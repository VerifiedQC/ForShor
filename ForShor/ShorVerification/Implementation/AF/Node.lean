import ForShor.ShorVerification.Implementation.AF.Adder
import ForShor.ShorVerification.Implementation.AF.Rows

/-!
# Ancilla-free phase products: the shaved node program (D7, D10)

The exact gate program of the ancilla-free Toom-Cook node (BUILD_SCOPE A §1.4–1.7, oracle
`build_scope/oracle/pp_af.py` with `Cfg(child = 'S', cmode = 'ccp', borrow = 'internal',
merge = False)`), as a list of `AF.Op`s over the operands' own qubits:

* **Limbs** (D7): `k` limbs of width `W`, the top one taking the rest; lower limbs unsigned, the top
  limb signed iff the operand is.
* **One side's departure** (A §1.4): the row is summed in place into its destination limb with
  in-place Cuccaro adders, one per NAF term. The carry-in is **borrowed internally**: the
  destination's own top bit, excluded from the residue `R`. Every overflow bit is reported to
  `onBit b γ` while it holds its value: the static bits first (`γ` from `sidePlan`), then each
  adder's carry between its two halves.
* **Point program** (A §1.5): x departs (taps against the untouched z limbs), z departs (taps against
  the x residue), the child on the two residues, z returns, x returns. The returns carry no phase.
* **Children** (A §1.6, the S convention of BUILD_SCOPE §3.2): every child is a signed phase product
  on the residues, preceded by the compensation taps that turn the residues' unsigned values into
  their two's-complement reading.
* **Controlled form** (A §1.7, `ccp`): adders uncontrolled, every tap a controlled tap and the child
  controlled.

No tap is dropped for its angle value (`AngleFree`, BUILD_SCOPE §3.3); the U-4 tap merge (A §9.4) is
not applied here.

The node's weights are a parameter (`c l` for point `l`); `AF/Body.lean` instantiates them with
`cramerCoeffFromPtsWidth` at `phaseLimbWidth`. Every function is total: on inputs outside the
construction's domain (a row without a `±1` entry, an empty residue) it emits nothing for that
piece; the dispatcher (`AF/Plan.lean`) only shaves where `AF.shaveable` holds.
-/

namespace Shor
namespace AF

open Operations

/-! ## Limbs and weights -/

/-- `k` limbs of `x` at limb width `W`; the top limb takes the rest. -/
def limbs (x : Reg) (k W : ℕ) : List Reg :=
  (List.range k).map fun j => if j + 1 = k then x.drop (j * W) else (x.drop (j * W)).take W

/-- Limb sign flags: only the top limb carries the operand's sign. -/
def limbFlags (k : ℕ) (signed : Bool) : List Bool :=
  (List.range k).map fun j => signed && decide (j + 1 = k)

/-- Bit weights of a `w`-bit register, unsigned or two's complement. -/
def wts (w : ℕ) (signed : Bool) : List ℤ :=
  (List.range w).map fun i => if signed && decide (i + 1 = w) then -((2 : ℤ) ^ i) else (2 : ℤ) ^ i

/-- The last qubit of a register (`0` if empty). -/
def lastQ (R : Reg) : ℕ := qAt R.qubits (R.width - 1)

/-! ## Operands of an evaluated product -/

/-- An operand of an evaluated phase product: `row r L f` reads `Σ_j r_j · val_{f_j}(L_j)`, and
`reg R s` reads `val_s(R)`. -/
inductive Spec where
  | row (r : List ℤ) (L : List Reg) (f : List Bool)
  | reg (R : Reg) (signed : Bool)

/-- The linear form of an operand over its (untouched) qubits. -/
def lin : Spec → List (ℕ × ℤ)
  | .reg R s => R.qubits.zip (wts R.width s)
  | .row r L f =>
      (List.range r.length).flatMap fun j =>
        if r.getD j 0 = 0 then []
        else
          let Lj := L.getD j Reg.empty
          (Lj.qubits.zip (wts Lj.width (f.getD j false))).map fun qw => (qw.1, r.getD j 0 * qw.2)

/-- A single-support row with entry `±1` is the limb itself, the sign moved into the angle. -/
def norm (sp : Spec) (a : Angle) : Spec × Angle :=
  match sp with
  | .row r L f =>
      match support r with
      | [j] =>
          if (r.getD j 0).natAbs = 1 then (.reg (L.getD j Reg.empty) (f.getD j false), a * ((r.getD j 0 : ℤ) : ℚ))
          else (sp, a)
      | _ => (sp, a)
  | .reg _ _ => (sp, a)

/-! ## One side's departure -/

/-- One in-place adder of a departure: `B += s · (A + cin)`, carry weight `κ = s · 2^(h + |A|)`. -/
structure Adder where
  A : List ℕ
  B : List ℕ
  s : ℤ
  kappa : ℤ

/-- The static data of one side's departure (`oracle/pp_af.side_plan`, internal borrow): the
static overflow bits with their weights (borrowed bit first), the adders, the residue and the
borrowed carry-in. -/
structure SidePlan where
  static : List (ℕ × ℤ)
  adders : List Adder
  R : Reg
  cin : ℕ

/-- Add `v` to the entry of `q` in an insertion-ordered map, appending it if new. -/
def accum (m : List (ℕ × ℤ)) (q : ℕ) (v : ℤ) : List (ℕ × ℤ) :=
  if m.any (fun e => e.1 = q) then m.map fun e => if e.1 = q then (e.1, e.2 + v) else e
  else m ++ [(q, v)]

/-- One term's contribution to the departure's static map, adders and injected total. -/
def sideStep (L : List Reg) (f : List Bool) (R : Reg) (md : ℕ)
    (acc : List (ℕ × ℤ) × List Adder × ℤ) (t : Term) : List (ℕ × ℤ) × List Adder × ℤ :=
  let Sj := L.getD t.j Reg.empty
  let wj := Sj.width
  let om := wts wj (f.getD t.j false)
  let a := min (md - t.h) wj
  let st := ((List.range wj).filter (a ≤ ·)).foldl
    (fun st i => accum st (qAt Sj.qubits i) (t.s * 2 ^ t.h * om.getD i 0)) acc.1
  if 1 ≤ a then
    let st := if f.getD t.j false && decide (a = wj) then
        accum st (qAt Sj.qubits (wj - 1)) (t.s * 2 ^ t.h * (-((2 : ℤ) ^ wj)))
      else st
    (st, acc.2.1 ++ [⟨Sj.qubits.take a, ((R.drop t.h).take a).qubits, t.s, t.s * 2 ^ (t.h + a)⟩],
      acc.2.2 + t.s * 2 ^ t.h)
  else (st, acc.2.1, acc.2.2)

/-- The departure plan of one side for a planned row (internal borrow). -/
def sidePlan (L : List Reg) (f : List Bool) (rp : RowPlan) : SidePlan :=
  let D := L.getD rp.d Reg.empty
  let md := D.width - 1
  let cin := lastQ D
  let R := D.take md
  let acc := rp.terms.foldl (sideStep L f R md) ([(cin, 0)], [], 0)
  let εd : ℤ := if f.getD rp.d false then -((2 : ℤ) ^ md) else (2 : ℤ) ^ md
  ⟨accum acc.1 cin (εd - acc.2.2), acc.2.1, R, cin⟩

/-- The departure program (`oracle/pp_af.depart`), over any op type that embeds `Op`. -/
def departWith {α : Type} (lift : Op → α) (sp : SidePlan) (onBit : ℕ → ℤ → List α) : List α :=
  (sp.static.flatMap fun e => onBit e.1 e.2) ++
    sp.adders.flatMap fun ad =>
      if 0 < ad.s then
        (majHalf ad.A ad.B sp.cin).map lift ++ onBit (qAt ad.A (ad.A.length - 1)) ad.kappa ++
          (umaHalf ad.A ad.B sp.cin).map lift
      else
        (umaHalf ad.A ad.B sp.cin).reverse.map lift ++ onBit (qAt ad.A (ad.A.length - 1)) ad.kappa ++
          (majHalf ad.A ad.B sp.cin).reverse.map lift

/-- The return of one side (`oracle/pp_af.ret`): the adders undone in reverse order, no carry out,
no phase. -/
def retOps (sp : SidePlan) : List Op :=
  sp.adders.reverse.flatMap fun ad =>
    let g := addNoCarry ad.A ad.B sp.cin
    if 0 < ad.s then g.reverse else g

/-! ## Children: the S convention -/

/-- Compensation taps (`oracle/pp_af.comp_taps`): `θ·val(X)·val(Z) − θ·⟦X⟧·⟦Z⟧` for operands read
unsigned (`sx`, `sz` false) or signed, using `val_u(R) = ⟦R⟧ + 2^m · top(R)`. -/
def compOps (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) : List Op :=
  let mx := X.width
  let mz := Z.width
  if !sx && !sz then
    tapBlock ctrl (lastQ X) ((List.range (mz - 1)).map fun j =>
        (qAt Z.qubits j, a * (2 : ℚ) ^ mx * (2 : ℚ) ^ j)) ++
      tapBlock ctrl (lastQ Z) ((List.range (mx - 1)).map fun i =>
        (qAt X.qubits i, a * (2 : ℚ) ^ mz * (2 : ℚ) ^ i))
  else if !sx then
    tapBlock ctrl (lastQ X) ((List.range mz).map fun j =>
      (qAt Z.qubits j, a * (2 : ℚ) ^ mx * ((wts mz true).getD j 0 : ℚ)))
  else if !sz then
    tapBlock ctrl (lastQ Z) ((List.range mx).map fun i =>
      (qAt X.qubits i, a * (2 : ℚ) ^ mz * ((wts mx true).getD i 0 : ℚ)))
  else []

/-- A child call in the S convention (`oracle/pp_af.call_child`): compensation, then the signed
child; nothing if either operand is empty. -/
def callChild (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) : List Op :=
  if X.width = 0 ∨ Z.width = 0 then []
  else
    compOps ctrl a X Z sx sz ++
      [match ctrl with
        | none => .child l a X Z
        | some c => .cchild l c a X Z]

/-! ## The evaluated product and the node -/

/-- Taps of the bit `b` (weight `γ`) against the linear form `P`, at angle `a`. -/
def tapsAgainst (ctrl : Option ℕ) (a : Angle) (P : List (ℕ × ℤ)) (b : ℕ) (γ : ℤ) : List Op :=
  tapBlock ctrl b (P.map fun pw => (pw.1, a * (γ : ℚ) * (pw.2 : ℚ)))

/-- The z half of an evaluated product, once x is a register: z departs against x, the child,
z returns. -/
def evalPPz (l : ℕ) (ctrl : Option ℕ) (a : Angle) (xs zs : Spec) : List Op :=
  match xs, zs with
  | .reg X sx, .row r L f =>
      match planRow r f with
      | none => []
      | some rp =>
          let a := a * (rp.sigma : ℚ)
          let sp := sidePlan L f rp
          departWith id sp (tapsAgainst ctrl a (lin (.reg X sx))) ++
            callChild l ctrl a X sp.R sx false ++ retOps sp
  | .reg X sx, .reg Z sz => callChild l ctrl a X Z sx sz
  | .row _ _ _, _ => []

/-- The evaluated product `exp(iπ·a·[c]·X·Z)` of two operands (`oracle/pp_af.eval_pp`, without the
U-4 context): x departs against the linear form of z, then `evalPPz` on the x residue, then x
returns. `l` is the point index the child is tagged with. -/
def evalPP (l : ℕ) (ctrl : Option ℕ) (a : Angle) (xs zs : Spec) : List Op :=
  let nx := norm xs a
  let nz := norm zs nx.2
  match nx.1 with
  | .row r L f =>
      match planRow r f with
      | none => []
      | some rp =>
          let a := nz.2 * (rp.sigma : ℚ)
          let sp := sidePlan L f rp
          departWith id sp (tapsAgainst ctrl a (lin nz.1)) ++
            evalPPz l ctrl a (.reg sp.R false) nz.1 ++ retOps sp
  | .reg X sx => evalPPz l ctrl nz.2 (.reg X sx) nz.1

/-- The shaved node on signed operands `x`, `z` at limb width `W`: the point programs of the
table's points in order, point `l` at angle `φ · c l`. -/
def nodeOps (k : ℕ) (pts : List Point) (c : ℕ → ℚ) (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (W : ℕ) : List Op :=
  let xl := limbs x k W
  let zl := limbs z k W
  let fl := limbFlags k true
  (List.range pts.length).flatMap fun l =>
    let r := row k (pts.getD l (.int 0))
    evalPP l ctrl (phi * c l) (.row r xl fl) (.row r zl fl)

end AF
end Shor
