import ForShor.ShorVerification.Implementation.AF.Plan

/-!
# Ancilla-free phase products: the structural census and the non-vacuity claim (T8, P-AF5)

`AF.Rec.census P wx wz` is the gate census (`GateResources`) of the ancilla-free lowering of a
signed phase product on operands of widths `wx`, `wz`, computed by a recursion on **widths only**:
it never builds a register or a gate list, so it can be evaluated by the kernel at 2048 bits
(B §6 R1). It mirrors the dispatcher (`AF/Plan.lean`) and the node program (`AF/Node.lean`):

* not shaved (no table, or not `shaveable`): the naive leaf, `wx · wz` taps;
* shaved: per point, the departures' taps (`(#static + #adders) × |partners|`: the z limbs of the
  row on the x side, the x residue on the z side), the adders (`8a − 2` CNOT and `4a − 2` Toffoli
  for an adder of width `a`, departure and return), the compensation taps and the child at the
  residue (or limb) widths, recursively; a child that is not narrower than its node is the leaf (as
  in `AF.opPlan`).

A tap is one `CPhase` (2 CNOT, 3 rotations) or, controlled, one `CCPhase` (2 CNOT, 2 Toffoli,
5 rotations). The count of distinct static bits of a departure is computed from the terms' adder
widths (`AF.Rec.sideShape`), as `AF.sidePlan`'s ordered map would merge them.

**Claims** (`Prop` definitions):
* `AF.Rec.CensusStmt P` / `CCensusStmt P`: the census is the resources of the lowered circuit,
  for every resource model and every pair of disjoint operands (`thm:census`).
* `AF.Rec.CensusBelowNaive P w` (decidable) and `AF.BelowNaiveStmt P w` (`lem:belowNaive`): at
  `w`-bit operands the ancilla-free circuit has strictly fewer gates than the naive leaf. With
  `CensusStmt` the first gives the second. Without it, every obligation of the lowerer would also
  hold for the naive all-leaf lowerer.
-/

namespace Shor
namespace AF
namespace Rec

open Operations

/-- `n` sequential copies of a resource vector (no ancilla). -/
def scale (n : ℕ) (r : GateResources) : GateResources :=
  { h := n * r.h, x := n * r.x, cnot := n * r.cnot, toffoli := n * r.toffoli, rz := n * r.rz }

/-- One tap: `CPhase`, or `CCPhase` when controlled. -/
def tapCost (cc : Bool) : GateResources :=
  if cc then { cnot := 2, toffoli := 2, rz := 5 } else { cnot := 2, rz := 3 }

/-- One in-place adder of width `a`, departure and return (`8a − 2` CNOT, `4a − 2` Toffoli). -/
def adderCost (a : ℕ) : GateResources := { cnot := 8 * a - 2, toffoli := 4 * a - 2 }

/-- The naive leaf on `wx × wz` operands. -/
def leaf (cc : Bool) (wx wz : ℕ) : GateResources := scale (wx * wz) (tapCost cc)

/-- Limb widths of a `w`-bit operand at limb width `W` (`AF.limbs`). -/
def limbWidths (w k W : ℕ) : List ℕ :=
  (List.range k).map fun j => if j + 1 = k then w - j * W else min W (w - j * W)

/-- Shape of one side's departure (`AF.sidePlan` without qubits): the number of distinct static
bits (the borrowed bit, the bits of each source limb at or above the smallest adder width of its
terms, and a source sign bit counted inside a full-width adder), and the adder widths. -/
def sideShape (ws : List ℕ) (f : List Bool) (rp : RowPlan) : ℕ × List ℕ :=
  let md := ws.getD rp.d 0 - 1
  let aOf : Term → ℕ := fun t => min (md - t.h) (ws.getD t.j 0)
  let js := (rp.terms.map (·.j)).dedup
  let nHi := js.foldl (fun acc j =>
    let tj := rp.terms.filter (·.j = j)
    let wj := ws.getD j 0
    let lo := (tj.map aOf).foldl min wj
    let sign := if f.getD j false && tj.any (fun t => decide (aOf t = wj ∧ 1 ≤ wj)) &&
        decide (lo = wj) then 1 else 0
    acc + (wj - lo) + sign) 0
  (1 + nHi, (rp.terms.map aOf).filter (1 ≤ ·))

/-- A child call (`AF.callChild`): compensation taps and the child, or the leaf if the child is not
narrower than `bound`. -/
def callChildCost (cc : Bool) (ch : ℕ → ℕ → GateResources) (bound cx cz : ℕ) (sx sz : Bool) :
    GateResources :=
  if cx = 0 ∨ cz = 0 then {}
  else
    let comp := if !sx && !sz then (cz - 1) + (cx - 1) else if !sx then cz else if !sz then cx else 0
    GateResources.seq (scale comp (tapCost cc))
      (if max cx cz < bound then ch cx cz else leaf cc cx cz)

/-- A multi-entry point (`AF.evalPP` on two rows). -/
def multiCost (cc : Bool) (ch : ℕ → ℕ → GateResources) (bound : ℕ) (r : List ℤ)
    (wsx wsz : List ℕ) (fl : List Bool) : GateResources :=
  match planRow r fl with
  | none => {}
  | some rp =>
      let sx := sideShape wsx fl rp
      let sz := sideShape wsz fl rp
      let pz := ((support r).map fun j => wsz.getD j 0).sum
      let mdx := wsx.getD rp.d 0 - 1
      let mdz := wsz.getD rp.d 0 - 1
      let taps := (sx.1 + sx.2.length) * pz + (sz.1 + sz.2.length) * mdx
      GateResources.seq (scale taps (tapCost cc))
        (GateResources.seq ((sx.2 ++ sz.2).foldl (fun acc a => GateResources.seq acc (adderCost a)) {})
          (callChildCost cc ch bound mdx mdz false false))

/-- One point of a node. -/
def pointCost (cc : Bool) (ch : ℕ → ℕ → GateResources) (bound : ℕ) (r : List ℤ)
    (wsx wsz : List ℕ) (fl : List Bool) : GateResources :=
  match support r with
  | [j] =>
      if (r.getD j 0).natAbs = 1 then
        callChildCost cc ch bound (wsx.getD j 0) (wsz.getD j 0) (fl.getD j false) (fl.getD j false)
      else multiCost cc ch bound r wsx wsz fl
  | _ => multiCost cc ch bound r wsx wsz fl

/-- The census with explicit fuel (each level narrows the operands, so `wx + wz + 1` suffices). -/
def censusFuel (P : ShorLoweringPolicy) (cc : Bool) : ℕ → ℕ → ℕ → GateResources
  | 0, wx, wz => leaf cc wx wz
  | fuel + 1, wx, wz =>
      match P.choose (max wx wz) with
      | none => leaf cc wx wz
      | some T =>
          if shaveable T wx wz then
            let W := min (wx / T.k) (wz / T.k)
            let wsx := limbWidths wx T.k W
            let wsz := limbWidths wz T.k W
            let fl := limbFlags T.k true
            (List.range T.pts.length).foldl (fun acc l =>
              GateResources.seq acc
                (pointCost cc (fun cx cz => censusFuel P cc fuel cx cz) (max wx wz)
                  (row T.k (T.pts.getD l (.int 0))) wsx wsz fl)) {}
          else leaf cc wx wz

/-- **The census** of the ancilla-free signed phase product on `wx × wz` operands. -/
def census (P : ShorLoweringPolicy) (wx wz : ℕ) : GateResources := censusFuel P false (wx + wz + 1) wx wz

/-- The census of the controlled product. -/
def cCensus (P : ShorLoweringPolicy) (wx wz : ℕ) : GateResources :=
  censusFuel P true (wx + wz + 1) wx wz

/-- **Statement (`thm:census`).** The census is the resources of the lowered ancilla-free circuit. -/
def CensusStmt (P : ShorLoweringPolicy) : Prop :=
  ∀ (M : LowGateResourceModel) (phi : Angle) (x z : ExtReg), ExtReg.OwnedDisjoint x z →
    LowGate.resources M (lowerGateRec (signedPlan P phi x z)) = census P x.width z.width

/-- **Statement.** The controlled twin. -/
def CCensusStmt (P : ShorLoweringPolicy) : Prop :=
  ∀ (M : LowGateResourceModel) (ctrl : ℕ) (phi : Angle) (x z : ExtReg),
    ExtReg.OwnedDisjoint x z → ExtReg.CtrlDisjoint ctrl x z →
    LowGate.resources M (lowerGateRec (cSignedPlan P ctrl phi x z)) = cCensus P x.width z.width

/-- The census at `w`-bit operands has strictly fewer gates than the naive leaf (decidable). -/
def CensusBelowNaive (P : ShorLoweringPolicy) (w : ℕ) : Prop :=
  (census P w w).totalGates < (leaf false w w).totalGates

instance (P : ShorLoweringPolicy) (w : ℕ) : Decidable (CensusBelowNaive P w) :=
  inferInstanceAs (Decidable (_ < _))

end Rec

/-- **Statement (`lem:belowNaive`).** At two `w`-bit disjoint operands the lowered ancilla-free
circuit has strictly fewer gates than ForShor's naive leaf on the same operands. -/
def BelowNaiveStmt (P : ShorLoweringPolicy) (w : ℕ) : Prop :=
  ∀ (M : LowGateResourceModel) (phi : Angle) (x z : ExtReg),
    x.width = w → z.width = w → ExtReg.OwnedDisjoint x z →
    (LowGate.resources M (lowerGateRec (signedPlan P phi x z))).totalGates <
      (LowGate.resources M (LowGate.Naive_SignedPhaseProd phi x z)).totalGates

end AF
end Shor
