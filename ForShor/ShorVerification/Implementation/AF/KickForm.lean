import ForShor.ShorVerification.Implementation.AF.Kick
import ForShor.ShorVerification.Implementation.AF.Body
import ForShor.ShorVerification.Implementation.ModularExponentiation.Statement
import ForShor.ShorVerification.Implementation.Readout.Support
import ForShor.ShorVerification.Framework.PhaseLeaf
import ForShor.ShorVerification.Framework.PrimitiveSynthesis

/-!
# The ancilla-free PhaseProduct in kick form: AF-B2u, AF-B2r, AF-B3 (M8; package P-AF11)

`build_scope/b2b3/B2B3_REPORT.md` §2, oracle `build_scope/b2b3/af_kick.py`. The AF node (`AF/Node.lean`)
is used unchanged: departures, borrowed carry, returns, per-point lowering, S children. Only the **tap
emission** changes. Every tap block `θ · b · Σ_R coef_R · val(R)` over partner registers `R` becomes, by
`b·p = (b + p − (b ⊕ p)) / 2` (`xor_identity`, proved):

* a fan-out `CNOT(b → R)`, a kick of `−θ/2 · val(R ⊕ b)`, the fan-out undone (`b` is never a target);
* a site kick of `θ/2 · Σω(R)` on `b`;
* `θ/2 · val(R)` deferred to the instance's accumulator and kicked at the flush points: after each
  side's departure, after a compensation, and at the end of a leaf.

A register of width `≥ mstar` is kicked as one register kick (`kreg`, a CMA-row gadget), and a narrower
one bit by bit (`kick`). With `mstar` above every width this is **AF-B2u** (the `uniform` contract);
otherwise it is **AF-B2r** (the `cma` leaf, `maxLeafBits` as the threshold). **AF-B3** is the site form
priced with the adaptive atlas, so it is the same circuit as AF-B2u with every site an atlas probe.

**Controlled taps** (owner's ruling): the `and` form, `θ·c·b·val(R) = θ·t·val(R)` with `t = c ∧ b` on one
clean transient. On the J5 board the transient is the **first qubit of the Step-3/4 scratch**
(`KickBoards.scratchHost`): untouched by Steps 1, 2 and 5 and returned exactly by Steps 3 and 4, so clean on the whole
support (`KickCert.ScratchHostStmt`). The flag, idle at Steps 1, 2 and 5 (`FlagHostStmt`), was the first host; it is
not clean there (it is `1` on part of the discarded-label mass after Step 4: P-AF16 finding T5). The `cnot` form (no transient, about twice
the kicks) is kept as an option.

`nodeOpsK` is the node program with block and flush events (`Ev`). `realise` runs the accumulator
(`KickTaps`) and gives the kick-form op list (`KOp`): CNOT, Toffoli, `kick`, `kreg`, children. Kicks become
gates through `Kick.siteKickOps` / `Kick.regKickOps` on the catalyst.

The claims are P-AF11's `Prop`s; the canaries are in `Emit/Tests/ShaveKickForm.lean`.
-/

namespace Shor
namespace AF
namespace KickForm

open Operations

/-! ## The parity identity -/

/-- `Σ ω · r` over (weight, bit) pairs. -/
def dot (l : List (ℤ × Bool)) : ℤ := (l.map fun p => p.1 * (if p.2 then 1 else 0)).sum

/-- **`b · p = (b + p − (b ⊕ p)) / 2`, summed over a register** (the identity behind every tap). -/
theorem xor_identity (b : Bool) (l : List (ℤ × Bool)) :
    2 * ((if b then 1 else 0) * dot l) =
      (if b then 1 else 0) * (l.map (·.1)).sum + dot l - dot (l.map fun p => (p.1, xor b p.2)) := by
  induction l with
  | nil => simp [dot]
  | cons p l ih =>
      obtain ⟨w, r⟩ := p
      simp only [dot, List.map_cons, List.sum_cons] at ih ⊢
      cases b <;> cases r <;> simp at ih ⊢ <;> linarith

/-! ## The kick-form ops -/

/-- An op of the kick form (angles in units of `π`, as `AF.Op`'s taps). -/
inductive KOp where
  | cnot (c t : ℕ)
  | tof (a b t : ℕ)
  | kick (q : ℕ) (θ : ℚ)
  | kreg (Q : List ℕ) (signed : Bool) (coef : ℚ)
  | child (θ : Angle) (X Z : Reg)
  | cchild (c : ℕ) (θ : Angle) (X Z : Reg)
  deriving Inhabited

/-- The configuration of the kick form. -/
structure Cfg where
  /-- Registers at least this wide are kicked whole (`kreg`). Above every width: AF-B2u. -/
  mstar : ℕ
  /-- The controlled `and` form (one transient); else the `cnot` form. -/
  ctlAnd : Bool := true
  /-- The transient of the `and` form (J5: the scratch's first qubit at Steps 1 and 5). -/
  t : ℕ := 0

/-- A partner: register, two's complement or not, coefficient. -/
abbrev Part := List ℕ × Bool × ℚ

/-- `Σω` of an `m`-bit register: `2^m − 1` unsigned, `−1` signed. -/
def sumw (m : ℕ) (s : Bool) : ℚ := if s then -1 else 2 ^ m - 1

/-- A register kick, whole or bit by bit. -/
def kreg' (cfg : Cfg) (Q : List ℕ) (s : Bool) (coef : ℚ) : List KOp :=
  if cfg.mstar ≤ Q.length then [.kreg Q s coef]
  else (Q.zip (wts Q.length s)).map fun qw => .kick qw.1 (coef * (qw.2 : ℚ))

/-- Add a term to an insertion-ordered accumulator keyed by the register. -/
def addAcc (d : List Part) (Q : List ℕ) (s : Bool) (coef : ℚ) : List Part :=
  if d.any (·.1 == Q) then d.map fun e => if e.1 == Q then (e.1, e.2.1, e.2.2 + coef) else e
  else d ++ [(Q, s, coef)]

/-- One uncontrolled block on bit `b` (`KickTaps._ublock`): ops, and the accumulator after it. -/
def ublock (cfg : Cfg) (b : ℕ) (regs : List Part) (acc : List Part) : List KOp × List Part :=
  let r := regs.foldl (fun (st : List KOp × ℚ × List Part) R =>
    let (Q, s, coef) := R
    let fan := Q.map fun q => KOp.cnot b q
    (st.1 ++ fan ++ kreg' cfg Q s (-coef / 2) ++ fan, st.2.1 + coef / 2 * sumw Q.length s,
      addAcc st.2.2 Q s (coef / 2))) ([], 0, acc)
  (r.1 ++ [.kick b r.2.1], r.2.2)

/-- The accumulators of one tap instance. -/
structure Acc where
  acc : List Part := []
  cacc : List Part := []

/-- One block (`KickTaps.block`), plain or controlled. -/
def block (cfg : Cfg) (ctrl : Option ℕ) (b : ℕ) (regs : List Part) (A : Acc) : List KOp × Acc :=
  let regs := regs.filter (·.1 ≠ [])
  if regs.isEmpty then ([], A)
  else match ctrl with
    | none => let r := ublock cfg b regs A.acc; (r.1, { A with acc := r.2 })
    | some c =>
        if cfg.ctlAnd then
          let r := ublock cfg cfg.t regs A.acc
          ([.tof c b cfg.t] ++ r.1 ++ [.tof c b cfg.t], { A with acc := r.2 })
        else
          let r1 := ublock cfg b (regs.map fun R => (R.1, R.2.1, R.2.2 / 2)) A.acc
          let r2 := ublock cfg b (regs.map fun R => (R.1, R.2.1, -R.2.2 / 2)) r1.2
          (r1.1 ++ [.cnot c b] ++ r2.1 ++ [.cnot c b],
            { acc := r2.2, cacc := regs.foldl (fun d R => addAcc d R.1 R.2.1 (R.2.2 / 2)) A.cacc })

/-- The flush (`KickTaps.flush`): the control block of the `cnot` form, then every deferred register. -/
def flush (cfg : Cfg) (ctrl : Option ℕ) (A : Acc) : List KOp :=
  let (pre, acc) := match ctrl, A.cacc with
    | some c, _ :: _ => ublock cfg c A.cacc A.acc
    | _, _ => ([], A.acc)
  pre ++ acc.flatMap fun R => kreg' cfg R.1 R.2.1 R.2.2

/-! ## The node with block and flush events -/

/-- An event of the node program: an arithmetic op, a tap block, a flush. -/
inductive Ev where
  | op (o : Op)
  | blk (b : ℕ) (regs : List Part)
  | fl

/-- The partner registers of an operand (`af_kick.regs_of`). -/
def regsOf : Spec → List (List ℕ × Bool × ℤ)
  | .reg R s => [(R.qubits, s, 1)]
  | .row r L f => (List.range r.length).filterMap fun j =>
      if r.getD j 0 = 0 then none else some ((L.getD j Reg.empty).qubits, f.getD j false, r.getD j 0)

def blocksAgainst (P : List (List ℕ × Bool × ℤ)) (a : Angle) (b : ℕ) (γ : ℤ) : List Ev :=
  [.blk b (P.map fun R => (R.1, R.2.1, a * (γ : ℚ) * (R.2.2 : ℚ)))]

/-- Compensation (`af_kick.comp_taps`) and the child, as `AF.callChild`. -/
def callChildK (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) : List Ev :=
  if X.width = 0 ∨ Z.width = 0 then []
  else
    let mx := X.width
    let mz := Z.width
    let comp : List Ev :=
      if !sx && !sz then
        [.blk (lastQ X) [(Z.qubits.take (mz - 1), false, a * 2 ^ mx)],
         .blk (lastQ Z) [(X.qubits.take (mx - 1), false, a * 2 ^ mz)]]
      else if !sx then [.blk (lastQ X) [(Z.qubits, true, a * 2 ^ mx)]]
      else if !sz then [.blk (lastQ Z) [(X.qubits, true, a * 2 ^ mz)]]
      else []
    comp ++ [.fl] ++
      [.op (match ctrl with
        | none => .child l a X Z
        | some c => .cchild l c a X Z)]

def evalPPzK (l : ℕ) (ctrl : Option ℕ) (a : Angle) (xs zs : Spec) : List Ev :=
  match xs, zs with
  | .reg X sx, .row r L f =>
      match planRow r f with
      | none => []
      | some rp =>
          let a := a * (rp.sigma : ℚ)
          let sp := sidePlan L f rp
          departWith Ev.op sp (blocksAgainst (regsOf (.reg X sx)) a) ++ [.fl] ++
            callChildK l ctrl a X sp.R sx false ++ (retOps sp).map Ev.op
  | .reg X sx, .reg Z sz => callChildK l ctrl a X Z sx sz
  | .row _ _ _, _ => []

/-- The evaluated product in kick form (`af_kick.eval_pp`, no U-4). -/
def evalPPK (l : ℕ) (ctrl : Option ℕ) (a : Angle) (xs zs : Spec) : List Ev :=
  let nx := norm xs a
  let nz := norm zs nx.2
  match nx.1 with
  | .row r L f =>
      match planRow r f with
      | none => []
      | some rp =>
          let a := nz.2 * (rp.sigma : ℚ)
          let sp := sidePlan L f rp
          departWith Ev.op sp (blocksAgainst (regsOf nz.1) a) ++ [.fl] ++
            evalPPzK l ctrl a (.reg sp.R false) nz.1 ++ (retOps sp).map Ev.op
  | .reg X sx => evalPPzK l ctrl nz.2 (.reg X sx) nz.1

/-- The shaved node in kick form (`nodeOps` with kick-form points). -/
def nodeOpsK (k : ℕ) (pts : List Point) (c : ℕ → ℚ) (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (W : ℕ) : List Ev :=
  let xl := limbs x k W
  let zl := limbs z k W
  let fl := limbFlags k true
  (List.range pts.length).flatMap fun l =>
    let r := row k (pts.getD l (.int 0))
    evalPPK l ctrl (phi * c l) (.row r xl fl) (.row r zl fl)

/-- The CPhase-grid leaf in kick form (`af_kick.leaf`): one block per bit of `X` against `Z`. -/
def leafK (a : Angle) (X Z : Reg) (sx sz : Bool) : List Ev :=
  ((List.range X.width).map fun i =>
    Ev.blk (qAt X.qubits i) [(Z.qubits, sz, a * ((wts X.width sx).getD i 0 : ℚ))]) ++ [.fl]

/-- **Realise** an event stream: the accumulator threaded through, every block and flush expanded. -/
def realise (cfg : Cfg) (ctrl : Option ℕ) (evs : List Ev) : List KOp :=
  (evs.foldl (fun (st : List KOp × Acc) e =>
    match e with
    | .op o =>
        (st.1 ++ (match o with
          | .cnot c t => [KOp.cnot c t]
          | .tof a b t => [.tof a b t]
          | .tap θ a b => [.cnot a b, .kick b (-θ / 2), .cnot a b, .kick a (θ / 2), .kick b (θ / 2)]
          | .ctap θ c a b => [.tof c a cfg.t, .cnot cfg.t b, .kick b (-θ / 2), .cnot cfg.t b, .kick cfg.t (θ / 2),
              .kick b (θ / 2), .tof c a cfg.t]
          | .child _ θ X Z => [.child θ X Z]
          | .cchild _ c θ X Z => [.cchild c θ X Z]), st.2)
    | .blk b regs => let r := block cfg ctrl b regs st.2; (st.1 ++ r.1, r.2)
    | .fl => (st.1 ++ flush cfg ctrl st.2, {})) ([], {})).1

/-! ## The three forms and the declarations that select them -/

/-- The kick forms. -/
inductive Form where
  /-- AF-B2u: every site kicked bit by bit (`uniform`, `catalyticB2`). -/
  | b2u
  /-- AF-B2r: registers of at least `mstar` bits kicked whole (`cma`, `maxLeafBits` the threshold). -/
  | b2r (mstar : ℕ)
  /-- AF-B3: the site form, every site an adaptive-atlas probe (`adaptiveB3`). -/
  | b3
  deriving DecidableEq, Repr

/-- The form a declaration selects beside `.shave`, if any (BUILD_SCOPE C §1.3 H7–H10, B2B3 §5). -/
def formOf (p : PrimitiveSynthesis) (l : PhaseLeaf) : Option Form :=
  match p, l with
  | .catalyticB2, _ => some .b2u
  | .adaptiveB3, _ => some .b3
  | .rossSelinger, .uniform => some .b2u
  | .rossSelinger, .cma _ (some k) _ => some (.b2r k)
  | .rossSelinger, .cma _ none _ => some (.b2r 0)
  | _, _ => none

/-- The configuration of a form, with the batching threshold above every width for the site forms. -/
def Form.cfg (f : Form) (t : ℕ) (big : ℕ) : Cfg :=
  match f with
  | .b2u | .b3 => { mstar := big, t := t }
  | .b2r k => { mstar := k, t := t }

/-! ## Statements (package P-AF11) -/

/-- One kick-form op on a bit state `σ` (read by `get`, a wire flipped by `fl`), with the phase of a kick
and of a register kick given by `kickPh` / `kregPh` (units of `π`). -/
def stepOn {σ : Type} (get : σ → ℕ → Bool) (fl : ℕ → σ → σ) (kickPh : ℚ → ℚ)
    (kregPh : List ℕ → Bool → ℚ → ℤ → ℚ) (st : σ × ℚ) (o : KOp) : σ × ℚ :=
  let (s, ph) := st
  let b := get s
  let valZ (Q : List ℕ) (sg : Bool) : ℤ :=
    ((List.range Q.length).map fun i => if b (qAt Q i) then (wts Q.length sg).getD i 0 else 0).sum
  match o with
  | .cnot c t => (if c ≠ t && b c then fl t s else s, ph)
  | .tof a c t => (if a ≠ c && a ≠ t && c ≠ t && b a && b c then fl t s else s, ph)
  | .kick q θ => (s, if b q then ph + kickPh θ else ph)
  | .kreg Q sg coef => (s, ph + kregPh Q sg coef (valZ Q sg))
  | .child θ X Z => (s, ph + θ * (sval (ExtReg.ofReg X) b : ℚ) * (sval (ExtReg.ofReg Z) b : ℚ))
  | .cchild c θ X Z =>
      (s, if b c then ph + θ * (sval (ExtReg.ofReg X) b : ℚ) * (sval (ExtReg.ofReg Z) b : ℚ) else ph)

/-- A kick-form stream with **exact** kicks on a bit state `σ`. -/
def runOn {σ : Type} (get : σ → ℕ → Bool) (fl : ℕ → σ → σ) (ops : List KOp) (s : σ) : σ × ℚ :=
  ops.foldl (stepOn get fl id fun _ _ coef v => coef * (v : ℚ)) (s, 0)

/-- The phase of a kick-form op stream on bits `s`, kicks taken as **exact phases** (the gadget lemmas
`Kick.SiteKickStmt` / `RegKickStmt` discharge them), and the bits after it. Children are their exact
products. In units of `π`. -/
def run (ops : List KOp) (s : ℕ → Bool) : (ℕ → Bool) × ℚ := runOn id flip ops s

/-- **Statement (P-AF11 core, `lowerPP_ket` at the node).** On disjoint operands where `T` shaves, the
kick-form body (kicks as exact phases) restores every wire, the transient included (which must start at
`0` and lie outside the operands and the control), and adds the product's phase. This is the `body_run`
shape for every configuration. -/
def NodeKickStmt : Prop :=
  ∀ (cfg : Cfg) (T : ToomCookTable) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg),
    T.Admissible → ExtReg.OwnedDisjoint x z → Shaveable T x.width z.width →
    (∀ c, ctrl = some c → c ∉ x.ownedQubits ∧ c ∉ z.ownedQubits ∧ c ≠ cfg.t) →
    cfg.t ∉ x.ownedQubits → cfg.t ∉ z.ownedQubits →
    ∀ s : ℕ → Bool, s cfg.t = false →
      run (realise cfg ctrl (nodeOpsK T.k T.pts (weight T x z) ctrl phi x.active z.active
          (phaseLimbWidth x z T.k))) s =
        (s, if ctrl.all s then phi * (sval x s : ℚ) * (sval z s : ℚ) else 0)

/-- **Statement (P-AF11).** The kick-form leaf is the CPhase grid's phase. -/
def LeafKickStmt : Prop :=
  ∀ (cfg : Cfg) (a : Angle) (X Z : Reg) (sx sz : Bool), Disjoint X Z →
    ∀ s : ℕ → Bool, (run (realise cfg none (leafK a X Z sx sz)) s).2 =
      a * ((List.range X.width).map fun i => if s (qAt X.qubits i) then ((wts X.width sx).getD i 0 : ℚ) else 0).sum *
        ((List.range Z.width).map fun j => if s (qAt Z.qubits j) then ((wts Z.width sz).getD j 0 : ℚ) else 0).sum

/-- A kick-form stream with every kick's turn **rounded**: a site kick to `W` bits (half up), a register
kick through its CMA rows at guard `G` (`Kick.realisedTurns`). Phases in units of `π`. -/
def roundTurn (W : ℕ) (t : ℚ) : ℚ :=
  let fr := t - (⌊t⌋ : ℚ)
  ((⌊fr * 2 ^ W + 1 / 2⌋ : ℤ) : ℚ) / 2 ^ W

/-- `runRounded` on a bit state `σ`. -/
def runRoundedOn {σ : Type} (get : σ → ℕ → Bool) (fl : ℕ → σ → σ) (W G : ℕ) (ops : List KOp) (s : σ) : ℚ :=
  (ops.foldl (stepOn get fl (fun θ => 2 * roundTurn W (θ / 2))
    fun _ _ coef v => 2 * Kick.realisedTurns v (Kick.rowsOfK (Kick.kConst (coef / 2) W G) W G) W G) (s, 0)).2

def runRounded (W G : ℕ) (ops : List KOp) (s : ℕ → Bool) : ℚ := runRoundedOn id flip W G ops s

/-- The distance of two phases (units of `π`) modulo `2`. -/
def circDist (a b : ℚ) : ℚ := |(a - b) - 2 * ((⌊(a - b) / 2 + 1 / 2⌋ : ℤ) : ℚ)|

/-- The worst-case certified error units of one register kick (`kick.units_star`). -/
def unitsStar (m : ℕ) (signed : Bool) (G : ℕ) : ℚ :=
  (2 : ℚ) ^ ((if signed then (m : ℤ) - 2 - G else (m : ℤ) - 1 - G)) + ((G + 1) / 2 : ℕ)

/-- **Statement (P-AF11, F5 rounding).** For every basis state, the rounded kick form is within
`2 · (sites/2 + Σ unitsStar) / 2^W` (units of `π`, i.e. `2π (…)/2^W` rad) of the exact kick form, modulo
a full turn. With `NodeKickStmt` this is the diagonal-error bound of WIRING §5. -/
def RoundingStmt : Prop :=
  ∀ (W G : ℕ) (ops : List KOp) (s : ℕ → Bool),
    let sites := (ops.filter fun o => match o with | .kick _ _ => true | _ => false).length
    let units := (ops.filterMap fun o => match o with
      | .kreg Q sg _ => some (unitsStar Q.length sg G) | _ => none).sum
    circDist (runRounded W G ops s) (run ops s).2 ≤ 2 * ((sites : ℚ) / 2 + units) / 2 ^ W

/-- **Statement (P-AF11, qubits).** The kick form adds only catalyst-class qubits: the gradient `W`
(AF-B2r; `b − 3` for AF-B2u), its carries (`W − 2`; `b − 3`), and the transient `t`. The transient is
the flag. This statement proves only that Steps 1, 2 and 5 do not *use* the flag; that it is *clean* (zero) there,
which `NodeKickStmt`'s transient needs, is not stated (M8 is not offered). -/
def FlagHostStmt : Prop :=
  ∀ (c N ctrl : ℕ) (data work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK data work)
    (_hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag), ctrl ≠ flag →
    flag ∉ (step1 c N ctrl data work hw).qubitSupport ∧ flag ∉ (step2 N data work hw).qubitSupport ∧
      flag ∉ (step5 (step5Constant c N) N ctrl data work hw).qubitSupport

end KickForm
end AF
end Shor
