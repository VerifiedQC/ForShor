import ForShor.ShorVerification.Implementation.AF.KickLower
import ForShor.ShorVerification.Implementation.QubitCount.Statement

/-!
# The kick forms' certificate statements, lemma and product level (K5; lane K)

`Prop` definitions only (the sketch-first packages prove them; `build_scope/lanes/K/CONSTRUCTION.md` §5–6).

**P-AF15a, the four lemmas the board layout needs** (each checked first on small cases, `lanes/K/cells/KCex.lean`):
* `Kick.SiteKickLowStmt` (O-1): the site kick on the **low `W − 3` qubits** of the gradient (AF-B2u's resident catalyst);
* `Kick.RegKickW2Stmt` (O-2): the register kick with **`W − 2` carries** (`RegKickStmt` assumes `W − 1`);
* `KickForm.RoundingGStmt` (O-3): `RoundingStmt` with a **per-register guard** `G(m, s)`;
* `KickForm.LeafRunStmt` (O-7): the leaf, **controlled or not**, restores every wire and the transient and adds
  `[c] · a · val(X) · val(Z)` (`LeafKickStmt` is uncontrolled and states the phase only).

**P-AF15, the bridge:**
* `KickLower.ProdOpsRunStmt`: the expanded stream of a whole product (every child in place) with exact kicks is the
  product's phase, every wire restored (`NodeKickStmt` + `LeafRunStmt` by fuel induction over `lowKOps`);
* `KickLower.ProdExactKetStmt`: its exact-phase circuit acts on kets as the product;
* `KickLower.GadgetTransportStmt` / `GadgetTransportLowStmt`: a child-free stream realised by the gadgets on the
  catalyst multiplies `ket ⊗ gradient` by the **rounded** phase (`runRoundedG`).

**P-AF16 (product level):** `KickLower.ProdApproxStmt`: the lowered product on `catState` is within
`π · boundG` of the exact product, AF-B2u, AF-B2r and AF-B3.

**P-AF16r, the restated interface** (P-AF16 run 1's sketch, findings T1–T4; T5 is a lowering repair, `ShaveKickBoards`):
* T1: AF-B2u's threshold `bigMstar = 2^30` is reached on registers at least `2^30` wide, which emit a register kick on
  the low catalyst. Every product statement assumes `x.width, z.width < bigMstar` for AF-B2u (`B2uWidthsOK`);
* T2: the transient premise (`ProdHyps`, `bit t = false`) is now stated for the configuration's transient `tc`, which
  the lowering sets to `KLayout.tIdle` for every uncontrolled product (their streams never name it);
* T3: `ProdDiagStmt`: the lowered product acts **diagonally** on `catState b`, by a rational angle within `boundG` of
  the exact one (`circDist`). A norm bound per basis state does not bound the operator on superpositions;
* T4: `SiteRunStmt`, `SiteDiagStmt`: the same for a macro site's stream (`siteOps`: strip blocks, compensation taps,
  children) and for the hybrid's unsigned product (`usingOps`), whose phase is the **unsigned** product.

**P-AF17 (product level):** `KickLower.PPKickPeakStmt`: the lowered product peaks at most at the operands plus
the catalyst plus the carries (the carries live only inside a kick: `inWindow`).
-/

namespace Shor
namespace AF

namespace Kick

/-- **The low `L = g.width` qubits of a `W`-qubit gradient**: `2^(−L/2) Σ_{k < 2^L} exp(−2πik/2^W) |k⟩` on `g`. The
three coarsest qubits of `gradient W` are a product factor that no site kick touches, so AF-B2u keeps only these
(`W − 3` resident qubits, the contract's `b − 3`). -/
noncomputable def gradientLow (qs : QSemantics) [RegEncoding qs.Basis] (W : ℕ) (g : Reg) (b : qs.Basis) :
    qs.State :=
  ∑ k ∈ Finset.range (2 ^ g.width),
    ((Real.sqrt (2 ^ g.width))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) : ℂ) •
      qs.ket (RegEncoding.writeNat g k b)

/-- **Statement (O-1).** `SiteKickStmt` on the low `W − 3` qubits of the gradient. -/
def SiteKickLowStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (W K q : ℕ) (g car : Reg) (b : qs.Basis), 4 ≤ W → g.width = W - 3 →
    q ∉ g.qubits → q ∉ car.qubits → Disjoint g car → W - 3 ≤ car.width →
    (∀ p ∈ car.qubits, RegEncoding.bit p b = false) →
    LowerGateClass.evalL (qs := qs)
        (lower W (siteKickOps q K W (qAt g.qubits) (fun i => qAt car.qubits (i - 1)))) (gradientLow qs W g b) =
      Complex.exp (2 * Real.pi * Complex.I * ((K * (if RegEncoding.bit q b then 1 else 0) : ℕ) : ℂ) / 2 ^ W) •
        gradientLow qs W g b

/-- **Statement (O-2).** `RegKickStmt` with `W − 2` carries: `rowOps` names the carries `c 1 … c (L − 2)` only. -/
def RegKickW2Stmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (W G : ℕ) (V : Reg) (signed : Bool) (K : ℕ) (g car : Reg) (b : qs.Basis), 3 ≤ W → g.width = W →
    (signed = true → 0 < V.width) →
    Disjoint V g → Disjoint V car → Disjoint g car → W - 2 ≤ car.width →
    (∀ p ∈ car.qubits, RegEncoding.bit p b = false) →
    LowerGateClass.evalL (qs := qs)
        (lower W (regKickOps V.qubits signed (rowsOfK K W G) W G (qAt g.qubits) (fun i => qAt car.qubits (i - 1))))
        (gradient qs W g b) =
      Complex.exp (2 * Real.pi * Complex.I *
          ((realisedTurns (if signed then extToInt (ExtReg.ofReg V) b else (RegEncoding.toNat V b : ℤ))
            (rowsOfK K W G) W G : ℚ) : ℂ)) •
        gradient qs W g b

end Kick

namespace KickForm

/-- `runRoundedOn` with the guard of each register kick read off its width and signedness. -/
def runRoundedGOn {σ : Type} (get : σ → ℕ → Bool) (fl : ℕ → σ → σ) (W : ℕ) (Gf : ℕ → Bool → ℕ) (ops : List KOp)
    (s : σ) : ℚ :=
  (ops.foldl (stepOn get fl (fun θ => 2 * roundTurn W (θ / 2))
    fun Q sg coef v =>
      2 * Kick.realisedTurns v (Kick.rowsOfK (Kick.kConst (coef / 2) W (Gf Q.length sg)) W (Gf Q.length sg)) W
        (Gf Q.length sg)) (s, 0)).2

def runRoundedG (W : ℕ) (Gf : ℕ → Bool → ℕ) (ops : List KOp) (s : ℕ → Bool) : ℚ := runRoundedGOn id flip W Gf ops s

/-- The rounding bound of a stream with per-register guards (units of `π`). -/
def boundG (W : ℕ) (Gf : ℕ → Bool → ℕ) (ops : List KOp) : ℚ :=
  let sites := (ops.filter fun o => match o with | .kick _ _ => true | _ => false).length
  let units := (ops.filterMap fun o => match o with
    | .kreg Q sg _ => some (unitsStar Q.length sg (Gf Q.length sg)) | _ => none).sum
  2 * ((sites : ℚ) / 2 + units) / 2 ^ W

/-- **Statement (O-3).** `RoundingStmt` with a per-register guard. -/
def RoundingGStmt : Prop :=
  ∀ (W : ℕ) (Gf : ℕ → Bool → ℕ) (ops : List KOp) (s : ℕ → Bool),
    circDist (runRoundedG W Gf ops s) (KickForm.run ops s).2 ≤ boundG W Gf ops

/-- The value of a register on bits, unsigned or two's complement (`LeafKickStmt`'s form). -/
def valOn (R : Reg) (sg : Bool) (s : ℕ → Bool) : ℚ :=
  ((List.range R.width).map fun i => if s (qAt R.qubits i) then ((wts R.width sg).getD i 0 : ℚ) else 0).sum

/-- **Statement (O-7).** The kick-form leaf, controlled or not, restores every wire (the transient, which starts at
`0`, included) and adds `[c] · a · val(X) · val(Z)`. -/
def LeafRunStmt : Prop :=
  ∀ (cfg : Cfg) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool), Disjoint X Z →
    (∀ c, ctrl = some c → c ∉ X.qubits ∧ c ∉ Z.qubits ∧ c ≠ cfg.t) →
    cfg.t ∉ X.qubits → cfg.t ∉ Z.qubits →
    ∀ s : ℕ → Bool, s cfg.t = false →
      KickForm.run (realise cfg ctrl (leafK a X Z sx sz)) s =
        (s, if ctrl.all s then a * valOn X sx s * valOn Z sz s else 0)

end KickForm

namespace KickLower

open KickForm

/-- The qubits a kick op names. -/
def _root_.Shor.AF.KickForm.KOp.qubits : KOp → List ℕ
  | .cnot c t => [c, t]
  | .tof a b t => [a, b, t]
  | .kick q _ => [q]
  | .kreg Q _ _ => Q
  | .child _ X Z => X.qubits ++ Z.qubits
  | .cchild c _ X Z => c :: (X.qubits ++ Z.qubits)

def _root_.Shor.AF.KickForm.KOp.isChild : KOp → Bool
  | .child .. | .cchild .. => true
  | _ => false

/-- The hypotheses on a product's operands, control and transient (`NodeKickStmt`'s). -/
def ProdHyps (cfg : Cfg) (ctrl : Option ℕ) (x z : ExtReg) : Prop :=
  ExtReg.OwnedDisjoint x z ∧ (∀ c, ctrl = some c → c ∉ x.ownedQubits ∧ c ∉ z.ownedQubits ∧ c ≠ cfg.t) ∧
    cfg.t ∉ x.ownedQubits ∧ cfg.t ∉ z.ownedQubits

/-- **Statement (P-AF15, bit level).** The expanded stream of a whole product, kicks exact: every wire restored (the
transient included), the product's phase added. Every policy, tree, configuration and control. -/
def ProdOpsRunStmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg),
    P.Admissible → ProdHyps cfg ctrl x z →
    ∀ s : ℕ → Bool, s cfg.t = false →
      KickForm.run (prodOps P t cfg ctrl phi x z) s =
        (s, if ctrl.all s then phi * (sval x s : ℚ) * (sval z s : ℚ) else 0)

/-- **Statement (P-AF15, gate level, exact phases).** -/
def ProdExactKetStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg)
    (b : qs.Basis),
    P.Admissible → ProdHyps cfg ctrl x z → RegEncoding.bit cfg.t b = false →
      LowerGateClass.evalL (qs := qs) (opsLow .exact (prodOps P t cfg ctrl phi x z)) (qs.ket b) =
        Complex.exp (((Angle.toReal (if ctrl.all (RegEncoding.bit · b) then
            phi * (sval x (RegEncoding.bit · b) : ℚ) * (sval z (RegEncoding.bit · b) : ℚ) else 0) : ℝ) : ℂ) *
          Complex.I) • qs.ket b

/-- The hypotheses of a gadget run: a child-free stream that names neither catalyst nor carries, whose register
kicks are on duplicate-free (and, signed, nonempty) registers, which restores its bits, on a state with clean carries. -/
def GadgetHyps (qs : QSemantics) [RegEncoding qs.Basis] (lay : KLayout) (ops : List KOp) (b : qs.Basis) : Prop :=
  Disjoint lay.cat lay.car ∧
    (∀ o ∈ ops, o.isChild = false ∧ ∀ q ∈ o.qubits, q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits) ∧
    (∀ o ∈ ops, ∀ (Q : List ℕ) (sg : Bool) (c : ℚ), o = .kreg Q sg c → Q.Nodup ∧ (sg = true → 0 < Q.length)) ∧
    (∀ q ∈ lay.car.qubits, RegEncoding.bit q b = false) ∧
    (KickForm.run ops (RegEncoding.bit · b)).1 = (RegEncoding.bit · b)

/-- **Statement (P-AF15, the gadgets, AF-B2r layout).** The stream realised by the gadgets on a `W`-qubit catalyst
with `W − 2` carries multiplies `ket ⊗ gradient` by the rounded phase. -/
def GadgetTransportStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (p : KParams) (lay : KLayout) (ops : List KOp) (b : qs.Basis),
    4 ≤ p.W → lay.cat.width = p.W → p.W - 2 ≤ lay.car.width → GadgetHyps qs lay ops b →
      LowerGateClass.evalL (qs := qs) (opsLow (.gadget p lay) ops) (Kick.gradient qs p.W lay.cat b) =
        Complex.exp (((Angle.toReal (runRoundedG p.W p.G ops (RegEncoding.bit · b)) : ℝ) : ℂ) * Complex.I) •
          Kick.gradient qs p.W lay.cat b

/-- **Statement (P-AF15, the gadgets, AF-B2u layout).** Site kicks only, on the low `W − 3` catalyst qubits with
`W − 3` carries. -/
def GadgetTransportLowStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (p : KParams) (lay : KLayout) (ops : List KOp) (b : qs.Basis),
    4 ≤ p.W → lay.cat.width = p.W - 3 → p.W - 3 ≤ lay.car.width → GadgetHyps qs lay ops b →
    (∀ o ∈ ops, match o with | .kreg .. => False | _ => True) →
      LowerGateClass.evalL (qs := qs) (opsLow (.gadget p lay) ops) (Kick.gradientLow qs p.W lay.cat b) =
        Complex.exp (((Angle.toReal (runRoundedG p.W p.G ops (RegEncoding.bit · b)) : ℝ) : ℂ) * Complex.I) •
          Kick.gradientLow qs p.W lay.cat b

/-- The catalyst state of a form: the gradient (AF-B2r), its low `W − 3` qubits (AF-B2u), none (AF-B3). -/
noncomputable def catState (qs : QSemantics) [RegEncoding qs.Basis] (f : Form) (p : KParams) (lay : KLayout)
    (b : qs.Basis) : qs.State :=
  match f with
  | .b2r _ => Kick.gradient qs p.W lay.cat b
  | .b2u => Kick.gradientLow qs p.W lay.cat b
  | .b3 => qs.ket b

/-- The layout a form needs (`KLayout.above` gives it). -/
def LayoutFits (f : Form) (p : KParams) (lay : KLayout) : Prop :=
  4 ≤ p.W ∧ Disjoint lay.cat lay.car ∧
  match f with
  | .b2r _ => lay.cat.width = p.W ∧ p.W - 2 ≤ lay.car.width
  | .b2u => lay.cat.width = p.W - 3 ∧ p.W - 3 ≤ lay.car.width
  | .b3 => True

/-- The product's qubits (operands' owned qubits, control, transient) avoid the catalyst and the carries. -/
def Apart (lay : KLayout) (ctrl : Option ℕ) (x z : ExtReg) : Prop :=
  ∀ q, (q ∈ x.ownedQubits ∨ q ∈ z.ownedQubits ∨ ctrl = some q ∨ q = lay.t) →
    q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits

/-- **Statement (P-AF16, one product).** The kick-form product on the catalyst state is within `π · boundG` of the
exact product (AF-B3: equal). AF-B2u below its threshold (T1; P-AF16 run 1 proves this form, `thm_prod_bdd`). -/
def ProdApproxStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (P : ShorLoweringPolicy) (t : ShorLoweringTree) (f : Form) (p : KParams) (lay : KLayout) (ctrl : Option ℕ)
    (phi : Angle) (x z : ExtReg) (b : qs.Basis),
    P.Admissible → LayoutFits f p lay → (f = .b2u → x.width < 2 ^ 30 ∧ z.width < 2 ^ 30) →
    ProdHyps (f.config p lay.t) ctrl x z → Apart lay ctrl x z →
    RegEncoding.bit lay.t b = false → (∀ q ∈ lay.car.qubits, RegEncoding.bit q b = false) →
      let ops := prodOps P t (f.config p lay.t) ctrl phi x z
      ‖LowerGateClass.evalL (qs := qs) (opsLow (f.realisation p lay) ops) (catState qs f p lay b) -
          Complex.exp (((Angle.toReal (if ctrl.all (RegEncoding.bit · b) then
              phi * (sval x (RegEncoding.bit · b) : ℚ) * (sval z (RegEncoding.bit · b) : ℚ) else 0) : ℝ) : ℂ) *
            Complex.I) • catState qs f p lay b‖ ≤
        (match f with | .b3 => 0 | _ => Real.pi * (boundG p.W p.G ops : ℝ))

/-! ## P-AF16r: the restated interface -/

/-- T1: under AF-B2u no register reaches the threshold `bigMstar`. -/
def B2uWidthsOK (f : Form) (wx wz : ℕ) : Prop := f = .b2u → wx < bigMstar ∧ wz < bigMstar

/-- The product's qubits and the configuration's transient `tc` avoid the catalyst and the carries. -/
def ApartT (lay : KLayout) (tc : ℕ) (ctrl : Option ℕ) (x z : ExtReg) : Prop :=
  ∀ q, (q ∈ x.ownedQubits ∨ q ∈ z.ownedQubits ∨ ctrl = some q ∨ q = tc) → q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits

/-- The exact phase of a signed product on the bits of `b` (units of `π`). -/
def prodPhase {B : Type} [RegEncoding B] (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg) (b : B) : Angle :=
  if ctrl.all (RegEncoding.bit · b) then
    phi * (sval x (RegEncoding.bit · b) : ℚ) * (sval z (RegEncoding.bit · b) : ℚ) else 0

/-- The exact phase of an unsigned product on the bits of `b` (units of `π`). -/
def usingPhase {B : Type} [RegEncoding B] (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (b : B) : Angle :=
  if ctrl.all (RegEncoding.bit · b) then
    phi * KickForm.valOn x false (RegEncoding.bit · b) * KickForm.valOn z false (RegEncoding.bit · b) else 0

/-- The rounding allowance of a form on a stream: `boundG` (AF-B3: exact). -/
def allowance (f : Form) (p : KParams) (ops : List KOp) : ℚ :=
  match f with | .b3 => 0 | _ => boundG p.W p.G ops

/-- **Statement (P-AF16r, T1–T3, one product).** The lowered product multiplies `catState b` by `exp(iπα)` for a
rational `α` within `allowance` of the exact phase (mod 2). -/
def ProdDiagStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (P : ShorLoweringPolicy) (t : ShorLoweringTree) (f : Form) (p : KParams) (lay : KLayout) (tc : ℕ)
    (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg) (b : qs.Basis),
    P.Admissible → LayoutFits f p lay → B2uWidthsOK f x.width z.width → ProdHyps (f.config p tc) ctrl x z →
    ApartT lay tc ctrl x z → RegEncoding.bit tc b = false → (∀ q ∈ lay.car.qubits, RegEncoding.bit q b = false) →
      let ops := prodOps P t (f.config p tc) ctrl phi x z
      ∃ α : Angle,
        LowerGateClass.evalL (qs := qs) (opsLow (f.realisation p lay) ops) (catState qs f p lay b) =
          Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) • catState qs f p lay b ∧
        circDist α (prodPhase ctrl phi x z b) ≤ allowance f p ops

/-- **Statement (P-AF16r, T4, bit level).** A macro site's stream (`ρ ≥ 1`) and the unsigned product's stream, kicks
exact, restore every wire (the transient included) and add the **unsigned** product's phase. -/
def SiteRunStmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cfg : Cfg) (rho : ℚ) (ctrl : Option ℕ) (phi : Angle) (x z : Reg),
    P.Admissible → 1 ≤ rho → ProdHyps cfg ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) →
    ∀ s : ℕ → Bool, s cfg.t = false →
      let ph := if ctrl.all s then phi * KickForm.valOn x false s * KickForm.valOn z false s else 0
      KickForm.run (siteOps P t cfg rho ctrl phi x z) s = (s, ph) ∧
        KickForm.run (usingOps P t cfg ctrl phi x z) s = (s, ph)

/-- **Statement (P-AF16r, T3–T4, one site).** The lowered site (`siteK`) and the lowered unsigned product act
diagonally on `catState b`, within `allowance` of the unsigned product's phase. -/
def SiteDiagStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (P : ShorLoweringPolicy) (t : ShorLoweringTree) (f : Form) (p : KParams) (lay : KLayout) (tc : ℕ) (rho : ℚ)
    (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (b : qs.Basis),
    P.Admissible → 1 ≤ rho → LayoutFits f p lay → B2uWidthsOK f x.width z.width →
    ProdHyps (f.config p tc) ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) → ApartT lay tc ctrl (ExtReg.ofReg x) (ExtReg.ofReg z) →
    RegEncoding.bit tc b = false → (∀ q ∈ lay.car.qubits, RegEncoding.bit q b = false) →
      (let ops := siteOps P t (f.config p tc) rho ctrl phi x z
       ∃ α : Angle,
        LowerGateClass.evalL (qs := qs) (opsLow (f.realisation p lay) ops) (catState qs f p lay b) =
          Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) • catState qs f p lay b ∧
        circDist α (usingPhase ctrl phi x z b) ≤ allowance f p ops) ∧
      (let ops := usingOps P t (f.config p tc) ctrl phi x z
       ∃ α : Angle,
        LowerGateClass.evalL (qs := qs) (opsLow (f.realisation p lay) ops) (catState qs f p lay b) =
          Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) • catState qs f p lay b ∧
        circDist α (usingPhase ctrl phi x z b) ≤ allowance f p ops)

/-- **Statement (P-AF17, one product).** The lowered product (AF-B2u / AF-B2r, uncontrolled) peaks at most at the
operands, the catalyst and the carries, counted from the operands and the resident catalyst.
AF-B2u below its threshold (`B2uWidthsOK`; P-AF17r run 1: without it a register of width `≥ 2^30` emits a register
kick on the low catalyst, whose row ops name gradient index `W − 2 ≥ cat.width`, a qubit outside the counted set). -/
def PPKickPeakStmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (t : ShorLoweringTree) (f : Form) (p : KParams) (lay : KLayout) (phi : Angle)
    (x z : ExtReg),
    P.Admissible → f ≠ .b3 → LayoutFits f p lay → B2uWidthsOK f x.width z.width →
    ProdHyps (f.config p lay.t) none x z → Apart lay none x z →
      (lowerPhaseProductK P t (f.realisation p lay) (f.config p lay.t) phi x z).peakQubitsFor P.negation
          (regQubitSet x.active ∪ regQubitSet z.active ∪ regQubitSet lay.cat) ≤
        x.width + z.width + lay.cat.width + lay.car.width

end KickLower
end AF
end Shor
