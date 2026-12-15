/-
Provenance (W1 E-D3, R7). New, except the section `Diag`, which is copied from
`projects/quantum_wiring/extensions/shortdlp_submissions/bridge/PTPJoin.lean` (section J2: `ket_orthonormal`,
`ket_span_top`, `ketBasis`, `coe_ketBasis`, `diagIso`, `diagIso_ket`; repository `extensions/shortdlp_submissions`,
file commit a335b6c, HEAD 6fb11a4; written against ForShor a4628e5). PTPJoin's J1, J3, padded lowering and `phaseOp`
are not ported: the ancilla-free PTP needs none of them.
-/
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.Proofs
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.States
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# W1: the uncontrolled phase triple products U1 and U5 (E-D3)

W1 (the stepping-stone circuit: windowed ForShor Algorithm 1 on variant (e)'s schedule with the joint `A1 | A5`
lookup; **not** variant (e) itself) loads the step-1 and step-5 phases with an *uncontrolled* phase triple product
on unsigned registers:

  `U1 : |L1⟩|x⟩|t⟩ ↦ exp(iπ · (2/N) · L1 · x · t)`,  `U5 : |r⟩|L5⟩|t⟩ ↦ exp(−iπ · (2/N) · r · L5 · t)`,

realised by ForShor's ancilla-free PhaseTripleProduct `PTP.AF.lowerFuel` over the closed ancilla-free
phase-product lowerer `PhaseProductLowerer.ofPolicyShaved`, with all three sign flags `false` (`ptpU`).

* `ptpU_ket`: the ket law, `lowerFuel_ket` at flags `false`.
* `ptpU_eq_diag` (**R7, the state-level lift**): on every state, `ptpU` is the diagonal isometry of its eigenphases
  (ForShor proves the state-level form `ptpCorrect` only for the signed `lower`); `ptpU_norm`, `ptpU_cc`.
* `ptpU_eq_CSPP`, `ptpU_eq_id`: on a sector where the product of the three unsigned reads is `T` times the signed
  reads of `x`, `z` and a control qubit is set, `ptpU` is ForShor's `CSignedPhaseProd ctrl (a·T) x z`; on a sector
  where the product is `0` it is the identity. These are the pieces W1's block agreement uses.
* `AFWidthWitness`, `W1PtWidths` (**R7, the width witness**, Prop): at (e)'s operand widths `(2048, 2048, 2106)`
  (U1) and `(2049, 2048, 2106)` (U5) the policy passes its check and the AF lowering's top level is a node (a table
  is chosen and the common limb width is positive). `afPtp2048_W1PtWidths`: kernel-checked for ForShor's
  `AfPtp2048` policy.

Correctness does not need the width witness (`lowerFuel_ket` holds whatever the policy chooses, leaves included);
the witness only says the recursion is not the bare leaf at these widths.
-/

namespace Shor.W1.PTP

open Shor Shor.PTP Shor.PTP.AF

/-! ## Diag (copied from QW PTPJoin J2) -/

section Diag

variable (qs : QSemantics)

theorem ket_orthonormal : Orthonormal ℂ qs.ket :=
  ⟨fun b => ket_norm_one qs b, fun _ _ h => qs.ket_inner_eq_zero_of_ne h⟩

theorem ket_span_top : ⊤ ≤ Submodule.span ℂ (Set.range qs.ket) := by
  intro ψ _
  exact qs.state_induction (fun ψ => ψ ∈ Submodule.span ℂ (Set.range qs.ket))
    (Submodule.zero_mem _) (fun _ _ h1 h2 => Submodule.add_mem _ h1 h2)
    (fun a _ h => Submodule.smul_mem _ a h) (fun b => Submodule.subset_span ⟨b, rfl⟩) ψ

/-- The kets as a basis of the state space (`QSemantics.state_induction` and orthonormality). -/
noncomputable def ketBasis : Module.Basis qs.Basis ℂ qs.State :=
  Module.Basis.mk (ket_orthonormal qs).linearIndependent (ket_span_top qs)

theorem coe_ketBasis : ⇑(ketBasis qs) = qs.ket := Module.Basis.coe_mk _ _

/-- The diagonal operator with unit-modulus entries `c`, as a linear isometry. -/
noncomputable def diagIso (c : qs.Basis → ℂ) (hc : ∀ b, ‖c b‖ = 1) : qs.State →ₗᵢ[ℂ] qs.State :=
  LinearMap.isometryOfOrthonormal ((ketBasis qs).constr ℂ (fun b => c b • qs.ket b))
    (v := ketBasis qs) (by rw [coe_ketBasis]; exact ket_orthonormal qs) (by
      have hfun : (⇑((ketBasis qs).constr ℂ (fun b => c b • qs.ket b)) ∘ ⇑(ketBasis qs)) =
          fun b => c b • qs.ket b := by
        funext b
        simp [Module.Basis.constr_basis]
      rw [hfun]
      refine ⟨fun b => by rw [norm_smul, hc, ket_norm_one, mul_one], fun b b' h => ?_⟩
      simp only [inner_smul_left, inner_smul_right, qs.ket_inner_eq_zero_of_ne h, mul_zero])

theorem diagIso_ket (c : qs.Basis → ℂ) (hc : ∀ b, ‖c b‖ = 1) (b : qs.Basis) :
    diagIso qs c hc (qs.ket b) = c b • qs.ket b := by
  have h := Module.Basis.constr_basis (ketBasis qs) ℂ (fun b => c b • qs.ket b) b
  rw [coe_ketBasis] at h
  simpa [diagIso] using h

end Diag

/-! ## The gate and its ket law -/

/-- **W1's phase triple product** (E-D3): the ancilla-free PTP of policy `Pt` over the closed ancilla-free
phase-product lowerer of `P`, on three registers read **unsigned** (flags `false`), with the fuel `lower` uses. -/
noncomputable def ptpU (Pt : PTPPolicy) (P : ShorLoweringPolicy) (a : Angle) (X Y Z : Reg) : LowGate :=
  lowerFuel Pt (PhaseProductLowerer.ofPolicyShaved P) (X.width + Y.width + Z.width + 1) a X Y Z false false false

/-- The eigenphase of `ptpU` on a basis state: `exp(iπ a · X · Y · Z)`, unsigned reads. -/
noncomputable def eigenU {B : Type*} [RegEncoding B] (a : Angle) (X Y Z : Reg) (b : B) : ℂ :=
  Complex.exp (((Angle.toReal a : ℝ) : ℂ) * Complex.I *
    (((valf false X b : ℤ) : ℂ) * ((valf false Y b : ℤ) : ℂ) * ((valf false Z b : ℤ) : ℂ)))

theorem norm_eigenU {B : Type*} [RegEncoding B] (a : Angle) (X Y Z : Reg) (b : B) :
    ‖eigenU a X Y Z b‖ = 1 := by
  unfold eigenU
  have h : ((Angle.toReal a : ℝ) : ℂ) * Complex.I *
      (((valf false X b : ℤ) : ℂ) * ((valf false Y b : ℤ) : ℂ) * ((valf false Z b : ℤ) : ℂ)) =
      (((Angle.toReal a * ((valf false X b * valf false Y b * valf false Z b : ℤ) : ℝ) : ℝ) : ℂ)) *
        Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem valf_false {B : Type*} [RegEncoding B] (R : Reg) (b : B) :
    valf false R b = ((RegEncoding.toNat R b : ℕ) : ℤ) := rfl

theorem ofPolicyShaved_need_zero (P : ShorLoweringPolicy) :
    (PhaseProductLowerer.ofPolicyShaved P).need = fun _ _ => (0, 0) := rfl

section Eval

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- **The ket law of `ptpU`** (`lowerFuel_ket` at flags `false`). -/
theorem ptpU_ket {Pt : PTPPolicy} (hPt : Pt.check = true) {P : ShorLoweringPolicy} (hP : P.Admissible)
    (a : Angle) {X Y Z : Reg} (hO : Operands X Y Z) (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (ptpU Pt P a X Y Z) (qs.ket b) = eigenU a X Y Z b • qs.ket b :=
  lowerFuel_ket qs Pt hPt (PhaseProductLowerer.ofPolicyShaved P) (ofPolicyShaved_need_zero P) hP _ a X Y Z
    false false false hO b

/-- The diagonal isometry with `ptpU`'s eigenphases. -/
noncomputable def diagU (a : Angle) (X Y Z : Reg) : qs.State →ₗᵢ[ℂ] qs.State :=
  diagIso qs (fun b => eigenU a X Y Z b) (fun b => norm_eigenU a X Y Z b)

/-- **R7: the state-level lift.** For a checked policy, an admissible lowering policy and three pairwise disjoint
registers, `ptpU` acts on **every** state as the diagonal isometry of its eigenphases (no clean-workspace
premise). -/
theorem ptpU_eq_diag {Pt : PTPPolicy} (hPt : Pt.check = true) {P : ShorLoweringPolicy} (hP : P.Admissible)
    (a : Angle) {X Y Z : Reg} (hO : Operands X Y Z) (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) (ptpU Pt P a X Y Z) ψ = diagU qs a X Y Z ψ := by
  have e0 : LowerGateClass.evalL (qs := qs) (ptpU Pt P a X Y Z) 0 = 0 := by
    simp
  refine QSemantics.state_induction
    (fun ψ => LowerGateClass.evalL (qs := qs) (ptpU Pt P a X Y Z) ψ = diagU qs a X Y Z ψ) ?_ ?_ ?_ ?_ ψ
  · rw [e0, map_zero]
  · intro ψ χ h1 h2
    rw [LowerGateClass.evalL_add, h1, h2, map_add]
  · intro c ψ h1
    rw [LowerGateClass.evalL_smul, h1, map_smul]
  · intro b
    rw [ptpU_ket qs hPt hP a hO b, diagU, diagIso_ket]

/-- `ptpU` is an isometry. -/
theorem ptpU_norm {Pt : PTPPolicy} (hPt : Pt.check = true) {P : ShorLoweringPolicy} (hP : P.Admissible)
    (a : Angle) {X Y Z : Reg} (hO : Operands X Y Z) (ψ : qs.State) :
    ‖LowerGateClass.evalL (qs := qs) (ptpU Pt P a X Y Z) ψ‖ = ‖ψ‖ := by
  rw [ptpU_eq_diag qs hPt hP a hO ψ]
  exact LinearIsometry.norm_map _ ψ

/-- `ptpU` as a linear map. -/
noncomputable def ptpUL (Pt : PTPPolicy) (P : ShorLoweringPolicy) (a : Angle) (X Y Z : Reg) :
    qs.State →ₗ[ℂ] qs.State where
  toFun := LowerGateClass.evalL (qs := qs) (ptpU Pt P a X Y Z)
  map_add' := LowerGateClass.evalL_add _
  map_smul' := LowerGateClass.evalL_smul _

omit [GateSemanticsFacts qs] in
@[simp] theorem ptpUL_apply (Pt : PTPPolicy) (P : ShorLoweringPolicy) (a : Angle) (X Y Z : Reg)
    (ψ : qs.State) : ptpUL qs Pt P a X Y Z ψ = LowerGateClass.evalL (qs := qs) (ptpU Pt P a X Y Z) ψ := rfl

/-- `ptpU` is diagonal, so it keeps every clean closure. -/
theorem ptpU_cc {Pt : PTPPolicy} (hPt : Pt.check = true) {P : ShorLoweringPolicy} (hP : P.Admissible)
    (a : Angle) {X Y Z : Reg} (hO : Operands X Y Z) {S : qs.Basis → Prop} {ψ : qs.State}
    (h : CleanClosure S ψ) : CleanClosure S (LowerGateClass.evalL (qs := qs) (ptpU Pt P a X Y Z) ψ) := by
  induction h with
  | zero =>
    have := LowerGateClass.evalL_smul (qs := qs) (ptpU Pt P a X Y Z) 0 (0 : qs.State)
    rw [zero_smul, zero_smul] at this
    rw [this]; exact CleanClosure.zero
  | ket b hb =>
    rw [ptpU_ket qs hPt hP a hO b]
    exact CleanClosure.smul _ (CleanClosure.ket b hb)
  | add _ _ ih1 ih2 => rw [LowerGateClass.evalL_add]; exact CleanClosure.add ih1 ih2
  | smul c _ ih => rw [LowerGateClass.evalL_smul]; exact CleanClosure.smul c ih

/-- **`ptpU` is a controlled signed phase product on a sector.** If on every ket of `S` the control `ctrl` is set
and the product of the three unsigned reads is `T` times the signed reads of `x` and `z`, then on the clean
closure of `S`, `ptpU a` acts as ForShor's `CSignedPhaseProd ctrl (a · T) x z`. -/
theorem ptpU_eq_CSPP {Pt : PTPPolicy} (hPt : Pt.check = true) {P : ShorLoweringPolicy} (hP : P.Admissible)
    (a : Angle) {X Y Z : Reg} (hO : Operands X Y Z) (ctrl : ℕ) (T : ℤ) (x z : ExtReg)
    {S : qs.Basis → Prop}
    (hS : ∀ b, S b → RegEncoding.bit ctrl b = true ∧
      valf false X b * valf false Y b * valf false Z b = T * extToInt x b * extToInt z b)
    {ψ : qs.State} (hψ : CleanClosure S ψ) :
    LowerGateClass.evalL (qs := qs) (ptpU Pt P a X Y Z) ψ =
      qs.eval (Gate.CSignedPhaseProd ctrl (a * (T : ℚ)) x z) ψ := by
  induction hψ with
  | zero =>
    have := LowerGateClass.evalL_smul (qs := qs) (ptpU Pt P a X Y Z) 0 (0 : qs.State)
    rw [zero_smul, zero_smul] at this
    rw [this, QSemantics.eval_zero]
  | ket b hb =>
    obtain ⟨hc, hprod⟩ := hS b hb
    rw [ptpU_ket qs hPt hP a hO b, PhaseSemantics.eval_CSignedPhaseProd_ket (qs := qs) ctrl _ x z b,
      ite_eq_left hc]
    congr 1
    unfold eigenU
    rw [Angle.toReal_mul_rat]
    have hc' : (((valf false X b : ℤ) : ℂ) * ((valf false Y b : ℤ) : ℂ) * ((valf false Z b : ℤ) : ℂ)) =
        ((T : ℤ) : ℂ) * ((extToInt x b : ℤ) : ℂ) * ((extToInt z b : ℤ) : ℂ) := by
      exact_mod_cast hprod
    rw [hc']
    congr 1
    push_cast
    ring
  | add _ _ ih1 ih2 => rw [LowerGateClass.evalL_add, QSemantics.eval_add, ih1, ih2]
  | smul c _ ih => rw [LowerGateClass.evalL_smul, QSemantics.eval_smul, ih]

/-- **`ptpU` is the identity where the product of the reads is `0`** (W1's block `v` with no address bit set, where
`A1 v = A5 v = 0`). -/
theorem ptpU_eq_id {Pt : PTPPolicy} (hPt : Pt.check = true) {P : ShorLoweringPolicy} (hP : P.Admissible)
    (a : Angle) {X Y Z : Reg} (hO : Operands X Y Z) {S : qs.Basis → Prop}
    (hS : ∀ b, S b → valf false X b * valf false Y b * valf false Z b = 0)
    {ψ : qs.State} (hψ : CleanClosure S ψ) :
    LowerGateClass.evalL (qs := qs) (ptpU Pt P a X Y Z) ψ = ψ := by
  induction hψ with
  | zero =>
    have := LowerGateClass.evalL_smul (qs := qs) (ptpU Pt P a X Y Z) 0 (0 : qs.State)
    rw [zero_smul, zero_smul] at this
    exact this
  | ket b hb =>
    rw [ptpU_ket qs hPt hP a hO b]
    have h0 := hS b hb
    have h0' : (((valf false X b : ℤ) : ℂ) * ((valf false Y b : ℤ) : ℂ) * ((valf false Z b : ℤ) : ℂ)) = 0 := by
      exact_mod_cast h0
    rw [show eigenU a X Y Z b = 1 by unfold eigenU; rw [h0', mul_zero, Complex.exp_zero], one_smul]
  | add _ _ ih1 ih2 => rw [LowerGateClass.evalL_add, ih1, ih2]
  | smul c _ ih => rw [LowerGateClass.evalL_smul, ih]

end Eval

/-! ## R7: the width witness at variant (e)'s widths -/

/-- The AF lowering of policy `Pt` at operand widths `(wx, wy, wz)` is a node at its top level: the policy passes
its check, a table is chosen at the widest operand, and the common limb width is positive. -/
def AFWidthWitness (Pt : PTPPolicy) (wx wy wz : ℕ) : Prop :=
  Pt.check = true ∧ ∃ T, Pt.choose (max wx (max wy wz)) = some T ∧ 1 ≤ limbWidth3 ![wx, wy, wz] T.k

/-- **The width witness at variant (e)'s widths** (`n = 2048`, `m = n + 58 = 2106`): U1 on `(L1, data, work)` =
`(2048, 2048, 2106)` and U5 on `(data with carry, L5, work)` = `(2049, 2048, 2106)`. -/
def W1PtWidths (Pt : PTPPolicy) : Prop :=
  AFWidthWitness Pt 2048 2048 2106 ∧ AFWidthWitness Pt 2049 2048 2106

/-- ForShor's `AfPtp2048` policy is a witness (kernel-checked). -/
theorem afPtp2048_W1PtWidths : W1PtWidths PolicySubmission.Policies.AfPtp2048.policy := by
  refine ⟨⟨PolicySubmission.Policies.AfPtp2048.check, PolicySubmission.Policies.AfPtp2048.tbl0, rfl,
      by decide +kernel⟩,
    ⟨PolicySubmission.Policies.AfPtp2048.check, PolicySubmission.Policies.AfPtp2048.tbl0, rfl,
      by decide +kernel⟩⟩

end Shor.W1.PTP

/-! ## Axioms (pinned) -/

/-- info: 'Shor.W1.PTP.ptpU_eq_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.PTP.ptpU_eq_diag

/-- info: 'Shor.W1.PTP.ptpU_eq_CSPP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.PTP.ptpU_eq_CSPP

/-- info: 'Shor.W1.PTP.afPtp2048_W1PtWidths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.PTP.afPtp2048_W1PtWidths
