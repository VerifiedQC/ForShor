import ApproxQFT.Integration.CoreReserve
import ForShor.ShorVerification.Implementation.Shor.Proofs.Readiness.ModMul
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.ModMul
import ForShor.ShorVerification.Implementation.ModularExponentiation.Proofs.FinalModMul

namespace ArithmeticAQFT
open Shor

def configContext {η : ℝ} (cfg : ModMulConfig η) : ArithmeticContext :=
  ⟨cfg.c, cfg.env.N, cfg.ctrl, cfg.env.data, cfg.env.work, cfg.env.scratch, cfg.flag,
    cfg.env.circuit_workspace, cfg.step4_workspace⟩

/-- Physical inputs with the carry, compiler/private storage, arithmetic workspace and flag zero. -/
def entryZero (ctx : ArithmeticContext) : List ℕ :=
  ctx.data.reserve.qubits ++ ctx.work.ownedQubits ++ ctx.scratch.ownedQubits ++ [ctx.flag]

def CoreBasisInput (ctx : ArithmeticContext) (b : Model.ModelBasis) : Prop :=
  Model.mToNat ctx.data.active b < ctx.N ∧ ∀ q ∈ entryZero ctx, b q = false

/-- Arbitrary joint superpositions are allowed on the legal residues, control and spectators. -/
noncomputable def coreInputCode (ctx : ArithmeticContext) : Submodule ℂ Model.State :=
  Submodule.span ℂ {ψ | ∃ b, CoreBasisInput ctx b ∧ ψ = Model.ket b}

theorem coreInput_ket {ctx b} (h : CoreBasisInput ctx b) : Model.ket b ∈ coreInputCode ctx :=
  Submodule.subset_span ⟨b, h, rfl⟩

private theorem zero_of_subset {ctx b} (hb : CoreBasisInput ctx b) (r : Reg)
    (h : r.qubits ⊆ entryZero ctx) : FreshZero r b :=
  (read_zero_iff _ _).mpr (fun _ hm => hb.2 _ (h hm))

private theorem entry_data {ctx : ArithmeticContext} : ctx.data.reserve.qubits ⊆ entryZero ctx := by
  intro q h; simp [entryZero, h]

private theorem entry_work {ctx : ArithmeticContext} : ctx.work.ownedQubits ⊆ entryZero ctx := by
  intro q h; simp [entryZero, h]

private theorem entry_scratch {ctx : ArithmeticContext} : ctx.scratch.ownedQubits ⊆ entryZero ctx := by
  intro q h; simp [entryZero, h]

private theorem entry_flag {ctx : ArithmeticContext} : (qubitReg ctx.flag).qubits ⊆ entryZero ctx := by
  intro q h; have he : q = ctx.flag := List.mem_singleton.mp h
  simp [entryZero, he]

theorem CoreBasisInput.good {ctx b} (h : CoreBasisInput ctx b) :
    GoodAlgorithm1BasisInput Model.qs ctx.N ctx.data ctx.work ctx.scratch ctx.flag b := by
  refine ⟨⟨h.1, zero_of_subset h _ (fun _ hm => entry_data (List.mem_of_mem_take hm)),
    zero_of_subset h _ (fun _ hm => entry_work (List.mem_append_left _ hm)),
    zero_of_subset h _ (fun _ hm => entry_work (List.mem_append_right _ (List.mem_of_mem_take hm))),
    zero_of_subset h _ entry_flag⟩, zero_of_subset h _ (fun _ hm => entry_scratch (List.mem_append_left _ hm)),
    zero_of_subset h _ (fun _ hm => entry_scratch (List.mem_append_right _ (List.mem_of_mem_take hm)))⟩

theorem coreInput_valid {η : ℝ} (cfg : ModMulConfig η) {ψ} (h : ψ ∈ coreInputCode (configContext cfg)) :
    cfg.ValidState Model.qs ψ := by
  apply (show coreInputCode (configContext cfg) ≤ ValidAlgorithm1State Model.qs _ _ _ _ _ from ?_) h
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  exact Submodule.subset_span ⟨b, CoreBasisInput.good hb, rfl⟩

theorem coreInput_reserve (ctx : ArithmeticContext) :
    coreInputCode ctx ≤ cleanReserveCode Model.qs (coreReserve ctx) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  apply Submodule.subset_span
  refine ⟨b, fun q hq => hb.2 q ?_, rfl⟩
  simp only [coreReserve, List.mem_append] at hq
  rcases hq with ((hd | hw) | hs)
  · exact entry_data (List.mem_of_mem_drop hd)
  · exact entry_work (List.mem_append_right _ hw)
  · exact entry_scratch (List.mem_append_right _ hs)

/-- The pinned layout isolates the control from data, work and flag. This adds comparator storage. -/
def FullControlIsolated (ctx : ArithmeticContext) : Prop :=
  ctx.ctrl ∉ ctx.data.ownedQubits ∧ ctx.ctrl ∉ ctx.work.ownedQubits ∧
    ctx.ctrl ∉ ctx.scratch.ownedQubits ∧ ctx.ctrl ≠ ctx.flag

theorem fullControl_of_config {η : ℝ} (cfg : ModMulConfig η) (hs : cfg.ctrl ∉ cfg.env.scratch.ownedQubits) :
    FullControlIsolated (configContext cfg) :=
  ⟨cfg.layout.2.2.2.1, cfg.layout.2.2.2.2.1, hs, cfg.layout.2.2.2.2.2⟩

def coreControlReg (ctx : ArithmeticContext) : ExtReg := ExtReg.ofReg (qubitReg ctx.ctrl)

private theorem control_owned (ctx : ArithmeticContext) : (coreControlReg ctx).ownedQubits = [ctx.ctrl] := rfl

theorem coreControl_disjoint (ctx : ArithmeticContext) (r : ExtReg) (h : ctx.ctrl ∉ r.ownedQubits) :
    (coreControlReg ctx).OwnedDisjoint r := by
  intro q hq
  rw [control_owned] at hq
  exact (List.mem_singleton.mp hq) ▸ h

theorem coreInput_compilerClean {ctx ψ} (iso : FullControlIsolated ctx) (h : ψ ∈ coreInputCode ctx) :
    ShorConcreteCleanState Model.qs (coreControlReg ctx) ctx.data ctx.work ctx.scratch
      (coreControl_disjoint ctx _ iso.2.2.1) ψ := by
  induction h using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨b, hb, rfl⟩ := hm
    apply ThreeRegsCleanState.ket
    · exact zero_of_subset hb _ (show ctx.scratch.ownedQubits ⊆ entryZero ctx from entry_scratch)
    · exact zero_of_subset hb _ (fun _ hm => entry_data (List.mem_of_mem_drop hm))
    · exact zero_of_subset hb _ (fun _ hm => entry_work (List.mem_append_right _ hm))
  | zero => exact CleanClosure.zero
  | add _ _ _ _ hi hj => exact CleanClosure.add hi hj
  | smul z _ _ hi => exact CleanClosure.smul z hi

set_option maxRecDepth 8192 in
theorem coreInput_compilerReady {η : ℝ} (cfg : ModMulConfig η) (L : PhaseProductLowerer)
    (hp : L.policy.Admissible) (iso : FullControlIsolated (configContext cfg))
    (hw : L.GateWorkspaceOK (configContext cfg).coreGate) {ψ}
    (h : ψ ∈ coreInputCode (configContext cfg)) :
    L.GateWorkspaceCleanState Model.qs (configContext cfg).coreGate hw ψ := by
  let ctx := configContext cfg
  have hf : ctx.flag ∉ (coreControlReg ctx).ownedQubits := by
    rw [control_owned, List.mem_singleton]
    exact iso.2.2.2.symm
  exact (PhaseProductLowerer.lowered_CmodMulInPlaceCore_ready_and_clean L hp _ _ _ _ _ _ _ _
    (coreControl_disjoint ctx _ iso.1) (coreControl_disjoint ctx _ iso.2.1)
    (coreControl_disjoint ctx _ iso.2.2.1) _ hf cfg.layout _ hw ψ (coreInput_compilerClean iso h)).1

def coreQFTBudget (A : ArithmeticPolicy) (ctx : ArithmeticContext) : ℚ :=
  2 * A.roleBound ctx .work + 2 * A.roleBound ctx .dataCarry + 4 * A.roleBound ctx .scratch

set_option maxRecDepth 8192 in
theorem core_qft_error {η : ℝ} (cfg : ModMulConfig η) (A : ArithmeticPolicy)
    (hp : A.compiler.policy.Admissible) (iso : FullControlIsolated (configContext cfg))
    (fits : ∀ s, (A.choice (siteRole s)).Fits A.compiler (siteRegister (configContext cfg) s))
    (hw : A.compiler.GateWorkspaceOK (configContext cfg).coreGate) {ψ}
    (h : ψ ∈ coreInputCode (configContext cfg)) :
    ‖Model.evalLG (buildCore A (configContext cfg) hw) ψ - Model.evalG cfg.approxGate ψ‖ ≤
      (coreQFTBudget A (configContext cfg) : ℝ) * ‖ψ‖ :=
  buildCore_substitution_bound A _ hp fits hw ψ (coreInput_compilerReady cfg _ hp iso hw h)
    (corePlan_providerReady A _ (coreInput_reserve _ h))

/-- Uniform arithmetic error on every unnormalized valid vector, including zero. -/
theorem arithmetic_error_homogeneous :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧ ∀ η (cfg : ModMulConfig η) (ψ : Model.State),
      cfg.ValidState Model.qs ψ →
      ‖Model.evalG cfg.approxGate ψ - Model.evalG cfg.idealGate ψ‖ ≤ stepErr K η * ‖ψ‖ := by
  obtain ⟨K, hK, hlim, hu⟩ := modMul_approx_valid_dist_uniform Model.qs
  refine ⟨K, hK, hlim, ?_⟩
  intro η cfg ψ hv
  by_cases hz : ψ = 0
  · simp [hz]
  let s : ℂ := (‖ψ‖ : ℂ)⁻¹
  have hn : 0 < ‖ψ‖ := norm_pos_iff.mpr hz
  have hsn : ‖s‖ = ‖ψ‖⁻¹ := by simp [s]
  have hunit : ‖s • ψ‖ = 1 := by rw [norm_smul, hsn, inv_mul_cancel₀ hn.ne']
  have hvalid : cfg.ValidState Model.qs (s • ψ) :=
    (ValidAlgorithm1State Model.qs _ _ _ _ _).smul_mem s hv
  have he := hu η cfg (s • ψ) ⟨hvalid, hunit⟩
  change ‖Model.evalG cfg.approxGate (s • ψ) - Model.evalG cfg.idealGate (s • ψ)‖ ≤ _ at he
  rw [map_smul, map_smul, ← smul_sub, norm_smul, hsn, ← div_eq_inv_mul] at he
  exact (div_le_iff₀ hn).mp he

set_option maxRecDepth 8192 in
theorem core_total_error :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧ ∀ η (cfg : ModMulConfig η) (A : ArithmeticPolicy),
      A.compiler.policy.Admissible → FullControlIsolated (configContext cfg) →
      (∀ s, (A.choice (siteRole s)).Fits A.compiler (siteRegister (configContext cfg) s)) →
      ∀ (hw : A.compiler.GateWorkspaceOK (configContext cfg).coreGate) {ψ},
      ψ ∈ coreInputCode (configContext cfg) →
      ‖Model.evalLG (buildCore A (configContext cfg) hw) ψ - Model.evalG cfg.idealGate ψ‖ ≤
        ((coreQFTBudget A (configContext cfg) : ℝ) + stepErr K η) * ‖ψ‖ := by
  obtain ⟨K, hk, hlim, he⟩ := arithmetic_error_homogeneous
  refine ⟨K, hk, hlim, ?_⟩
  intro η cfg A hp iso fits hw ψ h
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Model.evalG cfg.approxGate ψ) _).trans
    (add_le_add (core_qft_error cfg A hp iso fits hw h) (he η cfg ψ (coreInput_valid cfg h)))

private theorem ctrl_entry {ctx} (iso : FullControlIsolated ctx) : ctx.ctrl ∉ entryZero ctx := by
  simp only [entryZero, List.mem_append, List.mem_singleton]
  rintro (((hd | hw) | hs) | hf)
  · exact iso.1 (List.mem_append_right _ hd)
  · exact iso.2.1 hw
  · exact iso.2.2.1 hs
  · exact iso.2.2.2 hf

private theorem data_entry {η} (cfg : ModMulConfig η) :
    cfg.env.data.active.qubits.Disjoint (entryZero (configContext cfg)) := by
  intro q hq hm
  change q ∈ cfg.env.data.reserve.qubits ++ cfg.env.work.ownedQubits ++
    cfg.env.scratch.ownedQubits ++ [cfg.flag] at hm
  simp only [List.mem_append, List.mem_singleton] at hm
  have own : q ∈ cfg.env.data.ownedQubits := List.mem_append_left _ hq
  rcases hm with (((hd | hw) | hs) | hf)
  · exact cfg.env.data.active_reserve_disjoint hq hd
  · exact cfg.layout.1 own hw
  · apply cfg.step4_workspace.data_scratch_disjoint _ hs
    rwa [Gate.ExtReg.ownedQubits_grow]
  · exact cfg.layout.2.1 (hf ▸ own)

private theorem data_write_input {η} (cfg : ModMulConfig η) {b : Model.ModelBasis}
    (hb : ∀ q ∈ entryZero (configContext cfg), b q = false) {v : ℕ} (hv : v < cfg.env.N) :
    CoreBasisInput (configContext cfg) (Model.mWriteNat cfg.env.data.active v b) := by
  refine ⟨?_, ?_⟩
  · exact (Model.mToNat_mWriteNat b (hv.trans_le cfg.env.data_capacity)).trans_lt hv
  intro q hq
  exact (Model.mWriteNat_agree_off _ _ _ _ (fun hm => data_entry cfg hm hq)).trans (hb q hq)

/-- Initialize an arbitrary legal residue and either computational value of the isolated control. -/
def initializedBasis (ctx : ArithmeticContext) (v : ℕ) (k : Bool) : Model.ModelBasis :=
  Model.mWriteNat ctx.data.active v (Function.update (fun _ => false) ctx.ctrl k)

theorem initialized_mem {η} (cfg : ModMulConfig η) (iso : FullControlIsolated (configContext cfg))
    {v : ℕ} (hv : v < cfg.env.N) (k : Bool) :
    Model.ket (initializedBasis (configContext cfg) v k) ∈ coreInputCode (configContext cfg) := by
  apply coreInput_ket
  apply data_write_input cfg _ hv
  intro q hq
  have hne : q ≠ cfg.ctrl := fun he => ctrl_entry iso (he ▸ hq : cfg.ctrl ∈ entryZero (configContext cfg))
  exact Function.update_of_ne hne _ _

/-- The legal subspace contains arbitrary coherent amplitudes on different control/data labels. -/
theorem correlated_input {η} (cfg : ModMulConfig η) (iso : FullControlIsolated (configContext cfg))
    {v w : ℕ} (hv : v < cfg.env.N) (hw : w < cfg.env.N) (a b : ℂ) :
    a • Model.ket (initializedBasis (configContext cfg) v false) +
      b • Model.ket (initializedBasis (configContext cfg) w true) ∈ coreInputCode (configContext cfg) :=
  (coreInputCode _).add_mem ((coreInputCode _).smul_mem _ (initialized_mem cfg iso hv false))
    ((coreInputCode _).smul_mem _ (initialized_mem cfg iso hw true))

private theorem map_input {ctx : ArithmeticContext} (L : Model.State →ₗ[ℂ] Model.State)
    (h : ∀ b, CoreBasisInput ctx b → L (Model.ket b) ∈ coreInputCode ctx) :
    coreInputCode ctx ≤ (coreInputCode ctx).comap L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  exact h b hb

/-- Each exact multiplier writes only the new legal residue, so ideal round prefixes stay admitted. -/
theorem ideal_mul_mem {η} (cfg : ModMulConfig η) {ψ} (h : ψ ∈ coreInputCode (configContext cfg)) :
    Model.evalG cfg.idealGate ψ ∈ coreInputCode (configContext cfg) := by
  apply map_input (Model.evalG cfg.idealGate).toLinearEquiv.toLinearMap _ h
  intro b hb
  have he := IdealCtrlModMulExactSemantics.eval_idealCtrlModMul_good_ket_exact Model.qs
    cfg.c cfg.env.N _ _ _ _ b cfg.env.modulus_gt_one cfg.env.data_capacity cfg.coprime cfg.layout hb.good.1
  change Model.qs.eval (Gate.idealCtrlModMul ..) (Model.qs.ket b) ∈ _
  rw [he]
  apply coreInput_ket
  apply data_write_input cfg hb.2
  split
  · exact Nat.mod_lt _ (by have := cfg.env.modulus_gt_one; omega)
  · exact hb.1

private theorem control_change_input {ctx b b'} (iso : FullControlIsolated ctx) (hb : CoreBasisInput ctx b)
    (hoff : ∀ q, q ≠ ctx.ctrl → b' q = b q) : CoreBasisInput ctx b' := by
  refine ⟨(Model.mToNat_congr (r := ctx.data.active) ?_).trans_lt hb.1, ?_⟩
  · intro q hq
    exact hoff q (fun he => iso.1 (he ▸ List.mem_append_left _ hq))
  · intro q hq
    exact (hoff q (fun he => ctrl_entry iso (he ▸ hq))).trans (hb.2 q hq)

private theorem control_write_input {ctx b} (iso : FullControlIsolated ctx) (hb : CoreBasisInput ctx b)
    (v : ℕ) : CoreBasisInput ctx (Model.mWriteNat (qubitReg ctx.ctrl) v b) :=
  control_change_input iso hb fun _ hne => Model.mWriteNat_agree_off _ _ _ _ (fun hm => hne (List.mem_singleton.mp hm))

theorem control_H_mem {ctx ψ} (iso : FullControlIsolated ctx) (h : ψ ∈ coreInputCode ctx) :
    Model.evalG (.H ctx.ctrl) ψ ∈ coreInputCode ctx := by
  apply map_input (Model.hadamardLift ctx.ctrl).toLinearEquiv.toLinearMap _ h
  intro b hb
  change Model.hadamardLift ctx.ctrl (Model.ket b) ∈ _
  rw [Model.hadamardLift_ket]
  exact (coreInputCode ctx).smul_mem _ ((coreInputCode ctx).add_mem (coreInput_ket (control_write_input iso hb 0))
    ((coreInputCode ctx).smul_mem _ (coreInput_ket (control_write_input iso hb 1))))

theorem control_X_mem {ctx ψ} (iso : FullControlIsolated ctx) (h : ψ ∈ coreInputCode ctx) :
    Model.evalG (.X ctx.ctrl) ψ ∈ coreInputCode ctx := by
  apply map_input (Model.evalG (.X ctx.ctrl)).toLinearEquiv.toLinearMap _ h
  intro b hb
  change Model.permLift _ (Model.ket b) ∈ _
  rw [Model.permLift_ket, Model.xPerm_apply, Model.xBasis_eq]
  exact coreInput_ket (control_change_input iso hb fun _ hne => Function.update_of_ne hne _ _)

theorem control_phase_mem {ctx ψ} (θ : Angle) (h : ψ ∈ coreInputCode ctx) :
    Model.evalLG (.Phase ctx.ctrl θ) ψ ∈ coreInputCode ctx := by
  apply map_input (Model.evalLG (.Phase ctx.ctrl θ)).toLinearEquiv.toLinearMap _ h
  intro b hb
  change Model.diagLift _ _ (Model.ket b) ∈ _
  rw [Model.diagLift_ket]
  exact (coreInputCode ctx).smul_mem _ (coreInput_ket hb)

theorem control_project_mem {ctx ψ} (k : ℕ) (h : ψ ∈ coreInputCode ctx) :
    Model.measFilter (qubitReg ctx.ctrl) k ψ ∈ coreInputCode ctx := by
  apply map_input _ _ h
  intro b hb
  rw [Model.measFilter_ket]
  split
  · exact coreInput_ket hb
  · exact (coreInputCode ctx).zero_mem

/-- A branch specifies the actual coprime round multiplier, feedback angle and observed bit. -/
structure RecycledCoreRound (N : ℕ) where
  multiplier : ℕ
  coprime : Nat.Coprime multiplier N
  feedback : Angle
  outcome : Bool

/-- Keep the entire physical layout and change only the ideal round multiplier. -/
def roundConfig {η} (cfg : ModMulConfig η) (r : RecycledCoreRound cfg.env.N) : ModMulConfig η :=
  { cfg with c := r.multiplier, coprime := r.coprime }

@[simp] theorem roundConfig_code {η} (cfg : ModMulConfig η) (r : RecycledCoreRound cfg.env.N) :
    coreInputCode (configContext (roundConfig cfg r)) = coreInputCode (configContext cfg) := rfl

/-- One unnormalized ideal branch with a reset to zero after observing one. -/
noncomputable def idealCoreBranch {η} (cfg : ModMulConfig η) (r : RecycledCoreRound cfg.env.N)
    (ψ : Model.State) : Model.State :=
  let prepared := Model.evalG (.H cfg.ctrl) ψ
  let multiplied := Model.evalG (roundConfig cfg r).idealGate prepared
  let phased := Model.evalLG (.Phase cfg.ctrl r.feedback) multiplied
  let measured := Model.measFilter (qubitReg cfg.ctrl) r.outcome.toNat (Model.evalG (.H cfg.ctrl) phased)
  if r.outcome then Model.evalG (.X cfg.ctrl) measured else measured

theorem idealCoreBranch_mem {η} (cfg : ModMulConfig η) (iso : FullControlIsolated (configContext cfg))
    (r : RecycledCoreRound cfg.env.N) {ψ} (h : ψ ∈ coreInputCode (configContext cfg)) :
    idealCoreBranch cfg r ψ ∈ coreInputCode (configContext cfg) := by
  have hm := ideal_mul_mem (roundConfig cfg r) (control_H_mem iso h)
  have hp := control_phase_mem (ctx := configContext cfg) r.feedback hm
  have hk := control_project_mem r.outcome.toNat (control_H_mem iso hp)
  unfold idealCoreBranch
  split
  · exact control_X_mem iso hk
  · exact hk

/-- Every prescribed history prefix remains in the same physical input subspace.
Feedback angles and the next multiplier can vary along each history. -/
theorem idealCorePrefix_mem {η} (cfg : ModMulConfig η) (iso : FullControlIsolated (configContext cfg))
    (rounds : List (RecycledCoreRound cfg.env.N)) {ψ} (h : ψ ∈ coreInputCode (configContext cfg)) :
    rounds.foldl (fun v r => idealCoreBranch cfg r v) ψ ∈ coreInputCode (configContext cfg) := by
  induction rounds generalizing ψ with
  | nil => exact h
  | cons r rs ih => exact ih (idealCoreBranch_mem cfg iso r h)

/-- All three physical reserve pools are counted; the carry remains at its original address.
The total also includes the isolated control and flag. -/
def coreAllocated (ctx : ArithmeticContext) : ℕ :=
  ctx.data.ownedQubits.length + ctx.work.ownedQubits.length + ctx.scratch.ownedQubits.length + 2

def corePeak (A : ArithmeticPolicy) (ctx : ArithmeticContext)
    (hw : A.compiler.GateWorkspaceOK ctx.coreGate) : ℕ :=
  coreAllocated ctx + (coreResources A ctx hw).cleanAnc

end ArithmeticAQFT
