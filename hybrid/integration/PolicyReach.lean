import HybridCore
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Numerals
import ForShor.ShorVerification.Implementation.Lowerer.Instances
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Step2
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Primitives
import Hybrid.PolicyRoot
import ApproxQFT.Submission.FixtureLayout

/-!
# Reached clean states with a fixed empty-band witness (adapter lemma 5)

`reached_core_codes` (`HybridCore.lean`) runs ForShor's own lowered Steps 1–4 only to learn which
reserve bits are zero at the reached reference states. Any admissible policy with enough workspace
serves as that witness, so here it is the fixed empty-band policy `P₀`, never the submission's
policy. The conclusions are stated on the reference evaluations `Model.qs.eval (coreU_i ctx)`,
which do not mention any policy.
-/

namespace Hybrid
open Shor ArithmeticAQFT

/-! ## The witness policy -/

/-- The empty-band policy: ForShor's naive signed leaf at every width, default negation. -/
def P₀ : ShorLoweringPolicy := { bands := [], sorted := by simp }

/-- The empty-band policy as a lowerer. -/
abbrev P₀Lowerer : PhaseProductLowerer := PhaseProductLowerer.ofPolicy P₀

/-- The 2-band submission policy of the numerals (`standardPolicy2`) as a lowerer. -/
abbrev standardLowerer : PhaseProductLowerer := PhaseProductLowerer.ofPolicy standardPolicy2

theorem P₀_admissible : P₀.Admissible := by simp [ShorLoweringPolicy.Admissible, P₀]

theorem reserveNeed_P₀ (wx wz : Nat) : Policy.reserveNeed P₀ wx wz = (0, 0) := by
  rw [Policy.reserveNeed]
  rfl

/-- Leaf QFTs still need one sign bit on each side of every split product. -/
theorem qftWorkspaceNeed_P₀ (n : Nat) :
    Policy.qftWorkspaceNeed P₀ n = if n < 2 then (0, 0) else (1, 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold Policy.qftWorkspaceNeed at ih ⊢
    match n with
    | 0 => rw [qftWorkspaceNeedOf]; rfl
    | 1 => rw [qftWorkspaceNeedOf]; rfl
    | m + 2 =>
      rw [qftWorkspaceNeedOf]
      simp only [reserveNeed_P₀]
      rw [ih ((m + 2) / 2) (by omega), ih (m + 2 - (m + 2) / 2) (by omega)]
      split_ifs <;> simp_all

theorem qftReserveOK_P₀_iff (r : ExtReg) :
    Policy.QFTReserveOK P₀ r ↔ (2 ≤ r.width → 2 ≤ r.capacity) := by
  constructor
  · intro h hw
    have hl := h.reserve_large_enough
    have hn : ¬ r.width < 2 := by omega
    rw [qftWorkspaceNeed_P₀] at hl
    simp only [hn, ↓reduceIte] at hl
    omega
  · intro h
    refine ⟨?_⟩
    rw [qftWorkspaceNeed_P₀]
    split_ifs with hw
    · simp
    · have := h (by omega)
      simp only
      omega

/-! ## The minimal layout premise -/

/-- What `GateWorkspaceOK P₀ ctx.coreGate` needs beyond the layout facts of `ArithmeticContext`:
the leaf QFT pools (one x-side and one z-side bit) on the three Fourier registers. It does not
depend on any Toom–Cook band. -/
structure P₀Capacity (ctx : ArithmeticContext) : Prop where
  work : Policy.QFTReserveOK P₀ ctx.work
  dataCarry : Policy.QFTReserveOK P₀ (ctx.data.grow 1)
  scratch : Policy.QFTReserveOK P₀ ctx.scratch

/-- Numeric sufficient form: two spare work bits, three spare data bits (carry + two), two spare
scratch bits. -/
theorem P₀Capacity.of_capacity (ctx : ArithmeticContext) (hw : 2 ≤ ctx.work.capacity)
    (hd : 3 ≤ ctx.data.capacity) (hs : 2 ≤ ctx.scratch.capacity) : P₀Capacity ctx := by
  have hg : ctx.data.CanGrow 1 := le_trans (by decide) ctx.hworkspace.1
  refine ⟨(qftReserveOK_P₀_iff _).mpr fun _ => hw, (qftReserveOK_P₀_iff _).mpr fun _ => ?_,
    (qftReserveOK_P₀_iff _).mpr fun _ => hs⟩
  rw [ExtReg.capacity_grow _ _ hg]
  omega

/-! ## Static workspace facts for the empty-band policy -/

private theorem ws_owned_disjoint {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    ExtReg.OwnedDisjoint (ws.xExt.grow 1) (ws.zExt.grow 1) := by
  rw [ExtReg.OwnedDisjoint, Gate.ExtReg.ownedQubits_grow, Gate.ExtReg.ownedQubits_grow]
  change (x.qubits ++ ws.xReserve.qubits).Disjoint (z.qubits ++ ws.zReserve.qubits)
  rw [List.disjoint_append_left, List.disjoint_append_right, List.disjoint_append_right]
  exact ⟨⟨ws.xz_disjoint, List.disjoint_comm.mp ws.zReserve_not_x⟩,
    ⟨ws.xReserve_not_z, ws.reserve_disjoint⟩⟩

private theorem workspaceOK_P₀ {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    P₀Lowerer.WorkspaceOK (ws.xExt.grow 1) (ws.zExt.grow 1) :=
  ⟨ws_owned_disjoint ws, by show (Policy.reserveNeed P₀ _ _).1 ≤ _; rw [reserveNeed_P₀]; exact Nat.zero_le _,
    by show (Policy.reserveNeed P₀ _ _).2 ≤ _; rw [reserveNeed_P₀]; exact Nat.zero_le _⟩

private theorem cworkspaceOK_P₀ {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) (c : Nat)
    (hx : c ∉ x.qubits ++ ws.xReserve.qubits) (hz : c ∉ z.qubits ++ ws.zReserve.qubits) :
    P₀Lowerer.CWorkspaceOK c (ws.xExt.grow 1) (ws.zExt.grow 1) :=
  { toWorkspaceOKOf := workspaceOK_P₀ ws
    control_disjoint := by
      rw [ExtReg.CtrlDisjoint, Gate.ExtReg.ownedQubits_grow, Gate.ExtReg.ownedQubits_grow]
      exact ⟨hx, hz⟩ }

/-- Copy of ForShor's private `gateWorkspaceOK_H_reg` (`Shor/Proofs/Workspace.lean`). -/
private theorem gateWorkspaceOK_H_reg (L : PhaseProductLowerer) (r : Reg) :
    L.GateWorkspaceOK (H_reg r) := by
  unfold H_reg
  have hfold : ∀ (l : List ℕ) (U : Gate), L.GateWorkspaceOK U →
      L.GateWorkspaceOK (l.foldl (fun acc q => Gate.H q ;; acc) U) := by
    intro l
    induction l with
    | nil => intro U hU; simpa
    | cons q l ih =>
      intro U hU
      simp only [List.foldl_cons]
      exact ih (Gate.H q ;; U) ⟨trivial, hU⟩
  exact hfold (regQubits r) Gate.id trivial

/-- Copy of ForShor's private `constArithmeticWorkspace_of_cmpLtNWWorkspace`. -/
private theorem constArithmeticWorkspace_of_cmpLtNWWorkspace (N : ℕ)
    (dataCarry work scratch : ExtReg) (flag : ℕ)
    (hstep4 : CmpLtNWWorkspace N dataCarry work scratch flag) :
    ConstArithmeticWorkspace N dataCarry scratch flag := by
  have hscratchWidth : scratch.width = cmpLtNWWidth N dataCarry.active work.active := by
    simpa [ExtReg.width] using hstep4.scratch_width
  have hscratchPositive : 0 < scratch.width := by
    rw [hscratchWidth]
    unfold cmpLtNWWidth
    omega
  refine
    { data_can_grow := hstep4.data_can_grow
      scratch_can_grow := ?_
      data_scratch_disjoint := hstep4.data_scratch_disjoint
      flag_not_data := hstep4.flag_not_data
      flag_not_scratch := hstep4.flag_not_scratch
      scratch_positive := hscratchPositive
      constant_fits := ?_
      data_width_fits := ?_ }
  · change 1 ≤ regSize scratch.reserve
    rw [← hstep4.mul_zReserve_eq]
    exact hstep4.mulWorkspace.z_can_grow
  · have hlogWidth : Nat.log2 (N + 1) + 1 ≤ scratch.width - 1 := by
      rw [hscratchWidth]
      unfold cmpLtNWWidth
      omega
    have hN : N < 2 ^ (Nat.log2 (N + 1) + 1) :=
      lt_trans (Nat.lt_succ_self N) (Nat.lt_log2_self)
    exact lt_of_lt_of_le hN (Nat.pow_le_pow_right (by omega) hlogWidth)
  · rw [hscratchWidth]
    unfold cmpLtNWWidth
    simpa [ExtReg.width] using (show regSize dataCarry.active ≤
      2 + max (regSize dataCarry.active + regSize work.active)
        (Nat.log2 (N + 1) + 1 + regSize work.active) - 1 by omega)

private theorem mulWorkspace_zExt {N : ℕ} {data work scratch : ExtReg} {flag : ℕ}
    (h : CmpLtNWWorkspace N data work scratch flag) : h.mulWorkspace.zExt = scratch := by
  rw [Gate.PhaseProdWorkspace.zExt, ExtReg.withReserve, ExtReg.mk.injEq]
  exact ⟨rfl, h.mul_zReserve_eq⟩

/-- The empty-band witness is available from the context's layout, the control's isolation from
the data and work registers, and the leaf QFT capacity `P₀Capacity`. -/
theorem gateWorkspaceOK_P₀_of_ctx (ctx : ArithmeticContext)
    (hcd : ctx.ctrl ∉ ctx.data.ownedQubits) (hcw : ctx.ctrl ∉ ctx.work.ownedQubits)
    (hcap : P₀Capacity ctx) : P₀Lowerer.GateWorkspaceOK ctx.coreGate := by
  have hH := gateWorkspaceOK_H_reg P₀Lowerer ctx.work.active
  have hc1 : P₀Lowerer.CWorkspaceOK ctx.ctrl (ctx.hworkspace.step1Workspace.xExt.grow 1)
      (ctx.hworkspace.step1Workspace.zExt.grow 1) := by
    refine cworkspaceOK_P₀ _ _ ?_ hcw
    intro h
    apply hcd
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_of_mem_drop h)
  have hc5 : P₀Lowerer.CWorkspaceOK ctx.ctrl (ctx.hworkspace.step5Workspace.xExt.grow 1)
      (ctx.hworkspace.step5Workspace.zExt.grow 1) := by
    refine cworkspaceOK_P₀ _ _ ?_ hcw
    change ctx.ctrl ∉ (ctx.data.grow 1).ownedQubits
    rw [Gate.ExtReg.ownedQubits_grow]
    exact hcd
  have hq1 : P₀Lowerer.QFTReserveOK ctx.hworkspace.step1Workspace.zExt := hcap.work
  have hq2 : P₀Lowerer.QFTReserveOK ctx.hworkspace.step2Workspace.zExt := hcap.dataCarry
  have hq5 : P₀Lowerer.QFTReserveOK ctx.hworkspace.step5Workspace.zExt := hcap.work
  have hq4 : P₀Lowerer.QFTReserveOK ctx.hstep4.mulWorkspace.zExt := by
    rw [mulWorkspace_zExt]
    exact hcap.scratch
  have hconst := constArithmeticWorkspace_of_cmpLtNWWorkspace ctx.N (ctx.data.grow 1) ctx.work
    ctx.scratch ctx.flag ctx.hstep4
  have h1 : P₀Lowerer.GateWorkspaceOK (coreU1 ctx) := by
    simp [coreU1, step1, IQFT, Gate.CPhaseProdUsing, PhaseProductLowerer.GateWorkspaceOK, hH, hc1, hq1]
  have h2 : P₀Lowerer.GateWorkspaceOK (coreU2 ctx) := by
    simp [coreU2, step2, IQFT, Gate.PhaseProdUsing, PhaseProductLowerer.GateWorkspaceOK,
      workspaceOK_P₀ ctx.hworkspace.step2Workspace, hq2]
  have h4 : P₀Lowerer.GateWorkspaceOK (coreU4 ctx) := by
    simp [coreU4, step4, cmpLtNW, fastConstMulInto, cmpLtNWDifference, Gate.PhaseProdUsing,
      PhaseProductLowerer.GateWorkspaceOK, workspaceOK_P₀ ctx.hstep4.mulWorkspace, hq4]
  have h5 : P₀Lowerer.GateWorkspaceOK
      (Shor.step5 (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace) := by
    simp [step5, IQFT, Gate.CPhaseProdUsing, PhaseProductLowerer.GateWorkspaceOK, hH, hc5, hq5]
  exact ⟨h1, h2, ⟨hconst, hconst⟩, h4, h5⟩

/-- Conversely the leaf QFT capacity is necessary: `P₀Capacity` is exactly the extra premise. -/
theorem P₀Capacity.of_gateWorkspaceOK (ctx : ArithmeticContext)
    (hw : P₀Lowerer.GateWorkspaceOK ctx.coreGate) : P₀Capacity ctx := by
  have h1 : P₀Lowerer.GateWorkspaceOK (coreU1 ctx) := hw.1
  have h2 : P₀Lowerer.GateWorkspaceOK (coreU2 ctx) := hw.2.1
  have h4 : P₀Lowerer.GateWorkspaceOK (coreU4 ctx) := hw.2.2.2.1
  simp only [coreU1, step1, IQFT, PhaseProductLowerer.GateWorkspaceOK] at h1
  simp only [coreU2, step2, IQFT, PhaseProductLowerer.GateWorkspaceOK] at h2
  simp only [coreU4, step4, cmpLtNW, fastConstMulInto, PhaseProductLowerer.GateWorkspaceOK] at h4
  refine ⟨h1.2.2, h2.1, ?_⟩
  have hq := h4.1.1
  rw [mulWorkspace_zExt] at hq
  exact hq

theorem gateWorkspaceOK_P₀_iff (ctx : ArithmeticContext)
    (hcd : ctx.ctrl ∉ ctx.data.ownedQubits) (hcw : ctx.ctrl ∉ ctx.work.ownedQubits) :
    P₀Lowerer.GateWorkspaceOK ctx.coreGate ↔ P₀Capacity ctx :=
  ⟨P₀Capacity.of_gateWorkspaceOK ctx, gateWorkspaceOK_P₀_of_ctx ctx hcd hcw⟩

/-- Every `ModMulConfig` already isolates the control from data and work; with the leaf QFT
capacity it carries the empty-band witness. No Toom–Cook-sized reserve is required anywhere. -/
theorem gateWorkspaceOK_P₀ {η : ℝ} (cfg : ModMulConfig η) (hcap : P₀Capacity (configContext cfg)) :
    P₀Lowerer.GateWorkspaceOK (configContext cfg).coreGate :=
  gateWorkspaceOK_P₀_of_ctx _ cfg.layout.2.2.2.1 cfg.layout.2.2.2.2.1 hcap

/-! ## Reached clean states -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- `reached_core_codes` with the `P₀` witness and the full reached invariant exported: the exponent
(control) reserve, all scratch, `data.reserve.drop 1` and all of `work.reserve` are zero at the
input and at every reached reference stage. -/
theorem reached_core_codes_full {η : ℝ} (cfg : ModMulConfig η)
    (iso : FullControlIsolated (configContext cfg))
    (hw : P₀Lowerer.GateWorkspaceOK (configContext cfg).coreGate)
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    let ctx := configContext cfg
    let hx := coreControl_disjoint ctx _ iso.2.2.1
    let ψ₁ := Model.qs.eval (coreU1 ctx) ψ
    let ψ₂ := Model.qs.eval (coreU2 ctx) ψ₁
    let ψ₃ := Model.qs.eval (coreU3 ctx) ψ₂
    let ψ₄ := Model.qs.eval (coreU4 ctx) ψ₃
    ShorConcreteCleanState Model.qs (coreControlReg ctx) ctx.data ctx.work ctx.scratch hx ψ ∧
    ShorConcreteCleanState Model.qs (coreControlReg ctx) ctx.data ctx.work ctx.scratch hx ψ₁ ∧
    ShorConcreteCleanState Model.qs (coreControlReg ctx) ctx.data ctx.work ctx.scratch hx ψ₂ ∧
    ShorConcreteCleanState Model.qs (coreControlReg ctx) ctx.data ctx.work ctx.scratch hx ψ₃ ∧
    ShorConcreteCleanState Model.qs (coreControlReg ctx) ctx.data ctx.work ctx.scratch hx ψ₄ := by
  let L := P₀Lowerer
  have hp : L.policy.Admissible := P₀_admissible
  let ctx := configContext cfg
  let x := coreControlReg ctx
  have hxData := coreControl_disjoint ctx _ iso.1
  have hxWork := coreControl_disjoint ctx _ iso.2.1
  have hxScratch := coreControl_disjoint ctx _ iso.2.2.1
  have hflagX : ctx.flag ∉ x.ownedQubits := by
    change ctx.flag ∉ [ctx.ctrl]
    simpa only [List.mem_singleton] using iso.2.2.2.symm
  let carrier := shorConcreteCarrier x ctx.scratch hxScratch
  have hdataScratch : ctx.data.OwnedDisjoint ctx.scratch := by
    simpa [ExtReg.OwnedDisjoint, Gate.ExtReg.ownedQubits_grow] using
      ctx.hstep4.data_scratch_disjoint
  have hcarrierData := shorConcreteCarrier_ownedDisjoint_right x ctx.scratch ctx.data
    hxScratch hxData (ownedDisjoint_symm hdataScratch)
  have hcarrierWork := shorConcreteCarrier_ownedDisjoint_right x ctx.scratch ctx.work
    hxScratch hxWork (ownedDisjoint_symm ctx.hstep4.work_scratch_disjoint)
  have hbase := coreInput_compilerClean iso hψ
  have hcleanCarrier : ShorLoweringCleanState Model.qs carrier ctx.data ctx.work ψ := by
    simpa [carrier, shorConcreteCarrier] using! hbase
  let ψ₁ := LowerGateClass.evalL (qs := Model.qs) (L.lowerGate (coreU1 ctx) hw.1) ψ
  let ψ₂ := LowerGateClass.evalL (qs := Model.qs) (L.lowerGate (coreU2 ctx) hw.2.1) ψ₁
  let ψ₃ := LowerGateClass.evalL (qs := Model.qs) (L.lowerGate (coreU3 ctx) hw.2.2.1) ψ₂
  let ψ₄ := LowerGateClass.evalL (qs := Model.qs) (L.lowerGate (coreU4 ctx) hw.2.2.2.1) ψ₃
  have h1 := PhaseProductLowerer.lowered_step1_ready_and_full_clean Model.qs L hp carrier ctx.data ctx.work
    ctx.c ctx.N ctx.ctrl hcarrierWork ctx.hworkspace hw.1 ψ hcleanCarrier
  have h2 := PhaseProductLowerer.lowered_step2_ready_and_carry_clean Model.qs L hp carrier ctx.data ctx.work
    ctx.N hcarrierData ctx.hworkspace hw.2.1 ψ₁ h1.2
  have h1' : ShorConcreteCleanState Model.qs x ctx.data ctx.work ctx.scratch hxScratch ψ₁ := by
    simpa [carrier, shorConcreteCarrier] using! h1.2
  have h2' : ShorConcreteCleanState Model.qs x ctx.data ctx.work ctx.scratch hxScratch ψ₂ := by
    simpa [carrier, shorConcreteCarrier] using! h2.2
  have h3 := PhaseProductLowerer.lowered_step3_ready_and_clean L hp x ctx.data ctx.work ctx.scratch ctx.N ctx.flag
    hxData hxScratch ctx.hworkspace hflagX ctx.hstep4 hw.2.2.1 ψ₂ h2'
  have h4 := PhaseProductLowerer.lowered_step4_ready_and_clean L hp x ctx.data ctx.work ctx.scratch ctx.N ctx.flag
    hxData hxWork hxScratch ctx.hworkspace hflagX ctx.hstep4 hw.2.2.2.1 ψ₃ h3.2
  have he1 : ψ₁ = Model.qs.eval (coreU1 ctx) ψ := PhaseProductLowerer.lowerGate_correctness Model.qs L hp _ _ _ h1.1
  have he2 : ψ₂ = Model.qs.eval (coreU2 ctx) ψ₁ := PhaseProductLowerer.lowerGate_correctness Model.qs L hp _ _ _ h2.1
  have he3 : ψ₃ = Model.qs.eval (coreU3 ctx) ψ₂ := PhaseProductLowerer.lowerGate_correctness Model.qs L hp _ _ _ h3.1
  have he4 : ψ₄ = Model.qs.eval (coreU4 ctx) ψ₃ := PhaseProductLowerer.lowerGate_correctness Model.qs L hp _ _ _ h4.1
  have h3' : ShorConcreteCleanState Model.qs x ctx.data ctx.work ctx.scratch hxScratch ψ₃ := h3.2
  have h4' : ShorConcreteCleanState Model.qs x ctx.data ctx.work ctx.scratch hxScratch ψ₄ := h4.2
  change ShorConcreteCleanState Model.qs x ctx.data ctx.work ctx.scratch hxScratch ψ₁ at h1'
  rw [he4, he3, he2, he1] at h4'
  rw [he3, he2, he1] at h3'
  rw [he2, he1] at h2'
  rw [he1] at h1'
  exact ⟨hbase, h1', h2', h3', h4'⟩

/-- The same full export from the leaf-capacity premise instead of a workspace witness. -/
theorem reached_core_codes_full_of_capacity {η : ℝ} (cfg : ModMulConfig η)
    (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    let ctx := configContext cfg
    let hx := coreControl_disjoint ctx _ iso.2.2.1
    let ψ₁ := Model.qs.eval (coreU1 ctx) ψ
    let ψ₂ := Model.qs.eval (coreU2 ctx) ψ₁
    let ψ₃ := Model.qs.eval (coreU3 ctx) ψ₂
    let ψ₄ := Model.qs.eval (coreU4 ctx) ψ₃
    ShorConcreteCleanState Model.qs (coreControlReg ctx) ctx.data ctx.work ctx.scratch hx ψ ∧
    ShorConcreteCleanState Model.qs (coreControlReg ctx) ctx.data ctx.work ctx.scratch hx ψ₁ ∧
    ShorConcreteCleanState Model.qs (coreControlReg ctx) ctx.data ctx.work ctx.scratch hx ψ₂ ∧
    ShorConcreteCleanState Model.qs (coreControlReg ctx) ctx.data ctx.work ctx.scratch hx ψ₃ ∧
    ShorConcreteCleanState Model.qs (coreControlReg ctx) ctx.data ctx.work ctx.scratch hx ψ₄ :=
  reached_core_codes_full cfg iso (gateWorkspaceOK_P₀ cfg hcap) hψ

/-- The one-bit exports of `reached_core_codes`, witnessed by `P₀` instead of the submission. -/
theorem reached_core_codes_P₀ {η : ℝ} (cfg : ModMulConfig η)
    (iso : FullControlIsolated (configContext cfg))
    (hw : P₀Lowerer.GateWorkspaceOK (configContext cfg).coreGate)
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    let ctx := configContext cfg
    let ψ₁ := Model.qs.eval (coreU1 ctx) ψ
    let ψ₂ := Model.qs.eval (coreU2 ctx) ψ₁
    let ψ₃ := Model.qs.eval (coreU3 ctx) ψ₂
    let ψ₄ := Model.qs.eval (coreU4 ctx) ψ₃
    ψ ∈ retainedCode ctx.hworkspace.step1Workspace.Clean ∧
    ψ₁ ∈ retainedCode ctx.hworkspace.step2Workspace.Clean ∧
    ψ₃ ∈ retainedCode (Step4Input (ctx.data.grow 1) ctx.work ctx.scratch) ∧
    ψ₄ ∈ retainedCode ctx.hworkspace.step5Workspace.Clean :=
  reached_core_codes cfg P₀Lowerer P₀_admissible iso hw hψ

/-- The existing hybrid core theorem with the readiness witness decoupled from any submission. -/
theorem hybridCore_eval_P₀ {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg))
    (middle : Middle) (hm : MiddleExact Model.qs (fun _ => True) middle)
    (p : CorePhases (configContext cfg)) (iso : FullControlIsolated (configContext cfg))
    (hcap : P₀Capacity (configContext cfg))
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) (hybridCore cfg profile middle p) ψ =
      Model.qs.eval cfg.approxGate ψ :=
  hybridCore_eval cfg profile middle hm p P₀Lowerer P₀_admissible iso (gateWorkspaceOK_P₀ cfg hcap) hψ

/-! ## Pools inside the reserves are zero at every reached stage -/

/-- Basis states whose data reserve (carry excluded) and whole work reserve are zero. -/
def ReserveZero (ctx : ArithmeticContext) (b : Model.ModelBasis) : Prop :=
  ∀ q ∈ ctx.data.reserve.qubits.drop 1 ++ ctx.work.reserve.qubits, b q = false

theorem concreteClean_code (ctx : ArithmeticContext) {x : ExtReg}
    (hx : x.OwnedDisjoint ctx.scratch) {Q : Model.ModelBasis → Prop}
    (hQ : ∀ b, ReserveZero ctx b → Q b) {ψ : Model.State}
    (h : ShorConcreteCleanState Model.qs x ctx.data ctx.work ctx.scratch hx ψ) :
    ψ ∈ retainedCode Q := by
  let S := retainedCode Q
  refine ThreeRegsCleanState.rec' (qs := Model.qs) (motive := fun v _ => v ∈ S) S.zero_mem ?_
    (fun _ _ ih ih' => S.add_mem ih ih') (fun a _ _ ih => S.smul_mem a ih) h
  intro b _ hd hw
  apply Submodule.subset_span
  refine ⟨b, hQ b ?_, rfl⟩
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact (read_zero_iff _ b).mp hd q hq
  · exact (read_zero_iff _ b).mp hw q hq

/-- Pools inside `data.reserve.drop 1 ∪ work.reserve` give the pool code. -/
theorem PolicyPools.code_of_reserveZero (ctx : ArithmeticContext) (pl : PolicyPools)
    (hpl : pl.X.qubits ++ pl.Z.qubits ⊆ ctx.data.reserve.qubits.drop 1 ++ ctx.work.reserve.qubits)
    {b : Model.ModelBasis} (hb : ReserveZero ctx b) : pl.code b :=
  fun q hq => hb q (hpl hq)

/-- The pool subset relation the adapter uses (§2): `data.reserve.drop 1 ∪ work.reserve.drop 1`. -/
def PoolsInReserves (ctx : ArithmeticContext) (pl : PolicyPools) : Prop :=
  pl.X.qubits ++ pl.Z.qubits ⊆
    ctx.data.reserve.qubits.drop 1 ++ ctx.work.reserve.qubits.drop 1

theorem PoolsInReserves.wide {ctx : ArithmeticContext} {pl : PolicyPools}
    (h : PoolsInReserves ctx pl) :
    pl.X.qubits ++ pl.Z.qubits ⊆ ctx.data.reserve.qubits.drop 1 ++ ctx.work.reserve.qubits := by
  intro q hq
  rcases List.mem_append.mp (h hq) with hq | hq
  · exact List.mem_append_left _ hq
  · exact List.mem_append_right _ (List.mem_of_mem_drop hq)

/-- Every pool inside `data.reserve.drop 1 ∪ work.reserve.drop 1` is zero at the input and at
every reached reference stage. -/
theorem reached_pool_codes {η : ℝ} (cfg : ModMulConfig η)
    (iso : FullControlIsolated (configContext cfg))
    (hw : P₀Lowerer.GateWorkspaceOK (configContext cfg).coreGate)
    (pl : PolicyPools) (hpl : PoolsInReserves (configContext cfg) pl)
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    let ctx := configContext cfg
    let ψ₁ := Model.qs.eval (coreU1 ctx) ψ
    let ψ₂ := Model.qs.eval (coreU2 ctx) ψ₁
    let ψ₃ := Model.qs.eval (coreU3 ctx) ψ₂
    let ψ₄ := Model.qs.eval (coreU4 ctx) ψ₃
    ψ ∈ retainedCode pl.code ∧ ψ₁ ∈ retainedCode pl.code ∧ ψ₂ ∈ retainedCode pl.code ∧
    ψ₃ ∈ retainedCode pl.code ∧ ψ₄ ∈ retainedCode pl.code := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := reached_core_codes_full cfg iso hw hψ
  have hQ : ∀ b, ReserveZero (configContext cfg) b → pl.code b :=
    fun _ hb => PolicyPools.code_of_reserveZero (configContext cfg) pl hpl.wide hb
  exact ⟨concreteClean_code _ _ hQ h0, concreteClean_code _ _ hQ h1, concreteClean_code _ _ hQ h2,
    concreteClean_code _ _ hQ h3, concreteClean_code _ _ hQ h4⟩

private theorem ws_clean_of_reserveZero (ctx : ArithmeticContext) {a z : Reg}
    (ws : Gate.PhaseProdWorkspace a z)
    (hsub : ((ws.xExt.newBits 1).qubits ++ (ws.zExt.newBits 1).qubits).Subset
      (ctx.data.reserve.qubits.drop 1 ++ ctx.work.reserve.qubits))
    {b : Model.ModelBasis} (hb : ReserveZero ctx b) : ws.Clean b :=
  ⟨(read_zero_iff _ b).mpr (fun q hq => hb q (hsub (List.mem_append_left _ hq))),
    (read_zero_iff _ b).mpr (fun q hq => hb q (hsub (List.mem_append_right _ hq)))⟩

/-- The entry codes of the policy roots (`policyStep1/2/5_eval`) hold at the reached stages. -/
theorem reached_root_codes {η : ℝ} (cfg : ModMulConfig η)
    (iso : FullControlIsolated (configContext cfg))
    (hw : P₀Lowerer.GateWorkspaceOK (configContext cfg).coreGate)
    (pl : PolicyPools) (hpl : PoolsInReserves (configContext cfg) pl)
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    let ctx := configContext cfg
    let ψ₁ := Model.qs.eval (coreU1 ctx) ψ
    let ψ₂ := Model.qs.eval (coreU2 ctx) ψ₁
    let ψ₃ := Model.qs.eval (coreU3 ctx) ψ₂
    let ψ₄ := Model.qs.eval (coreU4 ctx) ψ₃
    ψ ∈ retainedCode (step1PolicyCode pl ctx.hworkspace) ∧
    ψ₁ ∈ retainedCode (step2PolicyCode pl ctx.hworkspace) ∧
    ψ₄ ∈ retainedCode (step5PolicyCode pl ctx.hworkspace) := by
  let ctx := configContext cfg
  obtain ⟨h0, h1, _, _, h4⟩ := reached_core_codes_full cfg iso hw hψ
  have hp : ∀ b, ReserveZero ctx b → pl.code b :=
    fun _ hb => PolicyPools.code_of_reserveZero ctx pl hpl.wide hb
  refine ⟨concreteClean_code _ _ (fun b hb => ⟨hp b hb, ?_⟩) h0,
    concreteClean_code _ _ (fun b hb => ⟨hp b hb, ?_⟩) h1,
    concreteClean_code _ _ (fun b hb => ⟨hp b hb, ?_⟩) h4⟩
  · refine ws_clean_of_reserveZero ctx _ ?_ hb
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ (List.mem_of_mem_take hq)
    · exact List.mem_append_right _ (List.mem_of_mem_take hq)
  · refine ws_clean_of_reserveZero ctx _ ?_ hb
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_right _ (List.mem_of_mem_take hq)
    · exact List.mem_append_left _ (List.mem_of_mem_take hq)
  · refine ws_clean_of_reserveZero ctx _ ?_ hb
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ (List.mem_of_mem_take hq)
    · exact List.mem_append_right _ (List.mem_of_mem_take hq)

#print axioms P₀_admissible
#print axioms reserveNeed_P₀
#print axioms qftWorkspaceNeed_P₀
#print axioms qftReserveOK_P₀_iff
#print axioms P₀Capacity.of_capacity
#print axioms gateWorkspaceOK_P₀_of_ctx
#print axioms P₀Capacity.of_gateWorkspaceOK
#print axioms gateWorkspaceOK_P₀_iff
#print axioms gateWorkspaceOK_P₀
#print axioms reached_core_codes_full
#print axioms reached_core_codes_full_of_capacity
#print axioms reached_core_codes_P₀
#print axioms hybridCore_eval_P₀
#print axioms concreteClean_code
#print axioms reached_pool_codes
#print axioms reached_root_codes

/-! ## Smoke check on the N = 3 fixture (`integration/CoreFixture.lean`'s `cfg`) -/

namespace PolicyReachFixture
open ArithmeticAQFT.ValidCoreChecks

theorem fixture_capacity : P₀Capacity (configContext cfg) :=
  P₀Capacity.of_capacity _ (by decide) (by decide) (by decide)

theorem fixture_gateWorkspaceOK_P₀ : P₀Lowerer.GateWorkspaceOK (configContext cfg).coreGate :=
  gateWorkspaceOK_P₀ cfg fixture_capacity

#print axioms fixture_capacity
#print axioms fixture_gateWorkspaceOK_P₀

end PolicyReachFixture

end Hybrid
