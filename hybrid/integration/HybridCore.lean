import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Step2
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Primitives
import Hybrid.Admission
import Hybrid.StreamProof
import Hybrid.Retained
import Hybrid.CTProvider

namespace Hybrid

open Shor ArithmeticAQFT

abbrev coreU1 (ctx : ArithmeticContext) := Shor.step1 ctx.c ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace
abbrev coreU2 (ctx : ArithmeticContext) := Shor.step2 ctx.N ctx.data ctx.work ctx.hworkspace
abbrev coreU3 (ctx : ArithmeticContext) := Shor.step3 ctx.N (ctx.data.grow 1) ctx.scratch ctx.flag
abbrev coreU4 (ctx : ArithmeticContext) := Shor.step4 ctx.N (ctx.data.grow 1) ctx.work ctx.scratch ctx.flag ctx.hstep4
abbrev coreK5 (ctx : ArithmeticContext) := Shor.step5Constant ctx.c ctx.N

def Step4Input (data work scratch : ExtReg) (b : Model.ModelBasis) : Prop :=
  data.FreshFor 1 b ∧ work.FreshFor 1 b ∧
    RegEncoding.toNat scratch.active b = 0 ∧ scratch.FreshFor 1 b

private theorem clean_step4_code (x data work scratch : ExtReg)
    (hx : x.OwnedDisjoint scratch) {ψ : Model.State}
    (h : ShorConcreteCleanState Model.qs x data work scratch hx ψ) :
    ψ ∈ retainedCode (Step4Input (data.grow 1) work scratch) := by
  let S := retainedCode (Step4Input (data.grow 1) work scratch)
  refine ThreeRegsCleanState.rec' (qs := Model.qs) (motive := fun v _ => v ∈ S) S.zero_mem ?_
    (fun _ _ ih ih' => S.add_mem ih ih') (fun a _ _ ih => S.smul_mem a ih) h
  intro b hs hd hw
  apply Submodule.subset_span
  refine ⟨b, ?_, rfl⟩
  have hmain := (read_zero_iff _ b).mp hs
  have hscratch : ∀ q ∈ scratch.ownedQubits, b q = false := by
    intro q hq
    exact hmain q (List.mem_append_right _ hq)
  refine ⟨(read_zero_iff _ b).mpr ?_, (read_zero_iff _ b).mpr ?_,
    (read_zero_iff _ b).mpr ?_, (read_zero_iff _ b).mpr ?_⟩
  · intro q hq
    exact (read_zero_iff _ b).mp hd q (List.mem_of_mem_take hq)
  · intro q hq
    exact (read_zero_iff _ b).mp hw q (List.mem_of_mem_take hq)
  · intro q hq
    exact hscratch q (List.mem_append_left _ hq)
  · intro q hq
    exact hscratch q (List.mem_append_right _ (List.mem_of_mem_take hq))

private theorem clean_workspace_of_reserves (x data work scratch : ExtReg)
    (hx : x.OwnedDisjoint scratch) {a z : Reg} (ws : Gate.PhaseProdWorkspace a z)
    (hsub : ((ws.xExt.newBits 1).qubits ++ (ws.zExt.newBits 1).qubits).Subset
      (data.reserve.qubits.drop 1 ++ work.reserve.qubits))
    {ψ : Model.State} (h : ShorConcreteCleanState Model.qs x data work scratch hx ψ) :
    ψ ∈ retainedCode ws.Clean := by
  let S := retainedCode ws.Clean
  refine ThreeRegsCleanState.rec' (qs := Model.qs) (motive := fun v _ => v ∈ S) S.zero_mem ?_
    (fun _ _ ih ih' => S.add_mem ih ih') (fun a _ _ ih => S.smul_mem a ih) h
  intro b _ hd hw
  apply Submodule.subset_span
  refine ⟨b, ?_, rfl⟩
  have zeroAt : ∀ q ∈ ((ws.xExt.newBits 1).qubits ++ (ws.zExt.newBits 1).qubits),
      b q = false := by
    intro q hq
    rcases List.mem_append.mp (hsub hq) with hq | hq
    · exact (read_zero_iff _ b).mp hd q hq
    · exact (read_zero_iff _ b).mp hw q hq
  exact ⟨(read_zero_iff _ b).mpr (fun q hq => zeroAt q (List.mem_append_left _ hq)),
    (read_zero_iff _ b).mpr (fun q hq => zeroAt q (List.mem_append_right _ hq))⟩

private theorem clean_ws1 (ctx : ArithmeticContext) (x : ExtReg)
    (hx : x.OwnedDisjoint ctx.scratch) {ψ : Model.State}
    (h : ShorConcreteCleanState Model.qs x ctx.data ctx.work ctx.scratch hx ψ) :
    ψ ∈ retainedCode ctx.hworkspace.step1Workspace.Clean := by
  apply clean_workspace_of_reserves x ctx.data ctx.work ctx.scratch hx _ _ h
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact List.mem_append_left _ (List.mem_of_mem_take hq)
  · exact List.mem_append_right _ (List.mem_of_mem_take hq)

private theorem clean_ws2 (ctx : ArithmeticContext) (x : ExtReg)
    (hx : x.OwnedDisjoint ctx.scratch) {ψ : Model.State}
    (h : ShorConcreteCleanState Model.qs x ctx.data ctx.work ctx.scratch hx ψ) :
    ψ ∈ retainedCode ctx.hworkspace.step2Workspace.Clean := by
  apply clean_workspace_of_reserves x ctx.data ctx.work ctx.scratch hx _ _ h
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact List.mem_append_right _ (List.mem_of_mem_take hq)
  · exact List.mem_append_left _ (List.mem_of_mem_take hq)

private theorem clean_ws5 (ctx : ArithmeticContext) (x : ExtReg)
    (hx : x.OwnedDisjoint ctx.scratch) {ψ : Model.State}
    (h : ShorConcreteCleanState Model.qs x ctx.data ctx.work ctx.scratch hx ψ) :
    ψ ∈ retainedCode ctx.hworkspace.step5Workspace.Clean := by
  apply clean_workspace_of_reserves x ctx.data ctx.work ctx.scratch hx _ _ h
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact List.mem_append_left _ (List.mem_of_mem_take hq)
  · exact List.mem_append_right _ (List.mem_of_mem_take hq)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reached_core_codes {η : ℝ}
    (cfg : ModMulConfig η) (L : PhaseProductLowerer) (hp : L.policy.Admissible)
    (iso : FullControlIsolated (configContext cfg))
    (hw : L.GateWorkspaceOK (configContext cfg).coreGate)
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    let ctx := configContext cfg
    let ψ₁ := Model.qs.eval (coreU1 ctx) ψ
    let ψ₂ := Model.qs.eval (coreU2 ctx) ψ₁
    let ψ₃ := Model.qs.eval (coreU3 ctx) ψ₂
    let ψ₄ := Model.qs.eval (coreU4 ctx) ψ₃
    ψ ∈ retainedCode ctx.hworkspace.step1Workspace.Clean ∧
    ψ₁ ∈ retainedCode ctx.hworkspace.step2Workspace.Clean ∧
    ψ₃ ∈ retainedCode (Step4Input (ctx.data.grow 1) ctx.work ctx.scratch) ∧
    ψ₄ ∈ retainedCode ctx.hworkspace.step5Workspace.Clean := by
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
  have final4 : ShorConcreteCleanState Model.qs x ctx.data ctx.work ctx.scratch hxScratch ψ₄ := h4.2
  have h₄ := clean_ws5 ctx x hxScratch final4
  have h₃ := clean_step4_code x ctx.data ctx.work ctx.scratch hxScratch h3.2
  have h₁ := clean_ws2 ctx x hxScratch h1'
  change ψ₄ ∈ _ at h₄
  change ψ₃ ∈ _ at h₃
  change ψ₁ ∈ _ at h₁
  rw [he4, he3, he2, he1] at h₄
  rw [he3, he2, he1] at h₃
  rw [he1] at h₁
  exact ⟨clean_ws1 ctx x hxScratch hbase, h₁, h₃, h₄⟩


private theorem retainedCode_image (p : Model.ModelBasis → Prop) :
    retainedCode p = Submodule.span ℂ (Model.qs.ket '' {b | p b}) := by
  unfold retainedCode
  congr 1
  ext v
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b,hb,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b,hb,rfl⟩

/-- The exact streamed comparator returns the existing reserve to zero,
including for superpositions in its reached input code. -/
theorem step4_returns_clean_helper (middle : Middle)
    (hm : MiddleExact Model.qs (fun _ => True) middle) (ctx : ArithmeticContext)
    (ad : StreamAdmission (coreLayout ctx) ctx.N (oddPart ctx))
    {ψ : Model.State}
    (hψ : ψ ∈ retainedCode (Step4Input (ctx.data.grow 1) ctx.work ctx.scratch)) :
    LowerGateClass.evalL (qs := Model.qs) (streamedComparator middle (coreLayout ctx) (oddPart ctx)) ψ ∈
      cleanReserveCode Model.qs [step4Helper ctx] := by
  let l := coreLayout ctx
  let S := cleanReserveCode Model.qs [step4Helper ctx]
  let g := streamedComparator middle l (oddPart ctx)
  rw [retainedCode_image] at hψ
  change LowerGateClass.evalL (qs := Model.qs) g ψ ∈ S
  induction hψ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨b,hb,rfl⟩ := hv
    have he := streamedComparator_basis middle (fun _ => True) hm l ad
      (by unfold WriteStable; intros; trivial) (by unfold WriteStable; intros; trivial)
      (by intros; trivial) b trivial
    change LowerGateClass.evalL (qs := Model.qs) g (Model.qs.ket b) = _ at he
    rw [he]
    apply Submodule.subset_span
    refine ⟨_, ?_, rfl⟩
    intro q hq
    have hq' : q = l.helper := List.mem_singleton.mp hq
    change streamedComparatorBasis l ctx.N b q = false
    rw [hq', streamedComparatorBasis_frame l ctx.N b l.flag_ne_helper.symm]
    exact step4Helper_zero_of_fresh ctx b hb.2.1
  | zero => rw [LowerGateClass.evalL_zero]; exact S.zero_mem
  | add v w _ _ hv hw => rw [LowerGateClass.evalL_add]; exact S.add_mem hv hw
  | smul a v _ hv => rw [LowerGateClass.evalL_smul]; exact S.smul_mem a hv

#print axioms step4_returns_clean_helper

structure CorePhases (ctx : ArithmeticContext) where
  load : RetainedPhase "Step1/root" ctx.data.active ctx.work.active (some ctx.ctrl)
    (step1Coefficient ctx.c ctx.N)
  subtract : RetainedPhase "Step2/root" ctx.work.active (ctx.data.grow 1).active none
    (step2Coefficient ctx.N ctx.data ctx.work)
  unload : RetainedPhase "Step5/root" (ctx.data.grow 1).active ctx.work.active (some ctx.ctrl)
    (step5Coefficient (coreK5 ctx) ctx.N)

/-- Computable assembly on physical coordinates. The layout witness is proof
erased, and arithmetic precision is already reflected in the register views. -/
def hybridCoreFor (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    (middle : Middle) (p : CorePhases ctx) : LowGate :=
  retainedStep1 middle ctx.c ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace p.load ;;
  retainedStep2 middle ctx.N ctx.data ctx.work ctx.hworkspace p.subtract ;;
  Step3.step3 middle s ctx.N ;;
  streamedComparator middle (coreLayout ctx) (oddPart ctx) ;;
  retainedStep5 middle (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace p.unload

def hybridCore {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
    (middle : Middle) (p : CorePhases (configContext cfg)) : LowGate :=
  hybridCoreFor (configContext cfg) (coreStep3Layout cfg profile) middle p


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem hybridCore_eval {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg))
    (middle : Middle) (hm : MiddleExact Model.qs (fun _ => True) middle)
    (p : CorePhases (configContext cfg)) (L : PhaseProductLowerer) (hp : L.policy.Admissible)
    (iso : FullControlIsolated (configContext cfg))
    (hw : L.GateWorkspaceOK (configContext cfg).coreGate)
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) (hybridCore cfg profile middle p) ψ =
      Model.qs.eval cfg.approxGate ψ := by
  let ctx := configContext cfg
  obtain ⟨hc1,hc2,hc4,hc5⟩ := reached_core_codes cfg L hp iso hw hψ
  have h1 := retainedStep1_eval middle hm ctx.c ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace p.load ψ hc1
  have h2 := retainedStep2_eval middle hm ctx.N ctx.data ctx.work ctx.hworkspace p.subtract _ hc2
  rw [retainedCode_image] at hc4
  have h4 := streamedComparator_upstream_on_code middle (fun _ => True) hm
    (coreLayout ctx) (coreLayout_admitted cfg profile)
    (coreLayout_fullData ctx) (coreLayout_work ctx) ctx.hstep4
    (by unfold WriteStable; intros; trivial) (by unfold WriteStable; intros; trivial) (by intros; trivial)
    (pred := Step4Input (ctx.data.grow 1) ctx.work ctx.scratch)
    (fun _ h => ⟨trivial,h⟩) hc4
  change LowerGateClass.evalL (qs := Model.qs)
    (streamedComparator middle (coreLayout ctx) (oddPart ctx))
    (Model.qs.eval (coreU3 ctx) (Model.qs.eval (coreU2 ctx) (Model.qs.eval (coreU1 ctx) ψ))) =
    Model.qs.eval (coreU4 ctx)
      (Model.qs.eval (coreU3 ctx) (Model.qs.eval (coreU2 ctx) (Model.qs.eval (coreU1 ctx) ψ))) at h4
  have h5 := retainedStep5_eval middle hm (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work
    ctx.hworkspace p.unload _ hc5
  have h3 := LowerGateClass.evalL_eq_eval_of_ket_eq Model.qs
    (Step3.step3 middle (coreStep3Layout cfg profile) ctx.N) (coreU3 ctx)
    (fun b => Step3.step3_upstream_ket middle (fun _ => True) hm
      (coreStep3Layout cfg profile) ctx.N (coreStep3_fits cfg profile)
      (by unfold WriteStable; intros; trivial) (by intros; trivial) b trivial)
    (Model.qs.eval (coreU2 ctx) (Model.qs.eval (coreU1 ctx) ψ))
  change LowerGateClass.evalL (qs := Model.qs) _ _ = Model.qs.eval (coreU1 ctx ;; coreU2 ctx ;;
    coreU3 ctx ;; coreU4 ctx ;; Shor.step5 (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace) ψ
  simp only [evalLowCLM_apply, evalHighCLM_apply, QSemantics.eval] at h1 h2 h3 h4 h5
  simp only [hybridCore, hybridCoreFor, LowerGateClass.evalL_seq, QSemantics.eval, GateSemanticsCore.eval_seq]
  rw [h1, h2, h3, h4, h5]

theorem hybridCore_error :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
        (middle : Middle) (_hm : MiddleExact Model.qs (fun _ => True) middle)
        (p : CorePhases (configContext cfg)) (L : PhaseProductLowerer) (_hp : L.policy.Admissible)
        (_iso : FullControlIsolated (configContext cfg))
        (_hw : L.GateWorkspaceOK (configContext cfg).coreGate) (ψ : Model.State),
        ψ ∈ coreInputCode (configContext cfg) → cfg.ValidState Model.qs ψ →
        ‖LowerGateClass.evalL (qs := Model.qs) (hybridCore cfg profile middle p) ψ -
          Model.qs.eval cfg.idealGate ψ‖ ≤ stepErr K η * ‖ψ‖ := by
  obtain ⟨K,hK,hmax,h⟩ := arithmetic_error_homogeneous
  refine ⟨K,hK,hmax,?_⟩
  intro η cfg profile middle hm p L hp iso hw ψ hcode hvalid
  rw [hybridCore_eval cfg profile middle hm p L hp iso hw hcode]
  exact h η cfg ψ hvalid

#print axioms reached_core_codes
#print axioms hybridCore_eval
#print axioms hybridCore_error


private theorem phaseSite_apart (id : String) (x z : Reg) (ctrl : Option Nat) (φ : Angle)
    (hd : Shor.Disjoint x z) (hc : ∀ c ∈ ctrl, c ∉ x.qubits ++ z.qubits) :
    (⟨id,x.qubits,z.qubits,ctrl,φ⟩ : PhaseSite).Apart := by
  refine ⟨x.nodup,z.nodup,?_,?_⟩
  · intro a ha b hb hab
    subst b
    exact (List.disjoint_left.mp hd) ha hb
  · intro c hcC
    exact ⟨fun a ha he => hc c hcC (he ▸ List.mem_append_left _ ha),
      fun b hb he => hc c hcC (he ▸ List.mem_append_right _ hb)⟩

def CorePhases.largestSquare (ctx : ArithmeticContext) (iso : FullControlIsolated ctx) : CorePhases ctx := by
  have hd : Shor.Disjoint ctx.data.active ctx.work.active :=
    fun _ hx hz => ctx.hworkspace.2.2 (List.mem_append_left _ hx) (List.mem_append_left _ hz)
  have hcarry : Shor.Disjoint (ctx.data.grow 1).active ctx.work.active :=
    fun _ hx hz => ctx.hstep4.data_work_disjoint (List.mem_append_left _ hx) (List.mem_append_left _ hz)
  have hctrlData : ctx.ctrl ∉ ctx.data.active.qubits :=
    fun h => iso.1 (List.mem_append_left _ h)
  have hctrlCarry : ctx.ctrl ∉ (ctx.data.grow 1).active.qubits := by
    intro h
    have ho : ctx.ctrl ∈ (ctx.data.grow 1).ownedQubits := List.mem_append_left _ h
    rw [Gate.ExtReg.ownedQubits_grow] at ho
    exact iso.1 ho
  have hctrlWork : ctx.ctrl ∉ ctx.work.active.qubits :=
    fun h => iso.2.1 (List.mem_append_left _ h)
  let a : (⟨"Step1/root",ctx.data.active.qubits,ctx.work.active.qubits,some ctx.ctrl,
    step1Coefficient ctx.c ctx.N⟩ : PhaseSite).Apart :=
    phaseSite_apart _ _ _ _ _ hd (by simp [hctrlData,hctrlWork])
  let b : (⟨"Step2/root",ctx.work.active.qubits,(ctx.data.grow 1).active.qubits,none,
    step2Coefficient ctx.N ctx.data ctx.work⟩ : PhaseSite).Apart :=
    phaseSite_apart _ _ _ _ _ hcarry.symm (by simp)
  let c : (⟨"Step5/root",(ctx.data.grow 1).active.qubits,ctx.work.active.qubits,some ctx.ctrl,
    step5Coefficient (coreK5 ctx) ctx.N⟩ : PhaseSite).Apart :=
    phaseSite_apart _ _ _ _ _ hcarry (by simp [hctrlCarry,hctrlWork])
  exact ⟨⟨largestSquarePolicy _ a, largestSquarePolicy_root _ _⟩,
    ⟨largestSquarePolicy _ b, largestSquarePolicy_root _ _⟩,
    ⟨largestSquarePolicy _ c, largestSquarePolicy_root _ _⟩⟩

/-- Concrete exact arithmetic core using the supplied largest-square PhaseProduct policy. -/
def largestSquareCore {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (iso : FullControlIsolated (configContext cfg)) :
    LowGate :=
  hybridCore cfg profile (largestSquareResolver "Core/CT").middle (CorePhases.largestSquare _ iso)

theorem largestSquareCore_eval {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (L : PhaseProductLowerer) (hp : L.policy.Admissible)
    (iso : FullControlIsolated (configContext cfg))
    (hw : L.GateWorkspaceOK (configContext cfg).coreGate)
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) (largestSquareCore cfg profile iso) ψ = Model.qs.eval cfg.approxGate ψ :=
  hybridCore_eval cfg profile _ (largestSquareResolver "Core/CT").middle_exact _ L hp iso hw hψ

#print axioms CorePhases.largestSquare
#print axioms largestSquareCore_eval

end Hybrid

