import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import HybridCore

namespace Hybrid.OldRelaxed
open Shor ArithmeticAQFT

set_option maxRecDepth 8192

abbrev mulCoefficient (N : Nat) (scratch : ExtReg) : Angle := 2*(N:ℚ)/ASize scratch.active

/-- Same scratch-register algorithm, with exact CT and the supplied
unsigned physical product occurrence. -/
def multiply (m : Middle) {id : String} (N : Nat) (work scratch : ExtReg)
    (p : RetainedPhase id work.active scratch.active none (mulCoefficient N scratch)) : LowGate :=
  fourierTranslate (scaledCT m 1 scratch.active) p.circuit

def difference (data work scratch : ExtReg) : LowGate :=
  .zeroExtend data 1 ;; .Negate scratch ;;
    .AddScaled scratch (data.grow 1) false (regSize work.active) ;; .zeroDealloc data 1

theorem difference_eval (data work scratch : ExtReg) (h : data.CanGrow 1) (ψ : Model.State) :
    evalLowCLM (difference data work scratch) ψ = evalHighCLM (cmpLtNWDifference data work scratch h) ψ :=
  rfl

theorem difference_adj_eval (data work scratch : ExtReg) (h : data.CanGrow 1) (ψ : Model.State) :
    evalLowCLM (difference data work scratch).adj ψ =
      evalHighCLM (cmpLtNWDifference data work scratch h).adj ψ := rfl

private theorem lift_preserves {P : Model.ModelBasis → Prop} {F : Model.State →L[ℂ] Model.State}
    (h : ∀ b, P b → F (Model.ket b) ∈ retainedCode P) : Preserves F P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  exact h b hb

private theorem workspace_disjoint {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    z.qubits.Disjoint ((ws.xExt.newBits 1).qubits ++ (ws.zExt.newBits 1).qubits) := by
  intro q hz hq
  rcases List.mem_append.mp hq with hx | hzr
  · exact ws.xReserve_not_z (List.mem_of_mem_take hx) hz
  · exact ws.z_reserve_disjoint hz (List.mem_of_mem_take hzr)

private theorem ct_keep_workspace {x z : Reg} (m : Middle)
    (hm : MiddleExact Model.qs (fun _ => True) m) (ws : Gate.PhaseProdWorkspace x z) (adj : Bool) :
    Preserves (evalLowCLM (if adj then (scaledCT m 1 z).adj else scaledCT m 1 z)) ws.Clean := by
  intro ψ hψ
  change evalLowCLM _ ψ ∈ retainedCode ws.Clean
  rw [workspace_code ws] at hψ ⊢
  cases adj
  · simp only [Bool.false_eq_true,ite_false]
    have h := retainedCT_forward m hm ws.zExt ψ
    change evalLowCLM (scaledCT m 1 z) ψ = _ at h
    rw [h]
    exact blockMap_preserves_reserve z _ (workspace_disjoint ws) (Model.qftMatrix ws.zExt.width) hψ
  · simp only [ite_true]
    have h := retainedCT_inverse m hm ws.zExt ψ
    change evalLowCLM (scaledCT m 1 z).adj ψ = _ at h
    rw [h]
    exact inverseQFT_preserves_reserve ws.zExt _ (workspace_disjoint ws) hψ

private theorem low_seq (a b : LowGate) (ψ : Model.State) :
    evalLowCLM (a ;; b) ψ = evalLowCLM b (evalLowCLM a ψ) := rfl
private theorem low_adj_seq (a b : LowGate) (ψ : Model.State) :
    evalLowCLM (a ;; b).adj ψ = evalLowCLM a.adj (evalLowCLM b.adj ψ) := rfl
private theorem low_adj_adj (a : LowGate) (ψ : Model.State) :
    evalLowCLM a.adj.adj ψ = evalLowCLM a ψ := rfl
private theorem high_seq (a b : Gate) (ψ : Model.State) :
    evalHighCLM (a ;; b) ψ = evalHighCLM b (evalHighCLM a ψ) := rfl

theorem multiply_eval (m : Middle) (hm : MiddleExact Model.qs (fun _ => True) m)
    {id : String} (N : Nat) (work scratch : ExtReg)
    (ws : Gate.PhaseProdWorkspace work.active scratch.active)
    (p : RetainedPhase id work.active scratch.active none (mulCoefficient N scratch)) :
    CodeEq (evalLowCLM (multiply m N work scratch p))
      (evalHighCLM (fastConstMulInto N work scratch ws)) ws.Clean := by
  intro ψ hψ
  have hc := ct_keep_workspace m hm ws false hψ
  change evalLowCLM (scaledCT m 1 scratch.active) ψ ∈ retainedCode ws.Clean at hc
  have hf := retainedCT_forward m hm ws.zExt
  have hi := retainedCT_inverse m hm ws.zExt
  change ∀ ψ, evalLowCLM (scaledCT m 1 scratch.active) ψ = evalHighCLM (Gate.QFT ws.zExt) ψ at hf
  change ∀ ψ, evalLowCLM (scaledCT m 1 scratch.active).adj ψ = evalHighCLM (Gate.QFT ws.zExt).adj ψ at hi
  simp only [multiply,fourierTranslate,low_seq,fastConstMulInto,high_seq]
  rw [hi,p.macro_state ws _ hc,hf]
  rfl

theorem multiply_adj_preserves (m : Middle) (hm : MiddleExact Model.qs (fun _ => True) m)
    {id : String} (N : Nat) (work scratch : ExtReg)
    (ws : Gate.PhaseProdWorkspace work.active scratch.active)
    (p : RetainedPhase id work.active scratch.active none (mulCoefficient N scratch)) :
    Preserves (evalLowCLM (multiply m N work scratch p).adj) ws.Clean := by
  intro ψ hψ
  have h := ct_keep_workspace m hm ws
  change evalLowCLM _ ψ ∈ retainedCode ws.Clean
  simp only [multiply,fourierTranslate,low_adj_seq,low_adj_adj]
  exact h true (p.adj_preserves _ (h false hψ))

theorem multiply_adj_eval (m : Middle) (hm : MiddleExact Model.qs (fun _ => True) m)
    {id : String} (N : Nat) (work scratch : ExtReg)
    (ws : Gate.PhaseProdWorkspace work.active scratch.active)
    (p : RetainedPhase id work.active scratch.active none (mulCoefficient N scratch)) :
    CodeEq (evalLowCLM (multiply m N work scratch p).adj)
      (evalHighCLM (fastConstMulInto N work scratch ws).adj) ws.Clean := by
  intro ψ hψ
  let A := multiply m N work scratch p
  let U := fastConstMulInto N work scratch ws
  have hr := multiply_adj_preserves m hm N work scratch ws p hψ
  have he := multiply_eval m hm N work scratch ws p (evalLowCLM A.adj ψ) hr
  change evalLowCLM A.adj ψ = evalHighCLM U.adj ψ
  calc
    _ = evalHighCLM U.adj (evalHighCLM U (evalLowCLM A.adj ψ)) := (evalHigh_adj_left ..).symm
    _ = evalHighCLM U.adj (evalLowCLM A (evalLowCLM A.adj ψ)) := by rw [he]
    _ = _ := by rw [evalLow_adj_right]

private theorem perm_keeps (σ : Equiv.Perm Model.ModelBasis) {wires : List Nat}
    {P : Model.ModelBasis → Prop} (stable : OutsideStable wires P)
    (frame : ∀ b q, q ∉ wires → σ b q = b q) (adj : Bool) :
    ∀ ψ ∈ retainedCode P,
      (if adj then (Model.permLift σ).symm else Model.permLift σ) ψ ∈ retainedCode P := by
  let L := (if adj then (Model.permLift σ).symm else Model.permLift σ).toLinearIsometry.toContinuousLinearMap
  have h : Preserves L P := by
    apply lift_preserves
    intro b hb
    have hket (u : Model.ModelBasis) (hu : P u) : Model.ket u ∈ retainedCode P :=
      Submodule.subset_span ⟨u,hu,rfl⟩
    change (if adj then (Model.permLift σ).symm else Model.permLift σ) (Model.ket b) ∈ retainedCode P
    cases adj
    · simp only [Bool.false_eq_true,ite_false,Model.permLift_ket]
      exact hket _ (stable b _ hb (frame b))
    · have he : (Model.permLift σ).symm (Model.ket b) = Model.ket (σ.symm b) := by
        apply (Model.permLift σ).injective
        rw [LinearIsometryEquiv.apply_symm_apply,Model.permLift_ket,Equiv.apply_symm_apply]
      simp only [ite_true,he]
      apply hket
      apply stable b _ hb
      intro q hq
      simpa only [Equiv.apply_symm_apply] using (frame (σ.symm b) q hq).symm
  intro ψ hψ
  exact h hψ

private theorem negate_frame (scratch : ExtReg) :
    ∀ b q, q ∉ scratch.active.qubits → Model.negatePerm scratch b q = b q := by
  intro b q hq
  rw [Model.negatePerm_apply]
  exact Model.mBit_mWriteNat_not_mem (r := scratch.active) (b := b) hq

private theorem add_frame (scratch data : ExtReg) (m : Nat) :
    ∀ b q, q ∉ scratch.active.qubits → Model.addScaledPerm scratch data false m b q = b q := by
  intro b q hq
  rw [Model.addScaledPerm_apply]
  by_cases hd : ExtReg.ActiveDisjoint scratch data
  · rw [Model.addScaledBasis_of_disjoint hd]
    exact Model.mBit_mWriteNat_not_mem (r := scratch.active) (b := b) hq
  · rw [Model.addScaledBasis_of_not_disjoint hd]

private theorem cnot_frame (sign flag : Nat) :
    ∀ b q, q ∉ [flag] → Model.cnotPerm sign flag b q = b q := by
  intro b q hq
  rw [Model.cnotPerm_apply,cnotBasis]
  split
  · rfl
  split
  · exact Model.mBit_mWriteNat_not_mem (r := qubitReg flag) (b := b) hq
  · rfl

private theorem diff_keeps (data work scratch : ExtReg) {P : Model.ModelBasis → Prop}
    (stable : OutsideStable scratch.active.qubits P) (adj : Bool) :
    Preserves (evalLowCLM (if adj then (difference data work scratch).adj else difference data work scratch)) P := by
  intro ψ hψ
  have hn := perm_keeps (Model.negatePerm scratch) stable (negate_frame scratch) adj
  have ha := perm_keeps (Model.addScaledPerm scratch (data.grow 1) false (regSize work.active)) stable
    (add_frame scratch (data.grow 1) (regSize work.active)) adj
  cases adj
  · exact ha _ (hn _ hψ)
  · exact hn _ (ha _ hψ)

private theorem flag_workspace_stable {N flag : Nat} {data work scratch : ExtReg}
    (ws : CmpLtNWWorkspace N data work scratch flag) :
    OutsideStable [flag] ws.mulWorkspace.Clean := by
  intro b u hb h
  refine ⟨FreshZero.of_eq_on_bits _ b u ?_ hb.1,FreshZero.of_eq_on_bits _ b u ?_ hb.2⟩
  · intro q hq
    apply h
    intro hr
    have he : q = flag := List.mem_singleton.mp hr
    subst q
    apply ws.flag_not_work
    apply List.mem_append_right
    rw [←ws.mul_xReserve_eq]
    exact List.mem_of_mem_take hq
  · intro q hq
    apply h
    intro hr
    have he : q = flag := List.mem_singleton.mp hr
    subst q
    apply ws.flag_not_scratch
    apply List.mem_append_right
    rw [←ws.mul_zReserve_eq]
    exact List.mem_of_mem_take hq

def signWire (N : Nat) (data work scratch : ExtReg) (flag : Nat)
    (ws : CmpLtNWWorkspace N data work scratch flag) : Nat :=
  cmpLtNWSignQubit scratch
    (ws.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _))

def comparator (m : Middle) {id : String} (N : Nat) (data work scratch : ExtReg) (flag : Nat)
    (ws : CmpLtNWWorkspace N data work scratch flag)
    (p : RetainedPhase id work.active scratch.active none (mulCoefficient N scratch)) : LowGate :=
  let A := multiply m N work scratch p
  let D := difference data work scratch
  A ;; D ;; .CNOT (signWire N data work scratch flag ws) flag ;; D.adj ;; A.adj

theorem comparator_eval (m : Middle) (hm : MiddleExact Model.qs (fun _ => True) m)
    {id : String} (N : Nat) (data work scratch : ExtReg) (flag : Nat)
    (ws : CmpLtNWWorkspace N data work scratch flag)
    (p : RetainedPhase id work.active scratch.active none (mulCoefficient N scratch)) :
    CodeEq (evalLowCLM (comparator m N data work scratch flag ws p))
      (evalHighCLM (cmpLtNW N data work scratch flag ws)) ws.mulWorkspace.Clean := by
  intro ψ hψ
  let A := multiply m N work scratch p
  let D := difference data work scratch
  let sign := signWire N data work scratch flag ws
  let C := LowGate.CNOT sign flag
  let pred : Model.ModelBasis → Prop := ws.mulWorkspace.Clean
  have hf := multiply_eval m hm N work scratch _ p ψ hψ
  have hi := multiply_adj_eval m hm N work scratch ws.mulWorkspace p
  have hct := ct_keep_workspace m hm ws.mulWorkspace
  have hD := diff_keeps data work scratch (workspace_outside ws.mulWorkspace)
  have hC : Preserves (evalLowCLM C) pred := perm_keeps (Model.cnotPerm sign flag)
    (flag_workspace_stable ws) (cnot_frame sign flag) false
  have ha : Preserves (evalLowCLM A) pred := by
    intro ψ hψ
    change evalLowCLM _ ψ ∈ retainedCode pred
    simp only [A,multiply,fourierTranslate,low_seq]
    exact hct true (p.preserves _ (hct false hψ))
  have h₁ : evalLowCLM A ψ ∈ retainedCode pred := ha hψ
  have h₂ : evalLowCLM D (evalLowCLM A ψ) ∈ retainedCode pred := hD false h₁
  have h₃ : evalLowCLM C (evalLowCLM D (evalLowCLM A ψ)) ∈ retainedCode pred := hC h₂
  have h₄ : evalLowCLM D.adj (evalLowCLM C (evalLowCLM D (evalLowCLM A ψ))) ∈ retainedCode pred :=
    hD true h₃
  change evalLowCLM (A ;; D ;; C ;; D.adj ;; A.adj) ψ = _
  simp only [low_seq,cmpLtNW,high_seq]
  rw [hi _ h₄,difference_adj_eval _ _ _ ws.data_can_grow]
  change evalHighCLM (fastConstMulInto N work scratch ws.mulWorkspace).adj
    (evalHighCLM (cmpLtNWDifference data work scratch ws.data_can_grow).adj
      (evalHighCLM (.CNOT sign flag) (evalLowCLM D (evalLowCLM A ψ)))) = _
  rw [difference_eval _ _ _ ws.data_can_grow]
  change evalLowCLM A ψ = evalHighCLM (fastConstMulInto N work scratch ws.mulWorkspace) ψ at hf
  rw [hf]
  rfl

#print axioms difference_eval
#print axioms multiply_eval
#print axioms multiply_adj_eval
#print axioms comparator_eval


private theorem step4_clean (ctx : ArithmeticContext) (b : Model.ModelBasis)
    (h : Step4Input (ctx.data.grow 1) ctx.work ctx.scratch b) : ctx.hstep4.mulWorkspace.Clean b := by
  have hwork : ctx.hstep4.mulWorkspace.xExt.reserve = ctx.work.reserve := ctx.hstep4.mul_xReserve_eq
  have hscratch : ctx.hstep4.mulWorkspace.zExt.reserve = ctx.scratch.reserve := ctx.hstep4.mul_zReserve_eq
  change FreshZero (ctx.hstep4.mulWorkspace.xExt.reserve.take 1) b ∧
    FreshZero (ctx.hstep4.mulWorkspace.zExt.reserve.take 1) b
  rw [hwork,hscratch]
  exact ⟨h.2.1,h.2.2.2⟩

private theorem step4_clean_code (ctx : ArithmeticContext) :
    retainedCode (Step4Input (ctx.data.grow 1) ctx.work ctx.scratch) ≤
      retainedCode ctx.hstep4.mulWorkspace.Clean := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  exact Submodule.subset_span ⟨b,step4_clean ctx b hb,rfl⟩

theorem scratch_restored (m : Middle) (hm : MiddleExact Model.qs (fun _ => True) m)
    (ctx : ArithmeticContext) {id : String}
    (p : RetainedPhase id ctx.work.active ctx.scratch.active none (mulCoefficient ctx.N ctx.scratch))
    (b : Model.ModelBasis) (hb : Step4Input (ctx.data.grow 1) ctx.work ctx.scratch b) :
    ∃ out : Model.ModelBasis,
      evalLowCLM (comparator m ctx.N (ctx.data.grow 1) ctx.work ctx.scratch ctx.flag ctx.hstep4 p)
        (Model.ket b) = Model.ket out ∧
      ∀ q ∈ ctx.scratch.ownedQubits, out q = b q := by
  have hclean := step4_clean ctx b hb
  have hcode : Model.ket b ∈ retainedCode ctx.hstep4.mulWorkspace.Clean :=
    Submodule.subset_span ⟨b,hclean,rfl⟩
  rw [comparator_eval m hm ctx.N (ctx.data.grow 1) ctx.work ctx.scratch ctx.flag ctx.hstep4 p _ hcode]
  obtain ⟨hd,hw,hs,hr⟩ := hb
  have he := eval_cmp_lt_nw_ket (qs := Model.qs) ctx.N (ctx.data.grow 1) ctx.work ctx.scratch
    ctx.flag ctx.hstep4 b hd hw hs hr
  refine ⟨_,he,?_⟩
  intro q hq
  have hn : q ∉ (qubitReg ctx.flag).qubits := by
    intro hf
    exact ctx.hstep4.flag_not_scratch (List.mem_singleton.mp hf ▸ hq)
  exact Model.mBit_mWriteNat_not_mem (r := qubitReg ctx.flag) (b := b) hn

structure Phases (ctx : ArithmeticContext) where
  retained : CorePhases ctx
  scratchProduct : RetainedPhase "OldStep4/mul" ctx.work.active ctx.scratch.active none
    (mulCoefficient ctx.N ctx.scratch)

def core (ctx : ArithmeticContext) (L : PhaseProductLowerer)
    (hw : L.GateWorkspaceOK ctx.coreGate) (middle : Middle) (p : Phases ctx) : LowGate :=
  retainedStep1 middle ctx.c ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace p.retained.load ;;
  retainedStep2 middle ctx.N ctx.data ctx.work ctx.hworkspace p.retained.subtract ;;
  L.lowerGate (coreU3 ctx) hw.2.2.1 ;;
  comparator middle ctx.N (ctx.data.grow 1) ctx.work ctx.scratch ctx.flag ctx.hstep4 p.scratchProduct ;;
  retainedStep5 middle (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace p.retained.unload

set_option maxHeartbeats 2000000 in
theorem core_eval {η : ℝ} (cfg : ModMulConfig η) (L : PhaseProductLowerer) (hp : L.policy.Admissible)
    (iso : FullControlIsolated (configContext cfg))
    (hw : L.GateWorkspaceOK (configContext cfg).coreGate)
    (middle : Middle) (hm : MiddleExact Model.qs (fun _ => True) middle)
    (phases : Phases (configContext cfg)) (ψ : Model.State) (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    evalLowCLM (core (configContext cfg) L hw middle phases) ψ = evalHighCLM cfg.approxGate ψ := by
  let ctx := configContext cfg
  obtain ⟨h1,h2,h4,h5⟩ := reached_core_codes cfg L hp iso hw hψ
  have hready := coreInput_compilerReady cfg L hp iso hw hψ
  let U := fun g => evalHighCLM g
  let Lc := fun g => evalLowCLM g
  let η1 := Lc (L.lowerGate (coreU1 ctx) hw.1) ψ
  let η2 := Lc (L.lowerGate (coreU2 ctx) hw.2.1) η1
  have he1 : η1 = U (coreU1 ctx) ψ :=
    PhaseProductLowerer.lowerGate_correctness Model.qs L hp _ _ _ hready.1
  have he2 : η2 = U (coreU2 ctx) η1 :=
    PhaseProductLowerer.lowerGate_correctness Model.qs L hp _ _ _ hready.2.1
  have he3 : Lc (L.lowerGate (coreU3 ctx) hw.2.2.1) η2 = U (coreU3 ctx) η2 :=
    PhaseProductLowerer.lowerGate_correctness Model.qs L hp _ _ _ hready.2.2.1
  have hstep3 : Lc (L.lowerGate (coreU3 ctx) hw.2.2.1)
      (U (coreU2 ctx) (U (coreU1 ctx) ψ)) = U (coreU3 ctx) (U (coreU2 ctx) (U (coreU1 ctx) ψ)) := by
    rw [he2,he1] at he3
    exact he3
  have hstep1 := retainedStep1_eval middle hm ctx.c ctx.N ctx.ctrl ctx.data ctx.work
    ctx.hworkspace phases.retained.load ψ h1
  have hstep2 := retainedStep2_eval middle hm ctx.N ctx.data ctx.work ctx.hworkspace phases.retained.subtract _ h2
  have hstep4 := comparator_eval middle hm ctx.N (ctx.data.grow 1) ctx.work ctx.scratch ctx.flag
    ctx.hstep4 phases.scratchProduct _ (step4_clean_code ctx h4)
  have hstep5 := retainedStep5_eval middle hm (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work
    ctx.hworkspace phases.retained.unload _ h5
  change evalLowCLM (core ctx L hw middle phases) ψ =
    evalHighCLM (coreU1 ctx ;; coreU2 ctx ;; coreU3 ctx ;; coreU4 ctx ;;
      Shor.step5 (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace) ψ
  simp only [U, Lc, evalLowCLM_apply, evalHighCLM_apply, QSemantics.eval] at hstep1 hstep2 hstep3 hstep4 hstep5
  simp only [core, evalLowCLM_apply, evalHighCLM_apply, LowerGateClass.evalL_seq, QSemantics.eval, GateSemanticsCore.eval_seq]
  rw [hstep1,hstep2,hstep3,hstep4]
  exact hstep5

def scratchPhaseGrid (ctx : ArithmeticContext) :
    RetainedPhase "OldStep4/mul" ctx.work.active ctx.scratch.active none (mulCoefficient ctx.N ctx.scratch) :=
  let site : PhaseSite := ⟨"OldStep4/mul",ctx.work.active.qubits,ctx.scratch.active.qubits,none,
    mulCoefficient ctx.N ctx.scratch⟩
  let h := ctSiteApart site.id ctx.work.active ctx.scratch.active site.coefficient ctx.hstep4.mulWorkspace.xz_disjoint
  ⟨site.grid h,rfl⟩

def scratchPhaseLargestSquare (ctx : ArithmeticContext) :
    RetainedPhase "OldStep4/mul" ctx.work.active ctx.scratch.active none (mulCoefficient ctx.N ctx.scratch) :=
  let site : PhaseSite := ⟨"OldStep4/mul",ctx.work.active.qubits,ctx.scratch.active.qubits,none,
    mulCoefficient ctx.N ctx.scratch⟩
  let h := ctSiteApart site.id ctx.work.active ctx.scratch.active site.coefficient ctx.hstep4.mulWorkspace.xz_disjoint
  ⟨largestSquarePolicy site h,largestSquarePolicy_root _ _⟩

#print axioms scratch_restored
#print axioms core_eval
#print axioms scratchPhaseGrid
#print axioms scratchPhaseLargestSquare


/-- Explicit unsigned-grid reference, with the same operand views as the
relaxed family. Eligibility proofs erase and do not evaluate a KMY provider. -/
def gridResolver (id : String) : CTResolver where
  tag := fun _ _ _ => id
  choose := fun x z θ h => PhaseSite.grid _ (ctSiteApart id x z θ h)
  root := fun _ _ _ _ => rfl

def gridRetained (ctx : ArithmeticContext) (iso : FullControlIsolated ctx) : CorePhases ctx :=
  let geometry := CorePhases.largestSquare ctx iso
  ⟨⟨PhaseSite.grid _ geometry.load.provider.apart,rfl⟩,
   ⟨PhaseSite.grid _ geometry.subtract.provider.apart,rfl⟩,
   ⟨PhaseSite.grid _ geometry.unload.provider.apart,rfl⟩⟩

def gridCore (ctx : ArithmeticContext) (L : PhaseProductLowerer)
    (hw : L.GateWorkspaceOK ctx.coreGate) (iso : FullControlIsolated ctx) : LowGate :=
  core ctx L hw (gridResolver "old/grid/ct").middle ⟨gridRetained ctx iso,scratchPhaseGrid ctx⟩

def largestSquareCore (ctx : ArithmeticContext) (L : PhaseProductLowerer)
    (hw : L.GateWorkspaceOK ctx.coreGate) (iso : FullControlIsolated ctx) : LowGate :=
  core ctx L hw (largestSquareResolver "old/relaxed/ct").middle
    ⟨CorePhases.largestSquare ctx iso,scratchPhaseLargestSquare ctx⟩

theorem gridCore_eval {η : ℝ} (cfg : ModMulConfig η) (L : PhaseProductLowerer)
    (hp : L.policy.Admissible) (iso : FullControlIsolated (configContext cfg))
    (hw : L.GateWorkspaceOK (configContext cfg).coreGate)
    (ψ : Model.State) (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    evalLowCLM (gridCore (configContext cfg) L hw iso) ψ = evalHighCLM cfg.approxGate ψ :=
  core_eval cfg L hp iso hw _ (gridResolver _).middle_exact _ ψ hψ

theorem largestSquareCore_eval {η : ℝ} (cfg : ModMulConfig η) (L : PhaseProductLowerer)
    (hp : L.policy.Admissible) (iso : FullControlIsolated (configContext cfg))
    (hw : L.GateWorkspaceOK (configContext cfg).coreGate)
    (ψ : Model.State) (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    evalLowCLM (largestSquareCore (configContext cfg) L hw iso) ψ = evalHighCLM cfg.approxGate ψ :=
  core_eval cfg L hp iso hw _ (largestSquareResolver _).middle_exact _ ψ hψ

#print axioms gridCore_eval
#print axioms largestSquareCore_eval

end Hybrid.OldRelaxed
