import Hybrid.PolicyPools
import ForShor.ShorVerification.Implementation.Compiler.Proofs.Correctness
import ForShor.ShorVerification.Implementation.Shor.Proofs.Readiness.Step1

/-!
# Policy roots (adapter lemma 4)

The submission policy's lowered ForShor macro (`L.lowerGate` of `Gate.PhaseProdUsing` or
`Gate.CPhaseProdUsing`) as the root phase product of the hybrid's Steps 1, 2 and 5, with the two
workspace pools fixed to `pl.X` and `pl.Z`. On every state whose pools are zero (`pl.code`) the lowered
circuit is exactly the diagonal macro phase, and it leaves the pools zero.
-/

namespace Hybrid
open Shor ArithmeticAQFT

/-! ## Local copies of `Retained.lean` private helpers -/

private theorem ket_in (Q : Model.ModelBasis → Prop) (b : Model.ModelBasis) (h : Q b) :
    Model.ket b ∈ retainedCode Q :=
  Submodule.subset_span ⟨b,h,rfl⟩

private theorem codeEq_of_ket {F G : Model.State →L[ℂ] Model.State} {Q : Model.ModelBasis → Prop}
    (h : ∀ b, Q b → F (Model.ket b) = G (Model.ket b)) : CodeEq F G Q := by
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem _ hm => obtain ⟨b,hb,rfl⟩ := hm; exact h b hb
  | zero => simp
  | add _ _ _ _ ih ih' => simp [ih,ih']
  | smul _ _ _ ih => simp [ih]

private theorem preserves_of_ket {F : Model.State →L[ℂ] Model.State} {Q : Model.ModelBasis → Prop}
    (h : ∀ b, Q b → F (Model.ket b) ∈ retainedCode Q) : Preserves F Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  exact h b hb

private theorem matrix_preserves (r : Reg) (Q : Model.ModelBasis → Prop)
    (h : OutsideStable r.qubits Q) (M : Matrix (Fin (ASize r)) (Fin (ASize r)) ℂ)
    {ψ : Model.State} (hψ : ψ ∈ retainedCode Q) :
    Model.liftMap (Model.blockVec r M) ψ ∈ retainedCode Q := by
  suffices hsub : retainedCode Q ≤ (retainedCode Q).comap (Model.liftMap (Model.blockVec r M)) from hsub hψ
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  change Model.liftMap _ (Model.ket b) ∈ retainedCode Q
  rw [Model.liftMap_ket,Model.blockVec_eq]
  apply (retainedCode Q).sum_mem
  intro y _
  apply (retainedCode Q).smul_mem
  apply ket_in
  apply h b _ hb
  intro q hq
  simp [Model.mWriteNat,hq]

private theorem qft_high_preserves (r : ExtReg) (Q : Model.ModelBasis → Prop)
    (h : OutsideStable r.active.qubits Q) (adj : Bool) :
    Preserves (evalHighCLM (if adj then (Gate.QFT r).adj else Gate.QFT r)) Q := by
  intro ψ hψ
  cases adj
  · exact matrix_preserves r.active Q h (Model.qftMatrix r.width) hψ
  · exact matrix_preserves r.active Q h (star (Model.qftMatrix r.width)) hψ

private theorem eval_low_seq (g h : LowGate) (ψ : Model.State) :
    evalLowCLM (g ;; h) ψ = evalLowCLM h (evalLowCLM g ψ) := rfl

private theorem eval_low_adj_seq (g h : LowGate) (ψ : Model.State) :
    evalLowCLM (g ;; h).adj ψ = evalLowCLM g.adj (evalLowCLM h.adj ψ) := rfl

private theorem eval_high_seq (g h : Shor.Gate) (ψ : Model.State) :
    evalHighCLM (g ;; h) ψ = evalHighCLM h (evalHighCLM g ψ) := rfl

private theorem eval_low_adj_adj (g : LowGate) (ψ : Model.State) :
    evalLowCLM g.adj.adj ψ = evalLowCLM g ψ := rfl

private theorem hadamards_aux (qs : List Nat) (l : LowGate) (g : Shor.Gate)
    (h : ∀ ψ, evalLowCLM l ψ = evalHighCLM g ψ) (ψ : Model.State) :
    evalLowCLM (qs.foldl (fun acc q => LowGate.H q ;; acc) l) ψ =
      evalHighCLM (qs.foldl (fun acc q => Shor.Gate.H q ;; acc) g) ψ := by
  induction qs generalizing l g with
  | nil => exact h ψ
  | cons q qs ih =>
    simp only [List.foldl_cons]
    apply ih
    intro ψ
    rw [eval_low_seq,eval_high_seq]
    exact h (evalLowCLM (.H q) ψ)

private theorem hadamards_exact (r : Reg) (ψ : Model.State) :
    evalLowCLM (retainedHadamards r.qubits) ψ = evalHighCLM (H_reg r) ψ :=
  hadamards_aux _ _ _ (fun _ => rfl) ψ

/-! ## Codes -/

theorem PolicyRoot.retainedCode_mono {Q R : Model.ModelBasis → Prop} (h : ∀ b, Q b → R b) :
    retainedCode Q ≤ retainedCode R :=
  Submodule.span_mono (by rintro _ ⟨b,hb,rfl⟩; exact ⟨b, h b hb, rfl⟩)

theorem PolicyRoot.outsideStable_and {wires : List Nat} {Q R : Model.ModelBasis → Prop}
    (hQ : OutsideStable wires Q) (hR : OutsideStable wires R) :
    OutsideStable wires (fun b => Q b ∧ R b) :=
  fun b u hb hu => ⟨hQ b u hb.1 hu, hR b u hb.2 hu⟩

/-- The pool code depends only on bits off any register disjoint from both pools. -/
theorem PolicyRoot.pool_code_outside (pl : PolicyPools) {wires : List Nat}
    (hX : wires.Disjoint pl.X.qubits) (hZ : wires.Disjoint pl.Z.qubits) :
    OutsideStable wires pl.code := by
  intro b u hb hu q hq
  rw [hu q ?_]
  · exact hb q hq
  · intro hw
    rcases List.mem_append.mp hq with hx | hz
    · exact hX hw hx
    · exact hZ hw hz

/-! ## The macro and its diagonal phase -/

/-- ForShor's unsigned phase-product macro, controlled iff `ctrl = some c`. -/
def policyMacro (ctrl : Option Nat) (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z) :
    Gate :=
  match ctrl with
  | some c => Gate.CPhaseProdUsing c φ x z ws
  | none => Gate.PhaseProdUsing φ x z ws

/-- The diagonal phase of `policyMacro` on a basis state; it does not depend on the workspace. -/
noncomputable def rootPhase (ctrl : Option Nat) (φ : Angle) (x z : Reg) (b : Model.ModelBasis) : ℂ :=
  let e := Complex.exp (((Angle.toReal φ : ℝ) : ℂ) * Complex.I *
    ((RegEncoding.toNat x b : ℂ) * (RegEncoding.toNat z b : ℂ)))
  match ctrl with
  | some c => if RegEncoding.bit c b then e else 1
  | none => e

theorem rootPhase_ne_zero (ctrl : Option Nat) (φ : Angle) (x z : Reg) (b : Model.ModelBasis) :
    rootPhase ctrl φ x z b ≠ 0 := by
  cases ctrl with
  | none => exact Complex.exp_ne_zero _
  | some c =>
    simp only [rootPhase]
    split
    · exact Complex.exp_ne_zero _
    · exact one_ne_zero

theorem policyMacro_ket (ctrl : Option Nat) (φ : Angle) (x z : Reg)
    (ws : Gate.PhaseProdWorkspace x z) (b : Model.ModelBasis) (hb : ws.Clean b) :
    evalHighCLM (policyMacro ctrl φ x z ws) (Model.ket b) = rootPhase ctrl φ x z b • Model.ket b := by
  cases ctrl with
  | none => exact GateSemanticsFacts.eval_PhaseProdUsing_ket Model.qs φ x z ws b hb
  | some c => exact GateSemanticsFacts.eval_CPhaseProdUsing_ket Model.qs c φ x z ws b hb

/-! ## Clean workspace for the lowered macro -/

/-- Public re-proof of ForShor's private
`gateWorkspaceCleanState_PhaseProdUsing_of_threeRegsClean` (`Readiness/Step2.lean`). -/
theorem gateWorkspaceCleanState_PhaseProdUsing_of_threeRegsClean
    {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    {L : PhaseProductLowerer} {r₁ r₂ r₃ : Reg} {x z : Reg} (φ : Angle)
    (ws : Gate.PhaseProdWorkspace x z) (hxReserve : ws.xExt.reserve = r₂)
    (hzReserve : ws.zExt.reserve = r₃)
    (hworkspace : L.GateWorkspaceOK (Gate.PhaseProdUsing φ x z ws))
    (ψ : qs.State) (hclean : ThreeRegsCleanState qs r₁ r₂ r₃ ψ) :
    L.GateWorkspaceCleanState qs (Gate.PhaseProdUsing φ x z ws) hworkspace ψ := by
  have hrecursive : RecursiveWorkspaceCleanState qs (ws.xExt.grow 1) (ws.zExt.grow 1) ψ :=
    threeRegsCleanState_to_grownRecursiveWorkspaceCleanState ws hxReserve hzReserve hclean
  simpa [Gate.PhaseProdUsing, PhaseProductLowerer.GateWorkspaceCleanState, PhaseProductLowerer.lowerGate,
    LowerGateClass.evalL_zeroExtend, ExtensionSemantics.eval_zeroExtend] using hrecursive

/-- The macro's compiler-clean condition is the grown-reserve cleanliness, for either form. -/
theorem gateWorkspaceCleanState_policyMacro
    {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    {L : PhaseProductLowerer} (ctrl : Option Nat) (φ : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z)
    (hworkspace : L.GateWorkspaceOK (policyMacro ctrl φ x z ws)) (ψ : qs.State)
    (hclean : RecursiveWorkspaceCleanState qs (ws.xExt.grow 1) (ws.zExt.grow 1) ψ) :
    L.GateWorkspaceCleanState qs (policyMacro ctrl φ x z ws) hworkspace ψ := by
  cases ctrl with
  | none =>
    simpa [policyMacro, Gate.PhaseProdUsing, PhaseProductLowerer.GateWorkspaceCleanState, PhaseProductLowerer.lowerGate,
      LowerGateClass.evalL_zeroExtend, ExtensionSemantics.eval_zeroExtend] using hclean
  | some c =>
    simpa [policyMacro, Gate.CPhaseProdUsing, PhaseProductLowerer.GateWorkspaceCleanState, PhaseProductLowerer.lowerGate,
      LowerGateClass.evalL_zeroExtend, ExtensionSemantics.eval_zeroExtend] using hclean

/-! ## Static workspace condition of the macro -/

theorem PolicyRoot.gateWorkspaceOK_uncontrolled_iff (L : PhaseProductLowerer) (φ : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z) :
    L.GateWorkspaceOK (policyMacro none φ x z ws) ↔
      L.WorkspaceOK (ws.xExt.grow 1) (ws.zExt.grow 1) := by
  simp [policyMacro, Gate.PhaseProdUsing, PhaseProductLowerer.GateWorkspaceOK]

theorem PolicyRoot.gateWorkspaceOK_controlled_iff (L : PhaseProductLowerer) (c : Nat) (φ : Angle)
    {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    L.GateWorkspaceOK (policyMacro (some c) φ x z ws) ↔
      L.CWorkspaceOK c (ws.xExt.grow 1) (ws.zExt.grow 1) := by
  simp [policyMacro, Gate.CPhaseProdUsing, PhaseProductLowerer.GateWorkspaceOK]

/-! ## Policy roots -/

/-- The submission policy's lowering of the (controlled) unsigned macro on `x × z`, with the
workspace reserves fixed to the pools `pl.X` (x side) and `pl.Z` (z side). -/
structure PolicyRoot (L : PhaseProductLowerer) (x z : Reg) (ctrl : Option Nat) (φ : Angle)
    (pl : PolicyPools) where
  ws : Gate.PhaseProdWorkspace x z
  xReserve_eq : ws.xReserve = pl.X
  zReserve_eq : ws.zReserve = pl.Z
  hws : L.GateWorkspaceOK (policyMacro ctrl φ x z ws)

namespace PolicyRoot
variable {L : PhaseProductLowerer} {x z : Reg} {ctrl : Option Nat} {φ : Angle} {pl : PolicyPools}

/-- The emitted circuit: exactly ForShor's `L.lowerGate` of the macro. -/
def circuit (r : PolicyRoot L x z ctrl φ pl) : LowGate :=
  L.lowerGate (policyMacro ctrl φ x z r.ws) r.hws

theorem x_pool_disjoint (r : PolicyRoot L x z ctrl φ pl) : x.qubits.Disjoint pl.X.qubits := by
  have h := r.ws.x_reserve_disjoint
  rw [r.xReserve_eq] at h
  exact h

theorem z_pool_disjoint (r : PolicyRoot L x z ctrl φ pl) : z.qubits.Disjoint pl.Z.qubits := by
  have h := r.ws.z_reserve_disjoint
  rw [r.zReserve_eq] at h
  exact h

theorem z_X_disjoint (r : PolicyRoot L x z ctrl φ pl) : z.qubits.Disjoint pl.X.qubits := by
  have h := r.ws.xReserve_not_z
  rw [r.xReserve_eq] at h
  exact List.disjoint_comm.mp h

theorem x_Z_disjoint (r : PolicyRoot L x z ctrl φ pl) : x.qubits.Disjoint pl.Z.qubits := by
  have h := r.ws.zReserve_not_x
  rw [r.zReserve_eq] at h
  exact List.disjoint_comm.mp h

/-- The pool code is stable under any change of the operand bits. -/
theorem code_outside_z (r : PolicyRoot L x z ctrl φ pl) : OutsideStable z.qubits pl.code :=
  PolicyRoot.pool_code_outside pl r.z_X_disjoint r.z_pool_disjoint

theorem code_outside_x (r : PolicyRoot L x z ctrl φ pl) : OutsideStable x.qubits pl.code :=
  PolicyRoot.pool_code_outside pl r.x_pool_disjoint r.x_Z_disjoint

/-- Zero pools make the root's own (grown) workspace clean. -/
theorem ws_clean (r : PolicyRoot L x z ctrl φ pl) {b : Model.ModelBasis} (hb : pl.code b) :
    r.ws.Clean b := by
  refine ⟨(read_zero_iff _ b).mpr ?_, (read_zero_iff _ b).mpr ?_⟩
  · intro q hq
    have hq' : q ∈ r.ws.xReserve.qubits := List.mem_of_mem_take hq
    rw [r.xReserve_eq] at hq'
    exact hb q (List.mem_append_left _ hq')
  · intro q hq
    have hq' : q ∈ r.ws.zReserve.qubits := List.mem_of_mem_take hq
    rw [r.zReserve_eq] at hq'
    exact hb q (List.mem_append_right _ hq')

/-- Zero pools are exactly ForShor's whole-reserve precondition for the grown operands. -/
theorem recursiveClean (r : PolicyRoot L x z ctrl φ pl) {ψ : Model.State}
    (hψ : ψ ∈ retainedCode pl.code) :
    RecursiveWorkspaceCleanState Model.qs (r.ws.xExt.grow 1) (r.ws.zExt.grow 1) ψ := by
  induction hψ using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨b,hb,rfl⟩ := hm
    refine CleanClosure.ket (qs := Model.qs) b ⟨(read_zero_iff _ b).mpr ?_, (read_zero_iff _ b).mpr ?_⟩
    · intro q hq
      have hq' : q ∈ r.ws.xReserve.qubits := List.mem_of_mem_drop (List.mem_of_mem_take hq)
      rw [r.xReserve_eq] at hq'
      exact hb q (List.mem_append_left _ hq')
    · intro q hq
      have hq' : q ∈ r.ws.zReserve.qubits := List.mem_of_mem_drop (List.mem_of_mem_take hq)
      rw [r.zReserve_eq] at hq'
      exact hb q (List.mem_append_right _ hq')
  | zero => exact CleanClosure.zero
  | add _ _ _ _ ih ih' => exact CleanClosure.add ih ih'
  | smul a _ _ ih => exact CleanClosure.smul a ih

/-- Correctness on the clean code, from `PhaseProductLowerer.lowerGate_correctness`. -/
theorem eval (hP : L.policy.Admissible) (r : PolicyRoot L x z ctrl φ pl) {ψ : Model.State}
    (hψ : ψ ∈ retainedCode pl.code) :
    evalLowCLM r.circuit ψ = evalHighCLM (policyMacro ctrl φ x z r.ws) ψ :=
  PhaseProductLowerer.lowerGate_correctness Model.qs L hP _ r.hws ψ
    (gateWorkspaceCleanState_policyMacro ctrl φ r.ws r.hws ψ (r.recursiveClean hψ))

/-- The diagonal phase law on clean basis states. -/
theorem ket (hP : L.policy.Admissible) (r : PolicyRoot L x z ctrl φ pl) {b : Model.ModelBasis}
    (hb : pl.code b) :
    evalLowCLM r.circuit (Model.ket b) = rootPhase ctrl φ x z b • Model.ket b := by
  rw [r.eval hP (ket_in _ b hb)]
  exact policyMacro_ket ctrl φ x z r.ws b (r.ws_clean hb)

/-- Analogue of `RetainedPhase.macro_ket`: on a clean basis state the lowered circuit agrees with
the macro over any workspace `ws'` that is clean there. -/
theorem macro_ket (hP : L.policy.Admissible) (r : PolicyRoot L x z ctrl φ pl)
    (ws' : Gate.PhaseProdWorkspace x z) {b : Model.ModelBasis} (hb : pl.code b)
    (hb' : ws'.Clean b) :
    evalLowCLM r.circuit (Model.ket b) = evalHighCLM (policyMacro ctrl φ x z ws') (Model.ket b) := by
  rw [r.ket hP hb, policyMacro_ket ctrl φ x z ws' b hb']

/-- Analogue of `RetainedPhase.macro_state` / `controlled_macro_state`. -/
theorem macro_state (hP : L.policy.Admissible) (r : PolicyRoot L x z ctrl φ pl)
    (ws' : Gate.PhaseProdWorkspace x z) :
    CodeEq (evalLowCLM r.circuit) (evalHighCLM (policyMacro ctrl φ x z ws'))
      (fun b => pl.code b ∧ ws'.Clean b) :=
  codeEq_of_ket (fun _ hb => r.macro_ket hP ws' hb.1 hb.2)

/-- Any code inside the pool code is preserved (clean-in, clean-out). -/
theorem preserves (hP : L.policy.Admissible) (r : PolicyRoot L x z ctrl φ pl)
    {Q : Model.ModelBasis → Prop} (hQ : ∀ b, Q b → pl.code b) :
    Preserves (evalLowCLM r.circuit) Q := by
  apply preserves_of_ket
  intro b hb
  rw [r.ket hP (hQ b hb)]
  exact (retainedCode Q).smul_mem _ (ket_in Q b hb)

theorem adj_preserves (hP : L.policy.Admissible) (r : PolicyRoot L x z ctrl φ pl)
    {Q : Model.ModelBasis → Prop} (hQ : ∀ b, Q b → pl.code b) :
    Preserves (evalLowCLM r.circuit.adj) Q := by
  apply preserves_of_ket
  intro b hb
  let θ := rootPhase ctrl φ x z b
  have hz : θ ≠ 0 := rootPhase_ne_zero ctrl φ x z b
  have he := evalLow_adj_left r.circuit (Model.ket b)
  rw [r.ket hP (hQ b hb), map_smul] at he
  change θ • evalLowCLM r.circuit.adj (Model.ket b) = _ at he
  have h := congrArg (fun ψ : Model.State => θ⁻¹ • ψ) he
  simp only [smul_smul, inv_mul_cancel₀ hz, one_smul] at h
  rw [h]
  exact (retainedCode Q).smul_mem _ (ket_in Q b hb)

/-- Clean-out: the pools are zero again after the circuit. -/
theorem clean_out (hP : L.policy.Admissible) (r : PolicyRoot L x z ctrl φ pl) {ψ : Model.State}
    (hψ : ψ ∈ retainedCode pl.code) : evalLowCLM r.circuit ψ ∈ retainedCode pl.code :=
  r.preserves hP (fun _ h => h) hψ

/-- Clean-out in ForShor's own vocabulary: both whole grown reserves are zero after the circuit. -/
theorem recursiveClean_out (hP : L.policy.Admissible) (r : PolicyRoot L x z ctrl φ pl) {ψ : Model.State}
    (hψ : ψ ∈ retainedCode pl.code) :
    RecursiveWorkspaceCleanState Model.qs (r.ws.xExt.grow 1) (r.ws.zExt.grow 1)
      (evalLowCLM r.circuit ψ) :=
  r.recursiveClean (r.clean_out hP hψ)

theorem macro_state_on (hP : L.policy.Admissible) (r : PolicyRoot L x z ctrl φ pl)
    (ws' : Gate.PhaseProdWorkspace x z) {C : Model.ModelBasis → Prop}
    (hC : ∀ b, C b → pl.code b ∧ ws'.Clean b) :
    CodeEq (evalLowCLM r.circuit) (evalHighCLM (policyMacro ctrl φ x z ws')) C :=
  fun ψ hψ => r.macro_state hP ws' ψ (PolicyRoot.retainedCode_mono hC hψ)

end PolicyRoot

/-! ## The Fourier slot of a step, on a code -/

/-- What the step proofs need from a lowered transform `T` of `r` on the code `C`. A `MiddleExact`
middle on every state gives it for every outside-stable code (`ctOn_of_exact`); a middle exact only
on the pool code is expected to give it for codes inside the pool code. -/
structure CTOn (T : LowGate) (r : ExtReg) (C : Model.ModelBasis → Prop) : Prop where
  forward : CodeEq (evalLowCLM T) (evalHighCLM (Gate.QFT r)) C
  inverse : CodeEq (evalLowCLM T.adj) (evalHighCLM (Gate.QFT r).adj) C
  preserves : Preserves (evalLowCLM T) C
  adj_preserves : Preserves (evalLowCLM T.adj) C

theorem ctOn_of_exact (middle : Middle) (hm : MiddleExact Model.qs (fun _ => True) middle)
    (r : ExtReg) {C : Model.ModelBasis → Prop} (hC : OutsideStable r.active.qubits C) :
    CTOn (scaledCT middle 1 r.active) r C where
  forward := fun ψ _ => retainedCT_forward middle hm r ψ
  inverse := fun ψ _ => retainedCT_inverse middle hm r ψ
  preserves := by
    intro ψ hψ
    change evalLowCLM _ ψ ∈ retainedCode C
    simpa only [Bool.false_eq_true, ite_false, retainedCT_forward middle hm, Submodule.mem_comap,
      ContinuousLinearMap.coe_coe] using qft_high_preserves r C hC false hψ
  adj_preserves := by
    intro ψ hψ
    change evalLowCLM _ ψ ∈ retainedCode C
    simpa only [ite_true, retainedCT_inverse middle hm, Submodule.mem_comap,
      ContinuousLinearMap.coe_coe] using qft_high_preserves r C hC true hψ

/-! ## Steps 1, 2 and 5 with policy roots -/

section Steps
variable {L : PhaseProductLowerer} {pl : PolicyPools}

/-- `retainedLoad` with a policy root. -/
def policyLoad {x z : Reg} {c : Nat} {φ : Angle} (middle : Middle)
    (r : PolicyRoot L x z (some c) φ pl) : LowGate :=
  retainedHadamards z.qubits ;; r.circuit ;; (scaledCT middle 1 z).adj

theorem policyLoad_eval_on (hP : L.policy.Admissible) {x z : Reg} {c : Nat} {φ : Angle}
    (middle : Middle) (r : PolicyRoot L x z (some c) φ pl) (ws' : Gate.PhaseProdWorkspace x z)
    {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → pl.code b ∧ ws'.Clean b)
    (hH : OutsideStable z.qubits C) (hT : CTOn (scaledCT middle 1 z) ws'.zExt C)
    (ψ : Model.State) (hψ : ψ ∈ retainedCode C) :
    evalLowCLM (policyLoad middle r) ψ =
      evalHighCLM (H_reg z ;; Gate.CPhaseProdUsing c φ x z ws' ;; IQFT ws'.zExt) ψ := by
  have hh := hadamards_preserves z.qubits false hH hψ
  change evalLowCLM (retainedHadamards z.qubits) ψ ∈ retainedCode C at hh
  have hr := r.preserves hP (fun b h => (hC b h).1) hh
  change evalLowCLM r.circuit (evalLowCLM (retainedHadamards z.qubits) ψ) ∈ retainedCode C at hr
  have hm := r.macro_state_on hP ws' hC _ hh
  change evalLowCLM r.circuit _ = evalHighCLM (Gate.CPhaseProdUsing c φ x z ws') _ at hm
  simp only [policyLoad, eval_low_seq, eval_high_seq, IQFT]
  rw [hT.inverse _ hr, hm, hadamards_exact]

theorem policyLoad_preserves_on (hP : L.policy.Admissible) {x z : Reg} {c : Nat} {φ : Angle}
    (middle : Middle) (r : PolicyRoot L x z (some c) φ pl) {e : ExtReg}
    {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → pl.code b)
    (hH : OutsideStable z.qubits C) (hT : CTOn (scaledCT middle 1 z) e C) (adj : Bool) :
    Preserves (evalLowCLM (if adj then (policyLoad middle r).adj else policyLoad middle r)) C := by
  intro ψ hψ
  have hd := hadamards_preserves z.qubits
  change evalLowCLM _ ψ ∈ retainedCode C
  cases adj
  · simp only [Bool.false_eq_true, ite_false, policyLoad, eval_low_seq]
    exact hT.adj_preserves (r.preserves hP hC (hd false hH hψ))
  · simp only [ite_true, policyLoad, eval_low_adj_seq, eval_low_adj_adj]
    exact hd true hH (r.adj_preserves hP hC (hT.preserves hψ))

/-- Step 1 with the policy root on `data.active × work.active`, controlled by `ctrl`. -/
def policyStep1 (middle : Middle) (c N ctrl : Nat) (data work : ExtReg)
    (_hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot L data.active work.active (some ctrl) (step1Coefficient c N) pl) : LowGate :=
  policyLoad middle r

/-- Step 2 with the uncontrolled policy root on `work.active × dataCarry`. -/
def policyStep2 (middle : Middle) (N : Nat) (data work : ExtReg)
    (_hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot L work.active (data.grow 1).active none (step2Coefficient N data work) pl) :
    LowGate :=
  scaledCT middle 1 (data.grow 1).active ;; r.circuit ;; (scaledCT middle 1 (data.grow 1).active).adj

/-- Step 5: the adjoint of the load with the policy root on `dataCarry × work.active`. -/
def policyStep5 (middle : Middle) (k5 N ctrl : Nat) (data work : ExtReg)
    (_hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot L (data.grow 1).active work.active (some ctrl) (step5Coefficient k5 N) pl) :
    LowGate :=
  (policyLoad middle r).adj

theorem policyStep1_eval_on (hP : L.policy.Admissible) (middle : Middle) (c N ctrl : Nat)
    (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot L data.active work.active (some ctrl) (step1Coefficient c N) pl)
    {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → pl.code b ∧ hw.step1Workspace.Clean b)
    (hH : OutsideStable work.active.qubits C)
    (hT : CTOn (scaledCT middle 1 work.active) hw.step1Workspace.zExt C)
    (ψ : Model.State) (hψ : ψ ∈ retainedCode C) :
    evalLowCLM (policyStep1 middle c N ctrl data work hw r) ψ =
      evalHighCLM (step1 c N ctrl data work hw) ψ :=
  policyLoad_eval_on hP middle r hw.step1Workspace hC hH hT ψ hψ

theorem policyStep2_eval_on (hP : L.policy.Admissible) (middle : Middle) (N : Nat)
    (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot L work.active (data.grow 1).active none (step2Coefficient N data work) pl)
    {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → pl.code b ∧ hw.step2Workspace.Clean b)
    (hT : CTOn (scaledCT middle 1 (data.grow 1).active) hw.step2Workspace.zExt C)
    (ψ : Model.State) (hψ : ψ ∈ retainedCode C) :
    evalLowCLM (policyStep2 middle N data work hw r) ψ =
      evalHighCLM (step2 N data work hw) ψ := by
  have hc := hT.preserves hψ
  change evalLowCLM (scaledCT middle 1 (data.grow 1).active) ψ ∈ retainedCode C at hc
  have hr := r.preserves hP (fun b h => (hC b h).1) hc
  change evalLowCLM r.circuit (evalLowCLM (scaledCT middle 1 (data.grow 1).active) ψ) ∈
    retainedCode C at hr
  have hm := r.macro_state_on hP hw.step2Workspace hC _ hc
  change evalLowCLM r.circuit _ = evalHighCLM (Gate.PhaseProdUsing (step2Coefficient N data work)
    work.active (data.grow 1).active hw.step2Workspace) _ at hm
  simp only [policyStep2, step2, IQFT, eval_low_seq, eval_high_seq]
  rw [hT.inverse _ hr, hm, hT.forward _ hψ]
  rfl

theorem policyStep5_eval_on (hP : L.policy.Admissible) (middle : Middle) (k5 N ctrl : Nat)
    (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot L (data.grow 1).active work.active (some ctrl) (step5Coefficient k5 N) pl)
    {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → pl.code b ∧ hw.step5Workspace.Clean b)
    (hH : OutsideStable work.active.qubits C)
    (hT : CTOn (scaledCT middle 1 work.active) hw.step5Workspace.zExt C)
    (ψ : Model.State) (hψ : ψ ∈ retainedCode C) :
    evalLowCLM (policyStep5 middle k5 N ctrl data work hw r) ψ =
      evalHighCLM (step5 k5 N ctrl data work hw) ψ := by
  let U := H_reg work.active ;;
    Gate.CPhaseProdUsing ctrl (step5Coefficient k5 N) (data.grow 1).active work.active
      hw.step5Workspace ;;
    IQFT hw.step5Workspace.zExt
  let L := policyLoad middle r
  have hc := policyLoad_preserves_on hP middle r (fun b h => (hC b h).1) hH hT true hψ
  change evalLowCLM L.adj ψ ∈ retainedCode C at hc
  have he : evalLowCLM L (evalLowCLM L.adj ψ) = evalHighCLM U (evalLowCLM L.adj ψ) :=
    policyLoad_eval_on hP middle r hw.step5Workspace hC hH hT _ hc
  change evalLowCLM L.adj ψ = evalHighCLM U.adj ψ
  calc
    _ = evalHighCLM U.adj (evalHighCLM U (evalLowCLM L.adj ψ)) :=
      (evalHigh_adj_left U _).symm
    _ = evalHighCLM U.adj (evalLowCLM L (evalLowCLM L.adj ψ)) := by rw [he]
    _ = _ := by rw [evalLow_adj_right]

/-- The code the policy roots need at Step 1: zero pools and ForShor's Step-1 sign bits. -/
def step1PolicyCode (pl : PolicyPools) {data work : ExtReg} (hw : ModMulCircuitWorkspaceOK data work) :
    Model.ModelBasis → Prop :=
  fun b => pl.code b ∧ hw.step1Workspace.Clean b

def step2PolicyCode (pl : PolicyPools) {data work : ExtReg} (hw : ModMulCircuitWorkspaceOK data work) :
    Model.ModelBasis → Prop :=
  fun b => pl.code b ∧ hw.step2Workspace.Clean b

def step5PolicyCode (pl : PolicyPools) {data work : ExtReg} (hw : ModMulCircuitWorkspaceOK data work) :
    Model.ModelBasis → Prop :=
  fun b => pl.code b ∧ hw.step5Workspace.Clean b

/-- Drop-in analogue of `retainedStep1_eval`: the only change in the hypothesis is the extra
`pl.code` conjunct, i.e. the pools are zero on entry. -/
theorem policyStep1_eval (hP : L.policy.Admissible) (middle : Middle)
    (hm : MiddleExact Model.qs (fun _ => True) middle)
    (c N ctrl : Nat) (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot L data.active work.active (some ctrl) (step1Coefficient c N) pl)
    (ψ : Model.State) (hψ : ψ ∈ retainedCode (step1PolicyCode pl hw)) :
    evalLowCLM (policyStep1 middle c N ctrl data work hw r) ψ =
      evalHighCLM (step1 c N ctrl data work hw) ψ := by
  have hH : OutsideStable work.active.qubits (step1PolicyCode pl hw) :=
    PolicyRoot.outsideStable_and r.code_outside_z (workspace_outside hw.step1Workspace)
  exact policyStep1_eval_on hP middle c N ctrl data work hw r (fun _ h => h) hH
    (ctOn_of_exact middle hm hw.step1Workspace.zExt hH) ψ hψ

theorem policyStep2_eval (hP : L.policy.Admissible) (middle : Middle)
    (hm : MiddleExact Model.qs (fun _ => True) middle)
    (N : Nat) (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot L work.active (data.grow 1).active none (step2Coefficient N data work) pl)
    (ψ : Model.State) (hψ : ψ ∈ retainedCode (step2PolicyCode pl hw)) :
    evalLowCLM (policyStep2 middle N data work hw r) ψ =
      evalHighCLM (step2 N data work hw) ψ := by
  have hH : OutsideStable (data.grow 1).active.qubits (step2PolicyCode pl hw) :=
    PolicyRoot.outsideStable_and r.code_outside_z (workspace_outside hw.step2Workspace)
  exact policyStep2_eval_on hP middle N data work hw r (fun _ h => h)
    (ctOn_of_exact middle hm hw.step2Workspace.zExt hH) ψ hψ

theorem policyStep5_eval (hP : L.policy.Admissible) (middle : Middle)
    (hm : MiddleExact Model.qs (fun _ => True) middle)
    (k5 N ctrl : Nat) (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot L (data.grow 1).active work.active (some ctrl) (step5Coefficient k5 N) pl)
    (ψ : Model.State) (hψ : ψ ∈ retainedCode (step5PolicyCode pl hw)) :
    evalLowCLM (policyStep5 middle k5 N ctrl data work hw r) ψ =
      evalHighCLM (step5 k5 N ctrl data work hw) ψ := by
  have hH : OutsideStable work.active.qubits (step5PolicyCode pl hw) :=
    PolicyRoot.outsideStable_and r.code_outside_z (workspace_outside hw.step5Workspace)
  exact policyStep5_eval_on hP middle k5 N ctrl data work hw r (fun _ h => h) hH
    (ctOn_of_exact middle hm hw.step5Workspace.zExt hH) ψ hψ

/-! Preservation (analogues of `retainedStep1/2/5_preserves`), for codes inside the pool code. -/

theorem policyStep1_preserves_on (hP : L.policy.Admissible) (middle : Middle) (c N ctrl : Nat)
    (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot L data.active work.active (some ctrl) (step1Coefficient c N) pl)
    {e : ExtReg} {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → pl.code b)
    (hH : OutsideStable work.active.qubits C) (hT : CTOn (scaledCT middle 1 work.active) e C) :
    Preserves (evalLowCLM (policyStep1 middle c N ctrl data work hw r)) C :=
  policyLoad_preserves_on hP middle r hC hH hT false

theorem policyStep2_preserves_on (hP : L.policy.Admissible) (middle : Middle) (N : Nat)
    (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot L work.active (data.grow 1).active none (step2Coefficient N data work) pl)
    {e : ExtReg} {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → pl.code b)
    (hT : CTOn (scaledCT middle 1 (data.grow 1).active) e C) :
    Preserves (evalLowCLM (policyStep2 middle N data work hw r)) C := by
  intro ψ hψ
  change evalLowCLM _ ψ ∈ retainedCode C
  simp only [policyStep2, eval_low_seq]
  exact hT.adj_preserves (r.preserves hP hC (hT.preserves hψ))

theorem policyStep5_preserves_on (hP : L.policy.Admissible) (middle : Middle) (k5 N ctrl : Nat)
    (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot L (data.grow 1).active work.active (some ctrl) (step5Coefficient k5 N) pl)
    {e : ExtReg} {C : Model.ModelBasis → Prop} (hC : ∀ b, C b → pl.code b)
    (hH : OutsideStable work.active.qubits C) (hT : CTOn (scaledCT middle 1 work.active) e C) :
    Preserves (evalLowCLM (policyStep5 middle k5 N ctrl data work hw r)) C :=
  policyLoad_preserves_on hP middle r hC hH hT true

end Steps

#print axioms gateWorkspaceCleanState_PhaseProdUsing_of_threeRegsClean
#print axioms gateWorkspaceCleanState_policyMacro
#print axioms policyMacro_ket
#print axioms PolicyRoot.gateWorkspaceOK_uncontrolled_iff
#print axioms PolicyRoot.gateWorkspaceOK_controlled_iff
#print axioms PolicyRoot.eval
#print axioms PolicyRoot.ket
#print axioms PolicyRoot.macro_state
#print axioms PolicyRoot.preserves
#print axioms PolicyRoot.adj_preserves
#print axioms PolicyRoot.clean_out
#print axioms PolicyRoot.recursiveClean_out
#print axioms ctOn_of_exact
#print axioms policyLoad_eval_on
#print axioms policyStep1_eval_on
#print axioms policyStep2_eval_on
#print axioms policyStep5_eval_on
#print axioms policyStep1_eval
#print axioms policyStep2_eval
#print axioms policyStep5_eval
#print axioms policyStep1_preserves_on
#print axioms policyStep2_preserves_on
#print axioms policyStep5_preserves_on

end Hybrid
