import Hybrid.PolicyPools
import Hybrid.LowererFacts
import Hybrid.ScaledFourier
import ForShor.ShorVerification.Implementation.QFT.Proofs.Lowering.Readiness
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.PlanReadiness.PlanValid

/-!
# A policy middle on two fixed clean pools

`policyMiddle L pl` lowers every bilinear middle call `x × z` to ForShor's
`Gate.PhaseProdUsing θ x z ws` with `ws.xReserve := pl.X`, `ws.zReserve := pl.Z`,
through the submission policy's own plan `L.phaseProdUsingPlan θ ws`, whenever
`PoolFit L pl x z` holds, and to `.id` otherwise.

Angle convention. Both sides use pi units: `θ : Angle = ℚ` is the coefficient of `π`.
ForShor's macro contributes `exp(i · Angle.toReal θ · x · z) = exp(i π θ x z)`
(`eval_PhaseProdUsing_ket`), the hybrid's `MiddleExact` asks for
`turnPhase (θ/2 · x · z) = exp(2π i · θ/2 · x · z)`; these are the same complex number, so the
same `θ` is passed through unchanged (`macroPhase_eq_turnPhase`).
-/

namespace Hybrid

open Shor ArithmeticAQFT

/-! ## Fit predicate -/

/-- Kernel-decidable instance for register disjointness, local to this file. -/
@[reducible] def decDisjoint (a b : Reg) : Decidable (Shor.Disjoint a b) :=
  decidable_of_iff (∀ q ∈ a.qubits, q ∉ b.qubits) List.disjoint_left.symm

attribute [local instance] decDisjoint

/-- The policy may place `x × z` on the fixed pools: operands pairwise disjoint from each
other and from both pools, and the pools large enough for `P` at the grown widths
`(|x|+1, |z|+1)`. The first pool qubit of each side is the sign-extension bit, the rest
must hold `L.need (|x|+1) (|z|+1)`. -/
def PoolFit (L : PhaseProductLowerer) (pl : PolicyPools) (x z : Reg) : Prop :=
  Shor.Disjoint x z ∧ Shor.Disjoint x pl.X ∧ Shor.Disjoint x pl.Z ∧
    Shor.Disjoint z pl.X ∧ Shor.Disjoint z pl.Z ∧
    1 + (L.need (regSize x + 1) (regSize z + 1)).1 ≤ regSize pl.X ∧
    1 + (L.need (regSize x + 1) (regSize z + 1)).2 ≤ regSize pl.Z

instance PoolFit.decidable (L : PhaseProductLowerer) (pl : PolicyPools) (x z : Reg) :
    Decidable (PoolFit L pl x z) := by
  unfold PoolFit
  infer_instance

namespace PoolFit

variable {L : PhaseProductLowerer} {pl : PolicyPools} {x z : Reg}

theorem apart (h : PoolFit L pl x z) : Shor.Disjoint x z := h.1

/-- The unsigned phase-product workspace on the fixed pools. -/
def workspace (h : PoolFit L pl x z) : Gate.PhaseProdWorkspace x z where
  xReserve := pl.X
  zReserve := pl.Z
  x_can_grow := by have := h.2.2.2.2.2.1; omega
  z_can_grow := by have := h.2.2.2.2.2.2; omega
  xz_disjoint := h.1
  x_reserve_disjoint := h.2.1
  z_reserve_disjoint := h.2.2.2.2.1
  xReserve_not_z := List.Disjoint.symm h.2.2.2.1
  zReserve_not_x := List.Disjoint.symm h.2.2.1
  reserve_disjoint := pl.disjoint

@[simp] theorem workspace_xReserve (h : PoolFit L pl x z) : h.workspace.xReserve = pl.X := rfl
@[simp] theorem workspace_zReserve (h : PoolFit L pl x z) : h.workspace.zReserve = pl.Z := rfl

/-- `PoolFit` is exactly ForShor's static condition for the policy lowering of the macro. -/
theorem workspaceOK (h : PoolFit L pl x z) :
    L.WorkspaceOK (h.workspace.xExt.grow 1) (h.workspace.zExt.grow 1) := by
  let ws := h.workspace
  change L.WorkspaceOK (ws.xExt.grow 1) (ws.zExt.grow 1)
  refine ⟨ws.ownedDisjoint_grow, ?_, ?_⟩
  all_goals
    simp only [ExtReg.width_grow _ _ ws.xExt_canGrow, ExtReg.width_grow _ _ ws.zExt_canGrow,
      ExtReg.capacity_grow _ _ ws.xExt_canGrow, ExtReg.capacity_grow _ _ ws.zExt_canGrow]
  · change (L.need (regSize x + 1) (regSize z + 1)).1 ≤ regSize pl.X - 1
    have := h.2.2.2.2.2.1; omega
  · change (L.need (regSize x + 1) (regSize z + 1)).2 ≤ regSize pl.Z - 1
    have := h.2.2.2.2.2.2; omega

/-- The controlled form of `workspaceOK` (roots R1/R5), for a control outside both operands
and both pools. -/
theorem cworkspaceOK (h : PoolFit L pl x z) {ctrl : ℕ}
    (hx : ctrl ∉ x.qubits ++ pl.X.qubits) (hz : ctrl ∉ z.qubits ++ pl.Z.qubits) :
    L.CWorkspaceOK ctrl (h.workspace.xExt.grow 1) (h.workspace.zExt.grow 1) where
  toWorkspaceOKOf := h.workspaceOK
  control_disjoint := by
    refine ⟨?_, ?_⟩
    · rw [Gate.ExtReg.ownedQubits_grow]; exact hx
    · rw [Gate.ExtReg.ownedQubits_grow]; exact hz

end PoolFit

/-! ## The middle -/

/-- The policy's own lowering of the unsigned macro on the fixed pools. -/
def policyProduct (L : PhaseProductLowerer) (pl : PolicyPools) {x z : Reg}
    (h : PoolFit L pl x z) (θ : Angle) : LowGate :=
  lowerGateRec (L.phaseProdUsingPlan θ h.workspace)

/-- Policy middle with fixed pools; `.id` when the pair does not fit (never taken at a
site where `PoolFit` is proved, see `policyMiddle_of_fit`). -/
def policyMiddle (L : PhaseProductLowerer) (pl : PolicyPools) : Middle := fun x z θ =>
  if h : PoolFit L pl x z then policyProduct L pl h θ else .id

theorem policyMiddle_of_fit (L : PhaseProductLowerer) (pl : PolicyPools) {x z : Reg}
    (h : PoolFit L pl x z) (θ : Angle) : policyMiddle L pl x z θ = policyProduct L pl h θ := by
  simp only [policyMiddle, h, dite_true]

theorem policyMiddle_of_not_fit (L : PhaseProductLowerer) (pl : PolicyPools) {x z : Reg}
    (h : ¬ PoolFit L pl x z) (θ : Angle) : policyMiddle L pl x z θ = .id := by
  simp only [policyMiddle, h, dite_false]

/-- `MiddleExact` restricted to the operand pairs admitted by `fit`. -/
def MiddleExactFit (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (code : qs.Basis → Prop) (fit : Reg → Reg → Prop) (middle : Middle) : Prop :=
  ∀ (x z : Reg), fit x z → ∀ (θ : Angle) (b : qs.Basis), code b →
    LowerGateClass.evalL (qs := qs) (middle x z θ) (qs.ket b) =
      turnPhase (θ / 2 * RegEncoding.toNat x b * RegEncoding.toNat z b) • qs.ket b

/-- An unrestricted exact middle is exact on every fit implying disjointness. -/
theorem MiddleExact.fit {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    {code : qs.Basis → Prop} {middle : Middle} (h : MiddleExact qs code middle)
    (fit : Reg → Reg → Prop) (hfit : ∀ x z, fit x z → Shor.Disjoint x z) :
    MiddleExactFit qs code fit middle :=
  fun x z hxz θ b hb => h x z (hfit x z hxz) θ b hb

/-- ForShor's macro phase (`exp(i π θ x z)`) is the hybrid's `turnPhase (θ/2 · x · z)`. -/
theorem macroPhase_eq_turnPhase (θ : Angle) (x z : ℕ) :
    Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I * ((x : ℂ) * (z : ℂ))) =
      turnPhase (θ / 2 * x * z) := by
  unfold Angle.toReal turnPhase
  congr 1
  push_cast
  ring

private theorem pools_fresh (pl : PolicyPools) {b : Model.ModelBasis} (hb : pl.code b) :
    FreshZero pl.X b ∧ FreshZero pl.Z b :=
  ⟨(read_zero_iff pl.X.qubits b).mpr fun q hq => hb q (List.mem_append_left _ hq),
    (read_zero_iff pl.Z.qubits b).mpr fun q hq => hb q (List.mem_append_right _ hq)⟩

/-- On a basis state with both pools zero, the lowered product is ForShor's macro. -/
theorem policyProduct_ket (L : PhaseProductLowerer) (hP : L.policy.Admissible) (pl : PolicyPools)
    {x z : Reg} (h : PoolFit L pl x z) (θ : Angle) (b : Model.ModelBasis) (hb : pl.code b) :
    LowerGateClass.evalL (qs := Model.qs) (policyProduct L pl h θ) (Model.qs.ket b) =
      Model.qs.eval (Gate.PhaseProdUsing θ x z h.workspace) (Model.qs.ket b) := by
  obtain ⟨hx, hz⟩ := pools_fresh pl hb
  have hready := (PhaseProductLowerer.phaseProdUsingPlan_ready_and_clean Model.qs L hP θ h.workspace
    (xWork := pl.X) (zWork := pl.Z) rfl rfl (Model.qs.ket b) h.workspaceOK
    (QFTWorkspaceCleanState.ket (qs := Model.qs) b hx hz)).1
  exact evalL_lowerGateRec_correct_offers (qs := Model.qs) hP _ _ hready

/-- **Exactness.** For an admissible policy, on basis states with both pools zero and on
every fitting operand pair, the policy middle is the hybrid's diagonal phase law. -/
theorem policyMiddle_exact (L : PhaseProductLowerer) (hP : L.policy.Admissible) (pl : PolicyPools) :
    MiddleExactFit Model.qs pl.code (PoolFit L pl) (policyMiddle L pl) := by
  intro x z h θ b hb
  obtain ⟨hx, hz⟩ := pools_fresh pl hb
  have hc : h.workspace.Clean b :=
    ⟨freshFor_of_freshZero_reserve _ _ _ hx, freshFor_of_freshZero_reserve _ _ _ hz⟩
  rw [policyMiddle_of_fit L pl h, policyProduct_ket L hP pl h θ b hb,
    GateSemanticsFacts.eval_PhaseProdUsing_ket Model.qs θ x z h.workspace b hc,
    macroPhase_eq_turnPhase]

/-- Basis-level clean-out: every basis state with clean pools is mapped to a multiple of
itself (so the pools stay zero); the `.id` branch is trivially of this form. -/
theorem policyMiddle_ket (L : PhaseProductLowerer) (hP : L.policy.Admissible) (pl : PolicyPools)
    (x z : Reg) (θ : Angle) (b : Model.ModelBasis) (hb : pl.code b) :
    ∃ c : ℂ, LowerGateClass.evalL (qs := Model.qs) (policyMiddle L pl x z θ) (Model.qs.ket b) =
      c • Model.qs.ket b := by
  by_cases h : PoolFit L pl x z
  · exact ⟨_, policyMiddle_exact L hP pl x z h θ b hb⟩
  · refine ⟨1, ?_⟩
    rw [policyMiddle_of_not_fit L pl h, one_smul]
    exact LowerGateClass.evalL_id (qs := Model.qs) _

/-- **Clean-out on the code space.** The policy middle preserves the span of basis states
whose pools are zero (`Preserves`/`retainedCode` of `Hybrid/Retained.lean`). -/
theorem policyMiddle_preserves (L : PhaseProductLowerer) (hP : L.policy.Admissible) (pl : PolicyPools)
    (x z : Reg) (θ : Angle) : Preserves (evalLowCLM (policyMiddle L pl x z θ)) pl.code := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨c, hc⟩ := policyMiddle_ket L hP pl x z θ b hb
  change evalLowCLM _ (Model.ket b) ∈ retainedCode pl.code
  rw [evalLowCLM_apply]
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) ∈ _
  rw [hc]
  exact (retainedCode pl.code).smul_mem c (Submodule.subset_span ⟨b, hb, rfl⟩)

/-! ## Footprint

ForShor proves the named footprint of a valid phase-product plan in
`Readout/Proofs/LowFootprintNamed.lean` (`lowerGateRec_lowFootprint`, `support_PhaseProdUsing`),
which is not part of this package's prebuilt ForShor closure. The argument is replayed here for
`LowGate.usedQubits`, with `gateFoot` a copy of ForShor's syntactic `Gate.qubitSupport`. -/

namespace PolicyFootprint

open Gate Operations

/-- The qubits named by the operands of a gate (ForShor's `Gate.qubitSupport`). -/
def gateFoot : Gate → Set ℕ
  | .id => ∅
  | .seq U V => gateFoot U ∪ gateFoot V
  | .adj U => gateFoot U
  | .H q => {q}
  | .X q => {q}
  | .CNOT a b => {a, b}
  | .Toffoli a b t => {a, b, t}
  | .QFT r => {q | q ∈ r.ownedQubits}
  | .RadixReverse r _ => {q | q ∈ r.qubits}
  | .SignedPhaseProd _ x z => {q | q ∈ x.ownedQubits ∨ q ∈ z.ownedQubits}
  | .CSignedPhaseProd ctrl _ x z => {q | q = ctrl ∨ q ∈ x.ownedQubits ∨ q ∈ z.ownedQubits}
  | .CmpGeConst _ d s f => {q | q ∈ d.ownedQubits ∨ q ∈ s.ownedQubits ∨ q = f}
  | .CSubConst _ d s f => {q | q ∈ d.ownedQubits ∨ q ∈ s.ownedQubits ∨ q = f}
  | .ShiftL r _ => {q | q ∈ r.ownedQubits}
  | .ShiftR r _ => {q | q ∈ r.ownedQubits}
  | .Negate r => {q | q ∈ r.ownedQubits}
  | .AddScaled d s _ _ => {q | q ∈ d.ownedQubits ∨ q ∈ s.ownedQubits}
  | .zeroExtend r _ => {q | q ∈ r.ownedQubits}
  | .signExtend r _ => {q | q ∈ r.ownedQubits}
  | .zeroDealloc r _ => {q | q ∈ r.ownedQubits}
  | .signDealloc r _ => {q | q ∈ r.ownedQubits}
  | .idealCtrlModMul _ _ data ctrl => {q | q ∈ data.qubits ∨ q = ctrl}

/-- Every owned qubit of every slot of a layout state lies in `S`. -/
def SlotsIn {k : ℕ} (st : LayoutState k) (S : Set ℕ) : Prop :=
  ∀ i, (∀ q ∈ (st.xslot i).ownedQubits, q ∈ S) ∧ (∀ q ∈ (st.zslot i).ownedQubits, q ∈ S)

theorem foot_allocChunkGate {k : ℕ} (i : Fin k) (src dst : ExtReg) :
    ∀ q ∈ gateFoot (allocChunkGate i src dst), q ∈ src.ownedQubits := by
  intro q hq
  unfold allocChunkGate at hq
  dsimp only at hq
  split_ifs at hq
  · simp [gateFoot] at hq
  · exact hq
  · exact hq

theorem foot_deallocChunkGate {k : ℕ} (i : Fin k) (src dst : ExtReg) :
    ∀ q ∈ gateFoot (deallocChunkGate i src dst), q ∈ src.ownedQubits := by
  intro q hq
  unfold deallocChunkGate at hq
  dsimp only at hq
  split_ifs at hq
  · simp [gateFoot] at hq
  · exact hq
  · exact hq

theorem foot_allocationsAux {k : ℕ} (src dst : LayoutState k) {S : Set ℕ}
    (hS : SlotsIn src S) : ∀ n hn, gateFoot (compileSignedAllocationsAux src dst n hn) ⊆ S := by
  intro n
  induction n with
  | zero => intro hn q hq; simp [compileSignedAllocationsAux, gateFoot] at hq
  | succ n ih =>
    intro hn q hq
    simp only [compileSignedAllocationsAux, gateFoot, Set.mem_union] at hq
    rcases hq with hq | hq | hq
    · exact ih _ hq
    · exact (hS _).1 q (foot_allocChunkGate _ _ _ q hq)
    · exact (hS _).2 q (foot_allocChunkGate _ _ _ q hq)

theorem foot_deallocationsAux {k : ℕ} (src dst : LayoutState k) {S : Set ℕ}
    (hS : SlotsIn src S) :
    ∀ n hn, gateFoot (compileSignedDeallocationsAux src dst n hn) ⊆ S := by
  intro n
  induction n with
  | zero => intro hn q hq; simp [compileSignedDeallocationsAux, gateFoot] at hq
  | succ n ih =>
    intro hn q hq
    simp only [compileSignedDeallocationsAux, gateFoot, Set.mem_union] at hq
    rcases hq with hq | hq | hq
    · exact (hS _).2 q (foot_deallocChunkGate _ _ _ q hq)
    · exact (hS _).1 q (foot_deallocChunkGate _ _ _ q hq)
    · exact ih _ hq

theorem foot_body {k : ℕ} {hk : 1 < k} {phi : Angle} {coeff : Fin (q k) → ℚ}
    {st : LayoutState k} {S : Set ℕ} (hS : SlotsIn st S) :
    ∀ ops, gateFoot (compileAnnotatedOpsToSignedGateAux k hk phi coeff st ops) ⊆ S := by
  intro ops
  induction ops with
  | nil => intro p hp; simp [compileAnnotatedOpsToSignedGateAux, gateFoot] at hp
  | cons a rest ih =>
    obtain ⟨op, term⟩ := a
    intro p hp
    have hx : ∀ i p, p ∈ (st.xslot i).ownedQubits → p ∈ S := fun i => (hS i).1
    have hz : ∀ i p, p ∈ (st.zslot i).ownedQubits → p ∈ S := fun i => (hS i).2
    cases op with
    | shiftL i n =>
      simp only [compileAnnotatedOpsToSignedGateAux, gateFoot, Set.mem_union,
        Set.mem_ofPred_eq] at hp
      rcases hp with hp | hp | hp
      · exact hx i p hp
      · exact hz i p hp
      · exact ih hp
    | shiftR i n =>
      simp only [compileAnnotatedOpsToSignedGateAux, gateFoot, Set.mem_union,
        Set.mem_ofPred_eq] at hp
      rcases hp with hp | hp | hp
      · exact hx i p hp
      · exact hz i p hp
      · exact ih hp
    | negate i =>
      simp only [compileAnnotatedOpsToSignedGateAux, gateFoot, Set.mem_union,
        Set.mem_ofPred_eq] at hp
      rcases hp with hp | hp | hp
      · exact hx i p hp
      · exact hz i p hp
      · exact ih hp
    | addScaled d s ng sh =>
      simp only [compileAnnotatedOpsToSignedGateAux, gateFoot, Set.mem_union,
        Set.mem_ofPred_eq] at hp
      rcases hp with (hp | hp) | (hp | hp) | hp
      · exact hx d p hp
      · exact hx s p hp
      · exact hz d p hp
      · exact hz s p hp
      · exact ih hp
    | phaseProduct i =>
      cases term with
      | none => exact ih (by simpa [compileAnnotatedOpsToSignedGateAux] using hp)
      | some l =>
        simp only [compileAnnotatedOpsToSignedGateAux, gateFoot, Set.mem_union,
          Set.mem_ofPred_eq] at hp
        rcases hp with (hp | hp) | hp
        · exact hx i p hp
        · exact hz i p hp
        · exact ih hp

theorem slotsIn_init {x z : ExtReg} {k : ℕ} {layout : Gate.PhaseProductLayout x z k}
    (hv : layout.Valid) :
    SlotsIn (initSignedLayoutState layout) {p | p ∈ x.ownedQubits ∨ p ∈ z.ownedQubits} := by
  intro i
  constructor
  · intro p hp
    left
    simp only [initSignedLayoutState, PhaseSplitLayout.child, ExtReg.withReserve,
      ExtReg.ownedQubits, List.mem_append] at hp
    rcases hp with hp | hp
    · exact List.mem_append_left _ (((List.take_sublist _ _).trans (List.drop_sublist _ _)).subset hp)
    · refine List.mem_append_right _ ?_
      rw [← hv.xSplit.reserve_partition]
      exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hp⟩
  · intro p hp
    right
    simp only [initSignedLayoutState, PhaseSplitLayout.child, ExtReg.withReserve,
      ExtReg.ownedQubits, List.mem_append] at hp
    rcases hp with hp | hp
    · exact List.mem_append_left _ (((List.take_sublist _ _).trans (List.drop_sublist _ _)).subset hp)
    · refine List.mem_append_right _ ?_
      rw [← hv.zSplit.reserve_partition]
      exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hp⟩

theorem slotsIn_target {k : ℕ} {st : LayoutState k} {S : Set ℕ} (hS : SlotsIn st S)
    (need : NeededWidths k) : SlotsIn (targetSignedLayoutState st need) S := by
  intro i
  simp only [targetSignedLayoutState, growExtRegTo, Gate.ExtReg.ownedQubits_grow]
  exact hS i

theorem foot_compiledSignedPhaseGateBy {R : WidthRule} {k : ℕ} {hk : 1 < k} {pts : List Point}
    {hpts : pts.length = q k} {ops : Prog k} {phi : Angle} {x z : ExtReg}
    {layout : Gate.PhaseProductLayout x z k} (hv : layout.Valid) :
    gateFoot (compiledSignedPhaseGateBy R k hk pts hpts ops phi x z layout)
      ⊆ gateFoot (Gate.SignedPhaseProd phi x z) := by
  have h0 := slotsIn_init hv
  intro p hp
  unfold compiledSignedPhaseGateBy compileOpsToSignedGateBy at hp
  simp only [gateFoot, Set.mem_union] at hp
  rcases hp with hp | hp | hp
  · exact foot_allocationsAux _ _ h0 _ _ hp
  · exact foot_body (slotsIn_target h0 _) _ hp
  · exact foot_deallocationsAux _ _ h0 _ _ hp

theorem foot_controlPhaseLeaves (c : ℕ) (G : Gate) :
    ∀ p ∈ gateFoot (controlPhaseLeaves c G), p = c ∨ p ∈ gateFoot G := by
  induction G with
  | seq U V ihU ihV =>
    intro p hp
    rcases hp with hp | hp
    · rcases ihU p hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases ihV p hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  | SignedPhaseProd phi x z => intro p hp; exact hp
  | _ => intro p hp; exact Or.inr hp

theorem mem_signedTermsAux {w : ℕ} :
    ∀ {i : ℕ} {l : List ℕ} {t : ℕ × ℤ}, t ∈ signedTermsAux w i l → t.1 ∈ l
  | _, [], _, h => by simp [signedTermsAux] at h
  | i, a :: l, t, h => by
    simp only [signedTermsAux, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_signedTermsAux h)

theorem used_sequence (S : Set ℕ) :
    ∀ (l : List LowGate), (∀ g ∈ l, ∀ p ∈ g.usedQubits, p ∈ S) →
      ∀ p ∈ (LowGate.sequence l).usedQubits, p ∈ S
  | [], _, p, hp => by simp [LowGate.sequence, LowGate.usedQubits] at hp
  | g :: l, h, p, hp => by
    simp only [LowGate.sequence, LowGate.usedQubits, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact h g (List.mem_cons_self ..) p hp
    · exact used_sequence S l (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) p hp

theorem used_CPhase (a t : ℕ) (θ : Angle) :
    ∀ p ∈ (LowGate.CPhase a t θ).usedQubits, p = a ∨ p = t := by
  intro p hp
  unfold LowGate.CPhase at hp
  split_ifs at hp <;> simp [LowGate.usedQubits] at hp <;> tauto

theorem used_CCPhase (a b c : ℕ) (θ : Angle) :
    ∀ p ∈ (LowGate.CCPhase a b c θ).usedQubits, p = a ∨ p = b ∨ p = c := by
  intro p hp
  unfold LowGate.CCPhase at hp
  split_ifs at hp
  · rcases used_CPhase _ _ _ p hp with h | h <;> tauto
  · rcases used_CPhase _ _ _ p hp with h | h <;> tauto
  · rcases used_CPhase _ _ _ p hp with h | h <;> tauto
  · simp only [LowGate.usedQubits, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with hp | hp | hp | hp | hp
    · rcases used_CPhase _ _ _ p hp with h | h <;> tauto
    all_goals tauto

theorem used_naiveSigned (phi : Angle) (x z : ExtReg) :
    ∀ p ∈ (LowGate.Naive_SignedPhaseProd phi x z).usedQubits,
      p ∈ x.active.qubits ∨ p ∈ z.active.qubits := by
  refine used_sequence {p | p ∈ x.active.qubits ∨ p ∈ z.active.qubits} _ ?_
  intro g hg
  simp only [LowGate.naiveSignedPhaseGates, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨xT, hxT, zT, hzT, rfl⟩ := hg
  intro p hp
  rcases used_CPhase _ _ _ p hp with rfl | rfl
  · exact Or.inl (mem_signedTermsAux hxT)
  · exact Or.inr (mem_signedTermsAux hzT)

theorem used_naiveCSigned (c : ℕ) (phi : Angle) (x z : ExtReg) :
    ∀ p ∈ (LowGate.Naive_CSignedPhaseProd c phi x z).usedQubits,
      p = c ∨ p ∈ x.active.qubits ∨ p ∈ z.active.qubits := by
  refine used_sequence {p | p = c ∨ p ∈ x.active.qubits ∨ p ∈ z.active.qubits} _ ?_
  intro g hg
  simp only [LowGate.naiveCSignedPhaseGates, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨xT, hxT, zT, hzT, rfl⟩ := hg
  intro p hp
  rcases used_CCPhase _ _ _ _ p hp with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (mem_signedTermsAux hxT))
  · exact Or.inr (Or.inr (mem_signedTermsAux hzT))

theorem mem_owned_of_grow {e : ExtReg} {n q : ℕ} (h : q ∈ extRegGrowQubits e n) :
    q ∈ e.ownedQubits := by
  simp only [extRegGrowQubits, List.mem_toFinset] at h
  rw [← Gate.ExtReg.ownedQubits_grow e n]
  exact List.mem_append_left _ h

/-- Every valid phase-product lowering plan uses only its gate's named qubits. -/
theorem lowerGateRec_used {P : ShorLoweringPolicy} {n : ℕ} {U : Gate}
    (plan : PhaseLoweringPlan P n U) (hv : plan.Valid) :
    ∀ p ∈ (lowerGateRec plan).usedQubits, p ∈ gateFoot U := by
  have hact : ∀ (e : ExtReg) (p : ℕ), p ∈ e.active.qubits → p ∈ e.ownedQubits :=
    fun e p h => List.mem_append_left _ h
  induction plan with
  | id => intro p hp; simp [lowerGateRec, LowGate.usedQubits] at hp
  | seq left right ihL ihR =>
    intro p hp
    simp only [lowerGateRec, LowGate.usedQubits, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact Or.inl (ihL hv.1 p hp)
    · exact Or.inr (ihR hv.2 p hp)
  | H _ b => intro p hp; simpa [lowerGateRec, LowGate.usedQubits, gateFoot] using hp
  | X _ b => intro p hp; simpa [lowerGateRec, LowGate.usedQubits, gateFoot] using hp
  | ShiftL _ r m | ShiftR _ r m | Negate _ r | signDealloc _ r m =>
    intro p hp
    simp only [lowerGateRec, LowGate.usedQubits, extRegActiveQubits, List.mem_toFinset] at hp
    exact hact r p hp
  | AddScaled _ d s b m =>
    intro p hp
    simp only [lowerGateRec, LowGate.usedQubits, extRegActiveQubits, Finset.mem_union,
      List.mem_toFinset] at hp
    rcases hp with hp | hp
    · exact Or.inl (hact d p hp)
    · exact Or.inr (hact s p hp)
  | zeroExtend _ r m | signExtend _ r m =>
    intro p hp; exact mem_owned_of_grow hp
  | zeroDealloc _ r m => intro p hp; simp [lowerGateRec, LowGate.usedQubits] at hp
  | RadixReverse _ r m =>
    intro p hp
    simp only [lowerGateRec, LowGate.usedQubits, List.mem_toFinset] at hp
    exact hp
  | signedBase phi x z =>
    intro p hp
    rcases used_naiveSigned phi x z p hp with h | h
    · exact Or.inl (hact x p h)
    · exact Or.inr (hact z p h)
  | signedStep phi x z T layout child ih =>
    intro p hp
    exact foot_compiledSignedPhaseGateBy hv.1.2.2.1 (ih hv.2 p hp)
  | cSignedBase c phi x z =>
    intro p hp
    rcases used_naiveCSigned c phi x z p hp with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hact x p h))
    · exact Or.inr (Or.inr (hact z p h))
  | cSignedStep c phi x z T layout child ih =>
    intro p hp
    rcases foot_controlPhaseLeaves c
        (compiledSignedPhaseGateBy P.widthRule T.k T.hk T.pts T.hpts T.ops phi x z layout) p
        (ih hv.2 p hp) with h | h
    · exact Or.inl h
    · exact Or.inr (foot_compiledSignedPhaseGateBy hv.1.1.2.2.1 h)
  | signedVia phi x z x' z' child ih => exact False.elim hv
  | cSignedVia c phi x z x' z' child ih => exact False.elim hv
  -- The ancilla-free route's arms (`Implementation/AF`).
  | CNOT _ c t => exact False.elim hv
  | Toffoli _ c₁ c₂ t => exact False.elim hv
  | signedBy phi x z G child ih => exact False.elim hv
  | cSignedBy c phi x z G child ih => exact False.elim hv

theorem foot_PhaseProdUsing (phi : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    ∀ p ∈ gateFoot (Gate.PhaseProdUsing phi x z ws),
      p ∈ x.qubits ∨ p ∈ ws.xReserve.qubits ∨ p ∈ z.qubits ∨ p ∈ ws.zReserve.qubits := by
  have hx : ∀ p, p ∈ ws.xExt.ownedQubits → p ∈ x.qubits ∨ p ∈ ws.xReserve.qubits := fun p h => by
    simpa [Gate.PhaseProdWorkspace.xExt, ExtReg.ownedQubits] using h
  have hz : ∀ p, p ∈ ws.zExt.ownedQubits → p ∈ z.qubits ∨ p ∈ ws.zReserve.qubits := fun p h => by
    simpa [Gate.PhaseProdWorkspace.zExt, ExtReg.ownedQubits] using h
  intro p hp
  simp only [Gate.PhaseProdUsing, gateFoot, Set.mem_union, Set.mem_ofPred_eq,
    Gate.ExtReg.ownedQubits_grow] at hp
  rcases hp with h | h | (h | h) | h | h
  · rcases hx p h with h' | h' <;> tauto
  · rcases hz p h with h' | h' <;> tauto
  · rcases hx p h with h' | h' <;> tauto
  · rcases hz p h with h' | h' <;> tauto
  · rcases hz p h with h' | h' <;> tauto
  · rcases hx p h with h' | h' <;> tauto

end PolicyFootprint

/-- **Footprint.** The policy middle uses only its operands and the two pools. -/
theorem policyMiddle_footprint (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L)
    (pl : PolicyPools) (x z : Reg) (θ : Angle) :
    (policyMiddle L pl x z θ).usedQubits ⊆
      x.qubits.toFinset ∪ z.qubits.toFinset ∪ pl.X.qubits.toFinset ∪ pl.Z.qubits.toFinset := by
  by_cases h : PoolFit L pl x z
  · rw [policyMiddle_of_fit L pl h]
    intro p hp
    have hx : ∀ p, p ∈ h.workspace.xExt.ownedQubits → p ∈ x.qubits ∨ p ∈ pl.X.qubits := fun p hp => by
      simpa [Gate.PhaseProdWorkspace.xExt, ExtReg.ownedQubits] using hp
    have hz : ∀ p, p ∈ h.workspace.zExt.ownedQubits → p ∈ z.qubits ∨ p ∈ pl.Z.qubits := fun p hp => by
      simpa [Gate.PhaseProdWorkspace.zExt, ExtReg.ownedQubits] using hp
    have hgx : p ∈ extRegGrowQubits h.workspace.xExt 1 → p ∈ x.qubits ∨ p ∈ pl.X.qubits :=
      fun hh => hx p (PolicyFootprint.mem_owned_of_grow hh)
    have hgz : p ∈ extRegGrowQubits h.workspace.zExt 1 → p ∈ z.qubits ∨ p ∈ pl.Z.qubits :=
      fun hh => hz p (PolicyFootprint.mem_owned_of_grow hh)
    unfold policyProduct at hp
    change p ∈ (LowGate.zeroExtend h.workspace.xExt 1 ;; LowGate.zeroExtend h.workspace.zExt 1 ;;
      L.lowerSignedPhaseProd θ (h.workspace.xExt.grow 1) (h.workspace.zExt.grow 1) ;;
      LowGate.zeroDealloc h.workspace.zExt 1 ;; LowGate.zeroDealloc h.workspace.xExt 1).usedQubits at hp
    simp only [LowGate.usedQubits, Finset.mem_union, Finset.notMem_empty, or_false] at hp
    simp only [Finset.mem_union, List.mem_toFinset]
    rcases hp with h1 | h1 | h1
    · have := hgx h1; tauto
    · have := hgz h1; tauto
    · have h' := F.footprint.used θ _ _ h.workspaceOK p h1
      simp only [Gate.ExtReg.ownedQubits_grow] at h'
      rcases h' with h' | h'
      · have := hx p h'; tauto
      · have := hz p h'; tauto
  · rw [policyMiddle_of_not_fit L pl h]
    simp [LowGate.usedQubits]

#print axioms PoolFit.workspaceOK
#print axioms PoolFit.cworkspaceOK
#print axioms policyProduct_ket
#print axioms policyMiddle_exact
#print axioms policyMiddle_preserves
#print axioms policyMiddle_footprint

end Hybrid
