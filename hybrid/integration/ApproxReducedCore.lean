import ApproxHybridCore

namespace Hybrid

open Shor ArithmeticAQFT

private theorem exact_step3_zeros (R : CTResolver)
    {data : Reg} {helper flag : Nat} (l : Step3.Layout data helper flag)
    (N : Nat) (hN : N < ASize data) (reserve : List Nat)
    (hd : data.qubits.Disjoint reserve) (hf : flag ∉ reserve) :
    Preserves (evalLowCLM (Step3.step3 R.middle l N))
      (fun b => ∀ q ∈ reserve, b q = false) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) ∈ retainedCode _
  rw [Step3.step3_basis R.middle (fun _ => True) R.middle_exact l N hN
    (by unfold WriteStable; intros; trivial) (by intros; trivial) b trivial]
  apply Submodule.subset_span
  refine ⟨_, ?_, rfl⟩
  intro q hq
  have hdata : q ∉ data.qubits := fun hm => hd hm hq
  have hflag : q ≠ flag := fun he => hf (he ▸ hq)
  rw [Step3.step3Basis_frame data flag N b hdata hflag]
  exact hb q hq

private theorem exact_step4_zeros (R : CTResolver) (l : Layout) {N M : Nat}
    (ad : StreamAdmission l N M) (reserve : List Nat) (hf : l.flag ∉ reserve) :
    Preserves (evalLowCLM (streamedComparator R.middle l M))
      (fun b => ∀ q ∈ reserve, b q = false) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) ∈ retainedCode _
  rw [streamedComparator_basis R.middle (fun _ => True) R.middle_exact l ad
    (by unfold WriteStable; intros; trivial) (by unfold WriteStable; intros; trivial)
    (by intros; trivial) b trivial]
  apply Submodule.subset_span
  refine ⟨_, ?_, rfl⟩
  intro q hq
  rw [streamedComparatorBasis_frame l N b (fun he => hf (he ▸ hq))]
  exact hb q hq

/-- Exact zero-scratch preservation for the actual approximate circuit. Each
retained transform preserves disjoint zeros, and the two sensitive programs
use their exact basis frame. This also applies to coherent spectator states. -/
theorem approxHybridCore_preserves_scratch {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (R : CTResolver)
    (t1 t2 t5 : Nat) (p : CorePhases (configContext cfg)) {ψ : Model.State}
    (hψ : ψ ∈ cleanReserveCode Model.qs (configContext cfg).scratch.ownedQubits) :
    evalLowCLM (approxHybridCore cfg profile R t1 t2 t5 p) ψ ∈
      cleanReserveCode Model.qs (configContext cfg).scratch.ownedQubits := by
  let ctx := configContext cfg
  let removed := ctx.scratch.ownedQubits
  have hd : (ctx.data.grow 1).active.qubits.Disjoint removed :=
    fun _ hq hs => ctx.hstep4.data_scratch_disjoint (List.mem_append_left _ hq) hs
  have hw : ctx.work.active.qubits.Disjoint removed :=
    fun _ hq hs => ctx.hstep4.work_scratch_disjoint (List.mem_append_left _ hq) hs
  have hf : ctx.flag ∉ removed := ctx.hstep4.flag_not_scratch
  have h1 := approxRetainedLoad_preserves_clean R t1 p.load removed hw false
  have h2 := approxRetainedStep2_preserves_clean R t2 p.subtract removed hd
  have h3 := exact_step3_zeros R (coreStep3Layout cfg profile) ctx.N (coreStep3_fits cfg profile) removed hd hf
  have h4 := exact_step4_zeros R (coreLayout ctx) (coreLayout_admitted cfg profile) removed hf
  have h5 := approxRetainedLoad_preserves_clean R t5 p.unload removed hw true
  change ψ ∈ cleanReserveCode Model.qs removed at hψ
  change _ ∈ cleanReserveCode Model.qs removed
  rw [← retained_zero_code] at hψ ⊢
  simp only [approxHybridCore, approxHybridCoreFor, evalLowCLM_apply, LowerGateClass.evalL_seq]
  exact h5 (h4 (h3 (h2 (h1 hψ))))

/-- The same physically scratch-excluding approximate gate intertwines with
zero-slot insertion for every state on the reduced register coordinates. -/
theorem approxReducedCore_intertwines {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (R : CTResolver)
    (t1 t2 t5 : Nat) (p : CorePhases (configContext cfg)) (iso : FullControlIsolated (configContext cfg))
    (ψ : ScratchFreeState (configContext cfg).scratch.ownedQubits) :
    let removed := (configContext cfg).scratch.ownedQubits
    let core := approxHybridCore cfg profile R t1 t2 t5 p
    Disjoint core.usedQubits removed.toFinset ∧
      insertZeroState removed (evalReducedCore removed core ψ) =
        evalLowCLM core (insertZeroState removed ψ) := by
  refine ⟨approxHybridCore_excludes_scratch cfg profile R t1 t2 t5 p iso, ?_⟩
  unfold evalReducedCore
  exact insert_erase_state _
    (approxHybridCore_preserves_scratch cfg profile R t1 t2 t5 p (insert_state_mem _ ψ))

theorem approxReducedCore_error :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
        (R : CTResolver) (t1 t2 t5 : Nat) (p : CorePhases (configContext cfg))
        (L : PhaseProductLowerer) (_hp : L.policy.Admissible)
        (_iso : FullControlIsolated (configContext cfg))
        (_hw : L.GateWorkspaceOK (configContext cfg).coreGate)
        (ψ : ScratchFreeState (configContext cfg).scratch.ownedQubits),
        let ctx := configContext cfg
        let removed := ctx.scratch.ownedQubits
        let input := insertZeroState removed ψ
        input ∈ coreInputCode ctx → cfg.ValidState Model.qs input →
        ‖insertZeroState removed (evalReducedCore removed (approxHybridCore cfg profile R t1 t2 t5 p) ψ) -
          Model.qs.eval cfg.idealGate input‖ ≤
          (stepErr K η + (ctBound (regSize ctx.work.active) t1 : ℝ) +
            2 * (ctBound (regSize (ctx.data.grow 1).active) t2 : ℝ) +
            (ctBound (regSize ctx.work.active) t5 : ℝ)) * ‖input‖ := by
  obtain ⟨K,hK,hmax,h⟩ := approxHybridCore_error
  refine ⟨K,hK,hmax,?_⟩
  intro η cfg profile R t1 t2 t5 p L hp iso hw ψ
  dsimp only
  intro hcode hvalid
  rw [(approxReducedCore_intertwines cfg profile R t1 t2 t5 p iso ψ).2]
  exact h η cfg profile R t1 t2 t5 p L hp iso hw _ hcode hvalid

#print axioms approxHybridCore_preserves_scratch
#print axioms approxReducedCore_intertwines
#print axioms approxReducedCore_error

end Hybrid
