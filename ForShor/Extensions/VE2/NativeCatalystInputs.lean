import ForShor.Extensions.VE2.NativeCatalyst
import ForShor.Extensions.VE2.LoweredInputs
import ForShor.Extensions.VE2.Proofs.QFTLayers

/-! Instantiate the raw preparation comparison using VE-layout's D4 and D5 fields.
No invariant on the synthesized side is required. -/
namespace Shor.VE2.Native.RunLayout

open Compose Words

variable {η : ℝ} {S : ℕ → Setup η} {R : RunLayout} {inst : ShorOrderFindingInstance}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs] {b : qs.Basis}

theorem site_iso_of_phases (phases : ∀ i < R.sched.length, R.PhaseInputs S qs i) :
    R.SiteIso qs := by
  intro i hi
  obtain ⟨d1, d2, d5, e1, e2, e5, _⟩ := (phases i hi).diagonal
  exact ⟨fun ψ => by rw [e1, QFTLayers.sf_diag_isometry],
    fun ψ => by rw [e2, QFTLayers.sf_diag_isometry],
    fun ψ => by rw [e5, QFTLayers.sf_diag_isometry]⟩

theorem Inputs.site_iso (h : R.Inputs S inst qs b) : R.SiteIso qs :=
  site_iso_of_phases h.phases

theorem ComparisonInputs.native_transfer (h : R.ComparisonInputs S qs b) :
    lawDist qs (R.nativePulses.eval (MState.init (qs.ket b)))
      (R.exactEntry.eval (MState.init (qs.ket b))) / 2 ≤ prepError :=
  RunLayout.native_transfer (S 0).L_adm (site_iso_of_phases h.phases) h.synthesis h.route.fixed.cat b h.initial.cat

theorem Inputs.native_transfer (h : R.Inputs S inst qs b) :
    lawDist qs (R.nativePulses.eval (MState.init (qs.ket b)))
      (R.exactEntry.eval (MState.init (qs.ket b))) / 2 ≤ prepError :=
  h.comparison.native_transfer

/-- Both native laws have total mass one, for use in TV postprocessing. -/
theorem ComparisonInputs.native_mass (h : R.ComparisonInputs S qs b) :
    HasSum (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) 1 ∧
    HasSum (recordProb (R.exactEntry.eval (MState.init (qs.ket b)))) 1 := by
  have h0 : HasSum (recordProb (MState.init (qs.ket b))) 1 := by
    simpa [ket_norm_one] using MGate.hasSum_recordProb_init (qs := qs) (qs.ket b)
  have keep {ψ : MState qs} (hm : HasSum (recordProb ψ) 1) :
      HasSum (recordProb (R.run.pulseBody.eval ψ)) 1 := by
    rw [← Cat.eval_asMeasured (S 0).L_adm]
    exact hasSum_recordProb_eval _ (pulseBody_iso (site_iso_of_phases h.phases)) hm
  rw [native_cleanup, exactEntry_eval R b h.initial.cat, ← Catalyst.prep_init R.cat b h.initial.cat]
  exact ⟨keep (hasSum_recordProb_eval _ (pulses_iso R) h0),
    keep (hasSum_recordProb_eval _ (Catalyst.prep_isom R.cat) h0)⟩

/-- Weaken the single actual charge to the existing conservative ledger entry. -/
theorem ComparisonInputs.native_transfer_pair (h : R.ComparisonInputs S qs b) :
    lawDist qs (R.nativePulses.eval (MState.init (qs.ket b)))
      (R.exactEntry.eval (MState.init (qs.ket b))) / 2 ≤ (assignedPair R.run : ℝ) := by
  rw [R.assignedPair_eq h.route.fixed.cat]
  have hp := (Rat.cast_lt (K := ℝ)).mpr intrinsic_pair_bounds.1
  exact h.native_transfer.trans (prepError_le.trans (le_trans (by norm_num) hp.le))

theorem Inputs.native_mass (h : R.Inputs S inst qs b) :
    HasSum (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) 1 ∧
    HasSum (recordProb (R.exactEntry.eval (MState.init (qs.ket b)))) 1 := h.comparison.native_mass

theorem Inputs.native_transfer_pair (h : R.Inputs S inst qs b) :
    lawDist qs (R.nativePulses.eval (MState.init (qs.ket b)))
      (R.exactEntry.eval (MState.init (qs.ket b))) / 2 ≤ (assignedPair R.run : ℝ) :=
  h.comparison.native_transfer_pair

end Shor.VE2.Native.RunLayout
