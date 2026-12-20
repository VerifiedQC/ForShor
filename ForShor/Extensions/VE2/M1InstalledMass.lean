import ForShor.Extensions.VE2.M1AlignedMass
import ForShor.Extensions.VE2.ParticipantD4ShortFirst

/-! Witness the premises on the installed D4 sites and the actual zero-input
short-tape execution. Normalization does not imply a recovery threshold. -/
namespace Shor.VE2.Native.LayoutNV

open RunLayout M1 Shor.Reference W1.RunENV Participant.Tape

/-- Keep the prepared input on the same installed witness for the low-first cut. -/
theorem installed_shared_on (ws : List ℕ) (fit : FitsWindows ws) :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout),
      R.FixedHardware ∧ R.ForInstanceOn S ws fixture ∧ R.sched = ws ∧
      (∀ i < ws.length, R.T i = Participant.table ws i) ∧
      (∀ i < R.sched.length, R.PhaseInputs S Model.qs i ∧ R.site1 i ≠ .id) ∧
      R.Prepared S Model.qs (R.dataOne Model.qs) ∧ R.SharedScratch S ∧
      27 ≤ (S 0).w.anc.width := by
  obtain ⟨S₀, R₀, b, fixed₀, f₀, prep₀, shared₀, cap₀, _, tables⟩ := structural_on ws fit
  let a : R₀.ArithmeticAt S₀ Model.qs := selectedRowsOn f₀.linked fixed₀
  let S := referenceSetupOn f₀.linked fixed₀ a
  let R := R₀.withSites S
  have fixed : R.FixedHardware := fixed₀.withSites S
  have fin : R.ForInstanceOn S ws fixture := f₀.install_reference fixed₀ a
  have phases : ∀ i < R.sched.length, R.PhaseInputs S Model.qs i :=
    fun i hi => f₀.linked.reference_phasesOn fixed₀ a i hi
  have prep : R.Prepared S Model.qs b := prep₀.install_reference_on f₀.linked fixed₀ a
  refine ⟨S, R, fixed, fin, fin.linked.sched, tables, ?_,
    prep.canonical_on (fin.linked.pulseLink fixed fit),
    shared₀.install_reference_on f₀.linked fixed₀ a, capacity_install f₀.linked fixed₀ a cap₀⟩
  exact fun i hi => ⟨phases i hi, LinkedOn.site1_ne_id fixed fin.linked hi (phases i hi)⟩

theorem installed_prepared_on (ws : List ℕ) (fit : FitsWindows ws) :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout),
      R.FixedHardware ∧ R.ForInstanceOn S ws fixture ∧ R.sched = ws ∧
      (∀ i < ws.length, R.T i = Participant.table ws i) ∧
      (∀ i < R.sched.length, R.PhaseInputs S Model.qs i ∧ R.site1 i ≠ .id) ∧
      R.Prepared S Model.qs (R.dataOne Model.qs) := by
  obtain ⟨S, R, hw, fin, sched, tables, sites, prep, _, _⟩ := installed_shared_on ws fit
  exact ⟨S, R, hw, fin, sched, tables, sites, prep⟩

/-- Both laws refer to the same layout, with the exact table selected by the
participant's ordered widths. No witness of normalization is taken as input. -/
theorem installed_physical_law (ws : List ℕ) (fit : FitsWindows ws) :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout),
      R.FixedHardware ∧ R.ForInstanceOn S ws fixture ∧ R.sched = ws ∧
      (∀ i < ws.length, R.T i = Participant.table ws i) ∧
      (∀ i < R.sched.length, R.PhaseInputs S Model.qs i ∧ R.site1 i ≠ .id) ∧
      SupportedOn R (aligned R (R.dataOne Model.qs)) ∧
      HasSum (recordProb (aligned R (R.dataOne Model.qs))) 1 ∧
      HasSum (recordProb (fun y => executeOn R y Model.qs)) 1 ∧
      ∀ z, Cat.push (shortDecoderOn R) (recordProb (fun y => executeOn R y Model.qs)) z =
        Cat.push (proj 0 (mask R R.sched.length)) (recordProb (aligned R (R.dataOne Model.qs))) z := by
  obtain ⟨S, R, fixed, fin, sched, tables, sites, _⟩ := installed_prepared_on ws fit
  have phases : ∀ i < R.sched.length, R.PhaseInputs S Model.qs i := fun i hi => (sites i hi).1
  have erase : EraseFits R := eraseFits_of_fits fixed (by rw [fin.linked.sched]; exact fit)
  obtain ⟨support, mass⟩ := aligned_supported_mass_on fin.linked erase phases (R.dataOne Model.qs)
  exact ⟨S, R, fixed, fin, sched, tables, sites, support, mass, executeOn_transfer R support mass⟩

/-- A concrete non-reference schedule, not a specialization to selected31. -/
theorem shortFirst_normalized :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout),
      R.ForInstanceOn S shortFirst fixture ∧ R.sched = shortFirst ∧
      (∀ i < R.sched.length, R.site1 i ≠ .id) ∧
      SupportedOn R (aligned R (R.dataOne Model.qs)) ∧
      HasSum (recordProb (fun y => executeOn R y Model.qs)) 1 := by
  obtain ⟨S, R, _, fin, sched, _, sites, support, _, mass, _⟩ :=
    installed_physical_law shortFirst shortFirst_fits
  exact ⟨S, R, fin, sched, fun i hi => (sites i hi).2, support, mass⟩

end Shor.VE2.Native.LayoutNV
