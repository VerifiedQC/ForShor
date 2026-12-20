import ForShor.Extensions.VE2.IFLookupPrefix
import ForShor.Extensions.VE2.M1InstalledMass
import ForShor.Extensions.VE2.M1Logical
import ForShor.Extensions.VE2.ParticipantResources

/-! The low-first implementation can change the bank junk and the length of
the physical record. Equality is on virtual histories after alignment, then
on compact records and the logical outcome after the corresponding decoders. -/
namespace Shor.VE2.Native.M1

open RunLayout Participant.Tape W1.F0

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {ws : List ℕ}
  {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs]

/-- Both sides use synthesized preparation and the same ordered schedule. -/
structure PulseAgreement (R : RunLayout) (S : ℕ → Setup η) (qs : QSemantics.{0})
    [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] : Prop where
  state : aligned R (R.dataOne qs) = R.nativePulses.eval (MState.init (qs.ket (R.dataOne qs)))
  physical_mass : HasSum (recordProb (fun y => executeOn R y qs)) 1
  native_mass : HasSum (recordProb (R.nativePulses.eval (MState.init (qs.ket (R.dataOne qs))))) 1
  compact : ∀ z, Cat.push (shortDecoderOn R) (recordProb (fun y => executeOn R y qs)) z =
    Cat.push (proj 0 (mask R R.sched.length))
      (recordProb (R.nativePulses.eval (MState.init (qs.ket (R.dataOne qs))))) z
  logical : lawSel (Run.logicalOutcome S R.sched.length ∘ shortDecoderOn R)
      (fun y => executeOn R y qs) =
    lawSel (Run.logicalOutcome S R.sched.length ∘ proj 0 (mask R R.sched.length))
      (R.nativePulses.eval (MState.init (qs.ket (R.dataOne qs))))

/-- The erase, disabled-target and guard cuts are proved on the reachable
prefix. Neither the cuts nor equality nor the two mass facts are premises. -/
theorem executeOn_equivalence (link : R.LinkedOn S ws) (hw : R.FixedHardware)
    (fit : FitsWindows ws) (phases : ∀ i < R.sched.length, R.PhaseInputs S qs i)
    (hp : R.Prepared S qs (R.dataOne qs)) : PulseAgreement R S qs := by
  have route := link.pulseLink hw fit
  have state := IFLookup.same_output_on route phases hp
  have erase := eraseFits_of_fits hw route.fit
  obtain ⟨support, mass⟩ := aligned_supported_mass_on link erase phases (R.dataOne qs)
  obtain ⟨physical, grouped⟩ := executeOn_transfer R support mass
  rw [state] at mass grouped
  exact ⟨state, physical, mass, grouped,
    lawSel_eq_of_push (Run.logicalOutcome S R.sched.length) physical.summable mass.summable grouped⟩

/-- A common success test sees the same distribution, without certifying
that any particular weight is a valid order test or meets a threshold. -/
theorem PulseAgreement.weighted (h : PulseAgreement R S qs) (w : ℕ → ℝ) :
    weightedSuccess (2 ^ 4096) w
      (lawSel (Run.logicalOutcome S R.sched.length ∘ shortDecoderOn R) (fun y => executeOn R y qs)) =
    weightedSuccess (2 ^ 4096) w
      (lawSel (Run.logicalOutcome S R.sched.length ∘ proj 0 (mask R R.sched.length))
        (R.nativePulses.eval (MState.init (qs.ket (R.dataOne qs))))) :=
  congrArg (weightedSuccess (2 ^ 4096) w) h.logical

end Shor.VE2.Native.M1

namespace Shor.VE2.Native.LayoutNV

open RunLayout M1 Shor.Reference W1.RunENV

/-- A single installed fixture supplies all witnesses, including the power
table and the prepared canonical input. No pairing of separate existentials. -/
theorem installed_equivalence (ws : List ℕ) (fit : FitsWindows ws) :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout),
      R.FixedHardware ∧ R.ForInstanceOn S ws fixture ∧ R.sched = ws ∧
      (∀ i < ws.length, R.T i = Participant.table ws i) ∧
      (∀ i < R.sched.length, R.PhaseInputs S Model.qs i ∧ R.site1 i ≠ .id) ∧
      R.Prepared S Model.qs (R.dataOne Model.qs) ∧ PulseAgreement R S Model.qs := by
  obtain ⟨S, R, hw, fin, sched, table, sites, prep⟩ := installed_prepared_on ws fit
  exact ⟨S, R, hw, fin, sched, table, sites, prep,
    executeOn_equivalence fin.linked hw fit (fun i hi => (sites i hi).1) prep⟩

theorem shortFirst_equivalent :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout),
      R.ForInstanceOn S shortFirst fixture ∧ R.sched = shortFirst ∧
      (∀ i < R.sched.length, R.site1 i ≠ .id) ∧ PulseAgreement R S Model.qs := by
  obtain ⟨S, R, _, fin, sched, _, sites, _, agreement⟩ :=
    installed_equivalence shortFirst shortFirst_fits
  exact ⟨S, R, fin, sched, fun i hi => (sites i hi).2, agreement⟩

/-- A changed-count regression. This compares two implementations at 256
windows; it does not turn the 256-window error-ledger refusal into a success. -/
theorem uniform16_equivalent :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout),
      R.ForInstanceOn S (List.replicate 256 16) fixture ∧ R.sched.length = 256 ∧
      PulseAgreement R S Model.qs := by
  obtain ⟨S, R, _, fin, sched, _, _, _, agreement⟩ :=
    installed_equivalence Participant.Resources.changedCount Participant.Resources.changedCount_fits
  exact ⟨S, R, fin, by rw [sched, Participant.Resources.changedCount, List.length_replicate], agreement⟩

end Shor.VE2.Native.LayoutNV
