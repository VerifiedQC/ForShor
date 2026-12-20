import ForShor.Extensions.VE2.M1Equivalence
import ForShor.Extensions.VE2.ParticipantBudget
import ForShor.Extensions.VE2.ParticipantWinDynamic
import ForShor.Extensions.VE2.ParticipantExactProjection
import ForShor.Extensions.VE2.NativeErase

/-! Compare the executed physical short tape with the ideal semiclassical
law for the *same* setup family. The word-accuracy hypothesis is explicit.
Exact gradient projection is applied only after charging synthesized entry. -/
namespace Shor.VE2.Native.RunLayout

open Compose Words Participant.Tape

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {qs : QSemantics.{0}}
  [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs] {b : qs.Basis}

/-- No external body bound or auxiliary-fiber normalization premise. -/
theorem ComparisonInputs.projected_tv (h : R.ComparisonInputs S qs b) (shared : R.SharedScratch S) :
    (∑' y, |Cat.push (proj 0 (mask R R.sched.length))
      (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) y -
      recordProb ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket b))) y|) / 2 ≤
      R.comparisonCharge S := by
  have windows := LinkedOn.pulseWindowsOn_proved h.route.fixed h.route.link h.route.fit shared h.phases
  have erase := eraseFits_of_fits h.route.fixed h.route.fit
  have projection := exact_projection_on erase h.route.link (nativeEraseBlock_proof qs) windows h.initial
  have steps : ∀ i < R.sched.length, (S i).WinStepClaim qs := by
    intro i hi
    obtain ⟨u⟩ := (h.route.link.window i hi).signed
    exact (S i).winStepCertified qs u
  have bound := h.projected_lifetime (proj 0 (mask R R.sched.length)) projection (h.body steps)
  simpa only [comparisonCharge, sum_roundEps] using bound

end Shor.VE2.Native.RunLayout

namespace Shor.VE2.Native.M1

open RunLayout Words Participant.Tape W1.F0

/-- Contract the compact-record comparison by the very same selector on both
sides. In particular, a fiber contains *all* of its physical preimages. -/
theorem decoded_tv_le {qs : QSemantics} {u v : MState qs} (p : Record → Record)
    (sel : Record → ℕ) (hu : HasSum (recordProb u) 1) (hv : HasSum (recordProb v) 1) :
    (∑' o, |lawSel (sel ∘ p) u o - lawSel sel v o|) / 2 ≤
      (∑' y, |Cat.push p (recordProb u) y - recordProb v y|) / 2 := by
  have hgroup : lawSel (sel ∘ p) u = Cat.pushTo sel (Cat.push p (recordProb u)) :=
    funext (group_sel p sel hu.summable)
  rw [hgroup]
  exact div_le_div_of_nonneg_right (Cat.pushTo_le sel (Cat.push_sum p hu) hv) (by norm_num)

noncomputable def physicalLaw {η : ℝ} (R : RunLayout) (S : ℕ → Setup η)
    (qs : QSemantics.{0}) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs] : ℕ → ℝ :=
  lawSel (Run.logicalOutcome S R.sched.length ∘ shortDecoderOn R) (fun y => executeOn R y qs)

/-- `compact` compares projected records. `logical` compares the decoded
distribution to W1's ideal law. All inequalities use total variation, not ℓ¹. -/
structure DistributionComparison {η : ℝ} (R : RunLayout) (S : ℕ → Setup η)
    (qs : QSemantics.{0}) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs] : Prop where
  agreement : PulseAgreement R S qs
  physical_mass : HasSum (physicalLaw R S qs) 1
  ideal_mass : HasSum (W1.scLaw qs (Run.addr S) (Run.idealG S) R.sched.length (R.dataOne qs)) 1
  compact : (∑' y, |Cat.push (shortDecoderOn R) (recordProb (fun x => executeOn R x qs)) y -
    recordProb ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (qs.ket (R.dataOne qs)))) y|) / 2 ≤
      R.comparisonCharge S
  logical : (∑' o, |physicalLaw R S qs o -
    W1.scLaw qs (Run.addr S) (Run.idealG S) R.sched.length (R.dataOne qs) o|) / 2 ≤
      R.comparisonCharge S
  weighted : ∀ w : ℕ → ℝ, (∀ o < 2 ^ 4096, 0 ≤ w o ∧ w o ≤ 1) →
    |weightedSuccess (2 ^ 4096) w (physicalLaw R S qs) - weightedSuccess (2 ^ 4096) w
      (W1.scLaw qs (Run.addr S) (Run.idealG S) R.sched.length (R.dataOne qs))| ≤ R.comparisonCharge S
  ledger : R.comparisonCharge S ≤ countLedger R.sched.length
  cap : countLedger R.sched.length ≤ comparisonCap R.sched.length

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {qs : QSemantics.{0}}
  [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

theorem compare_physical (h : R.ComparisonInputs S qs (R.dataOne qs)) (shared : R.SharedScratch S) :
    DistributionComparison R S qs := by
  have agreement := executeOn_equivalence h.route.link h.route.fixed h.route.fit h.phases h.initial
  have hu := agreement.physical_mass
  have hv : HasSum (recordProb ((Run.idealRunX S R.sched.length R.cat).eval
      (MState.init (qs.ket (R.dataOne qs))))) 1 := by
    rw [← Run.retained_full h.initial]
    exact Run.retained_mass h.initial _
  have ideal := Run.idealRunX_scLaw_on h.route h.initial
  have hQ : 2 ^ Run.offset S R.sched.length = (2 ^ 4096 : ℕ) := by
    rw [h.route.link.offset_sum, h.route.fit.1]
  have compact := h.projected_tv shared
  rw [← funext agreement.compact] at compact
  refine ⟨agreement, ?_, ?_, compact, ?_, ?_, h.route.comparison_charge, countLedger_le _⟩
  · exact Cat.pushTo_sum (Run.logicalOutcome S R.sched.length ∘ shortDecoderOn R) hu
  · rw [← ideal]
    exact Cat.pushTo_sum (Run.logicalOutcome S R.sched.length) hv
  · rw [← ideal]
    exact (decoded_tv_le (shortDecoderOn R) (Run.logicalOutcome S R.sched.length) hu hv).trans compact
  · intro w hw
    rw [← ideal]
    exact (logical_success_push_le (S := S) (M := R.sched.length) hQ
      (shortDecoderOn R) w hw hu hv).trans compact

theorem DistributionComparison.tv (h : DistributionComparison R S qs) :
    (∑' o, |physicalLaw R S qs o -
      W1.scLaw qs (Run.addr S) (Run.idealG S) R.sched.length (R.dataOne qs) o|) / 2 ≤
      comparisonCap R.sched.length := h.logical.trans (h.ledger.trans h.cap)

theorem DistributionComparison.event_gap (h : DistributionComparison R S qs)
    (w : ℕ → ℝ) (hw : ∀ o < 2 ^ 4096, 0 ≤ w o ∧ w o ≤ 1) :
    |weightedSuccess (2 ^ 4096) w (physicalLaw R S qs) - weightedSuccess (2 ^ 4096) w
      (W1.scLaw qs (Run.addr S) (Run.idealG S) R.sched.length (R.dataOne qs))| ≤
        comparisonCap R.sched.length := (h.weighted w hw).trans (h.ledger.trans h.cap)

end Shor.VE2.Native.M1

namespace Shor.VE2.Native.LayoutNV

open RunLayout M1 Shor.Reference W1.RunENV

/-- The only accuracy premise is the existing semantic guarantee for the
assigned synthesis words. The setup, scratch and both laws share one witness. -/
theorem installed_distribution (ws : List ℕ) (fit : FitsWindows ws)
    (H_syn : Words.WordAccuracy Model.qs) :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout),
      R.FixedHardware ∧ R.ForInstanceOn S ws fixture ∧ R.sched = ws ∧
      (∀ i < ws.length, R.T i = Participant.table ws i) ∧
      (∀ i < R.sched.length, R.PhaseInputs S Model.qs i ∧ R.site1 i ≠ .id) ∧
      R.Prepared S Model.qs (R.dataOne Model.qs) ∧ R.SharedScratch S ∧
      27 ≤ (S 0).w.anc.width ∧ DistributionComparison R S Model.qs := by
  obtain ⟨S, R, hw, fin, sched, table, sites, prep, shared, capacity⟩ := installed_shared_on ws fit
  have inputs : R.ComparisonInputs S Model.qs (R.dataOne Model.qs) :=
    ⟨fin.linked.pulseLink hw fit, prep, fun i hi => (sites i hi).1, H_syn⟩
  exact ⟨S, R, hw, fin, sched, table, sites, prep, shared, capacity, compare_physical inputs shared⟩

theorem fitted_distribution_tv (ws : List ℕ) (fit : FitsWindows ws)
    (H_syn : Words.WordAccuracy Model.qs) :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout),
      R.ForInstanceOn S ws fixture ∧ R.sched = ws ∧
      (∑' o, |physicalLaw R S Model.qs o -
        W1.scLaw Model.qs (Run.addr S) (Run.idealG S) ws.length (R.dataOne Model.qs) o|) / 2 ≤
        comparisonCap ws.length := by
  obtain ⟨S, R, _, fin, sched, _, _, _, _, _, comparison⟩ := installed_distribution ws fit H_syn
  refine ⟨S, R, fin, sched, ?_⟩
  rw [← sched]
  exact comparison.tv

end Shor.VE2.Native.LayoutNV
