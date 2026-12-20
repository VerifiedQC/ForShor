import ForShor.Extensions.VE2.M1Distribution
import ForShor.Extensions.VE2.V9Final

/-! One physical shot, followed by the least passing continued-fraction
denominator. Only an exact order counts; zero and proper multiples do not. -/
namespace Shor.VE2.Native
open W1 W1.F0 RunLayout M1

namespace RunLayout

/-- Eligibility under the current outward certificate. Failure does not lower
bound the actual error or rule out a different proof of success. -/
def CertifiedCount (m : ℕ) : Prop :=
  comparisonCap m ≤ 0.005 ∧ 0.0086 ≤ 0.01328 - comparisonCap m

theorem certifiedCount_iff (m : ℕ) : CertifiedCount m ↔ m ≤ 158 := by
  unfold CertifiedCount comparisonCap
  constructor
  · intro h
    by_contra hn
    have lower : (159 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 159 ≤ m by omega)
    linarith only [h.2, lower]
  · intro h
    have upper : (m : ℝ) ≤ 158 := by exact_mod_cast h
    constructor <;> linarith only [upper]

theorem count_refusals : ¬ CertifiedCount 159 ∧ ¬ CertifiedCount 256 := by
  rw [certifiedCount_iff, certifiedCount_iff]
  decide

variable {η : ℝ} {R : RunLayout} {S : ℕ → VE2.Setup η} {inst : ShorOrderFindingInstance}

set_option exponentiation.threshold 2049 in
theorem SliceInstance.log2_N (f : R.SliceInstance S inst) : Nat.log2 inst.N = 2047 := by
  have modulus : inst.N = ifN := f.instanceOn.modulus.symm.trans f.linked.route.fixed.N
  rw [modulus, Nat.log2_eq_log_two, Nat.log_eq_iff (Or.inl (by decide))]
  exact ⟨ifN_bits.1, ifN_bits.2⟩

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs]

theorem SliceInstance.physical_cf (f : R.SliceInstance S inst)
    (prep : R.Prepared S qs (R.dataOne qs)) (comparison : DistributionComparison R S qs)
    (T : ℕ → ℕ) (complete : ContinuedFractionSearchComplete T) :
    0.01328 - comparisonCap R.sched.length ≤
      weightedSuccess (2 ^ 4096) (cfWeight inst T) (physicalLaw R S qs) := by
  have ideal := f.ideal_cf prep T complete
  have gap := comparison.event_gap (cfWeight inst T) (fun o _ => hitWeight_mem _ _ o)
  have floor := (cf_ideal_floor f.log2_N).trans ideal
  change 0.01328 ≤ weightedSuccess (2 ^ 4096) (cfWeight inst T)
    (scLaw qs (Run.addr S) (Run.idealG S) R.sched.length (R.dataOne qs)) at floor
  linarith only [floor, (abs_le.mp gap).1]

end RunLayout

namespace LayoutNV
open Shor.Reference W1.RunENV

/-- A certified installation carries one common witness from its submitted
table through the physical decoder. No success premise is an input. -/
def RecoversOnce (ws : List ℕ) : Prop :=
  ∃ (S : ℕ → VE2.Setup (referencePrecision ℓe)) (R : RunLayout),
    R.FixedHardware ∧ R.ForInstanceOn S ws fixture ∧ R.sched = ws ∧
    (∀ i < ws.length, R.T i = Participant.table ws i) ∧
    (∀ i < R.sched.length, R.PhaseInputs S Model.qs i ∧ R.site1 i ≠ .id) ∧
    R.Prepared S Model.qs (R.dataOne Model.qs) ∧ R.SharedScratch S ∧
    27 ≤ (S 0).w.anc.width ∧ DistributionComparison R S Model.qs ∧
    (∑' o, |physicalLaw R S Model.qs o -
      W1.scLaw Model.qs (Run.addr S) (Run.idealG S) ws.length (R.dataOne Model.qs) o|) / 2 ≤ 0.005 ∧
    (∃ T : ℕ → ℕ, ContinuedFractionSearchComplete T) ∧
    ∀ T : ℕ → ℕ, ContinuedFractionSearchComplete T →
      0.0086 ≤ weightedSuccess (2 ^ 4096) (cfWeight fixture T) (physicalLaw R S Model.qs)

theorem installed_recovery (ws : List ℕ) (fit : FitsWindows ws) (eligible : CertifiedCount ws.length)
    (syn : Words.WordAccuracy Model.qs) : RecoversOnce ws := by
  obtain ⟨S,R,hw,f,sched,table,sites,prep,shared,cap,comparison⟩ := installed_distribution ws fit syn
  have slices := f.slices hw fit cap
  have gates : CertifiedCount R.sched.length := by rw [sched]; exact eligible
  refine ⟨S,R,hw,f,sched,table,sites,prep,shared,cap,comparison,?_,W1.RunNV.exists_cf,?_⟩
  · rw [← sched]
    exact comparison.tv.trans gates.1
  · intro T complete
    exact gates.2.trans (slices.physical_cf prep comparison T complete)

def schedule156 := List.replicate 40 27 ++ List.replicate 116 26
def schedule158 := List.replicate 5 27 ++ List.replicate 152 26 ++ [9]
def schedule159 := List.replicate 38 25 ++ List.replicate 121 26

set_option maxRecDepth 100000 in
theorem recovery156 (syn : Words.WordAccuracy Model.qs) : RecoversOnce schedule156 := by
  refine installed_recovery _ ?_ ?_ syn
  · unfold FitsWindows schedule156; decide +kernel
  · rw [certifiedCount_iff]; simp [schedule156]

theorem recovery157 (syn : Words.WordAccuracy Model.qs) : RecoversOnce shortFirst :=
  installed_recovery _ shortFirst_fits ((certifiedCount_iff _).mpr (by rw [shortFirst_length]; decide)) syn

set_option maxRecDepth 100000 in
theorem recovery158 (syn : Words.WordAccuracy Model.qs) : RecoversOnce schedule158 := by
  refine installed_recovery _ ?_ ?_ syn
  · unfold FitsWindows schedule158; decide +kernel
  · rw [certifiedCount_iff]; simp [schedule158]

set_option maxRecDepth 100000 in
theorem fitted_refusals : FitsWindows schedule159 ∧ ¬ CertifiedCount schedule159.length ∧
    FitsWindows Participant.Resources.changedCount ∧ ¬ CertifiedCount Participant.Resources.changedCount.length := by
  refine ⟨?_, ?_, Participant.Resources.changedCount_fits, ?_⟩
  · unfold FitsWindows schedule159; decide +kernel
  · rw [certifiedCount_iff]; simp [schedule159]
  · rw [certifiedCount_iff, Participant.Resources.changedCount, List.length_replicate]; decide

end LayoutNV
end Shor.VE2.Native
