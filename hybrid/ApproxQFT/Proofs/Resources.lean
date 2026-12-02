import ApproxQFT.Resources

namespace ArithmeticAQFT

open Shor

theorem planResourcesWith_eq (M : LowGateResourceModel) (middle : MiddleEmitter)
    (perm : Reg → ℕ → LowGate) {r : Reg} (p : QFTPlan r) :
    planResourcesWith M middle perm p = LowGate.resources M (p.lowerWith middle perm) := by
  induction p with
  | empty | singleton => rfl
  | split r _ right pairs left ihr ihl =>
    simp only [planResourcesWith, QFTPlan.lowerWith, LowGate.resources] at *
    rw [ihr, ihl]

theorem planResources_eq (M : LowGateResourceModel) {r : Reg} (p : QFTPlan r) :
    planResources M p = LowGate.resources M (lowerPlan p) :=
  planResourcesWith_eq M directMiddle .RadixReverse p

theorem resources_total_seq (a b : GateResources) :
    (a.seq b).totalGates = a.totalGates + b.totalGates := by
  simp only [GateResources.seq, GateResources.totalGates]
  omega

theorem resources_total_eq_gateCount (M : LowGateResourceModel) (g : LowGate) :
    (LowGate.resources M g).totalGates = LowGate.gateCount M.toCostModel g := by
  induction g with
  | seq u v hu hv => exact (resources_total_seq _ _).trans (congrArg₂ (· + ·) hu hv)
  | adj u hu => exact hu
  | _ => rfl

theorem planResources_gateCount (M : LowGateResourceModel) {r : Reg} (p : QFTPlan r) :
    (planResources M p).totalGates = LowGate.gateCount M.toCostModel (lowerPlan p) := by
  rw [planResources_eq, resources_total_eq_gateCount]

theorem phaseHistogram_flip (g : LowGate) (inverse : Bool) :
    phaseHistogram g (!inverse) = (phaseHistogram g inverse).map Neg.neg := by
  induction g generalizing inverse with
  | seq u v hu hv => simp only [phaseHistogram, hu inverse, hv inverse, Multiset.map_add]
  | adj u hu => exact hu (!inverse)
  | Phase q θ => cases inverse <;> simp [phaseHistogram]
  | _ => rfl

theorem phaseHistogram_adjoint (g : LowGate) :
    phaseHistogram g.adj = (phaseHistogram g).map Neg.neg := phaseHistogram_flip g false

theorem cphase_histogram (q t : ℕ) (hne : q ≠ t) (θ : Angle) :
    phaseHistogram (LowGate.CPhase q t θ) = {θ / 2, θ / 2, -(θ / 2)} := by
  simp [LowGate.CPhase, hne, phaseHistogram, neg_div]

theorem cphase_resources (M : LowGateResourceModel) (q t : ℕ) (hne : q ≠ t) (θ : Angle) :
    LowGate.resources M (LowGate.CPhase q t θ) = { cnot := 2, rz := 3 } := by
  unfold LowGate.CPhase
  rw [ite_eq_right hne]
  rfl

/-- Both published price conventions charge the same elementary phases, including
inside expanded table programs. Their remaining macro leaves carry zero rz. -/
private theorem histogram_card_for_price (P : ShorLoweringPolicy)
    (perm : Reg → ℕ → GateResources) (hp : ∀ r a, (perm r a).rz = 0)
    (g : LowGate) (inverse : Bool) :
    (phaseHistogram g inverse).card =
      (LowGate.resources { P.resourceModel with radixReverse := perm } g).rz := by
  induction g generalizing inverse with
  | seq u v hu hv => exact (Multiset.card_add _ _).trans (congrArg₂ (· + ·) (hu inverse) (hv inverse))
  | adj u hu => exact hu (!inverse)
  | Negate r => cases h : P.negation <;>
      simp [phaseHistogram, LowGate.resources, ShorLoweringPolicy.resourceModel, shorGateResourceModelFor,
        h, negateResourcesFor, negateResources, negateResourcesPreSwap, cuccaroModAddResources]
  | RadixReverse r a => exact (hp r a).symm
  | _ => rfl

theorem phaseOccurrences_upstream (P : ShorLoweringPolicy) (g : LowGate) :
    phaseOccurrences g = (LowGate.resources (upstreamAbstractModel P) g).rz :=
  histogram_card_for_price P _ (fun _ _ => rfl) g false

theorem phaseOccurrences_fixedWire (P : ShorLoweringPolicy) (g : LowGate) :
    phaseOccurrences g = (LowGate.resources (fixedWireBlockSwapModel P) g).rz :=
  histogram_card_for_price P _ (fun _ _ => rfl) g false

end ArithmeticAQFT
