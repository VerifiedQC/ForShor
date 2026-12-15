import ForShor.Extensions.HRSHybrid.ShaveTreeHybrid
import ForShor.Extensions.HRSHybrid.ShaveMeasuredPeak
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Readiness

/-!
# The coherent AF hybrid's statements at the printed circuit (no `hq` premise)

The coherent AF hybrid is parameterised by the exponent QFT's reserve proof `hq`. `AFHybridCoherentCorrectStmt` and
`AFHybridCoherentPeak2048Stmt` (and the tree twins) quantify over it. `afHybrid_hq` / `afTreeHybrid_hq` discharge it at
the reference layout, every policy, tree, instance and precision: the layout's exponent reserve is large enough
(`Reference.allocatedReferenceWorkspaceLargeEnough`). The `Printed` statements are the same claims about the circuit
built with that proof, the one the documents print. Proofs: `Proofs/ShavePrinted.lean`.
-/

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveCert

open Hybrid ArithmeticAQFT Reference QubitCount

/-- The printed coherent hybrid's exponent-QFT reserve proof: the reference layout's exponent reserve suffices. -/
theorem afHybrid_hq (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) :
    (PhaseProductLowerer.ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m).x :=
  ⟨(PhaseProductLowerer.Reference.allocatedReferenceWorkspaceLargeEnough _ inst m).exponent_large_enough⟩

theorem afTreeHybrid_hq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) :
    (PhaseProductLowerer.ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t) inst m).x :=
  ⟨(PhaseProductLowerer.Reference.allocatedReferenceWorkspaceLargeEnough _ inst m).exponent_large_enough⟩

/-- At the printed circuit (`afHybrid_hq`). -/
def AFHybridCoherentCorrectPrintedStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 →
        referenceSuccessProbabilityAt m inst.N ≤
          probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (PhaseProductLowerer.Reference.allocateReferenceLayout
              (PhaseProductLowerer.ofPolicyShaved P) inst m).x.active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout
              (PhaseProductLowerer.ofPolicyShaved P) inst m).x.active)
            (C := afCoherentHybrid P inst m (afHybrid_hq P inst m))
            (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))

/-- At the printed circuit. -/
def AFHybridCoherentPeak2048PrintedStmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N → inst.N % 2 = 1 →
      (coherentLiveAt P inst m2048).card = referenceXWidth inst + 4398 ∧
        after (afCoherentHybrid P inst m2048 (afHybrid_hq P inst m2048)) true (coherentLiveAt P inst m2048) = coherentLiveAt P inst m2048 ∧
        (afCoherentHybrid P inst m2048 (afHybrid_hq P inst m2048)).peakQubitsFor (PhaseProductLowerer.ofPolicyShaved P).policy.negation
            (coherentLiveAt P inst m2048) =
          referenceXWidth inst + 4398 + 2

/-- At the printed circuit (`afTreeHybrid_hq`). -/
def AFTreeHybridCoherentCorrectPrintedStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 →
        referenceSuccessProbabilityAt m inst.N ≤
          probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (PhaseProductLowerer.Reference.allocateReferenceLayout
              (PhaseProductLowerer.ofTreeShaved P t) inst m).x.active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout
              (PhaseProductLowerer.ofTreeShaved P t) inst m).x.active)
            (C := afTreeCoherentHybrid P t inst m (afTreeHybrid_hq P t inst m))
            (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))

/-- At the printed circuit. -/
def AFTreeHybridCoherentPeak2048PrintedStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N → inst.N % 2 = 1 →
      (coherentLiveAtTree P t inst m2048).card = referenceXWidth inst + 4398 ∧
        after (afTreeCoherentHybrid P t inst m2048 (afTreeHybrid_hq P t inst m2048)) true (coherentLiveAtTree P t inst m2048) = coherentLiveAtTree P t inst m2048 ∧
        (afTreeCoherentHybrid P t inst m2048 (afTreeHybrid_hq P t inst m2048)).peakQubitsFor (PhaseProductLowerer.ofTreeShaved P t).policy.negation
            (coherentLiveAtTree P t inst m2048) =
          referenceXWidth inst + 4398 + 2

end ShaveCert
end HRSHybrid
end IR
end Shor
