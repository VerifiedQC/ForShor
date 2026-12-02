import ForShor.ShorVerification.Implementation.Lowerer.Reference.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Layout
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Readiness
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Success
import ForShor.ShorVerification.Implementation.Lowerer.Instances

/-!
# The reference program over an abstract phase-product lowerer

The part of `Reference/Standard/Main.lean` that `Submission/Correct.lean`
uses, with `L : PhaseProductLowerer` in place of the policy: every layout is
ready, so the circuit and the program are defined outright, and the program at
precision level `m` meets `referenceSuccessProbabilityAt m`.

The layout sizes each phase-product site with `referenceSiteReserve L`: the
larger of `L.need` and upstream's balanced-split need at `L.policy`. At
`PhaseProductLowerer.ofPolicy P` that is upstream's `referenceSiteReserve P`
by unfolding, so the layout is upstream's layout.

This file does not import `Shor/Main.lean` or the gate count.
-/

namespace Shor

namespace PhaseProductLowerer

namespace Reference

open _root_.Shor.Reference

/-! ## Readiness -/

theorem referenceReady (L : PhaseProductLowerer) : ReferenceReady L :=
  fun inst m => reference_ready L inst m

/-! ## The circuit and the programs -/

/-- The lowered order-finding circuit of an instance at precision level `m`. -/
def referenceShorCircuit (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    LowGate :=
  referenceShorCircuitOf (reference_ready L inst m)

/-- The circuit, measuring the exponent register. -/
def referenceShorProg (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ShorOrderFindingProgram :=
  referenceProgramOf (reference_ready L inst m)

/-- The reference program at precision level `m`, with every phase product
lowered through `L`. -/
def referenceProgramAt (L : PhaseProductLowerer) (_hP : L.policy.Admissible) (m : ℕ)
    (inst : ShorOrderFindingInstance) : ShorOrderFindingProgram :=
  referenceShorProg L inst m

/-! ## The claims, proved -/

section

variable (qs : QSemantics) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
  [LowerGateClass qs]

theorem referenceSuccessAt (L : PhaseProductLowerer) (hP : L.policy.Admissible) (m : ℕ) :
    ReferenceSuccessAt qs L m :=
  fun T hT inst _ => programOf_success (qs := qs) L hP m T hT inst

end

section

variable {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
  [LowerGateClass qs]

/-- **The reference program at level `m` achieves its declared bound**, for
every phase-product lowerer whose policy is admissible. -/
theorem referenceProgramAt_success (L : PhaseProductLowerer) (hP : L.policy.Admissible) (m : ℕ) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      referenceSuccessProbabilityAt m inst.N ≤
        probability_of_success
          (qs := qs)
          (evalC := LowerGateClass.evalL (qs := qs))
          (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (referenceProgramAt L hP m inst).output)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (referenceProgramAt L hP m inst).output)
          (C := (referenceProgramAt L hP m inst).circuit)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
  programOf_success (qs := qs) L hP m

end

/-! ## The layout at the policy instance is upstream's -/

/-- At the policy instance the site reserve is upstream's: the policy's split need is its own
(`PhaseProductLowerer.Balanced.siteNeed_ofPolicy`). -/
theorem referenceSiteReserve_ofPolicy (P : ShorLoweringPolicy) :
    referenceSiteReserve (ofPolicy P) = _root_.Shor.Reference.referenceSiteReserve P := rfl

/-- At the policy instance the layout is upstream's layout. -/
theorem allocateReferenceLayout_ofPolicy (P : ShorLoweringPolicy)
    (inst : ShorOrderFindingInstance) (m : ℕ) :
    allocateReferenceLayout (ofPolicy P) inst m
      = _root_.Shor.Reference.allocateReferenceLayout P inst m := rfl

end Reference

end PhaseProductLowerer

end Shor
