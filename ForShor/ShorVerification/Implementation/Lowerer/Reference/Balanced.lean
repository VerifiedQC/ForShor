import ForShor.ShorVerification.Implementation.Lowerer.Reference.Main
import ForShor.ShorVerification.Implementation.Lowerer.Balanced
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Main

/-!
# The balanced reference program over an abstract phase-product lowerer

The part of `Reference/Balanced/Main.lean` a submission uses, with `L : PhaseProductLowerer` in place
of the policy: the reference circuit with every phase product balanced through `L`
(`PhaseProductLowerer.Balanced.balance`, the split wherever `L`'s fit check passes) at the reference
layout, and its program. The layout is the reference program's (`allocateReferenceLayout L`, each site
sized for its own split, `referenceSiteReserve`), and so are the precision and the declared bound:
balancing changes no success probability (`lowerGate_balance_correctness`), so the balanced program
meets the reference program's bound (`balancedProgramAt_success`).
-/

namespace Shor

namespace PhaseProductLowerer

namespace Reference

open _root_.Shor.Reference
open _root_.Shor.Balanced (Rule)

/-- The reference circuit at precision `m`, every phase product balanced through `L` by the rule
`R`. Same layout as `referenceShorCircuit`. -/
def balancedShorCircuit (L : PhaseProductLowerer) (R : Rule) (inst : ShorOrderFindingInstance)
    (m : ℕ) : LowGate :=
  L.lowerGate
    (Balanced.balance L R (orderFindingApprox inst.a inst.N (allocateReferenceLayout L inst m).x
      (allocateReferenceLayout L inst m).data (allocateReferenceLayout L inst m).work
      (allocateReferenceLayout L inst m).scratch (allocateReferenceLayout L inst m).flag
      (reference_modMulCircuitWorkspaceOK L inst m) (reference_step4Workspace L inst m)))
    (Balanced.balance_ok L R _ (reference_gateWorkspaceOK L inst m))

/-- The balanced reference program at precision level `m`, measuring the exponent register. -/
def balancedProgramAt (L : PhaseProductLowerer) (R : Rule) (m : ℕ)
    (inst : ShorOrderFindingInstance) : ShorOrderFindingProgram where
  circuit := balancedShorCircuit L R inst m
  output := (allocateReferenceLayout L inst m).x.active

section

variable {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
  [LowerGateClass qs]

/-- From the framework's initial state the balanced and the reference programs have the same
success probability: both act on it as the order-finding circuit does. -/
theorem balancedProgramAt_prob_eq (L : PhaseProductLowerer) (hP : L.policy.Admissible) (R : Rule)
    (m : ℕ) (T : ℕ → ℕ) (inst : ShorOrderFindingInstance) :
    probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := (balancedProgramAt L R m inst).output) (r := ord inst.a inst.N inst.coprime)
        (Q := ASize (balancedProgramAt L R m inst).output)
        (C := (balancedProgramAt L R m inst).circuit)
        (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis)))
      =
    probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := (referenceProgramAt L hP m inst).output) (r := ord inst.a inst.N inst.coprime)
        (Q := ASize (referenceProgramAt L hP m inst).output)
        (C := (referenceProgramAt L hP m inst).circuit)
        (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
  let G := orderFindingApprox inst.a inst.N (allocateReferenceLayout L inst m).x
    (allocateReferenceLayout L inst m).data (allocateReferenceLayout L inst m).work
    (allocateReferenceLayout L inst m).scratch (allocateReferenceLayout L inst m).flag
    (reference_modMulCircuitWorkspaceOK L inst m) (reference_step4Workspace L inst m)
  have hw : L.GateWorkspaceOK G := reference_gateWorkspaceOK L inst m
  have hclean : L.GateWorkspaceCleanState qs G hw (qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
    (referenceLayout_ready (qs := qs) L inst m).workspace_clean hP
  have hb : LowerGateClass.evalL (qs := qs) (balancedProgramAt L R m inst).circuit
      (qs.ket (RegEncoding.zero (Basis := qs.Basis))) = qs.eval G (qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
    Balanced.lowerGate_balance_correctness qs L hP R G hw _ hclean
  have hr : LowerGateClass.evalL (qs := qs) (referenceProgramAt L hP m inst).circuit
      (qs.ket (RegEncoding.zero (Basis := qs.Basis))) = qs.eval G (qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
    lowerGate_correctness qs L hP G hw _ hclean
  have ho : (balancedProgramAt L R m inst).output = (referenceProgramAt L hP m inst).output := rfl
  rw [ho]
  unfold probability_of_success MeasureClass.probMeas
  apply Finset.sum_congr rfl
  intro o _
  rw [hb, hr]

/-- **The balanced reference program at level `m` achieves the reference program's declared
bound**, for every phase-product lowerer whose policy is admissible and every rule. -/
theorem balancedProgramAt_success (L : PhaseProductLowerer) (hP : L.policy.Admissible) (R : Rule)
    (m : ℕ) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      referenceSuccessProbabilityAt m inst.N ≤
        probability_of_success
          (qs := qs)
          (evalC := LowerGateClass.evalL (qs := qs))
          (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (balancedProgramAt L R m inst).output)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (balancedProgramAt L R m inst).output)
          (C := (balancedProgramAt L R m inst).circuit)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
  intro T hT inst
  rw [balancedProgramAt_prob_eq (qs := qs) L hP R m T inst]
  exact referenceProgramAt_success (qs := qs) L hP m T hT inst

end

end Reference

end PhaseProductLowerer

end Shor
