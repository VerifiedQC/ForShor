import ForShor.ShorVerification.Implementation.Shor.Proofs.Readiness.IQFT
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Sequencing
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Primitives
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Step1
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Step5

/-!
# `Shor.Proofs.Readiness.IQFT` over an abstract phase-product lowerer

The policy-parameterized declarations of `Shor/Proofs/Readiness/IQFT.lean`, with
`L : PhaseProductLowerer` in place of the policy. Declarations of that file that
do not mention the policy are used from it as they are; its private helpers
that the ported proofs need are repeated here, unchanged.
-/

namespace Shor

namespace PhaseProductLowerer
open Gate
open Classical

private theorem lowered_IQFT_ready_and_full_clean
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (L : PhaseProductLowerer)
    (hP : L.policy.Admissible)
    (x data work : ExtReg)
    (hxData :
      ExtReg.OwnedDisjoint x data)
    (hxWork :
      ExtReg.OwnedDisjoint x work)
    (hworkspace :
      GateWorkspaceOK
        L
        (IQFT x))
    (ψ : qs.State)
    (hclean :
      ShorLoweringCleanState
        qs x data work ψ) :
    LoweredCleanResult
      qs
      L
      (ShorLoweringCleanState
        qs x data work)
      (IQFT x)
      hworkspace
      ψ := by
  have hxReserveActive :
      Disjoint x.reserve x.active :=
    Disjoint.symm
      x.active_reserve_disjoint

  have hdataReserveActive :
      Disjoint (data.reserve.drop 1) x.active :=
    reserve_drop_active_disjoint_of_ownedDisjoint
      (ownedDisjoint_symm hxData)
      1

  have hworkReserveActive :
      Disjoint work.reserve x.active :=
    reserve_active_disjoint_of_ownedDisjoint
      (ownedDisjoint_symm hxWork)

  /-
  The high-level inverse QFT changes only `x.active`, so all three
  reserve registers remain zero.
  -/
  have hHighClean :
      ShorLoweringCleanState
        qs x data work
        (qs.eval (IQFT x) ψ) := by
    exact
      eval_IQFT_preserves_threeRegsCleanState
        x
        x.reserve
        (data.reserve.drop 1)
        work.reserve
        hxReserveActive
        hdataReserveActive
        hworkReserveActive
        hclean

  /-
  `GateWorkspaceCleanState` for an adjoint QFT asks for the QFT
  workspace to be clean after applying the inverse QFT.
  -/
  have hQFTWorkspaceClean :
      QFTWorkspaceCleanState
        qs
        (qftXWork L x)
        (qftZWork L x)
        (qs.eval (IQFT x) ψ) := by
    exact
      threeRegsCleanState_to_QFTWorkspaceCleanState_first
        L
        x
        rfl
        hHighClean

  have hgateClean :
      GateWorkspaceCleanState
        qs
        L
        (IQFT x)
        hworkspace
        ψ := by
    simpa [
      IQFT,
      GateWorkspaceCleanState
    ] using hQFTWorkspaceClean

  constructor

  · exact hgateClean

  · rw [
      lowerGate_correct
        qs
        L
        hP
        (IQFT x)
        hworkspace
        ψ
        hgateClean
    ]

    exact hHighClean

/-- The final inverse QFT uses only the real exponent reserve for lowering,
while preserving the strengthened exponent-plus-scratch clean register. -/
theorem lowered_IQFT_ready_and_concrete_clean
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (L : PhaseProductLowerer)
    (hP : L.policy.Admissible)
    (x data work scratch : ExtReg)
    (hxData : x.OwnedDisjoint data)
    (hxWork : x.OwnedDisjoint work)
    (hxScratch : x.OwnedDisjoint scratch)
    (hworkspace :
      GateWorkspaceOK L (IQFT x))
    (ψ : qs.State)
    (hclean :
      ShorConcreteCleanState
        qs x data work scratch hxScratch ψ) :
    LoweredCleanResult
      qs L
      (ShorConcreteCleanState
        qs x data work scratch hxScratch)
      (IQFT x) hworkspace ψ := by
  have hcombinedActive :
      Disjoint
        (exponentScratchCleanReg x scratch hxScratch)
        x.active := by
    rw [Disjoint, List.disjoint_left]
    intro q hqCombined hqActive
    simp only [
      exponentScratchCleanReg,
      Reg.append,
      ExtReg.ownedReg,
      List.mem_append
    ] at hqCombined
    rcases hqCombined with hqReserve | hqScratch
    · exact
        (not_mem_right_of_mem_left_of_disjoint
          (Disjoint.symm x.active_reserve_disjoint) hqReserve)
          hqActive
    · rw [ExtReg.OwnedDisjoint, List.disjoint_left] at hxScratch
      exact hxScratch
        (by
          rw [ExtReg.ownedQubits, List.mem_append]
          exact Or.inl hqActive)
        (by
          rw [ExtReg.ownedQubits, List.mem_append]
          simpa only [
            ExtReg.ownedReg,
            Reg.append,
            List.mem_append
          ] using hqScratch)

  have hdataActive :
      Disjoint (data.reserve.drop 1) x.active :=
    reserve_drop_active_disjoint_of_ownedDisjoint
      (ownedDisjoint_symm hxData) 1
  have hworkActive :
      Disjoint work.reserve x.active :=
    reserve_active_disjoint_of_ownedDisjoint
      (ownedDisjoint_symm hxWork)

  have hHighClean :
      ShorConcreteCleanState
        qs x data work scratch hxScratch
        (qs.eval (IQFT x) ψ) :=
    eval_IQFT_preserves_threeRegsCleanState
      x
      (exponentScratchCleanReg x scratch hxScratch)
      (data.reserve.drop 1)
      work.reserve
      hcombinedActive hdataActive hworkActive hclean

  have hLoweringClean :
      ShorLoweringCleanState
        qs x data work (qs.eval (IQFT x) ψ) :=
    ShorConcreteCleanState.to_lowering hHighClean

  have hQFTWorkspaceClean :
      QFTWorkspaceCleanState
        qs
        (qftXWork L x)
        (qftZWork L x)
        (qs.eval (IQFT x) ψ) :=
    threeRegsCleanState_to_QFTWorkspaceCleanState_first
      L x rfl hLoweringClean

  have hgateClean :
      GateWorkspaceCleanState
        qs L
        (IQFT x) hworkspace ψ := by
    simpa [IQFT, GateWorkspaceCleanState] using hQFTWorkspaceClean

  constructor
  · exact hgateClean
  · rw [
      lowerGate_correct
        qs L
        hP
        (IQFT x) hworkspace ψ hgateClean
    ]
    exact hHighClean

end PhaseProductLowerer

end Shor
