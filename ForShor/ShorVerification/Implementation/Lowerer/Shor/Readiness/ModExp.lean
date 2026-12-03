import ForShor.ShorVerification.Implementation.Shor.Proofs.Readiness.ModExp
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Sequencing
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.ModMul

/-!
# `Shor.Proofs.Readiness.ModExp` over an abstract phase-product lowerer

The policy-parameterized declarations of `Shor/Proofs/Readiness/ModExp.lean`, with
`L : PhaseProductLowerer` in place of the policy. Declarations of that file that
do not mention the policy are used from it as they are; its private helpers
that the ported proofs need are repeated here, unchanged.
-/

namespace Shor

namespace PhaseProductLowerer
open Gate
open Classical

/--
Main theorem for the modular-exponentiation loop.

The theorem folds `lowered_CmodMulInPlaceCore_ready_and_clean` over the list of
control qubits, preserving the lowered Shor workspace invariant after every
controlled modular multiplication.
-/
theorem lowered_modExpApproxStepsValid_ready_and_clean
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (L : PhaseProductLowerer)
    (hP : L.policy.Admissible)
    (x data work scratch : ExtReg)
    (a N flag e : ℕ)
    (ctrls : List ℕ)
    (hmod :
      ModMulCircuitWorkspaceOK data work)
    (hxData :
      ExtReg.OwnedDisjoint x data)
    (hxWork :
      ExtReg.OwnedDisjoint x work)
    (hxScratch :
      ExtReg.OwnedDisjoint x scratch)
    (hflagX :
      flag ∉ x.ownedQubits)
    (hstep4 :
      CmpLtNWWorkspace N (data.grow 1) work scratch flag)
    (hLayout :
      ∀ ctrl ∈ ctrls,
        ModMulCoreLayout data work flag ctrl)
    (hworkspace :
      GateWorkspaceOK
        L
        (modExpApproxStepsValid
          a N data work scratch flag hmod hstep4 e ctrls))
    (ψ : qs.State)
    (hclean :
      ShorConcreteCleanState
        qs x data work scratch hxScratch ψ) :
    LoweredCleanResult
      qs
      L
      (ShorConcreteCleanState
        qs x data work scratch hxScratch)
      (modExpApproxStepsValid
        a N data work scratch flag hmod hstep4 e ctrls)
      hworkspace
      ψ := by
  induction ctrls generalizing e ψ with
  | nil =>
      constructor
      · simp [
          modExpApproxStepsValid,
          GateWorkspaceCleanState
        ]
      · simpa [
          LoweredCleanResult,
          modExpApproxStepsValid,
          lowerGate,
          LowerGateClass.evalL_id
        ] using hclean

  | cons ctrl ctrls ih =>
      let c := (a ^ (2 ^ e)) % N

      let U :=
        CmodMulInPlaceCore
          c N ctrl data work scratch flag hmod hstep4

      let V :=
        modExpApproxStepsValid
          a N data work scratch flag hmod hstep4
          (e + 1) ctrls

      change
        GateWorkspaceOK L U
          ∧
        GateWorkspaceOK L V
        at hworkspace

      have hHeadLayout :
          ModMulCoreLayout
            data work flag ctrl :=
        hLayout ctrl (by simp)

      have hTailLayout :
          ∀ q ∈ ctrls,
            ModMulCoreLayout
              data work flag q := by
        intro q hq
        exact hLayout q (by simp [hq])

      have hU :
          LoweredCleanResult
            qs L
            (ShorConcreteCleanState
              qs x data work scratch hxScratch)
            U hworkspace.1 ψ :=
        lowered_CmodMulInPlaceCore_ready_and_clean
          L
          hP
          x data work scratch
          c N ctrl flag
          hxData
          hxWork
          hxScratch
          hmod
          hflagX
          hHeadLayout
          hstep4
          hworkspace.1
          ψ
          hclean

      let ψ' :=
        LowerGateClass.evalL
          (qs := qs)
          (lowerGate
            L
            U
            hworkspace.1)
          ψ

      have hV :
          LoweredCleanResult
            qs L
            (ShorConcreteCleanState
              qs x data work scratch hxScratch)
            V hworkspace.2 ψ' :=
        ih
          (e := e + 1)
          (ψ := ψ')
          hTailLayout
          hworkspace.2
          hU.2

      have hseq :=
        LoweredCleanResult.seq
          hworkspace
          ψ
          hU
          hV

      simpa [
        U,
        V,
        c,
        modExpApproxStepsValid
      ] using hseq

end PhaseProductLowerer

end Shor
