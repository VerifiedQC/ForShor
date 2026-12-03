import ForShor.ShorVerification.Implementation.Shor.Proofs.Readiness.ModMul
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Sequencing
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Primitives
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Step2
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Step5

/-!
# `Shor.Proofs.Readiness.ModMul` over an abstract phase-product lowerer

The policy-parameterized declarations of `Shor/Proofs/Readiness/ModMul.lean`, with
`L : PhaseProductLowerer` in place of the policy. Declarations of that file that
do not mention the policy are used from it as they are; its private helpers
that the ported proofs need are repeated here, unchanged.
-/

namespace Shor

namespace PhaseProductLowerer
open Gate
open Classical

/--
Main theorem for one controlled modular-multiplication core.

It sequences Steps 1 through 5, threading `ShorLoweringCleanState` through the
lowered implementation and discharging each stage's local workspace-clean
obligation.
-/
theorem lowered_CmodMulInPlaceCore_ready_and_clean
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (L : PhaseProductLowerer)
    (hP : L.policy.Admissible)
    (x data work scratch : ExtReg)
    (c N ctrl flag : ℕ)
    (hxData :
      ExtReg.OwnedDisjoint x data)
    (hxWork :
      ExtReg.OwnedDisjoint x work)
    (hxScratch :
      ExtReg.OwnedDisjoint x scratch)
    (hmod :
      ModMulCircuitWorkspaceOK data work)
    (hflagX :
      flag ∉ x.ownedQubits)
    (_hlayout :
      ModMulCoreLayout data work flag ctrl)
    (hstep4 :
      CmpLtNWWorkspace N (data.grow 1) work scratch flag)
    (hworkspace :
      GateWorkspaceOK
        L
        (CmodMulInPlaceCore
          c N ctrl data work scratch flag hmod hstep4))
    (ψ : qs.State)
    (hclean :
      ShorConcreteCleanState
        qs x data work scratch hxScratch ψ) :
    LoweredCleanResult
      qs
      L
      (ShorConcreteCleanState
        qs x data work scratch hxScratch)
      (CmodMulInPlaceCore
        c N ctrl data work scratch flag hmod hstep4)
      hworkspace
      ψ := by
  let carrier := shorConcreteCarrier x scratch hxScratch

  have hdataScratch : data.OwnedDisjoint scratch := by
    simpa [ExtReg.OwnedDisjoint, Gate.ExtReg.ownedQubits_grow] using
      hstep4.data_scratch_disjoint
  have hcarrierData : carrier.OwnedDisjoint data := by
    exact
      shorConcreteCarrier_ownedDisjoint_right
        x scratch data hxScratch hxData
        (ownedDisjoint_symm hdataScratch)
  have hcarrierWork : carrier.OwnedDisjoint work := by
    exact
      shorConcreteCarrier_ownedDisjoint_right
        x scratch work hxScratch hxWork
        (ownedDisjoint_symm hstep4.work_scratch_disjoint)
  have hcleanCarrier :
      ShorLoweringCleanState qs carrier data work ψ := by
    simpa [carrier, shorConcreteCarrier] using! hclean

  let U1 :=
    step1
      c N ctrl data work hmod

  let U2 :=
    step2
      N data work hmod

  let U3 :=
    step3 N (data.grow 1) scratch flag

  let U4 :=
    step4
      N
      (data.grow 1)
      work
      scratch
      flag
      hstep4

  let U5 :=
    step5
      (step5Constant c N)
      N ctrl data work hmod

  change
    GateWorkspaceOK L U1
      ∧
    GateWorkspaceOK L U2
      ∧
    GateWorkspaceOK L U3
      ∧
    GateWorkspaceOK L U4
      ∧
    GateWorkspaceOK L U5
    at hworkspace

  have hworkspace45 :
      GateWorkspaceOK L (U4 ;; U5) := by
    exact hworkspace.2.2.2

  have hworkspace345 :
      GateWorkspaceOK L (U3 ;; U4 ;; U5) := by
    exact hworkspace.2.2

  have hworkspace2345 :
      GateWorkspaceOK L (U2 ;; U3 ;; U4 ;; U5) := by
    exact hworkspace.2

  have hworkspace12345 :
      GateWorkspaceOK L (U1 ;; U2 ;; U3 ;; U4 ;; U5) := by
    exact hworkspace

  let ψ1 :=
    LowerGateClass.evalL
      (qs := qs)
      (lowerGate
        L
        U1 hworkspace.1)
      ψ

  have h1 :
      LoweredCleanResult
        qs L
        (ShorConcreteCleanState
          qs x data work scratch hxScratch)
        U1 hworkspace.1 ψ :=
    by
      simpa [carrier, shorConcreteCarrier] using!
        (lowered_step1_ready_and_full_clean
          qs L hP carrier data work
          c N ctrl
          hcarrierWork
          hmod
          hworkspace.1 ψ hcleanCarrier)

  let ψ2 :=
    LowerGateClass.evalL
      (qs := qs)
      (lowerGate
        L
        U2 hworkspace.2.1)
      ψ1

  have h2 :
      LoweredCleanResult
        qs L
        (ShorConcreteCleanState
          qs x data work scratch hxScratch)
        U2 hworkspace.2.1 ψ1 :=
    by
      simpa [carrier, shorConcreteCarrier] using!
        (lowered_step2_ready_and_carry_clean
          qs L hP carrier data work
          N
          hcarrierData
          hmod
          hworkspace.2.1
          ψ1
          (by
            simpa [carrier, shorConcreteCarrier] using! h1.2))

  let ψ3 :=
    LowerGateClass.evalL
      (qs := qs)
      (lowerGate
        L
        U3 hworkspace.2.2.1)
      ψ2

  have h3 :
      LoweredCleanResult
        qs L
        (ShorConcreteCleanState
          qs x data work scratch hxScratch)
        U3 hworkspace.2.2.1 ψ2 :=
    lowered_step3_ready_and_clean
      L hP x data work scratch N flag
      hxData hxScratch hmod hflagX hstep4
      hworkspace.2.2.1
      ψ2
      h2.2

  let ψ4 :=
    LowerGateClass.evalL
      (qs := qs)
      (lowerGate
        L
        U4 hworkspace.2.2.2.1)
      ψ3

  have h4 :
      LoweredCleanResult
        qs L
        (ShorConcreteCleanState
          qs x data work scratch hxScratch)
        U4 hworkspace.2.2.2.1 ψ3 :=
    lowered_step4_ready_and_clean
      L
      hP
      x data work scratch
      N flag
      hxData hxWork hxScratch hmod hflagX hstep4
      hworkspace.2.2.2.1
      ψ3
      h3.2

  have h5 :
      LoweredCleanResult
        qs L
        (ShorConcreteCleanState
          qs x data work scratch hxScratch)
        U5 hworkspace.2.2.2.2 ψ4 :=
    by
      simpa [carrier, shorConcreteCarrier] using!
        (lowered_step5_ready_and_full_clean
          qs L hP carrier data work
          (step5Constant c N)
          N ctrl
          hcarrierData
          hcarrierWork
          hmod
          hworkspace.2.2.2.2
          ψ4
          (by
            simpa [carrier, shorConcreteCarrier] using! h4.2))

  have h45 :
      LoweredCleanResult
        qs L
        (ShorConcreteCleanState
          qs x data work scratch hxScratch)
        (U4 ;; U5)
        hworkspace45
        ψ3 :=
    LoweredCleanResult.seq
      hworkspace45
      ψ3
      h4
      h5

  have h345 :
      LoweredCleanResult
        qs L
        (ShorConcreteCleanState
          qs x data work scratch hxScratch)
        (U3 ;; U4 ;; U5)
        hworkspace345
        ψ2 :=
    LoweredCleanResult.seq
      hworkspace345
      ψ2
      h3
      h45

  have h2345 :
      LoweredCleanResult
        qs L
        (ShorConcreteCleanState
          qs x data work scratch hxScratch)
        (U2 ;; U3 ;; U4 ;; U5)
        hworkspace2345
        ψ1 :=
    LoweredCleanResult.seq
      hworkspace2345
      ψ1
      h2
      h345

  have h12345 :
      LoweredCleanResult
        qs L
        (ShorConcreteCleanState
          qs x data work scratch hxScratch)
        (U1 ;; U2 ;; U3 ;; U4 ;; U5)
        hworkspace12345
        ψ :=
    LoweredCleanResult.seq
      hworkspace12345
      ψ
      h1
      h2345

  simpa [
    U1,
    U2,
    U3,
    U4,
    U5,
    CmodMulInPlaceCore
  ] using h12345

end PhaseProductLowerer

end Shor
