import ForShor.ShorVerification.Implementation.Shor.Proofs.Readiness.Init
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Sequencing
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Primitives

/-!
# `Shor.Proofs.Readiness.Init` over an abstract phase-product lowerer

The policy-parameterized declarations of `Shor/Proofs/Readiness/Init.lean`, with
`L : PhaseProductLowerer` in place of the policy. Declarations of that file that
do not mention the policy are used from it as they are; its private helpers
that the ported proofs need are repeated here, unchanged.
-/

namespace Shor

namespace PhaseProductLowerer
open Gate
open Classical

private theorem eval_X_preserves_threeRegsCleanState
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    (q : ℕ)
    (r₁ r₂ r₃ : Reg)
    {ψ : qs.State}
    (h₁q :
      Disjoint r₁ (qubitReg q))
    (h₂q :
      Disjoint r₂ (qubitReg q))
    (h₃q :
      Disjoint r₃ (qubitReg q))
    (hclean :
      ThreeRegsCleanState
        qs r₁ r₂ r₃ ψ) :
    ThreeRegsCleanState
      qs r₁ r₂ r₃
      (qs.eval (Gate.X q) ψ) := by
  induction hclean with
  | zero =>
      rw [qs.eval_zero]
      exact ThreeRegsCleanState.zero

  | ket b h₁ h₂ h₃ =>
      rw [PauliXSemantics.eval_X_ket]

      apply ThreeRegsCleanState.ket

      · unfold FreshZero at h₁ ⊢
        rw [
          RegEncoding.toNat_left_write_right
            r₁
            (qubitReg q)
            h₁q
            b
            (if RegEncoding.bit q b then 0 else 1)
        ]
        exact h₁

      · unfold FreshZero at h₂ ⊢
        rw [
          RegEncoding.toNat_left_write_right
            r₂
            (qubitReg q)
            h₂q
            b
            (if RegEncoding.bit q b then 0 else 1)
        ]
        exact h₂

      · unfold FreshZero at h₃ ⊢
        rw [
          RegEncoding.toNat_left_write_right
            r₃
            (qubitReg q)
            h₃q
            b
            (if RegEncoding.bit q b then 0 else 1)
        ]
        exact h₃

  | add hψ hφ ihψ ihφ =>
      rw [qs.eval_add]
      exact ThreeRegsCleanState.add ihψ ihφ

  | smul a hψ ihψ =>
      rw [qs.eval_smul]
      exact ThreeRegsCleanState.smul a ihψ

theorem lowered_H_reg_ready_and_full_clean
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
        (H_reg x.active))
    (ψ : qs.State)
    (hclean :
      ShorLoweringCleanState
        qs x data work ψ) :
    LoweredCleanResult
      qs
      L
      (ShorLoweringCleanState
        qs x data work)
      (H_reg x.active)
      hworkspace
      ψ := by
  have hgateClean :
      GateWorkspaceCleanState
        qs
        L
        (H_reg x.active)
        hworkspace
        ψ :=
    WorkspaceFree.clean (workspaceFree_H_reg x.active)
      hworkspace ψ

  have hxReserve :
      Disjoint x.reserve x.active :=
    Disjoint.symm
      x.active_reserve_disjoint

  have hdataReserve :
      Disjoint (data.reserve.drop 1) x.active :=
    reserve_drop_active_disjoint_of_ownedDisjoint
      (ownedDisjoint_symm hxData)
      1

  have hworkReserve :
      Disjoint work.reserve x.active :=
    reserve_active_disjoint_of_ownedDisjoint
      (ownedDisjoint_symm hxWork)

  constructor

  · exact hgateClean

  · rw [
      lowerGate_correct
        qs
        L
        hP
        (H_reg x.active)
        hworkspace
        ψ
        hgateClean
    ]

    exact
      eval_H_reg_preserves_threeRegsCleanState
        x.active
        x.reserve
        (data.reserve.drop 1)
        work.reserve
        hxReserve
        hdataReserve
        hworkReserve
        hclean

private theorem eval_initY1_preserves_fullShorWorkspaceCleanState
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    (x data work : ExtReg)
    (hxData :
      ExtReg.OwnedDisjoint x data)
    (hmod :
      ModMulCircuitWorkspaceOK data work)
    {ψ : qs.State}
    (hclean :
      ShorLoweringCleanState
        qs x data work ψ) :
    ShorLoweringCleanState
      qs x data work
      (qs.eval (initY1 data.active) ψ) := by
  cases hqubits : data.active.qubits with
  | nil =>
      have hgate :
          initY1 data.active = Gate.id := by
        simp [initY1, hqubits]

      rw [hgate, qs.eval_id]
      exact hclean

  | cons q qubits =>
      have hgate :
          initY1 data.active = Gate.X q := by
        simp [initY1, hqubits]

      have hqActive :
          q ∈ data.active.qubits := by
        simp [hqubits]

      have hxReserveData :
          Disjoint x.reserve data.active :=
        reserve_active_disjoint_of_ownedDisjoint
          hxData

      have hdataReserveData :
          Disjoint (data.reserve.drop 1) data.active :=
        reserve_drop_active_disjoint_self data 1

      have hworkDataOwned :
          ExtReg.OwnedDisjoint work data :=
        ownedDisjoint_symm hmod.2.2

      have hworkReserveData :
          Disjoint work.reserve data.active :=
        reserve_active_disjoint_of_ownedDisjoint
          hworkDataOwned

      have hxQubit :
          Disjoint x.reserve (qubitReg q) :=
        disjoint_qubitReg_of_mem_right
          hxReserveData
          hqActive

      have hdataQubit :
          Disjoint (data.reserve.drop 1) (qubitReg q) :=
        disjoint_qubitReg_of_mem_right
          hdataReserveData
          hqActive

      have hworkQubit :
          Disjoint work.reserve (qubitReg q) :=
        disjoint_qubitReg_of_mem_right
          hworkReserveData
          hqActive

      rw [hgate]

      exact
        eval_X_preserves_threeRegsCleanState
          q
          x.reserve
          (data.reserve.drop 1)
          work.reserve
          hxQubit
          hdataQubit
          hworkQubit
          hclean

theorem lowered_initY1_ready_and_full_clean
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (L : PhaseProductLowerer)
    (hP : L.policy.Admissible)
    (x data work : ExtReg)
    (hxData :
      ExtReg.OwnedDisjoint x data)
    (hmod :
      ModMulCircuitWorkspaceOK data work)
    (hworkspace :
      GateWorkspaceOK
        L
        (initY1 data.active))
    (ψ : qs.State)
    (hclean :
      ShorLoweringCleanState
        qs x data work ψ) :
    LoweredCleanResult
      qs
      L
      (ShorLoweringCleanState
        qs x data work)
      (initY1 data.active)
      hworkspace
      ψ := by
  have hgateClean :
      GateWorkspaceCleanState
        qs
        L
        (initY1 data.active)
        hworkspace
        ψ :=
    WorkspaceFree.clean (workspaceFree_initY1 data.active)
      hworkspace ψ

  constructor

  · exact hgateClean

  · rw [
      lowerGate_correct
        qs
        L
        hP
        (initY1 data.active)
        hworkspace
        ψ
        hgateClean
    ]

    exact
      eval_initY1_preserves_fullShorWorkspaceCleanState
        x
        data
        work
        hxData
        hmod
        hclean

end PhaseProductLowerer

end Shor
