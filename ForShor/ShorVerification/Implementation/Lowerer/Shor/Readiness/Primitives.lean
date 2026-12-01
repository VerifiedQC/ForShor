import ForShor.ShorVerification.Implementation.Shor.Proofs.Readiness.Primitives
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Sequencing

/-!
# `Shor.Proofs.Readiness.Primitives` over an abstract phase-product lowerer

The policy-parameterized declarations of `Shor/Proofs/Readiness/Primitives.lean`, with
`L : PhaseProductLowerer` in place of the policy. Declarations of that file that
do not mention the policy are used from it as they are; its private helpers
that the ported proofs need are repeated here, unchanged.
-/

namespace Shor

namespace PhaseProductLowerer
open Gate
open Classical

theorem WorkspaceFree.clean
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    {L : PhaseProductLowerer}
    {G : Gate}
    (hfree : WorkspaceFree G)
    (hworkspace :
      GateWorkspaceOK L G)
    (ψ : qs.State) :
    GateWorkspaceCleanState
      qs
      L
      G
      hworkspace
      ψ := by
  induction hfree generalizing ψ with
  | id =>
      trivial

  | H q =>
      trivial

  | X q =>
      trivial

  | @seq U V hU hV ihU ihV =>
      change
        GateWorkspaceCleanState
            qs
            L
            U
            hworkspace.1
            ψ
          ∧
        GateWorkspaceCleanState
            qs
            L
            V
            hworkspace.2
            (LowerGateClass.evalL
              (qs := qs)
              (lowerGate
                L
                U
                hworkspace.1)
              ψ)

      exact
        ⟨ihU hworkspace.1 ψ,
          ihV hworkspace.2
            (LowerGateClass.evalL
              (qs := qs)
              (lowerGate
                L
                U
                hworkspace.1)
              ψ)⟩

/-- Every active qubit after growing was already owned by the original
extendable register. -/
private lemma mem_grow_active_owned
    (e : ExtReg)
    (n : ℕ)
    {q : ℕ}
    (hq :
      q ∈ (e.grow n).active.qubits) :
    q ∈ e.ownedQubits := by
  have hq' :
      q ∈
        e.active.qubits ++
          List.take n e.reserve.qubits := by
    simpa [
      ExtReg.grow,
      ExtReg.newBits,
      Reg.append,
      Reg.take
    ] using hq

  rw [ExtReg.ownedQubits, List.mem_append]
  rcases List.mem_append.mp hq' with hqActive | hqNew
  · exact Or.inl hqActive
  · exact Or.inr (List.mem_of_mem_take hqNew)

/-- A reserve remains disjoint from the active portion of a disjoint
register after that register is grown. -/
private lemma reserve_grow_active_disjoint_of_ownedDisjoint
    {x y : ExtReg}
    (hxy :
      ExtReg.OwnedDisjoint x y)
    (n : ℕ) :
    Disjoint x.reserve (y.grow n).active := by
  have hxy' := hxy
  rw [
    ExtReg.OwnedDisjoint,
    List.disjoint_left
  ] at hxy'

  rw [Disjoint, List.disjoint_left]
  intro q hqx hqGrow

  apply hxy'
  · rw [ExtReg.ownedQubits, List.mem_append]
    exact Or.inr hqx
  · exact mem_grow_active_owned y n hqGrow

/-- The reserve remaining after growth is disjoint from the grown active
register. -/
private lemma reserve_drop_grow_active_disjoint_self
    (e : ExtReg)
    (n : ℕ) :
    Disjoint
      (e.reserve.drop n)
      (e.grow n).active := by
  simpa [
    ExtReg.grow,
    ExtReg.remainingReserve
  ] using
    (Disjoint.symm
      (e.grow n).active_reserve_disjoint)

private theorem eval_step3_preserves_lowering_clean
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    (x data work scratch : ExtReg)
    (N flag : ℕ)
    (hxData :
      ExtReg.OwnedDisjoint x data)
    (hxScratch :
      ExtReg.OwnedDisjoint x scratch)
    (hmod :
      ModMulCircuitWorkspaceOK data work)
    (hflagX :
      flag ∉ x.ownedQubits)
    (hstep4 :
      CmpLtNWWorkspace N (data.grow 1) work scratch flag)
    {ψ : qs.State}
    (hclean :
      ShorConcreteCleanState
        qs x data work scratch hxScratch ψ) :
    ShorConcreteCleanState
      qs x data work scratch hxScratch
      (qs.eval
        (step3
          N
          (data.grow 1)
          scratch
          flag)
        ψ) := by
  have hxCarry :
      Disjoint x.reserve (data.grow 1).active :=
    reserve_grow_active_disjoint_of_ownedDisjoint hxData 1

  have hdataCarry :
      Disjoint (data.reserve.drop 1) (data.grow 1).active :=
    reserve_drop_grow_active_disjoint_self data 1

  have hworkCarry :
      Disjoint work.reserve (data.grow 1).active :=
    reserve_active_disjoint_of_ownedDisjoint
      hmod.work_dataCarry_disjoint

  have hcombinedCarry :
      Disjoint
        (exponentScratchCleanReg x scratch hxScratch)
        (data.grow 1).active := by
    rw [Disjoint, List.disjoint_left]
    intro q hqCombined hqCarry
    simp only [
      exponentScratchCleanReg,
      Reg.append,
      ExtReg.ownedReg,
      List.mem_append
    ] at hqCombined
    rcases hqCombined with hqExponent | hqScratch
    · exact
        (not_mem_right_of_mem_left_of_disjoint
          hxCarry hqExponent) hqCarry
    · have hscratchCarry := hstep4.data_scratch_disjoint
      rw [ExtReg.OwnedDisjoint, List.disjoint_left] at hscratchCarry
      exact hscratchCarry
        (List.mem_append_left _ hqCarry)
        (by simpa [ExtReg.ownedQubits] using hqScratch)

  have hflagCombined :
      flag ∉
        (exponentScratchCleanReg x scratch hxScratch).qubits := by
    intro hqCombined
    simp only [
      exponentScratchCleanReg,
      Reg.append,
      ExtReg.ownedReg,
      List.mem_append
    ] at hqCombined
    rcases hqCombined with hqExponent | hqScratch
    · apply hflagX
      rw [ExtReg.ownedQubits, List.mem_append]
      exact Or.inr hqExponent
    · exact hstep4.flag_not_scratch
        (by simpa [ExtReg.ownedQubits] using hqScratch)

  induction hclean with
  | zero =>
      rw [qs.eval_zero]
      exact ThreeRegsCleanState.zero

  | ket b hbasis =>
      rcases hbasis with ⟨hcombined, hdata, hwork⟩
      rcases
          eval_step3_local_ket
            (qs := qs)
            N
            (data.grow 1)
            scratch
            flag
            b
            (by
              intro hq
              apply hstep4.flag_not_data
              have howned :
                  flag ∈ (data.grow 1).ownedQubits :=
                List.mem_append_left _ hq
              simpa [Gate.ExtReg.ownedQubits_grow] using howned) with
        ⟨b', heval, hlocal⟩

      rw [heval]
      apply ThreeRegsCleanState.ket

      · exact
          FreshZero.of_eq_on_bits
            (exponentScratchCleanReg x scratch hxScratch)
            b
            b'
            (by
              intro q hq
              apply hlocal q
              · exact
                  not_mem_right_of_mem_left_of_disjoint
                    hcombinedCarry hq
              · intro hqFlag
                subst q
                exact hflagCombined hq)
            hcombined

      · exact
          FreshZero.of_eq_on_bits
            (data.reserve.drop 1)
            b
            b'
            (by
              intro q hq
              apply hlocal q
              · exact
                  not_mem_right_of_mem_left_of_disjoint
                    hdataCarry hq
              · intro hqFlag
                subst q
                apply hstep4.flag_not_data
                rw [ExtReg.ownedQubits, List.mem_append]
                exact Or.inr hq)
            hdata

      · exact
          FreshZero.of_eq_on_bits
            work.reserve
            b
            b'
            (by
              intro q hq
              apply hlocal q
              · exact
                  not_mem_right_of_mem_left_of_disjoint
                    hworkCarry hq
              · intro hqFlag
                subst q
                apply hstep4.flag_not_work
                rw [ExtReg.ownedQubits, List.mem_append]
                exact Or.inr hq)
            hwork

  | add hψ hφ ihψ ihφ =>
      rw [qs.eval_add]
      exact ThreeRegsCleanState.add ihψ ihφ

  | smul a hψ ihψ =>
      rw [qs.eval_smul]
      exact ThreeRegsCleanState.smul a ihψ
private theorem shorConcreteCleanState_to_constArithmeticCleanState
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    (x data work scratch : ExtReg)
    (hxScratch : x.OwnedDisjoint scratch)
    {ψ : qs.State}
    (hclean :
      ShorConcreteCleanState
        qs x data work scratch hxScratch ψ) :
    CmpGeConstCleanState qs (data.grow 1) scratch ψ := by
  induction hclean with
  | zero => exact CleanClosure.zero
  | ket b hbasis =>
      rcases hbasis with ⟨hcombined, hdata, hwork⟩
      apply CleanClosure.ket
      refine ⟨?_, ?_, ?_⟩
      · unfold ExtReg.FreshFor
        apply FreshZero.of_subset
            ((data.grow 1).newBits 1)
            (data.reserve.drop 1)
            b
        · intro q hq
          simpa [ExtReg.grow, ExtReg.newBits, ExtReg.remainingReserve,
            Reg.take, Reg.drop] using List.mem_of_mem_take hq
        · exact hdata
      · have hscratchZero :
            RegEncoding.toNat scratch.active b = 0 := by
          apply FreshZero.of_subset
              scratch.active
              (exponentScratchCleanReg x scratch hxScratch)
              b
          · intro q hq
            simp only [
              exponentScratchCleanReg,
              Reg.append,
              ExtReg.ownedReg,
              List.mem_append
            ]
            exact Or.inr (Or.inl hq)
          · exact hcombined
        rw [extToInt, ExtReg.toNat, hscratchZero]
        cases scratch.width <;> simp [tcDecodeWidth]
      · unfold ExtReg.FreshFor
        apply FreshZero.of_subset
            (scratch.newBits 1)
            (exponentScratchCleanReg x scratch hxScratch)
            b
        · intro q hq
          simp only [
            exponentScratchCleanReg,
            Reg.append,
            ExtReg.ownedReg,
            List.mem_append
          ]
          exact Or.inr (Or.inr (List.mem_of_mem_take hq))
        · exact hcombined
  | add hψ hφ ihψ ihφ => exact CleanClosure.add ihψ ihφ
  | smul a hψ ihψ => exact CleanClosure.smul a ihψ

theorem lowered_step3_ready_and_clean
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (L : PhaseProductLowerer)
    (hP : L.policy.Admissible)
    (x data work scratch : ExtReg)
    (N flag : ℕ)
    (hxData :
      ExtReg.OwnedDisjoint x data)
    (hxScratch :
      ExtReg.OwnedDisjoint x scratch)
    (hmod :
      ModMulCircuitWorkspaceOK data work)
    (hflagX :
      flag ∉ x.ownedQubits)
    (hstep4 :
      CmpLtNWWorkspace N (data.grow 1) work scratch flag)
    (hworkspace :
      GateWorkspaceOK
        L
        (step3 N (data.grow 1) scratch flag))
    (ψ : qs.State)
    (hclean :
      ShorConcreteCleanState
        qs x data work scratch hxScratch ψ) :
    LoweredCleanResult
      qs
      L
      (ShorConcreteCleanState
        qs x data work scratch hxScratch)
      (step3 N (data.grow 1) scratch flag)
      hworkspace
      ψ := by
  have hcmpClean :
      CmpGeConstCleanState
        qs (data.grow 1) scratch ψ :=
    shorConcreteCleanState_to_constArithmeticCleanState
      x data work scratch hxScratch hclean

  have hgateClean :
      GateWorkspaceCleanState
        qs
        L
        (step3 N (data.grow 1) scratch flag)
        hworkspace
        ψ := by
    change
      CmpGeConstCleanState qs (data.grow 1) scratch ψ ∧
      CSubConstCleanState qs N (data.grow 1) scratch flag
        (LowerGateClass.evalL (qs := qs)
          (lowerCmpGeConst N (data.grow 1) scratch flag hworkspace.1) ψ)
    refine ⟨hcmpClean, ?_⟩
    simpa [CSubConstCleanState, CSubConstCleanBasis] using!
      evalL_lowerCmpGeConst_preserves_clean
        N (data.grow 1) scratch flag hworkspace.1 ψ hcmpClean

  constructor
  · exact hgateClean
  · rw [
      lowerGate_correct
        qs
        L
        hP
        (step3 N (data.grow 1) scratch flag)
        hworkspace
        ψ
        hgateClean
    ]
    exact
      eval_step3_preserves_lowering_clean
        x data work scratch N flag
        hxData hxScratch hmod hflagX hstep4 hclean

end PhaseProductLowerer

end Shor
