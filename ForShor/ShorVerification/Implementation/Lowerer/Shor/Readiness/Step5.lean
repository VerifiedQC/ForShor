import ForShor.ShorVerification.Implementation.Shor.Proofs.Readiness.Step5
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Sequencing
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Primitives
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Init
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Step1

/-!
# `Shor.Proofs.Readiness.Step5` over an abstract phase-product lowerer

The policy-parameterized declarations of `Shor/Proofs/Readiness/Step5.lean`, with
`L : PhaseProductLowerer` in place of the policy. Declarations of that file that
do not mention the policy are used from it as they are; its private helpers
that the ported proofs need are repeated here, unchanged.
-/

namespace Shor

namespace PhaseProductLowerer
open Gate
open Classical

private theorem LoweredCleanResult.adj
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    {L : PhaseProductLowerer}
    (hP : L.policy.Admissible)
    {P : qs.State → Prop}
    {U : Gate}
    {hworkspace :
      GateWorkspaceOK L U}
    {ψ : qs.State}
    (hpost :
      P (qs.eval (†U) ψ))
    (hforward :
      LoweredCleanResult
        qs
        L
        P
        U
        hworkspace
        (qs.eval (†U) ψ)) :
    LoweredCleanResult
      qs
      L
      P
      (†U)
      hworkspace
      ψ := by
  have hadjClean :
      GateWorkspaceCleanState
        qs
        L
        (†U)
        hworkspace
        ψ := by
    change
      GateWorkspaceCleanState
        qs
        L
        U
        hworkspace
        (qs.eval (†U) ψ)

    exact hforward.1

  constructor
  · exact hadjClean

  · rw [
      lowerGate_correct
        qs
        L
        hP
        (†U)
        hworkspace
        ψ
        hadjClean
    ]

    exact hpost

private def step5Forward
    (k5val N ctrl : ℕ)
    (data work : ExtReg)
    (hmod :
      ModMulCircuitWorkspaceOK data work) :
    Gate :=
  let φ : Angle :=
    (2 *
      ((k5val % N : ℕ) : ℚ)) /
    (N : ℚ)

  H_reg work.active ;;
  Gate.CPhaseProdUsing
    ctrl
    φ
    (data.grow 1).active
    work.active
    hmod.step5Workspace ;;
  IQFT hmod.step5Workspace.zExt

private theorem step5_eq_adj_step5Forward
    {Basis : Type u}
    [RegEncoding Basis]
    (k5val N ctrl : ℕ)
    (data work : ExtReg)
    (hmod :
      ModMulCircuitWorkspaceOK data work) :
    step5
        k5val N ctrl data work hmod
      =
    †(step5Forward
        k5val N ctrl data work hmod) := by
  rfl

private theorem
    threeRegsCleanState_to_grownRecursiveWorkspaceCleanState_of_subset
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    {r₁ r₂ r₃ : Reg}
    {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z)
    (hxReserve :
      ∀ q,
        q ∈ ws.xExt.reserve.qubits →
        q ∈ r₂.qubits)
    (hzReserve :
      ∀ q,
        q ∈ ws.zExt.reserve.qubits →
        q ∈ r₃.qubits)
    {ψ : qs.State}
    (hclean :
      ThreeRegsCleanState
        qs r₁ r₂ r₃ ψ) :
    RecursiveWorkspaceCleanState
      qs
      (ws.xExt.grow 1)
      (ws.zExt.grow 1)
      ψ := by
  induction hclean with
  | zero =>
      exact CleanClosure.zero

  | ket b h₁ h₂ h₃ =>
      have hxZero :
          FreshZero ws.xExt.reserve b :=
        FreshZero.of_subset
          ws.xExt.reserve
          r₂
          b
          hxReserve
          h₂

      have hzZero :
          FreshZero ws.zExt.reserve b :=
        FreshZero.of_subset
          ws.zExt.reserve
          r₃
          b
          hzReserve
          h₃

      exact
        CleanClosure.ket
          b
          ⟨
            freshFor_grow_capacity_of_freshZero_reserve
              ws.xExt 1 b hxZero,
            freshFor_grow_capacity_of_freshZero_reserve
              ws.zExt 1 b hzZero
          ⟩

  | add hψ hφ ihψ ihφ =>
      exact CleanClosure.add ihψ ihφ

  | smul a hψ ihψ =>
      exact CleanClosure.smul a ihψ

private theorem
    gateWorkspaceCleanState_CPhaseProdUsing_of_threeRegsClean_of_subset
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    {L : PhaseProductLowerer}
    {r₁ r₂ r₃ : Reg}
    {x z : Reg}
    (ctrl : ℕ)
    (φ : Angle)
    (ws : Gate.PhaseProdWorkspace x z)
    (hxReserve :
      ∀ q,
        q ∈ ws.xExt.reserve.qubits →
        q ∈ r₂.qubits)
    (hzReserve :
      ∀ q,
        q ∈ ws.zExt.reserve.qubits →
        q ∈ r₃.qubits)
    (hworkspace :
      GateWorkspaceOK
        L
        (Gate.CPhaseProdUsing
          ctrl φ x z ws))
    (ψ : qs.State)
    (hclean :
      ThreeRegsCleanState
        qs r₁ r₂ r₃ ψ) :
    GateWorkspaceCleanState
      qs
      L
      (Gate.CPhaseProdUsing
        ctrl φ x z ws)
      hworkspace
      ψ := by
  have hrecursive :
      RecursiveWorkspaceCleanState
        qs
        (ws.xExt.grow 1)
        (ws.zExt.grow 1)
        ψ :=
    threeRegsCleanState_to_grownRecursiveWorkspaceCleanState_of_subset
      ws
      hxReserve
      hzReserve
      hclean

  simpa [
    Gate.CPhaseProdUsing,
    GateWorkspaceCleanState,
    lowerGate,
    LowerGateClass.evalL_zeroExtend,
    ExtensionSemantics.eval_zeroExtend
  ] using hrecursive

private theorem
    eval_CPhaseProdUsing_preserves_threeRegsCleanState_of_subset
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    {r₁ r₂ r₃ : Reg}
    (ctrl : ℕ)
    (φ : Angle)
    {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z)
    (hxReserve :
      ∀ q,
        q ∈ ws.xExt.reserve.qubits →
        q ∈ r₂.qubits)
    (hzReserve :
      ∀ q,
        q ∈ ws.zExt.reserve.qubits →
        q ∈ r₃.qubits)
    {ψ : qs.State}
    (hclean :
      ThreeRegsCleanState
        qs r₁ r₂ r₃ ψ) :
    ThreeRegsCleanState
      qs r₁ r₂ r₃
      (qs.eval
        (Gate.CPhaseProdUsing
          ctrl φ x z ws)
        ψ) := by
  induction hclean with
  | zero =>
      rw [qs.eval_zero]
      exact ThreeRegsCleanState.zero

  | ket b h₁ h₂ h₃ =>
      have hxZero :
          FreshZero ws.xExt.reserve b :=
        FreshZero.of_subset
          ws.xExt.reserve
          r₂
          b
          hxReserve
          h₂

      have hzZero :
          FreshZero ws.zExt.reserve b :=
        FreshZero.of_subset
          ws.zExt.reserve
          r₃
          b
          hzReserve
          h₃

      have hwsClean :
          ws.Clean b := by
        constructor
        · exact
            freshFor_of_freshZero_reserve
              ws.xExt 1 b hxZero

        · exact
            freshFor_of_freshZero_reserve
              ws.zExt 1 b hzZero

      rw [
        GateSemanticsFacts.eval_CPhaseProdUsing_ket
          qs ctrl φ x z ws b hwsClean
      ]

      exact
        ThreeRegsCleanState.smul
          _
          (ThreeRegsCleanState.ket
            b h₁ h₂ h₃)

  | add hψ hφ ihψ ihφ =>
      rw [qs.eval_add]
      exact ThreeRegsCleanState.add ihψ ihφ

  | smul a hψ ihψ =>
      rw [qs.eval_smul]
      exact ThreeRegsCleanState.smul a ihψ

private theorem lowered_step5Forward_ready_and_full_clean
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (L : PhaseProductLowerer)
    (hP : L.policy.Admissible)
    (x data work : ExtReg)
    (k5val N ctrl : ℕ)
    (_hxData :
      ExtReg.OwnedDisjoint x data)
    (hxWork :
      ExtReg.OwnedDisjoint x work)
    (hmod :
      ModMulCircuitWorkspaceOK data work)
    (hworkspace :
      GateWorkspaceOK
        L
        (step5Forward
          k5val N ctrl data work hmod))
    (ψ : qs.State)
    (hclean :
      ShorLoweringCleanState
        qs x data work ψ) :
    LoweredCleanResult
      qs
      L
      (ShorLoweringCleanState
        qs x data work)
      (step5Forward
        k5val N ctrl data work hmod)
      hworkspace
      ψ := by
  let φ : Angle :=
    (2 *
      ((k5val % N : ℕ) : ℚ)) /
    (N : ℚ)

  let U1 : Gate :=
    H_reg work.active

  let U2 : Gate :=
    Gate.CPhaseProdUsing
      ctrl
      φ
      (data.grow 1).active
      work.active
      hmod.step5Workspace

  let U3 : Gate :=
    IQFT hmod.step5Workspace.zExt

  change
    GateWorkspaceOK L U1
      ∧
    GateWorkspaceOK L U2
      ∧
    GateWorkspaceOK L U3
    at hworkspace

  change
    LoweredCleanResult
      qs
      L
      (ShorLoweringCleanState
        qs x data work)
      (U1 ;; U2 ;; U3)
      hworkspace
      ψ

  have hxWorkActive :
      Disjoint x.reserve work.active :=
    reserve_active_disjoint_of_ownedDisjoint
      hxWork

  have hdataWorkActive :
      Disjoint (data.reserve.drop 1) work.active :=
    reserve_drop_active_disjoint_of_ownedDisjoint
      hmod.2.2
      1

  have hworkWorkActive :
      Disjoint work.reserve work.active :=
    Disjoint.symm
      work.active_reserve_disjoint

  have hDataGrowReserve :
      ∀ q,
        q ∈ (data.grow 1).reserve.qubits →
        q ∈ data.reserve.qubits := by
    intro q hq
    have hqTail :
        q ∈ data.reserve.qubits.tail := by
      simpa [
        ExtReg.grow,
        ExtReg.remainingReserve,
        Reg.drop
      ] using hq
    exact List.tail_subset data.reserve.qubits hqTail

  have hStep5XReserve :
      ∀ q,
        q ∈ hmod.step5Workspace.xExt.reserve.qubits →
        q ∈ (data.reserve.drop 1).qubits := by
    intro q hq
    simpa [
      ModMulCircuitWorkspaceOK.step5Workspace,
      Gate.PhaseProdWorkspace.ofExtRegs,
      Gate.PhaseProdWorkspace.xExt,
      ExtReg.withReserve
    ] using! hq

  have hStep5ZReserve :
      ∀ q,
        q ∈ hmod.step5Workspace.zExt.reserve.qubits →
        q ∈ work.reserve.qubits := by
    intro q hq
    simpa [
      ModMulCircuitWorkspaceOK.step5Workspace,
      Gate.PhaseProdWorkspace.ofExtRegs,
      Gate.PhaseProdWorkspace.zExt,
      ExtReg.withReserve
    ] using hq

  /- Hadamard stage. -/

  have hU1Clean :
      GateWorkspaceCleanState
        qs
        L
        U1
        hworkspace.1
        ψ := by
    exact
      WorkspaceFree.clean (workspaceFree_H_reg work.active)
        hworkspace.1
        ψ

  let ψ1 : qs.State :=
    LowerGateClass.evalL
      (qs := qs)
      (lowerGate
        L
        U1
        hworkspace.1)
      ψ

  have hψ1 :
      ShorLoweringCleanState
        qs x data work ψ1 := by
    dsimp only [ψ1]

    rw [
      lowerGate_correct
        qs
        L
        hP
        U1
        hworkspace.1
        ψ
        hU1Clean
    ]

    simpa only [U1] using
      eval_H_reg_preserves_threeRegsCleanState
        work.active
        x.reserve
        (data.reserve.drop 1)
        work.reserve
        hxWorkActive
        hdataWorkActive
        hworkWorkActive
        hclean

  have hU1 :
      LoweredCleanResult
        qs
        L
        (ShorLoweringCleanState
          qs x data work)
        U1
        hworkspace.1
        ψ :=
    ⟨hU1Clean, hψ1⟩

  /- Controlled phase-product stage. -/

  have hU2Clean :
      GateWorkspaceCleanState
        qs
        L
        U2
        hworkspace.2.1
        ψ1 := by
    exact
      gateWorkspaceCleanState_CPhaseProdUsing_of_threeRegsClean_of_subset
        ctrl
        φ
        hmod.step5Workspace
        hStep5XReserve
        hStep5ZReserve
        hworkspace.2.1
        ψ1
        hψ1

  let ψ2 : qs.State :=
    LowerGateClass.evalL
      (qs := qs)
      (lowerGate
        L
        U2
        hworkspace.2.1)
      ψ1

  have hψ2 :
      ShorLoweringCleanState
        qs x data work ψ2 := by
    dsimp only [ψ2]

    rw [
      lowerGate_correct
        qs
        L
        hP
        U2
        hworkspace.2.1
        ψ1
        hU2Clean
    ]

    simpa only [U2] using
      eval_CPhaseProdUsing_preserves_threeRegsCleanState_of_subset
        ctrl
        φ
        hmod.step5Workspace
        hStep5XReserve
        hStep5ZReserve
        hψ1

  have hU2 :
      LoweredCleanResult
        qs
        L
        (ShorLoweringCleanState
          qs x data work)
        U2
        hworkspace.2.1
        ψ1 :=
    ⟨hU2Clean, hψ2⟩

  /- Inverse-QFT stage. -/

  have hzExtActive :
      hmod.step5Workspace.zExt.active =
        work.active := by
    rfl

  have hxZExt :
      Disjoint
        x.reserve
        hmod.step5Workspace.zExt.active := by
    simpa only [hzExtActive] using hxWorkActive

  have hdataZExt :
      Disjoint
        (data.reserve.drop 1)
        hmod.step5Workspace.zExt.active := by
    simpa only [hzExtActive] using hdataWorkActive

  have hworkZExt :
      Disjoint
        work.reserve
        hmod.step5Workspace.zExt.active := by
    simpa only [hzExtActive] using hworkWorkActive

  have hHighU3 :
      ShorLoweringCleanState
        qs x data work
        (qs.eval U3 ψ2) := by
    simpa only [U3] using
      eval_IQFT_preserves_threeRegsCleanState
        hmod.step5Workspace.zExt
        x.reserve
        (data.reserve.drop 1)
        work.reserve
        hxZExt
        hdataZExt
        hworkZExt
        hψ2

  have hzReserve :
      hmod.step5Workspace.zExt.reserve =
        work.reserve := by
    rfl

  have hQFTLocal :
      QFTWorkspaceCleanState
        qs
        (qftXWork
          L
          hmod.step5Workspace.zExt)
        (qftZWork
          L
          hmod.step5Workspace.zExt)
        (qs.eval U3 ψ2) := by
    exact
      threeRegsCleanState_to_QFTWorkspaceCleanState
        L
        hmod.step5Workspace.zExt
        hzReserve
        hHighU3

  have hU3Clean :
      GateWorkspaceCleanState
        qs
        L
        U3
        hworkspace.2.2
        ψ2 := by
    simpa [
      U3,
      IQFT,
      GateWorkspaceCleanState
    ] using hQFTLocal

  have hU3 :
      LoweredCleanResult
        qs
        L
        (ShorLoweringCleanState
          qs x data work)
        U3
        hworkspace.2.2
        ψ2 := by
    constructor
    · exact hU3Clean

    · rw [
        lowerGate_correct
          qs
          L
          hP
          U3
          hworkspace.2.2
          ψ2
          hU3Clean
      ]

      exact hHighU3

  have hU23 :
      LoweredCleanResult
        qs
        L
        (ShorLoweringCleanState
          qs x data work)
        (U2 ;; U3)
        hworkspace.2
        ψ1 := by
    apply
      LoweredCleanResult.seq
        hworkspace.2
        ψ1
        hU2

    simpa only [ψ2] using hU3

  have hworkspace123 :
      GateWorkspaceOK L (U1 ;; U2 ;; U3) := by
    exact hworkspace

  apply
    LoweredCleanResult.seq
      hworkspace123
      ψ
      hU1

  simpa only [ψ1] using hU23

private theorem qeval_injective
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsCore qs]
    (U : Gate) :
    Function.Injective (qs.eval U) := by
  intro ψ φ h

  have h' :=
    congrArg (qs.eval (†U)) h

  simpa only [qs.eval_adj_apply] using h'

private theorem eval_adj_seq_eq
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsCore qs]
    (U V : Gate)
    (ψ : qs.State) :
    qs.eval (†(U ;; V)) ψ
      =
    qs.eval (†U)
      (qs.eval (†V) ψ) := by
  apply qeval_injective qs (U ;; V)

  calc
    qs.eval
        (U ;; V)
        (qs.eval (†(U ;; V)) ψ)
        =
      ψ := by
        exact qs.eval_apply_adj (U ;; V) ψ

    _ =
      qs.eval
        (U ;; V)
        (qs.eval (†U)
          (qs.eval (†V) ψ)) := by
        rw [
          qs.eval_seq,
          qs.eval_apply_adj,
          qs.eval_apply_adj
        ]

private theorem eval_adj_adj_eq
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsCore qs]
    (U : Gate)
    (ψ : qs.State) :
    qs.eval (†(†U)) ψ =
      qs.eval U ψ := by
  apply qeval_injective qs (†U)

  calc
    qs.eval
        (†U)
        (qs.eval (†(†U)) ψ)
        =
      ψ := by
        exact qs.eval_apply_adj (†U) ψ

    _ =
      qs.eval
        (†U)
        (qs.eval U ψ) := by
        symm
        exact qs.eval_adj_apply U ψ

private theorem eval_step5_QFT_preserves_full_clean
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    (x data work : ExtReg)
    (hxWork :
      ExtReg.OwnedDisjoint x work)
    (hmod :
      ModMulCircuitWorkspaceOK data work)
    (ψ : qs.State)
    (hclean :
      ShorLoweringCleanState
        qs x data work ψ) :
    ShorLoweringCleanState
      qs x data work
      (qs.eval
        (Gate.QFT hmod.step5Workspace.zExt)
        ψ) := by
  have hxWorkActive :
      Disjoint x.reserve work.active :=
    reserve_active_disjoint_of_ownedDisjoint
      hxWork

  have hdataWorkActive :
      Disjoint (data.reserve.drop 1) work.active :=
    reserve_drop_active_disjoint_of_ownedDisjoint
      hmod.2.2
      1

  have hworkWorkActive :
      Disjoint work.reserve work.active :=
    Disjoint.symm
      work.active_reserve_disjoint

  have hzActive :
      hmod.step5Workspace.zExt.active =
        work.active := by
    rfl

  have hxZActive :
      Disjoint
        x.reserve
        hmod.step5Workspace.zExt.active := by
    simpa only [hzActive] using hxWorkActive

  have hdataZActive :
      Disjoint
        (data.reserve.drop 1)
        hmod.step5Workspace.zExt.active := by
    simpa only [hzActive] using hdataWorkActive

  have hworkZActive :
      Disjoint
        work.reserve
        hmod.step5Workspace.zExt.active := by
    simpa only [hzActive] using hworkWorkActive

  induction hclean with
  | zero =>
      rw [qs.eval_zero]
      exact ThreeRegsCleanState.zero

  | ket b hx hdata hwork =>
      classical

      rw [QFTSemantics.eval_QFT_ket]
      apply ThreeRegsCleanState.smul

      let f :
          Fin
              (2 ^
                hmod.step5Workspace.zExt.width) →
            qs.State :=
        fun y =>
          qftPhase
              (2 ^
                hmod.step5Workspace.zExt.width)
              (ExtReg.toNat
                hmod.step5Workspace.zExt
                b)
              y.1
            •
          qs.ket
            (RegEncoding.writeNat
              hmod.step5Workspace.zExt.active
              y.1
              b)

      have hterm :
          ∀ y :
              Fin
                (2 ^
                  hmod.step5Workspace.zExt.width),
            ThreeRegsCleanState
              qs
              x.reserve
              (data.reserve.drop 1)
              work.reserve
              (f y) := by
        intro y

        apply ThreeRegsCleanState.smul
        apply ThreeRegsCleanState.ket

        · unfold FreshZero at hx ⊢
          rw [
            RegEncoding.toNat_left_write_right
              x.reserve
              hmod.step5Workspace.zExt.active
              hxZActive
              b
              y.1
          ]
          exact hx

        · unfold FreshZero at hdata ⊢
          rw [
            RegEncoding.toNat_left_write_right
              (data.reserve.drop 1)
              hmod.step5Workspace.zExt.active
              hdataZActive
              b
              y.1
          ]
          exact hdata

        · unfold FreshZero at hwork ⊢
          rw [
            RegEncoding.toNat_left_write_right
              work.reserve
              hmod.step5Workspace.zExt.active
              hworkZActive
              b
              y.1
          ]
          exact hwork

      have hsum :
          ∀ s :
              Finset
                (Fin
                  (2 ^
                    hmod.step5Workspace.zExt.width)),
            ThreeRegsCleanState
              qs
              x.reserve
              (data.reserve.drop 1)
              work.reserve
              (∑ y ∈ s, f y) := by
        intro s

        induction s using Finset.induction_on with
        | empty =>
            simpa using
              (ThreeRegsCleanState.zero :
                ThreeRegsCleanState
                  qs
                  x.reserve
                  (data.reserve.drop 1)
                  work.reserve
                  0)

        | @insert y s hy ih =>
            rw [Finset.sum_insert hy]
            exact
              ThreeRegsCleanState.add
                (hterm y)
                ih

      simpa [f] using hsum Finset.univ

  | add hψ hφ ihψ ihφ =>
      rw [qs.eval_add]
      exact
        ThreeRegsCleanState.add
          ihψ
          ihφ

  | smul a hψ ihψ =>
      rw [qs.eval_smul]
      exact
        ThreeRegsCleanState.smul
          a
          ihψ

private theorem eval_H_involutive_ket
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    (q : ℕ)
    (b : qs.Basis) :
    qs.eval (Gate.H q)
        (qs.eval (Gate.H q) (qs.ket b))
      =
    qs.ket b := by
  let r : Reg :=
    qubitReg q

  let a : ℂ :=
    (1 / Real.sqrt (2 : ℝ) : ℂ)

  let b0 : qs.Basis :=
    RegEncoding.writeNat r 0 b

  let b1 : qs.Basis :=
    RegEncoding.writeNat r 1 b

  have hnlt :
      RegEncoding.toNat r b < 2 := by
    have h :=
      RegEncoding.toNat_lt_ASize r b

    simpa [r, ASize] using h

  have hn :
      RegEncoding.toNat r b = 0
        ∨
      RegEncoding.toNat r b = 1 := by
    omega

  have hb0 :
      RegEncoding.bit q b0 = false := by
    dsimp only [b0, r]

    simp

  have hb1 :
      RegEncoding.bit q b1 = true := by
    dsimp only [b1, r]

    simp

  have h00 :
      RegEncoding.writeNat r 0 b0 = b0 := by
    dsimp only [b0]

    exact
      writeNat_writeNat_same
        r 0 0 b

  have h01 :
      RegEncoding.writeNat r 1 b0 = b1 := by
    dsimp only [b0, b1]

    exact
      writeNat_writeNat_same
        r 1 0 b

  have h10 :
      RegEncoding.writeNat r 0 b1 = b0 := by
    dsimp only [b0, b1]

    exact
      writeNat_writeNat_same
        r 0 1 b

  have h11 :
      RegEncoding.writeNat r 1 b1 = b1 := by
    dsimp only [b1]

    exact
      writeNat_writeNat_same
        r 1 1 b

  rw [
    HadamardSemantics.eval_H_ket,
    qs.eval_smul,
    qs.eval_add,
    qs.eval_smul,
    HadamardSemantics.eval_H_ket,
    HadamardSemantics.eval_H_ket
  ]

  change
    a •
      (
        a •
          (
            qs.ket
              (RegEncoding.writeNat r 0 b0)
              +
            (if RegEncoding.bit q b0
             then (-1 : ℂ)
             else 1) •
              qs.ket
                (RegEncoding.writeNat r 1 b0)
          )
          +
        (if RegEncoding.bit q b
         then (-1 : ℂ)
         else 1) •
          (
            a •
              (
                qs.ket
                  (RegEncoding.writeNat r 0 b1)
                  +
                (if RegEncoding.bit q b1
                 then (-1 : ℂ)
                 else 1) •
                  qs.ket
                    (RegEncoding.writeNat r 1 b1)
              )
          )
      )
      =
    qs.ket b

  rw [h00, h01, h10, h11, hb0, hb1]
  simp only [ite_true, neg_one_smul]

  rcases hn with hn | hn
  · have hb :
        RegEncoding.bit q b = false := by
      rw [
        bit_eq_testBit_toNat_qubitReg
          q b,
        hn
      ]
      decide

    have hbEq :
        b0 = b := by
      dsimp only [b0]
      simpa [hn] using
        (RegEncoding.writeNat_toNat r b)

    simpa [
      a,
      hb,
      hbEq,
      sub_eq_add_neg,
      add_assoc,
      add_comm,
      add_left_comm
    ] using
      hadamard_plus_identity
        a
        hadamard_scale_sq
        (qs.ket b0)
        (qs.ket b1)

  · have hb :
        RegEncoding.bit q b = true := by
      rw [
        bit_eq_testBit_toNat_qubitReg
          q b,
        hn
      ]
      decide

    have hbEq :
        b1 = b := by
      dsimp only [b1]
      simpa [hn] using
        (RegEncoding.writeNat_toNat r b)

    simpa [
      a,
      hb,
      hbEq,
      sub_eq_add_neg,
      add_assoc,
      add_comm,
      add_left_comm
    ] using
      hadamard_minus_identity
        a
        hadamard_scale_sq
        (qs.ket b0)
        (qs.ket b1)

private theorem eval_H_involutive
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    (q : ℕ)
    (ψ : qs.State) :
    qs.eval (Gate.H q)
        (qs.eval (Gate.H q) ψ)
      =
    ψ := by
  refine
    qs.state_induction
      (P := fun φ =>
        qs.eval (Gate.H q)
            (qs.eval (Gate.H q) φ)
          =
        φ)
      ?_
      ?_
      ?_
      ?_
      ψ

  · rw [qs.eval_zero, qs.eval_zero]

  · intro ψ₁ ψ₂ hψ₁ hψ₂
    calc
      qs.eval (Gate.H q)
          (qs.eval (Gate.H q) (ψ₁ + ψ₂))
          =
        qs.eval (Gate.H q)
          (qs.eval (Gate.H q) ψ₁ +
           qs.eval (Gate.H q) ψ₂) := by
          rw [qs.eval_add]
      _ =
        qs.eval (Gate.H q)
            (qs.eval (Gate.H q) ψ₁)
          +
        qs.eval (Gate.H q)
            (qs.eval (Gate.H q) ψ₂) := by
          rw [qs.eval_add]
      _ = ψ₁ + ψ₂ := by
          rw [hψ₁, hψ₂]

  · intro a ψ hψ
    calc
      qs.eval (Gate.H q)
          (qs.eval (Gate.H q) (a • ψ))
          =
        qs.eval (Gate.H q)
          (a • qs.eval (Gate.H q) ψ) := by
          rw [qs.eval_smul]
      _ =
        a •
          qs.eval (Gate.H q)
            (qs.eval (Gate.H q) ψ) := by
          rw [qs.eval_smul]
      _ = a • ψ := by
          rw [hψ]

  · intro b
    exact
      eval_H_involutive_ket
        qs q b

private theorem eval_adj_H_eq_eval_H
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    (q : ℕ)
    (ψ : qs.State) :
    qs.eval (†(Gate.H q)) ψ
      =
    qs.eval (Gate.H q) ψ := by
  apply qeval_injective qs (Gate.H q)

  rw [
    qs.eval_apply_adj,
    eval_H_involutive
  ]

private theorem eval_H_preserves_threeRegsCleanState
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
      (qs.eval (Gate.H q) ψ) := by
  induction hclean with
  | zero =>
      rw [qs.eval_zero]
      exact ThreeRegsCleanState.zero

  | ket b h₁ h₂ h₃ =>
      rw [HadamardSemantics.eval_H_ket]

      apply ThreeRegsCleanState.smul
      apply ThreeRegsCleanState.add

      · apply ThreeRegsCleanState.ket

        · unfold FreshZero at h₁ ⊢
          rw [
            RegEncoding.toNat_left_write_right
              r₁
              (qubitReg q)
              h₁q
              b
              0
          ]
          exact h₁

        · unfold FreshZero at h₂ ⊢
          rw [
            RegEncoding.toNat_left_write_right
              r₂
              (qubitReg q)
              h₂q
              b
              0
          ]
          exact h₂

        · unfold FreshZero at h₃ ⊢
          rw [
            RegEncoding.toNat_left_write_right
              r₃
              (qubitReg q)
              h₃q
              b
              0
          ]
          exact h₃

      · apply ThreeRegsCleanState.smul
        apply ThreeRegsCleanState.ket

        · unfold FreshZero at h₁ ⊢
          rw [
            RegEncoding.toNat_left_write_right
              r₁
              (qubitReg q)
              h₁q
              b
              1
          ]
          exact h₁

        · unfold FreshZero at h₂ ⊢
          rw [
            RegEncoding.toNat_left_write_right
              r₂
              (qubitReg q)
              h₂q
              b
              1
          ]
          exact h₂

        · unfold FreshZero at h₃ ⊢
          rw [
            RegEncoding.toNat_left_write_right
              r₃
              (qubitReg q)
              h₃q
              b
              1
          ]
          exact h₃

  | add hψ hφ ihψ ihφ =>
      rw [qs.eval_add]
      exact
        ThreeRegsCleanState.add
          ihψ
          ihφ

  | smul a hψ ihψ =>
      rw [qs.eval_smul]
      exact
        ThreeRegsCleanState.smul
          a
          ihψ

private theorem eval_adj_H_preserves_threeRegsCleanState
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
      (qs.eval (†(Gate.H q)) ψ) := by
  rw [eval_adj_H_eq_eval_H]

  exact
    eval_H_preserves_threeRegsCleanState
      q
      r₁
      r₂
      r₃
      h₁q
      h₂q
      h₃q
      hclean

private theorem
    eval_adj_hadamardFold_preserves_threeRegsCleanState
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    (qubits : List ℕ)
    (acc : Gate)
    (r₁ r₂ r₃ : Reg)
    (hqubits :
      ∀ q,
        q ∈ qubits →
        Disjoint r₁ (qubitReg q)
          ∧
        Disjoint r₂ (qubitReg q)
          ∧
        Disjoint r₃ (qubitReg q))
    (hacc :
      ∀ φ : qs.State,
        ThreeRegsCleanState
            qs r₁ r₂ r₃ φ →
        ThreeRegsCleanState
          qs r₁ r₂ r₃
          (qs.eval (†acc) φ))
    (ψ : qs.State)
    (hclean :
      ThreeRegsCleanState
        qs r₁ r₂ r₃ ψ) :
    ThreeRegsCleanState
      qs r₁ r₂ r₃
      (qs.eval
        (†(qubits.foldl
          (fun acc q =>
            (Gate.H q) ;; acc)
          acc))
        ψ) := by
  induction qubits generalizing acc ψ with
  | nil =>
      simpa using hacc ψ hclean

  | cons q qubits ih =>
      simp only [List.foldl]

      apply ih
      · intro p hp
        exact hqubits p (by simp [hp])

      · intro φ hφ

        rw [eval_adj_seq_eq]

        have hAfterAcc :
            ThreeRegsCleanState
              qs r₁ r₂ r₃
              (qs.eval (†acc) φ) :=
          hacc φ hφ

        have hq :=
          hqubits q (by simp)

        exact
          eval_adj_H_preserves_threeRegsCleanState
            q
            r₁
            r₂
            r₃
            hq.1
            hq.2.1
            hq.2.2
            hAfterAcc

      · exact hclean

private theorem eval_adj_H_reg_work_preserves_full_clean
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    (x data work : ExtReg)
    (hxWork :
      ExtReg.OwnedDisjoint x work)
    (hmod :
      ModMulCircuitWorkspaceOK data work)
    (ψ : qs.State)
    (hclean :
      ShorLoweringCleanState
        qs x data work ψ) :
    ShorLoweringCleanState
      qs x data work
      (qs.eval
        (†(H_reg work.active))
        ψ) := by
  have hxWorkActive :
      Disjoint x.reserve work.active :=
    reserve_active_disjoint_of_ownedDisjoint
      hxWork

  have hdataWorkActive :
      Disjoint (data.reserve.drop 1) work.active :=
    reserve_drop_active_disjoint_of_ownedDisjoint
      hmod.2.2
      1

  have hworkWorkActive :
      Disjoint work.reserve work.active :=
    Disjoint.symm
      work.active_reserve_disjoint

  have hqubits :
      ∀ q,
        q ∈ regQubits work.active →
        Disjoint x.reserve (qubitReg q)
          ∧
        Disjoint (data.reserve.drop 1) (qubitReg q)
          ∧
        Disjoint work.reserve (qubitReg q) := by
    intro q hq

    have hqActive :
        q ∈ work.active.qubits := by
      simpa [regQubits] using hq

    exact
      ⟨
        disjoint_qubitReg_of_mem_right
          hxWorkActive
          hqActive,
        disjoint_qubitReg_of_mem_right
          hdataWorkActive
          hqActive,
        disjoint_qubitReg_of_mem_right
          hworkWorkActive
          hqActive
      ⟩

  have hid :
      ∀ φ : qs.State,
        ThreeRegsCleanState
            qs
            x.reserve
            (data.reserve.drop 1)
            work.reserve
            φ →
        ThreeRegsCleanState
          qs
          x.reserve
          (data.reserve.drop 1)
          work.reserve
          (qs.eval (†Gate.id) φ) := by
    intro φ hφ

    have heval :
        qs.eval (†Gate.id) φ = φ := by
      have h :=
        qs.eval_apply_adj Gate.id φ

      simpa only [qs.eval_id] using h

    rw [heval]
    exact hφ

  unfold H_reg

  exact
    eval_adj_hadamardFold_preserves_threeRegsCleanState
      (qs := qs)
      (regQubits work.active)
      Gate.id
      x.reserve
      (data.reserve.drop 1)
      work.reserve
      hqubits
      hid
      ψ
      hclean

private theorem eval_adj_step5Forward_eq
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsCore qs]
    (k5val N ctrl : ℕ)
    (data work : ExtReg)
    (hmod :
      ModMulCircuitWorkspaceOK data work)
    (ψ : qs.State) :
    qs.eval
        (†(step5Forward
          k5val N ctrl data work hmod))
        ψ
      =
    qs.eval
      (†(H_reg work.active))
      (qs.eval
        (†(Gate.CPhaseProdUsing
          ctrl
          ((2 *
              ((k5val % N : ℕ) : ℚ)) /
            (N : ℚ))
          (data.grow 1).active
          work.active
          hmod.step5Workspace))
        (qs.eval
          (Gate.QFT
            hmod.step5Workspace.zExt)
          ψ)) := by
  unfold step5Forward
  dsimp

  rw [
    eval_adj_seq_eq,
    eval_adj_seq_eq
  ]

  simp only [IQFT]

  rw [eval_adj_adj_eq]

/--
Main semantic preservation theorem for the Step-5 adjoint block.

The high-level adjoint Step-5 circuit is decomposed into QFT, adjoint
controlled phase product, and adjoint Hadamards. Each component preserves
`ShorLoweringCleanState`, so the whole adjoint does as well.
-/
theorem eval_adj_step5Forward_preserves_full_clean
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    (x data work : ExtReg)
    (k5val N ctrl : ℕ)
    (hxWork :
      ExtReg.OwnedDisjoint x work)
    (hmod :
      ModMulCircuitWorkspaceOK data work)
    (ψ : qs.State)
    (hclean :
      ShorLoweringCleanState
        qs x data work ψ) :
    ShorLoweringCleanState
      qs x data work
      (qs.eval
        (†(step5Forward
          k5val N ctrl data work hmod))
        ψ) := by
  let φ : Angle :=
    (2 *
      ((k5val % N : ℕ) : ℚ)) /
    (N : ℚ)

  let ψQFT : qs.State :=
    qs.eval
      (Gate.QFT
        hmod.step5Workspace.zExt)
      ψ

  have hQFT :
      ShorLoweringCleanState
        qs x data work ψQFT := by
    dsimp only [ψQFT]

    exact
      eval_step5_QFT_preserves_full_clean
        qs
        x
        data
        work
        hxWork
        hmod
        ψ
        hclean

  let ψPhase : qs.State :=
    qs.eval
      (†(Gate.CPhaseProdUsing
        ctrl
        φ
        (data.grow 1).active
        work.active
        hmod.step5Workspace))
      ψQFT

  have hPhase :
      ShorLoweringCleanState
        qs x data work ψPhase := by
    dsimp only [ψPhase]

    exact
      eval_adj_step5_CPhaseProdUsing_preserves_full_clean
        qs
        x
        data
        work
        ctrl
        φ
        hmod
        ψQFT
        hQFT

  have hHadamard :
      ShorLoweringCleanState
        qs x data work
        (qs.eval
          (†(H_reg work.active))
          ψPhase) := by
    exact
      eval_adj_H_reg_work_preserves_full_clean
        qs
        x
        data
        work
        hxWork
        hmod
        ψPhase
        hPhase

  rw [
    eval_adj_step5Forward_eq
      qs
      k5val
      N
      ctrl
      data
      work
      hmod
      ψ
  ]

  simpa only [φ, ψQFT, ψPhase] using hHadamard

/--
Main lowered-readiness theorem for Step 5.

It packages Step 5's adjoint semantic preservation with the local lowering
workspace obligations, producing a `LoweredCleanResult` for the public
`step5` gate.
-/
theorem lowered_step5_ready_and_full_clean
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (L : PhaseProductLowerer)
    (hP : L.policy.Admissible)
    (x data work : ExtReg)
    (k5val N ctrl : ℕ)
    (hxData :
      ExtReg.OwnedDisjoint x data)
    (hxWork :
      ExtReg.OwnedDisjoint x work)
    (hmod :
      ModMulCircuitWorkspaceOK data work)
    (hworkspace :
      GateWorkspaceOK
        L
        (step5
          k5val N ctrl data work hmod))
    (ψ : qs.State)
    (hclean :
      ShorLoweringCleanState
        qs x data work ψ) :
    LoweredCleanResult
      qs
      L
      (ShorLoweringCleanState
        qs x data work)
      (step5
        k5val N ctrl data work hmod)
      hworkspace
      ψ := by
  let U : Gate :=
    step5Forward
      k5val N ctrl data work hmod

  have hstep5 :
      step5
          k5val N ctrl data work hmod
        =
      †U := by
    rfl

  change
    LoweredCleanResult
      qs
      L
      (ShorLoweringCleanState
        qs x data work)
      (†U)
      hworkspace
      ψ

  have hpost :
      ShorLoweringCleanState
        qs x data work
        (qs.eval (†U) ψ) := by
    simpa only [U] using
      eval_adj_step5Forward_preserves_full_clean
        qs
        x
        data
        work
        k5val
        N
        ctrl
        hxWork
        hmod
        ψ
        hclean

  have hforward :
      LoweredCleanResult
        qs
        L
        (ShorLoweringCleanState
          qs x data work)
        U
        hworkspace
        (qs.eval (†U) ψ) := by
    simpa only [U] using
      lowered_step5Forward_ready_and_full_clean
        qs
        L
        hP
        x
        data
        work
        k5val
        N
        ctrl
        hxData
        hxWork
        hmod
        hworkspace
        (qs.eval (†U) ψ)
        hpost

  exact
    LoweredCleanResult.adj
      hP
      hpost
      hforward

/-- The policy spelling. -/
theorem threeRegsCleanState_to_QFTWorkspaceCleanState_first
    {qs : QSemantics} [RegEncoding qs.Basis] (L : PhaseProductLowerer) (r : ExtReg)
    {r₁ r₂ r₃ : Reg} (hreserve : r.reserve = r₁)
    {ψ : qs.State} (hclean : ThreeRegsCleanState qs r₁ r₂ r₃ ψ) :
    QFTWorkspaceCleanState qs (qftXWork L r) (qftZWork L r) ψ :=
  threeRegsCleanState_to_QFTWorkspaceCleanState_firstOf _ r hreserve hclean
end PhaseProductLowerer

end Shor
