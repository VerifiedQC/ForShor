import ForShor.ShorVerification.Implementation.Shor.Statement
import ForShor.ShorVerification.Implementation.Shor.Proofs.Support
import ForShor.ShorVerification.Implementation.Shor.Proofs.Correctness
import ForShor.ShorVerification.Implementation.Shor.Proofs.Workspace
import ForShor.ShorVerification.Implementation.PhaseProduct.Main
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.GateCount.Lemmas
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.Coefficients
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.GeneratedProgram
import ForShor.ShorVerification.Implementation.QFT.Main
import ForShor.ShorVerification.Implementation.QFT.Proofs.GateCount
import ForShor.ShorVerification.Implementation.QFT.Proofs.PolicyGateCount
import ForShor.ShorVerification.Implementation.ModularExponentiation.Main
import ForShor.ShorVerification.Implementation.Compiler.Main

namespace Shor
open Operations

open Filter

variable (nm : NegationMethod)

/-! =========================================================
    Shor gate count

The proof of `ShorGateCountBound`: the phase-product and QFT bounds, read
through `Policy.lowerGate`, bound one controlled modular multiplication; the
exponentiation adds one factor of `n`; the order-finding circuit adds its QFT
and initialisation. `Shor/Main.lean` states the final theorems.
========================================================= -/

/-! ---------------------------------------------------------
    The counting vocabulary
--------------------------------------------------------- -/

section CountingInterface

/-- The Shor-level comparison rate `n^(2 + ε)`, clamped to nonzero input width. -/
noncomputable def shorGateRate (ε : ℝ) (n : ℕ) : ℝ :=
  Real.rpow (((max 1 n : ℕ) : ℝ)) (2 + ε)

/-- Gate count of a fully lowered approximate order-finding circuit. -/
noncomputable def shorOrderFindingGateCountFor
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    (P : ShorLoweringPolicy)
    (a N : ℕ)
    (x y work scratch : ExtReg)
    (flag : ℕ)
    (hmodWorkspace : ModMulCircuitWorkspaceOK y work)
    (hstep4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hLowerWorkspace :
      Policy.GateWorkspaceOK P
        (orderFindingApprox a N x y work scratch flag
          hmodWorkspace hstep4)) : ℕ :=
  LowGate.gateCount (shorGateCostModelFor nm)
    (orderFindingApproxLow P a N x y work scratch flag
      hmodWorkspace hstep4 hLowerWorkspace)

/-- **The gate count of the lowered order-finding circuit**, under a negation method: there is a constant per
work-bit budget such that the circuit has `O(n^(2+ε))` gates, `n` the data width. `ShorGateCountBound` is the
`oneQubit` case. -/
def ShorGateCountBoundFor (qs : QSemantics) [RegEncoding qs.Basis] (ε : ℝ) (k : ℕ) (hk : 1 < k)
    (ops : Prog k) (pts : List Point) (hpts : pts.length = q k) : Prop :=
  ∀ cWork : ℕ, 1 ≤ cWork → ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (inst : ShorOrderFindingInstance) (x y work scratch : ExtReg) (flag : ℕ) (b0 : qs.Basis)
      (_hm : regSize x.active = Nat.log2 (2 * inst.N^2))
      (_hn : regSize y.active = Nat.log2 (2 * inst.N)) (η : ℝ)
      (hready : LoweredShorReady qs (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
        η inst.a inst.N x y work scratch flag b0)
      (hws : Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
        hready.circuit),
      let n := y.width
      n₀ ≤ n → algorithm1ExtraBits η ≤ (cWork - 1) * regSize y.active →
      (LowGate.gateCount (shorGateCostModelFor nm)
          (Policy.lowerGate (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
            hready.circuit hws) : ℝ)
        ≤ C * Real.rpow (((max 1 n : ℕ) : ℝ)) (2 + ε)

/-- The same at the precision `shorPrecision N x`, under a negation method. -/
def ShorGateCountBoundAtShorPrecisionFor (qs : QSemantics) [RegEncoding qs.Basis] (ε : ℝ) (k : ℕ)
    (hk : 1 < k) (ops : Prog k) (pts : List Point) (hpts : pts.length = q k) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (inst : ShorOrderFindingInstance) (x y work scratch : ExtReg) (flag : ℕ) (b0 : qs.Basis)
      (_hm : regSize x.active = Nat.log2 (2 * inst.N^2))
      (_hn : regSize y.active = Nat.log2 (2 * inst.N))
      (hready : LoweredShorReady qs (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
        (shorPrecision inst.N x.active) inst.a inst.N x y work scratch flag b0)
      (hws : Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
        hready.circuit),
      let n := y.width
      n₀ ≤ n →
      (LowGate.gateCount (shorGateCostModelFor nm)
          (Policy.lowerGate (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
            hready.circuit hws) : ℝ)
        ≤ C * Real.rpow (((max 1 n : ℕ) : ℝ)) (2 + ε)

theorem ShorGateCountBoundFor_oneQubit (qs : QSemantics) [RegEncoding qs.Basis] (ε : ℝ) (k : ℕ)
    (hk : 1 < k) (ops : Prog k) (pts : List Point) (hpts : pts.length = q k) :
    ShorGateCountBoundFor .oneQubit qs ε k hk ops pts hpts = ShorGateCountBound qs ε k hk ops pts hpts :=
  rfl

theorem ShorGateCountBoundAtShorPrecisionFor_oneQubit (qs : QSemantics) [RegEncoding qs.Basis]
    (ε : ℝ) (k : ℕ) (hk : 1 < k) (ops : Prog k) (pts : List Point) (hpts : pts.length = q k) :
    ShorGateCountBoundAtShorPrecisionFor .oneQubit qs ε k hk ops pts hpts
      = ShorGateCountBoundAtShorPrecision qs ε k hk ops pts hpts :=
  rfl

end CountingInterface

/-! ---------------------------------------------------------
    The phase products through `Policy.lowerGate`

The modular multiplication runs its phase products as `PhaseProdUsing` and
`CPhaseProdUsing` gates, lowered by `Policy.lowerGate`. Each lowers to the
signed product on its operands grown by one qubit, so the phase-product bound
applies.
--------------------------------------------------------- -/

section PhaseProductGates

/-- Final unsigned PhaseProduct asymptotic statement for a fixed `k` and source
program `ops`: above some threshold, the lowered gate count is bounded by
`C * n^(log_k (2k - 1))`. -/
def PhaseProductGateCountBoundFor
    {Basis : Type u} [RegEncoding Basis] (k : ℕ) (hk : 1 < k) (ops : Prog k)
    (pts : List Point) (hpts : pts.length = q k) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z)
      (hworkspace : Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) (Gate.PhaseProdUsing φ x z ws)),
      let n := max (regSize x) (regSize z)
      n₀ ≤ n →
      (LowGate.gateCount (shorGateCostModelFor nm)
          (Policy.lowerGate (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) (Gate.PhaseProdUsing φ x z ws) hworkspace) : ℝ)
        ≤ C * Real.rpow n (phaseProductExponent k)

/-- Public controlled PhaseProduct asymptotic statement, using the same
PhaseProduct safe rate but quantifying over the control qubit. -/
def CPhaseProductGateCountBoundFor
    {Basis : Type u} [RegEncoding Basis] (k : ℕ) (hk : 1 < k) (ops : Prog k)
    (pts : List Point) (hpts : pts.length = q k) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (ctrl : ℕ) (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z)
      (hworkspace : Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) (Gate.CPhaseProdUsing ctrl φ x z ws)),
      let n := max (regSize x) (regSize z)
      n₀ ≤ n →
      (LowGate.gateCount (shorGateCostModelFor nm)
          (Policy.lowerGate (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) (Gate.CPhaseProdUsing ctrl φ x z ws) hworkspace) : ℝ)
        ≤ C * phaseProductSafeRate k n

/-- The public unsigned macro's workspace proof contains exactly the signed
recursive workspace proof needed by its central signed phase-product node. -/
lemma phaseProdUsing_signedWorkspace
    (Pol : ShorLoweringPolicy)
    (φ : Angle)
    (x z : Reg)
    (ws : Gate.PhaseProdWorkspace x z)
    (hworkspace :
      Policy.GateWorkspaceOK Pol
        (Gate.PhaseProdUsing φ x z ws)) :
    Policy.WorkspaceOK Pol
      (ws.xExt.grow 1)
      (ws.zExt.grow 1) := by
  simpa [Policy.GateWorkspaceOK, Gate.PhaseProdUsing] using hworkspace

/-- Rewrites the public unsigned `PhaseProdUsing` lowering as the signed
recurrence on the two one-bit-grown workspace registers. -/
lemma lowerGate_PhaseProdUsing_gateCount_eq_signed
    {Basis : Type u}
    [RegEncoding Basis]
    (k : ℕ)
    (hk : 1 < k)
    (ops : Prog k)
    (pts : List Point)
    (hpts : pts.length = q k)
    (φ : Angle)
    (x z : Reg)
    (ws : Gate.PhaseProdWorkspace x z)
    (hworkspace :
      Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
        (Gate.PhaseProdUsing φ x z ws)) :
    LowGate.gateCount (shorGateCostModelFor nm)
      (Policy.lowerGate
        (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
        (Gate.PhaseProdUsing φ x z ws)
        hworkspace)
      =
    signedPhaseProductGateCountFor nm
      (Basis := Basis)
      k hk ops pts hpts φ
      (ws.xExt.grow 1)
      (ws.zExt.grow 1) := by
  simp [
    Policy.lowerGate,
    Gate.PhaseProdUsing,
    signedPhaseProductGateCountFor,
    lowerSignedPhaseProd,
    Policy.lowerSignedPhaseProd,
    LowGate.gateCount,
    shorGateCostModelFor,
    LowGateResourceModel.toCostModel,
    shorGateResourceModelFor,
    shorGateResourceModel,
    GateResources.totalGates
  ]
  rfl

/-- The unsigned phase-product gate through `Policy.lowerGate`, for a table
satisfying C1–C4. -/
theorem phaseProductGateCountBoundFor_of_programOK
    {Basis : Type u}
    [RegEncoding Basis]
    (k : ℕ)
    (hk : 1 < k)
    (ops : Prog k)
    (pts : List Point)
    (hpts : pts.length = q k)
    (hops : PhaseProductProgramOK k hk pts hpts ops) :
    PhaseProductGateCountBoundFor nm (Basis := Basis) k hk ops pts hpts := by
  obtain ⟨C, hC, n₀, hn₀, h⟩ :=
    unsignedPhaseProductBoundFor_of_programOK nm (Basis := Basis) k hk ops pts hpts hops
  refine ⟨C, hC, n₀, hn₀, ?_⟩
  intro φ x z ws hworkspace
  dsimp only
  intro hn
  rw [lowerGate_PhaseProdUsing_gateCount_eq_signed nm
    (Basis := Basis) k hk ops pts hpts φ x z ws hworkspace]
  exact h φ x z ws
    (Policy.workspaceOK_const_iff.mp (phaseProdUsing_signedWorkspace _ φ x z ws hworkspace)) hn

namespace CPhaseProductReduction

/-- Extracts controlled signed recursive workspace from a public controlled PhaseProduct workspace proof. -/
lemma cPhaseProdUsing_controlledWorkspace
    (ops : Prog k)
    (ctrl : ℕ)
    (φ : Angle)
    (x z : Reg)
    (ws : Gate.PhaseProdWorkspace x z)
    (hworkspace :
      Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
        (Gate.CPhaseProdUsing ctrl φ x z ws)) :
    CSignedRecursiveWorkspaceOK ops ctrl
      (ws.xExt.grow 1)
      (ws.zExt.grow 1) :=
  Policy.cWorkspaceOK_const_iff.mp
    (by simpa [Policy.GateWorkspaceOK, Gate.CPhaseProdUsing] using hworkspace)

/-- Identifies public controlled PhaseProduct lowering cost with controlled signed recursive cost. -/
lemma lowerGate_CPhaseProdUsing_gateCount_eq_cSigned
    {Basis : Type u}
    [RegEncoding Basis]
    (k : ℕ)
    (hk : 1 < k)
    (ops : Prog k)
    (pts : List Point)
    (hpts : pts.length = q k)
    (ctrl : ℕ)
    (φ : Angle)
    (x z : Reg)
    (ws : Gate.PhaseProdWorkspace x z)
    (hworkspace :
      Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
        (Gate.CPhaseProdUsing
          ctrl φ x z ws)) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (Policy.lowerGate
          (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
          (Gate.CPhaseProdUsing
            ctrl φ x z ws)
          hworkspace)
      =
    cSignedPhaseProductGateCountFor nm
      (Basis := Basis)
      k hk ops pts hpts ctrl φ
      (ws.xExt.grow 1)
      (ws.zExt.grow 1) := by
  simp [
    Policy.lowerGate,
    Gate.CPhaseProdUsing,
    cSignedPhaseProductGateCountFor,
    lowerCSignedPhaseProd,
    Policy.lowerCSignedPhaseProd,
    LowGate.gateCount,
    shorGateCostModelFor,
    LowGateResourceModel.toCostModel,
    shorGateResourceModelFor,
    shorGateResourceModel,
    GateResources.totalGates
  ]
  rfl

theorem cPhaseProductGateCountBoundFor_of_programOK
    {Basis : Type u}
    [RegEncoding Basis]
    (k : ℕ)
    (hk : 1 < k)
    (ops : Prog k)
    (pts : List Point)
    (hpts : pts.length = q k)
    (hops : PhaseProductProgramOK k hk pts hpts ops) :
    CPhaseProductGateCountBoundFor nm
      (Basis := Basis) k hk ops pts hpts := by
  obtain ⟨C, hC, n₀, hn₀, hbound⟩ :=
    phaseProductGateCountBoundFor_of_programOK nm
      (Basis := Basis) k hk ops pts hpts hops
  refine ⟨5 * C, by positivity, n₀, hn₀, ?_⟩
  intro ctrl φ x z ws hworkspace
  dsimp only
  intro hn
  let hc :
      CSignedRecursiveWorkspaceOK ops ctrl
        (ws.xExt.grow 1)
        (ws.zExt.grow 1) :=
    cPhaseProdUsing_controlledWorkspace
      _ ctrl φ x z ws hworkspace
  let hs :
      SignedRecursiveWorkspaceOK ops
        (ws.xExt.grow 1)
        (ws.zExt.grow 1) :=
    hc.toSignedRecursiveWorkspaceOK
  have hunsignedWorkspace :
      Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
        (Gate.PhaseProdUsing φ x z ws) := by
    simpa [Policy.GateWorkspaceOK, Gate.PhaseProdUsing] using
      Policy.workspaceOK_const_iff.mpr hs
  have hdomNat :
      cSignedPhaseProductGateCountFor nm
          (Basis := Basis)
          k hk ops pts hpts ctrl φ
          (ws.xExt.grow 1)
          (ws.zExt.grow 1)
        ≤
      5 *
        signedPhaseProductGateCountFor nm
          (Basis := Basis)
          k hk ops pts hpts φ
          (ws.xExt.grow 1)
          (ws.zExt.grow 1) :=
    cSignedPhaseProductGateCountFor_le_five_signed nm
      (Basis := Basis)
      k hk ops pts hpts ctrl φ
      (ws.xExt.grow 1)
      (ws.zExt.grow 1)
      hc
  have hb :=
    hbound φ x z ws hunsignedWorkspace hn
  rw [
    lowerGate_CPhaseProdUsing_gateCount_eq_cSigned nm
      (Basis := Basis)
      k hk ops pts hpts ctrl φ x z ws hworkspace
  ]
  have hdomReal :
      (cSignedPhaseProductGateCountFor nm
          (Basis := Basis)
          k hk ops pts hpts ctrl φ
          (ws.xExt.grow 1)
          (ws.zExt.grow 1) : ℝ)
        ≤
      5 *
        (signedPhaseProductGateCountFor nm
          (Basis := Basis)
          k hk ops pts hpts φ
          (ws.xExt.grow 1)
          (ws.zExt.grow 1) : ℝ) := by
    exact_mod_cast hdomNat
  have hsignedEq :
      signedPhaseProductGateCountFor nm
          (Basis := Basis)
          k hk ops pts hpts φ
          (ws.xExt.grow 1)
          (ws.zExt.grow 1)
        =
      LowGate.gateCount (shorGateCostModelFor nm)
        (Policy.lowerGate
          (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
          (Gate.PhaseProdUsing φ x z ws)
          hunsignedWorkspace) := by
    symm
    exact
      lowerGate_PhaseProdUsing_gateCount_eq_signed nm
        (Basis := Basis)
        k hk ops pts hpts φ x z ws hunsignedWorkspace
  rw [hsignedEq] at hdomReal
  have hb' :
      (LowGate.gateCount (shorGateCostModelFor nm)
          (Policy.lowerGate
            (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
            (Gate.PhaseProdUsing φ x z ws)
            hunsignedWorkspace) : ℝ)
        ≤
      C *
        Real.rpow
          (max (regSize x : ℝ) (regSize z : ℝ))
          (phaseProductExponent k) := by
    simpa only [Nat.cast_max] using hb
  have hn1 :
      1 ≤ max (regSize x) (regSize z) :=
    le_trans hn₀ hn
  have hsafe :
      phaseProductSafeRate
          k (max (regSize x) (regSize z))
        =
      Real.rpow
        (max (regSize x) (regSize z) : ℝ)
        (phaseProductExponent k) := by
    simp [phaseProductSafeRate, max_eq_right hn1]
  rw [hsafe]
  calc
  _ ≤
      5 *
        (LowGate.gateCount (shorGateCostModelFor nm)
          (Policy.lowerGate
            (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
            (Gate.PhaseProdUsing φ x z ws)
            hunsignedWorkspace) : ℝ) := by
    simpa only using hdomReal

  _ ≤
      5 *
        (C *
          Real.rpow
            (max (regSize x) (regSize z) : ℝ)
            (phaseProductExponent k)) := by
    exact
      mul_le_mul_of_nonneg_left
        hb'
        (by norm_num)

  _ =
      5 * C *
        Real.rpow
          (max (regSize x) (regSize z) : ℝ)
          (phaseProductExponent k) := by
    ring


end CPhaseProductReduction

/-- The QFT bound with the clamped rate the estimates below are written in:
above `n₀ ≥ 1` the two rates agree. -/
lemma qftGateCountBoundFor_safeRate
    {Basis : Type u} [RegEncoding Basis] {k : ℕ} {hk : 1 < k} {ops : Prog k}
    {pts : List Point} {hpts : pts.length = q k}
    (h : QFTGateCountBoundFor nm (Basis := Basis) k hk ops pts hpts) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (r : ExtReg)
        (hworkspace : Policy.QFTReserveOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) r),
        n₀ ≤ r.width →
        (LowGate.gateCount (shorGateCostModelFor nm)
            (Policy.lowerQFT (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) r hworkspace) : ℝ)
          ≤ C * phaseProductSafeRate k r.width := by
  obtain ⟨C, hC, n₀, hn₀, hb⟩ := h
  refine ⟨C, hC, n₀, hn₀, fun r hws hn => ?_⟩
  have h1 : 1 ≤ r.width := hn₀.trans hn
  simpa [phaseProductSafeRate, phaseProductExponent, max_eq_right h1] using hb r hws hn

/-! ### The component bounds for a policy and an exponent

The assembly below is written for a policy `P` and an exponent `γ > 1`: it asks that the phase
product, the controlled phase product and the QFT lowered through `P` each cost `O(n ^ γ)`. A
table is the constant policy with `γ = log_k (2k - 1)`. -/

/-- The comparison function `n ↦ n ^ γ` with its input clamped to at least one. -/
noncomputable def rpowSafeRate (γ : ℝ) (n : ℕ) : ℝ :=
  Real.rpow (((max 1 n : ℕ) : ℝ)) γ

/-- A width of at least one is below its own `γ`-th power, for `γ > 1`. -/
lemma natCast_le_rpow_of_one_lt {γ : ℝ} (hγ : 1 < γ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ≤ Real.rpow (n : ℝ) γ :=
  Real.self_le_rpow_of_one_le (by exact_mod_cast hn) hγ.le

/-- The unsigned phase-product gate lowered through `P` costs `O(n ^ γ)`. -/
def Policy.PhaseProductGateCountBoundFor
    {Basis : Type u} [RegEncoding Basis] (P : ShorLoweringPolicy) (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z)
      (hworkspace : Policy.GateWorkspaceOK P (Gate.PhaseProdUsing φ x z ws)),
      let n := max (regSize x) (regSize z)
      n₀ ≤ n →
      (LowGate.gateCount (shorGateCostModelFor nm)
          (Policy.lowerGate P (Gate.PhaseProdUsing φ x z ws) hworkspace) : ℝ)
        ≤ C * Real.rpow n γ

/-- The controlled phase-product gate lowered through `P` costs `O(n ^ γ)`. -/
def Policy.CPhaseProductGateCountBoundFor
    {Basis : Type u} [RegEncoding Basis] (P : ShorLoweringPolicy) (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (ctrl : ℕ) (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z)
      (hworkspace : Policy.GateWorkspaceOK P (Gate.CPhaseProdUsing ctrl φ x z ws)),
      let n := max (regSize x) (regSize z)
      n₀ ≤ n →
      (LowGate.gateCount (shorGateCostModelFor nm)
          (Policy.lowerGate P (Gate.CPhaseProdUsing ctrl φ x z ws) hworkspace) : ℝ)
        ≤ C * rpowSafeRate γ n

/-- The QFT lowered through `P` costs `O(n ^ γ)`. -/
def Policy.QFTGateCountBoundFor
    {Basis : Type u} [RegEncoding Basis] (P : ShorLoweringPolicy) (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (r : ExtReg) (hworkspace : Policy.QFTReserveOK P r),
      n₀ ≤ r.width →
      (LowGate.gateCount (shorGateCostModelFor nm) (Policy.lowerQFT P r hworkspace) : ℝ)
        ≤ C * Real.rpow r.width γ

/-- The QFT bound with the clamped rate the estimates below are written in. -/
lemma Policy.qftGateCountBoundFor_safeRate
    {Basis : Type u} [RegEncoding Basis] {P : ShorLoweringPolicy} {γ : ℝ}
    (h : Policy.QFTGateCountBoundFor nm (Basis := Basis) P γ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (r : ExtReg) (hworkspace : Policy.QFTReserveOK P r),
        n₀ ≤ r.width →
        (LowGate.gateCount (shorGateCostModelFor nm) (Policy.lowerQFT P r hworkspace) : ℝ)
          ≤ C * rpowSafeRate γ r.width := by
  obtain ⟨C, hC, n₀, hn₀, hb⟩ := h
  refine ⟨C, hC, n₀, hn₀, fun r hws hn => ?_⟩
  have h1 : 1 ≤ r.width := hn₀.trans hn
  simpa [rpowSafeRate, max_eq_right h1] using hb r hws hn

/-- `Policy.ShorGateCountBoundFor` in the form the assembly proves: over a `ShorApproxSetup`. -/
def Policy.ShorGateCountBoundSetupFor (qs : QSemantics) [RegEncoding qs.Basis] (ε : ℝ)
    (P : ShorLoweringPolicy) : Prop :=
  ∀ cWork : ℕ, 1 ≤ cWork → ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (inst : ShorOrderFindingInstance) (x y work scratch : ExtReg)
      (_hxWidth : regSize x.active = Nat.log2 (2 * inst.N^2))
      (_hyWidth : regSize y.active = Nat.log2 (2 * inst.N))
      (flag : ℕ) (b0 : qs.Basis) (η : ℝ)
      (hsetup : ShorApproxSetup qs η inst.N x y work scratch flag b0),
      let n := y.width
      n₀ ≤ n → algorithm1ExtraBits η ≤ (cWork - 1) * regSize y.active →
      ∀ hLowerWorkspace :
        Policy.GateWorkspaceOK P
          (orderFindingApprox inst.a inst.N x y work scratch flag hsetup.circuit_workspace
            hsetup.step4_workspace),
      (LowGate.gateCount (shorGateCostModelFor nm)
          (orderFindingApproxLow P
            inst.a inst.N x y work scratch flag hsetup.circuit_workspace hsetup.step4_workspace
            hLowerWorkspace) : ℝ)
        ≤ C * Real.rpow (((max 1 n : ℕ) : ℝ)) (2 + ε)

/-- The lowered order-finding circuit under `P` has `O(n^(2+ε))` gates, priced under a negation
method: one constant per work-bit budget. -/
def Policy.ShorGateCountBoundFor (qs : QSemantics) [RegEncoding qs.Basis] (ε : ℝ)
    (P : ShorLoweringPolicy) : Prop :=
  ∀ cWork : ℕ, 1 ≤ cWork → ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (inst : ShorOrderFindingInstance) (x y work scratch : ExtReg) (flag : ℕ) (b0 : qs.Basis)
      (_hm : regSize x.active = Nat.log2 (2 * inst.N^2))
      (_hn : regSize y.active = Nat.log2 (2 * inst.N)) (η : ℝ)
      (hready : LoweredShorReady qs P η inst.a inst.N x y work scratch flag b0)
      (hws : Policy.GateWorkspaceOK P hready.circuit),
      let n := y.width
      n₀ ≤ n → algorithm1ExtraBits η ≤ (cWork - 1) * regSize y.active →
      (LowGate.gateCount (shorGateCostModelFor nm)
          (Policy.lowerGate P hready.circuit hws) : ℝ)
        ≤ C * Real.rpow (((max 1 n : ℕ) : ℝ)) (2 + ε)

/-- The bound over a `ShorApproxSetup` gives the bound over `LoweredShorReady`. -/
lemma Policy.shorGateCountBoundFor_of_setupFor {qs : QSemantics} [RegEncoding qs.Basis] {ε : ℝ}
    {P : ShorLoweringPolicy} (h : Policy.ShorGateCountBoundSetupFor nm qs ε P) :
    Policy.ShorGateCountBoundFor nm qs ε P := by
  intro cWork hcWork
  obtain ⟨C, hC, n₀, hn₀, hmain⟩ := h cWork hcWork
  refine ⟨C, hC, n₀, hn₀, ?_⟩
  intro inst x y work scratch flag b0 hm hn η hready hws
  dsimp only
  intro hle hExtra
  exact hmain inst x y work scratch hm hn flag b0 η hready.toShorApproxSetup hle hExtra hws

/-- The same at the precision `shorPrecision N x`. -/
def Policy.ShorGateCountBoundAtShorPrecisionFor (qs : QSemantics) [RegEncoding qs.Basis] (ε : ℝ)
    (P : ShorLoweringPolicy) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (inst : ShorOrderFindingInstance) (x y work scratch : ExtReg) (flag : ℕ) (b0 : qs.Basis)
      (_hm : regSize x.active = Nat.log2 (2 * inst.N^2))
      (_hn : regSize y.active = Nat.log2 (2 * inst.N))
      (hready : LoweredShorReady qs P
        (shorPrecision inst.N x.active) inst.a inst.N x y work scratch flag b0)
      (hws : Policy.GateWorkspaceOK P hready.circuit),
      let n := y.width
      n₀ ≤ n →
      (LowGate.gateCount (shorGateCostModelFor nm) (Policy.lowerGate P hready.circuit hws) : ℝ)
        ≤ C * Real.rpow (((max 1 n : ℕ) : ℝ)) (2 + ε)

end PhaseProductGates

/-! ---------------------------------------------------------
    The register layout the count uses
--------------------------------------------------------- -/

/--
Width and register-layout assumptions used internally by the counting proof.
All public registers are extended registers; only their active widths enter
the asymptotic estimate.
-/
def ShorGateCountLayout
    (cWork n : ℕ)
    (x y work scratch : ExtReg)
    (flag : ℕ) : Prop :=
  regSize y.active = n ∧
  n ≤ regSize x.active ∧
  regSize x.active ≤ 2 * n ∧
  n ≤ regSize work.active ∧
  regSize work.active ≤ cWork * n ∧
  regSize scratch.active ≤ (cWork + 4) * n ∧
  ModExpLayout x.active y work flag

/-! ---------------------------------------------------------
    Lowered-gate utility lemmas

The proof estimates high-level gates through `lowerGate`. This section provides
small exact cost equations for sequencing, adjoints, Hadamard registers, Shor's
modular-multiplication steps, primitive arithmetic substeps, and uniform power
rescaling.
--------------------------------------------------------- -/

variable {γ : ℝ}

section LoweredGateUtilities

/-- Concrete low-gate count of one high-level gate after PhaseProduct-aware lowering. -/
noncomputable def loweredGateCountFor
    {Basis : Type u}
    [RegEncoding Basis]
    (P : ShorLoweringPolicy)
    (G : Gate) (hworkspace : Policy.GateWorkspaceOK P G) : ℕ :=
  LowGate.gateCount (shorGateCostModelFor nm)
    (Policy.lowerGate P G hworkspace)

/-- Lowered costs add across sequential composition. -/
@[simp] lemma loweredGateCountFor_seq
    {Basis : Type u}
    [RegEncoding Basis]
    (P : ShorLoweringPolicy)
    (U V : Gate)
    (hworkspace : Policy.GateWorkspaceOK P (U ;; V)) :
    loweredGateCountFor nm (Basis := Basis) P (U ;; V) hworkspace =
      loweredGateCountFor nm (Basis := Basis) P U hworkspace.1 +
      loweredGateCountFor nm (Basis := Basis) P V hworkspace.2 := by
  rfl

/-- Taking an adjoint does not change the lowered gate count in this cost model. -/
@[simp] lemma loweredGateCountFor_adj
    {Basis : Type u}
    [RegEncoding Basis]
    (P : ShorLoweringPolicy)
    (U : Gate)
    (hworkspace : Policy.GateWorkspaceOK P (†U)) :
    loweredGateCountFor nm (Basis := Basis) P (†U) hworkspace =
      loweredGateCountFor nm (Basis := Basis) P U hworkspace := by
  simp [loweredGateCountFor, Policy.lowerGate]

/-- Applying Hadamards to every qubit in a register costs exactly the register width. -/
lemma lowered_H_reg_gateCount
    {Basis : Type u}
    [RegEncoding Basis]
    (P : ShorLoweringPolicy)
    (r : Reg)
    (hworkspace : Policy.GateWorkspaceOK P (H_reg r)) :
    loweredGateCountFor nm (Basis := Basis) P (H_reg r) hworkspace =
      regSize r := by
  have hfold :
      ∀ (l : List ℕ) (U : Gate)
        (hU : Policy.GateWorkspaceOK P U)
        (hws : Policy.GateWorkspaceOK P
          (l.foldl (fun acc q => Gate.H q ;; acc) U)),
        loweredGateCountFor nm (Basis := Basis) P
          (l.foldl (fun acc q => Gate.H q ;; acc) U) hws =
        l.length + loweredGateCountFor nm (Basis := Basis) P U hU := by
    intro l
    induction l with
    | nil =>
        intro U hU hws
        simp
    | cons q l ih =>
        intro U hU hws
        simp only [List.foldl_cons]
        rw [ih (Gate.H q ;; U) (by exact ⟨trivial, hU⟩)]
        simp [loweredGateCountFor, Policy.lowerGate, LowGate.gateCount]
        omega
  simpa [H_reg, regQubits, regSize] using!
    hfold (regQubits r) Gate.id trivial hworkspace

/-- Expands controlled modular multiplication into the five Algorithm 1 core steps. -/
lemma test_core_expand
    {Basis : Type u}
    [RegEncoding Basis]
    (P : ShorLoweringPolicy)
    (c N ctrl : ℕ) (data work scratch : ExtReg) (flag : ℕ)
    (hmod : ModMulCircuitWorkspaceOK data work)
    (hstep4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag)
    (hworkspace :
      Policy.GateWorkspaceOK P
        (CmodMulInPlaceCore c N ctrl data work scratch flag
          hmod hstep4)) :
    loweredGateCountFor nm (Basis := Basis) P
        (CmodMulInPlaceCore c N ctrl data work scratch flag
          hmod hstep4)
        hworkspace
      =
    loweredGateCountFor nm (Basis := Basis) P
        (step1 c N ctrl data work hmod)
        hworkspace.1
      +
    loweredGateCountFor nm (Basis := Basis) P
        (step2 N data work hmod)
        hworkspace.2.1
      +
    loweredGateCountFor nm (Basis := Basis) P
        (step3 N (data.grow 1) scratch flag)
        hworkspace.2.2.1
      +
    loweredGateCountFor nm (Basis := Basis) P
        (step4 N (data.grow 1) work scratch flag hstep4)
        hworkspace.2.2.2.1
      +
    loweredGateCountFor nm (Basis := Basis) P
        (step5 (step5Constant c N) N ctrl data work hmod)
        hworkspace.2.2.2.2 := by
  simp [CmodMulInPlaceCore]
  omega

/-- Decomposes Step 1 into work Hadamards, controlled PhaseProduct, and QFT. -/
lemma step1_gateCount_decompose
    {Basis : Type u}
    [RegEncoding Basis]
    (P : ShorLoweringPolicy)
    (c N ctrl : ℕ) (data work : ExtReg)
    (hmod : ModMulCircuitWorkspaceOK data work)
    (hworkspace :
      Policy.GateWorkspaceOK P (step1 c N ctrl data work hmod)) :
    loweredGateCountFor nm (Basis := Basis) P
        (step1 c N ctrl data work hmod) hworkspace
      =
    loweredGateCountFor nm (Basis := Basis) P (H_reg work.active) hworkspace.1
      +
    loweredGateCountFor nm (Basis := Basis) P
        (Gate.CPhaseProdUsing ctrl
          ((2 * (((c + N - 1) % N : ℕ) : ℚ)) / (N : ℚ))
          data.active work.active hmod.step1Workspace)
        hworkspace.2.1
      +
    loweredGateCountFor nm (Basis := Basis) P
        (Gate.QFT hmod.step1Workspace.zExt) hworkspace.2.2 := by
  simp [step1, IQFT]
  omega

/-- Decomposes Step 2 into QFT, PhaseProduct, and inverse-QFT. -/
lemma step2_gateCount_decompose
    {Basis : Type u}
    [RegEncoding Basis]
    (P : ShorLoweringPolicy)
    (N : ℕ) (data work : ExtReg)
    (hmod : ModMulCircuitWorkspaceOK data work)
    (hworkspace :
      Policy.GateWorkspaceOK P (step2 N data work hmod)) :
    loweredGateCountFor nm (Basis := Basis) P
        (step2 N data work hmod) hworkspace
      =
    loweredGateCountFor nm (Basis := Basis) P
        (Gate.QFT hmod.step2Workspace.zExt) hworkspace.1
      +
    loweredGateCountFor nm (Basis := Basis) P
        (Gate.PhaseProdUsing
          ((2 * (N : ℚ)) /
            (2 : ℚ) ^ (regSize work.active + regSize (data.grow 1).active))
          work.active (data.grow 1).active hmod.step2Workspace)
        hworkspace.2.1
      +
    loweredGateCountFor nm (Basis := Basis) P
        (Gate.QFT hmod.step2Workspace.zExt) hworkspace.2.2 := by
  simp [step2, IQFT]
  omega

/-- Decomposes Step 5 into work Hadamards, controlled PhaseProduct, and QFT. -/
lemma step5_gateCount_decompose
    {Basis : Type u}
    [RegEncoding Basis]
    (P : ShorLoweringPolicy)
    (k5 N ctrl : ℕ) (data work : ExtReg)
    (hmod : ModMulCircuitWorkspaceOK data work)
    (hworkspace :
      Policy.GateWorkspaceOK P
        (step5 k5 N ctrl data work hmod)) :
    loweredGateCountFor nm (Basis := Basis) P
        (step5 k5 N ctrl data work hmod) hworkspace
      =
    loweredGateCountFor nm (Basis := Basis) P (H_reg work.active) hworkspace.1
      +
    loweredGateCountFor nm (Basis := Basis) P
        (Gate.CPhaseProdUsing ctrl
          ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ))
          (data.grow 1).active work.active hmod.step5Workspace)
        hworkspace.2.1
      +
    loweredGateCountFor nm (Basis := Basis) P
        (Gate.QFT hmod.step5Workspace.zExt) hworkspace.2.2 := by
  -- `erw`: after each rewrite the workspace proof is typed at `†X` while the next lemma
  -- expects `X`; the two agree only after unfolding `GateWorkspaceOK`.
  simp only [step5, IQFT]
  erw [loweredGateCountFor_adj nm (Basis := Basis), loweredGateCountFor_seq nm (Basis := Basis),
    loweredGateCountFor_seq nm (Basis := Basis), loweredGateCountFor_adj nm (Basis := Basis)]
  have hq : ∀ h, loweredGateCountFor nm (Basis := Basis) P
      (†Gate.QFT hmod.step5Workspace.zExt) h
        = loweredGateCountFor nm (Basis := Basis) P
            (Gate.QFT hmod.step5Workspace.zExt) hworkspace.2.2 :=
    fun h => loweredGateCountFor_adj nm (Basis := Basis) P _ h
  erw [hq]
  omega

/-- The controlled bitwise constant loader uses exactly one CNOT per valid
listed bit. -/
lemma gateCount_lowerCopyBitPowers_of_valid
    (dst : ExtReg) (ctrl : ℕ) (bits : List ℕ)
    (hvalid : ∀ i ∈ bits, i < dst.width) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (lowerCopyBitPowers dst ctrl bits) = bits.length := by
  induction bits with
  | nil => simp [lowerCopyBitPowers]
  | cons i bits ih =>
      have hi : i < dst.width := hvalid i (by simp)
      have htail : ∀ j ∈ bits, j < dst.width := by
        intro j hj
        exact hvalid j (by simp [hj])
      simp [lowerCopyBitPowers, hi, ih htail, LowGate.gateCount,
        Nat.add_comm]

@[simp] lemma gateCount_shor_CNOT (ctrl target : ℕ) :
    LowGate.gateCount (shorGateCostModelFor nm) (LowGate.CNOT ctrl target) = 1 := rfl

@[simp] lemma gateCount_shor_negate (r : ExtReg) :
    LowGate.gateCount (shorGateCostModelFor nm) (LowGate.Negate r) =
      (negateResourcesFor nm r).totalGates := by
  rfl

@[simp] lemma gateCount_shor_addScaled
    (dst src : ExtReg)
    (negSrc : Bool)
    (shift : ℕ) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (LowGate.AddScaled dst src negSrc shift) =
      (addScaledResources dst src negSrc shift).totalGates := by
  rfl

@[simp] lemma gateCount_shor_zeroExtend (r : ExtReg) (n : ℕ) :
    LowGate.gateCount (shorGateCostModelFor nm) (LowGate.zeroExtend r n) = 0 := rfl

@[simp] lemma gateCount_shor_zeroDealloc (r : ExtReg) (n : ℕ) :
    LowGate.gateCount (shorGateCostModelFor nm) (LowGate.zeroDealloc r n) = 0 := rfl

/-- A number below `2^w` has at most `w` nonzero binary digits. -/
lemma bitIndices_length_le_of_lt_two_pow
    {N w : ℕ}
    (hN : N < 2 ^ w) :
    N.bitIndices.length ≤ w := by
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  calc
    N.bitIndices.toFinset.card ≤ (Finset.range w).card := by
      apply Finset.card_le_card
      intro i hi
      simp only [List.mem_toFinset] at hi
      simp only [Finset.mem_range]
      by_contra hnot
      have hwi : w ≤ i := Nat.le_of_not_gt hnot
      have hpow : 2 ^ w ≤ 2 ^ i :=
        Nat.pow_le_pow_right (by omega) hwi
      have hiN : 2 ^ i ≤ N :=
        Nat.two_pow_le_of_mem_bitIndices hi
      omega
    _ = w := Finset.card_range w

/-- Concrete Step 3 costs at most four negations of the comparator scratch, three ripple adders and one
bit per scratch position per preparation, whichever negation method is charged. The method enters only
through `negateWidthBoundFor`; `step3_gateCount_le` instantiates it. Constant preparation writes at most
one bit per scratch position and then uses one linear-cost negation. -/
lemma step3_gateCount_le_negateBound
    {Basis : Type u}
    [RegEncoding Basis]
    (P : ShorLoweringPolicy)
    (N : ℕ)
    (dataCarry scratch : ExtReg)
    (flag : ℕ)
    (hworkspace :
      Policy.GateWorkspaceOK P
        (step3 N dataCarry scratch flag)) :
    loweredGateCountFor nm
        (Basis := Basis) P
        (step3 N dataCarry scratch flag)
        hworkspace
      ≤
    4 * negateWidthBoundFor nm scratch.width + 31 * scratch.width + 12 := by

  have hbits0 :=
    bitIndices_length_le_of_lt_two_pow
      hworkspace.1.constant_fits

  have hbits :
      N.bitIndices.length ≤ scratch.width := by
    omega

  have hdata :
      dataCarry.width ≤ scratch.width := by
    exact
      hworkspace.1.data_width_fits.trans
        (Nat.sub_le _ _)

  have hvalid :
      ∀ i ∈ N.bitIndices,
        i < scratch.width := by
    intro i hi

    have hpow :
        2 ^ i ≤ N :=
      Nat.two_pow_le_of_mem_bitIndices hi

    by_contra hnot

    have hwidth :
        scratch.width ≤ i :=
      Nat.le_of_not_gt hnot

    have hmono :
        2 ^ scratch.width ≤ 2 ^ i :=
      Nat.pow_le_pow_right
        (by omega)
        hwidth

    have hNFull :
        N < 2 ^ scratch.width := by
      exact
        hworkspace.1.constant_fits.trans_le
          (Nat.pow_le_pow_right
            (by omega)
            (Nat.sub_le _ _))

    omega

  have hcopy :=
    gateCount_lowerCopyBitPowers_of_valid nm
      scratch
      (constArithmeticUnitQubit
        scratch
        hworkspace.1.scratch_can_grow)
      N.bitIndices
      hvalid

  simp only [
    step3,
    loweredGateCountFor,
    Policy.lowerGate,
    lowerCmpGeConst,
    lowerCSubConst,
    lowerPrepareNegConst,
    lowerCopyConstFromUnit,
    LowGate.gateCount_seq_eq,
    LowGate.gateCount_adj_eq,
    LowGate.gateCount_X_eq,
    gateCount_shor_CNOT,
    gateCount_shor_negate,
    gateCount_shor_addScaled,
    gateCount_shor_zeroExtend,
    gateCount_shor_zeroDealloc,
    hcopy
  ]

  have hneg := negateResourcesFor_totalGates_le nm scratch
  rw [negateGateBoundFor_eq] at hneg
  generalize (negateResourcesFor nm scratch).totalGates = g at hneg ⊢
  simp [
    addScaledResources,
    shiftedAddWidth,
    cuccaroModAddResources,
    GateResources.totalGates
  ]

  omega

/-- The Step 3 slope per method: the pre-swap value is the `scratch` one (`100`). -/
def step3Slope : NegationMethod → ℕ
  | .oneQubit => 200
  | .scratch => 100

/-- Concrete Step 3 has linear cost in its real comparator-scratch width, under either negation method. -/
lemma step3_gateCount_le
    {Basis : Type u}
    [RegEncoding Basis]
    (P : ShorLoweringPolicy)
    (N : ℕ)
    (dataCarry scratch : ExtReg)
    (flag : ℕ)
    (hworkspace :
      Policy.GateWorkspaceOK P
        (step3 N dataCarry scratch flag)) :
    loweredGateCountFor nm
        (Basis := Basis) P
        (step3 N dataCarry scratch flag)
        hworkspace
      ≤
    step3Slope nm * (scratch.width + 1) := by
  have h := step3_gateCount_le_negateBound nm
    (Basis := Basis) P N dataCarry scratch flag hworkspace
  cases nm <;> simp only [negateWidthBoundFor, rippleAdderGateBound, step3Slope] at h ⊢ <;> omega

/-- Decompose the Fourier multiplication used by concrete Step 4. -/
lemma fastConstMulInto_gateCount_decompose
    {Basis : Type u}
    [RegEncoding Basis]
    (P : ShorLoweringPolicy)
    (N : ℕ) (work scratch : ExtReg)
    (hmul : Gate.PhaseProdWorkspace work.active scratch.active)
    (hworkspace : Policy.GateWorkspaceOK P
      (fastConstMulInto N work scratch hmul)) :
    loweredGateCountFor nm (Basis := Basis) P
        (fastConstMulInto N work scratch hmul) hworkspace =
      loweredGateCountFor nm (Basis := Basis) P
          (Gate.QFT hmul.zExt) hworkspace.1 +
      loweredGateCountFor nm (Basis := Basis) P
          (Gate.PhaseProdUsing
            ((2 * (N : ℚ)) / (ASize hmul.zExt.active : ℚ))
            work.active scratch.active hmul) hworkspace.2.1 +
      loweredGateCountFor nm (Basis := Basis) P
          (Gate.QFT hmul.zExt) hworkspace.2.2 := by
  simp only [fastConstMulInto, loweredGateCountFor_seq]
  rw [loweredGateCountFor_adj]
  omega

/-- The non-Fourier difference block in Step 4 costs one negation and one ripple adder on the scratch,
whichever negation method is charged. -/
lemma cmpLtNWDifference_gateCount_le_negateBound
    {Basis : Type u}
    [RegEncoding Basis]
    (P : ShorLoweringPolicy)
    (dataCarry work scratch : ExtReg)
    (hdata : dataCarry.CanGrow 1)
    (hworkspace :
      Policy.GateWorkspaceOK P
        (cmpLtNWDifference
          dataCarry work scratch hdata)) :
    loweredGateCountFor nm
        (Basis := Basis) P
        (cmpLtNWDifference
          dataCarry work scratch hdata)
        hworkspace
      ≤
    negateWidthBoundFor nm scratch.width + 9 * scratch.width + 2 := by
  have hneg := negateResourcesFor_totalGates_le nm scratch
  rw [negateGateBoundFor_eq] at hneg
  simp only [
    cmpLtNWDifference,
    loweredGateCountFor,
    Policy.lowerGate,
    LowGate.gateCount_seq_eq,
    gateCount_shor_negate,
    gateCount_shor_addScaled,
    gateCount_shor_zeroExtend,
    gateCount_shor_zeroDealloc
  ]
  generalize (negateResourcesFor nm scratch).totalGates = g at hneg ⊢
  simp [
    addScaledResources,
    shiftedAddWidth,
    cuccaroModAddResources,
    GateResources.totalGates
  ]
  omega

/-- The Step 4 difference slope per method: the pre-swap value is the `scratch` one (`20`). -/
def diffSlope : NegationMethod → ℕ
  | .oneQubit => 43
  | .scratch => 20

/-- The non-Fourier difference block in Step 4 is linear in scratch width, under either method. -/
lemma cmpLtNWDifference_gateCount_le
    {Basis : Type u}
    [RegEncoding Basis]
    (P : ShorLoweringPolicy)
    (dataCarry work scratch : ExtReg)
    (hdata : dataCarry.CanGrow 1)
    (hworkspace :
      Policy.GateWorkspaceOK P
        (cmpLtNWDifference
          dataCarry work scratch hdata)) :
    loweredGateCountFor nm
        (Basis := Basis) P
        (cmpLtNWDifference
          dataCarry work scratch hdata)
        hworkspace
      ≤
    diffSlope nm * scratch.width + 4 := by
  have h := cmpLtNWDifference_gateCount_le_negateBound nm
    (Basis := Basis) P dataCarry work scratch hdata hworkspace
  cases nm <;> simp only [negateWidthBoundFor, rippleAdderGateBound, diffSlope] at h ⊢ <;> omega

/-- Step 4 is compute, copy one sign bit, then uncompute. -/
lemma step4_gateCount_decompose
    {Basis : Type u}
    [RegEncoding Basis]
    (P : ShorLoweringPolicy)
    (N : ℕ) (dataCarry work scratch : ExtReg) (flag : ℕ)
    (hstep4 : CmpLtNWWorkspace N dataCarry work scratch flag)
    (hworkspace : Policy.GateWorkspaceOK P
      (step4 N dataCarry work scratch flag hstep4)) :
    loweredGateCountFor nm (Basis := Basis) P
        (step4 N dataCarry work scratch flag hstep4) hworkspace =
      2 * loweredGateCountFor nm (Basis := Basis) P
        (fastConstMulInto N work scratch hstep4.mulWorkspace)
        hworkspace.1 +
      2 * loweredGateCountFor nm (Basis := Basis) P
        (cmpLtNWDifference dataCarry work scratch hstep4.data_can_grow)
        hworkspace.2.1 + 1 := by
  simp only [step4, cmpLtNW, loweredGateCountFor_seq]
  rw [loweredGateCountFor_adj, loweredGateCountFor_adj]
  simp [loweredGateCountFor, Policy.lowerGate]
  omega

/-- Step 1's PhaseProduct target workspace has the same width as the work register. -/
@[simp] lemma width_step1Workspace_zExt
    {data work : ExtReg}
    (hmod : ModMulCircuitWorkspaceOK data work) :
    (hmod.step1Workspace.zExt).width = work.width := by
  rfl

/-- Step 2's PhaseProduct target workspace is the one-bit-grown data register. -/
@[simp] lemma width_step2Workspace_zExt
    {data work : ExtReg}
    (hmod : ModMulCircuitWorkspaceOK data work) :
    (hmod.step2Workspace.zExt).width = data.width + 1 := by
  simpa [ModMulCircuitWorkspaceOK.step2Workspace,
    Gate.PhaseProdWorkspace.ofExtRegs, Gate.PhaseProdWorkspace.zExt] using!
    ExtReg.width_grow data 1 hmod.data_canGrow_one

/-- Step 5's PhaseProduct target workspace has the same width as the work register. -/
@[simp] lemma width_step5Workspace_zExt
    {data work : ExtReg}
    (hmod : ModMulCircuitWorkspaceOK data work) :
    (hmod.step5Workspace.zExt).width = work.width := by
  rfl

/-- If `W ≤ c*n`, then the `γ`-th power of `W` is absorbed by a constant times the `γ`-th power of `n`. -/
lemma rpow_le_constPow_mul_rpow
    (γ : ℝ) (c W n : ℕ)
    (hγ : 1 < γ)
    (hW : W ≤ c * n) :
    Real.rpow (W : ℝ) (γ)
      ≤
    Real.rpow (c : ℝ) (γ) *
      Real.rpow (n : ℝ) (γ) := by
  have hα : 0 ≤ γ := by
    linarith [hγ]
  have hWR : (W : ℝ) ≤ ((c * n : ℕ) : ℝ) := by
    exact_mod_cast hW
  calc
    Real.rpow (W : ℝ) (γ)
        ≤ Real.rpow ((c * n : ℕ) : ℝ) (γ) :=
      Real.rpow_le_rpow (by positivity) hWR hα
    _ =
      Real.rpow ((c : ℕ) : ℝ) (γ) *
        Real.rpow ((n : ℕ) : ℝ) (γ) := by
      rw [Nat.cast_mul]
      exact Real.mul_rpow (by positivity) (by positivity)

end LoweredGateUtilities

/-! ---------------------------------------------------------
    Controlled modular-multiplication core

This section combines the component bounds for PhaseProduct, controlled
PhaseProduct, QFT, Hadamards, and primitive arithmetic into one bound for a
single controlled modular-multiplication core.
--------------------------------------------------------- -/

section ModMulCoreBound

set_option maxHeartbeats 2500000 in
/-- A full controlled modular-multiplication core costs one PhaseProduct-rate
term at the data width.  The concrete constant preparation in Step 3 is
linear, so it is absorbed without an extra width factor.

This is the method-independent skeleton: the negation method enters only through the three slopes `s3`
(Step 3 costs at most `s3 (w + 1)`), `d4` (the Step 4 difference costs at most `d4 w + 4`) and `κ`
(the resulting linear coefficient, `s3 + 2 d4 + 2 ≤ κ`). -/
lemma cmodMulInPlaceCore_gateCount_phase_bound_of_slopes
    {Basis : Type u}
    [RegEncoding Basis]
    (cWork : ℕ)
    (P : ShorLoweringPolicy) (hγ : 1 < γ)
    (hPhase : Policy.PhaseProductGateCountBoundFor nm (Basis := Basis) P γ)
    (hCPhase : Policy.CPhaseProductGateCountBoundFor nm (Basis := Basis) P γ)
    (hQFT : Policy.QFTGateCountBoundFor nm (Basis := Basis) P γ)
    (s3 d4 κ : ℕ)
    (hcore : s3 + 2 * d4 + 2 ≤ κ)
    (hS3 : ∀ (N : ℕ) (dataCarry scratch : ExtReg) (flag : ℕ)
      (hws : Policy.GateWorkspaceOK P
        (step3 N dataCarry scratch flag)),
      loweredGateCountFor nm (Basis := Basis) P
        (step3 N dataCarry scratch flag) hws ≤ s3 * (scratch.width + 1))
    (hD : ∀ (dataCarry work scratch : ExtReg) (hdata : dataCarry.CanGrow 1)
      (hws : Policy.GateWorkspaceOK P
        (cmpLtNWDifference dataCarry work scratch hdata)),
      loweredGateCountFor nm (Basis := Basis) P
        (cmpLtNWDifference dataCarry work scratch hdata) hws ≤ d4 * scratch.width + 4) :
    ∃ A : ℝ, 0 < A ∧
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (n c N ctrl : ℕ)
        (data work scratch : ExtReg)
        (flag : ℕ)
        (hmod : ModMulCircuitWorkspaceOK data work)
        (hstep4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag)
        (hworkspace :
          Policy.GateWorkspaceOK P
            (CmodMulInPlaceCore
              c N ctrl data work scratch flag hmod hstep4)),
        n₀ ≤ n →
        data.width = n →
        n ≤ work.width →
        work.width ≤ cWork * n →
        scratch.width ≤ (cWork + 4) * n →
        (loweredGateCountFor nm (Basis := Basis) P
          (CmodMulInPlaceCore
            c N ctrl data work scratch flag hmod hstep4) hworkspace : ℝ)
          ≤ A * Real.rpow (n : ℝ) (γ) := by
  rcases hPhase with ⟨Cp, hCp, np, hnp, hPhase⟩
  rcases hCPhase with ⟨Cc, hCc, nc, hnc, hCPhase⟩
  rcases Policy.qftGateCountBoundFor_safeRate nm hQFT with ⟨Cq, hCq, nq, hnq, hQFT⟩
  let cMax : ℕ := max 2 (cWork + 5)
  let S : ℝ := Real.rpow (cMax : ℝ) γ
  have hcoreR : (s3 : ℝ) + 2 * (d4 : ℝ) + 2 ≤ (κ : ℝ) := by exact_mod_cast hcore
  let L : ℝ := (κ : ℝ) * cMax + 20
  let A : ℝ := (3 * Cp + 2 * Cc + 8 * Cq) * S + L + 1
  have hS : 0 < S := by
    dsimp [S, cMax]
    positivity
  have hL : 0 ≤ L := by
    dsimp [L]
    positivity
  have hA : 0 < A := by
    dsimp [A]
    positivity
  refine ⟨A, hA, max np (max nc nq), by omega, ?_⟩
  intro n c N ctrl data work scratch flag hmod hstep4 hworkspace hn hdata
    hworkLower hworkUpper hscratchUpper
  have hn1 : 1 ≤ n := le_trans hnp (le_trans (Nat.le_max_left _ _) hn)
  have hnp' : np ≤ n := le_trans (Nat.le_max_left _ _) hn
  have hnc' : nc ≤ n :=
    le_trans (Nat.le_max_left nc nq)
      (le_trans (Nat.le_max_right np (max nc nq)) hn)
  have hnq' : nq ≤ n :=
    le_trans (Nat.le_max_right nc nq)
      (le_trans (Nat.le_max_right np (max nc nq)) hn)
  have hcarry :
      (data.grow 1).width = n + 1 := by
    rw [ExtReg.width_grow data 1 hmod.data_canGrow_one, hdata]
  have hcMaxTwo : 2 ≤ cMax := Nat.le_max_left _ _
  have hcMaxWork : cWork ≤ cMax := by
    exact (Nat.le_add_right cWork 5).trans (Nat.le_max_right _ _)
  have hcMaxScratch : cWork + 4 ≤ cMax := by
    exact (Nat.le_succ (cWork + 4)).trans (Nat.le_max_right _ _)
  have hnCarry : n + 1 ≤ 2 * n := by omega
  have hworkMax : work.width ≤ cMax * n := by
    exact hworkUpper.trans (Nat.mul_le_mul_right n hcMaxWork)
  have hscratchMax : scratch.width ≤ cMax * n := by
    exact hscratchUpper.trans (Nat.mul_le_mul_right n hcMaxScratch)
  have hcarryMax : (data.grow 1).width ≤ cMax * n := by
    rw [hcarry]
    exact hnCarry.trans (Nat.mul_le_mul_right n hcMaxTwo)
  have hdataMax : data.width ≤ cMax * n := by
    rw [hdata]
    have : 1 ≤ cMax := by omega
    nlinarith
  have hmaxDataWork :
      max (regSize data.active) (regSize work.active) ≤ cMax * n := by
    simpa [ExtReg.width] using max_le hdataMax hworkMax
  have hmaxCarryWork :
      max (regSize (data.grow 1).active) (regSize work.active) ≤ cMax * n := by
    simpa [ExtReg.width] using max_le hcarryMax hworkMax
  have hmaxWorkCarry :
      max (regSize work.active) (regSize (data.grow 1).active) ≤ cMax * n := by
    simpa [ExtReg.width] using max_le hworkMax hcarryMax
  have hmaxWorkScratch :
      max (regSize work.active) (regSize scratch.active) ≤ cMax * n := by
    simpa [ExtReg.width] using max_le hworkMax hscratchMax
  let hws1 := hworkspace.1
  let hws2 := hworkspace.2.1
  let hws3 := hworkspace.2.2.1
  let hws4 := hworkspace.2.2.2.1
  let hws5 := hworkspace.2.2.2.2
  have hC1 := hCPhase ctrl
    ((2 * (((c + N - 1) % N : ℕ) : ℚ)) / (N : ℚ))
    data.active work.active hmod.step1Workspace hws1.2.1
  have hC1' := hC1 (by
    have : n ≤ max (regSize data.active) (regSize work.active) := by
      rw [← hdata]
      simp[ExtReg.width]
    exact hnc'.trans this)
  have hC5 := hCPhase ctrl
    ((2 * (((step5Constant c N) % N : ℕ) : ℚ)) / (N : ℚ))
    (data.grow 1).active work.active hmod.step5Workspace hws5.2.1
  have hC5' := hC5 (by
    have : n ≤ max (regSize (data.grow 1).active) (regSize work.active) := by
      have : n ≤ (data.grow 1).width := by rw [hcarry]; omega
      have hle :
          (data.grow 1).width ≤
            max (regSize (data.grow 1).active) (regSize work.active) := by
        simp [ExtReg.width]
      exact this.trans hle
    exact hnc'.trans this)
  have hP2 := hPhase
    ((2 * (N : ℚ)) /
      (2 : ℚ) ^ (regSize work.active + regSize (data.grow 1).active))
    work.active (data.grow 1).active hmod.step2Workspace hws2.2.1
  have hP2' := hP2 (by
    have : n ≤ max (regSize work.active) (regSize (data.grow 1).active) := by
      have : n ≤ (data.grow 1).width := by rw [hcarry]; omega
      have hle :
          (data.grow 1).width ≤
            max (regSize work.active) (regSize (data.grow 1).active) := by
        simp [ExtReg.width]
      exact this.trans hle
    exact hnp'.trans this)
  have hQ1 := hQFT hmod.step1Workspace.zExt hws1.2.2 (by
    simpa using hnq'.trans hworkLower)
  have hQ2a := hQFT hmod.step2Workspace.zExt hws2.1 (by
    rw [width_step2Workspace_zExt]
    omega)
  have hQ2b := hQFT hmod.step2Workspace.zExt hws2.2.2 (by
    rw [width_step2Workspace_zExt]
    omega)
  have hQ5 := hQFT hmod.step5Workspace.zExt hws5.2.2 (by
    simpa using hnq'.trans hworkLower)
  have hStep4ZExt : hstep4.mulWorkspace.zExt = scratch := by
    rw [Gate.PhaseProdWorkspace.zExt, ExtReg.withReserve, ExtReg.mk.injEq]
    exact ⟨rfl, hstep4.mul_zReserve_eq⟩
  have hscratchLower : n ≤ scratch.width := by
    change n ≤ regSize scratch.active
    rw [hstep4.scratch_width]
    unfold cmpLtNWWidth
    have hnWork : n ≤ regSize work.active := by
      simpa [ExtReg.width] using hworkLower
    omega
  have hP4 := hPhase
    ((2 * (N : ℚ)) /
      (ASize hstep4.mulWorkspace.zExt.active : ℚ))
    work.active scratch.active hstep4.mulWorkspace hws4.1.2.1
  have hP4' := hP4 (by
    have hnMax : n ≤
        max (regSize work.active) (regSize scratch.active) := by
      exact hworkLower.trans (by simp [ExtReg.width])
    exact hnp'.trans hnMax)
  have hQ4a := hQFT hstep4.mulWorkspace.zExt hws4.1.1 (by
    rw [hStep4ZExt]
    exact hnq'.trans hscratchLower)
  have hQ4b := hQFT hstep4.mulWorkspace.zExt hws4.1.2.2 (by
    rw [hStep4ZExt]
    exact hnq'.trans hscratchLower)
  have hscaleDataWork :=
    rpow_le_constPow_mul_rpow γ cMax
      (max (regSize data.active) (regSize work.active)) n hγ hmaxDataWork
  have hscaleCarryWork :=
    rpow_le_constPow_mul_rpow γ cMax
      (max (regSize (data.grow 1).active) (regSize work.active)) n hγ hmaxCarryWork
  have hscaleWorkCarry :=
    rpow_le_constPow_mul_rpow γ cMax
      (max (regSize work.active) (regSize (data.grow 1).active)) n hγ hmaxWorkCarry
  have hscaleWork :=
    rpow_le_constPow_mul_rpow γ cMax work.width n hγ hworkMax
  have hscaleCarry :=
    rpow_le_constPow_mul_rpow γ cMax (data.grow 1).width n hγ hcarryMax
  have hscaleWorkScratch :=
    rpow_le_constPow_mul_rpow γ cMax
      (max (regSize work.active) (regSize scratch.active)) n hγ
      hmaxWorkScratch
  have hscaleScratch :=
    rpow_le_constPow_mul_rpow γ cMax scratch.width n hγ hscratchMax
  have hC1b :
      (loweredGateCountFor nm (Basis := Basis) P
        (Gate.CPhaseProdUsing ctrl
          ((2 * (((c + N - 1) % N : ℕ) : ℚ)) / (N : ℚ))
          data.active work.active hmod.step1Workspace) hws1.2.1 : ℝ)
        ≤ Cc * S * Real.rpow (n : ℝ) γ := by
    have hmaxPos :
        1 ≤ max (regSize data.active) (regSize work.active) := by
      have hnMax :
          n ≤ max (regSize data.active) (regSize work.active) := by
        rw [← hdata]
        simp [ExtReg.width]
      exact hn1.trans hnMax
    have hsafe :
        rpowSafeRate γ
            (max (regSize data.active) (regSize work.active)) =
          Real.rpow
            ((max (regSize data.active) (regSize work.active) : ℕ) : ℝ)
            (γ) := by
      simp [rpowSafeRate, max_eq_right hmaxPos]
    rw [hsafe] at hC1'
    have hb :=
      hC1'.trans
        (mul_le_mul_of_nonneg_left hscaleDataWork (le_of_lt hCc))
    simpa [loweredGateCountFor, S, mul_assoc] using hb
  have hC5b :
      (loweredGateCountFor nm (Basis := Basis) P
        (Gate.CPhaseProdUsing ctrl
          ((2 * (((step5Constant c N) % N : ℕ) : ℚ)) / (N : ℚ))
          (data.grow 1).active work.active hmod.step5Workspace) hws5.2.1 : ℝ)
        ≤ Cc * S * Real.rpow (n : ℝ) γ := by
    have hmaxPos :
        1 ≤
          max (regSize (data.grow 1).active) (regSize work.active) := by
      have hnCarry' : n ≤ (data.grow 1).width := by
        rw [hcarry]
        omega
      have hcarryMax' :
          (data.grow 1).width ≤
            max (regSize (data.grow 1).active) (regSize work.active) := by
        simp [ExtReg.width]
      exact hn1.trans (hnCarry'.trans hcarryMax')
    have hsafe :
        rpowSafeRate γ
            (max (regSize (data.grow 1).active) (regSize work.active)) =
          Real.rpow
            ((max (regSize (data.grow 1).active)
              (regSize work.active) : ℕ) : ℝ)
            (γ) := by
      simp [rpowSafeRate, max_eq_right hmaxPos]
    rw [hsafe] at hC5'
    have hb :=
      hC5'.trans
        (mul_le_mul_of_nonneg_left hscaleCarryWork (le_of_lt hCc))
    simpa [loweredGateCountFor, S, mul_assoc] using hb
  have hP2b :
      (loweredGateCountFor nm (Basis := Basis) P
        (Gate.PhaseProdUsing
          ((2 * (N : ℚ)) /
            (2 : ℚ) ^ (regSize work.active + regSize (data.grow 1).active))
          work.active (data.grow 1).active hmod.step2Workspace) hws2.2.1 : ℝ)
        ≤ Cp * S * Real.rpow (n : ℝ) γ := by
    have hb :=
      hP2'.trans
        (mul_le_mul_of_nonneg_left hscaleWorkCarry (le_of_lt hCp))
    simpa [loweredGateCountFor, S, mul_assoc] using hb
  have hQ1b :
      (loweredGateCountFor nm (Basis := Basis) P
        (Gate.QFT hmod.step1Workspace.zExt) hws1.2.2 : ℝ)
        ≤ Cq * S * Real.rpow (n : ℝ) γ := by
    rw [width_step1Workspace_zExt] at hQ1
    have hsafe : rpowSafeRate γ work.width =
        Real.rpow (work.width : ℝ) (γ) := by
      simp [rpowSafeRate, max_eq_right (hworkLower.trans' hn1)]
    rw [hsafe] at hQ1
    have hb :=
      hQ1.trans (mul_le_mul_of_nonneg_left hscaleWork (le_of_lt hCq))
    simpa [loweredGateCountFor, Policy.lowerGate, S, mul_assoc] using hb
  have hQ2ab :
      (loweredGateCountFor nm (Basis := Basis) P
        (Gate.QFT hmod.step2Workspace.zExt) hws2.1 : ℝ)
        ≤ Cq * S * Real.rpow (n : ℝ) γ := by
    rw [width_step2Workspace_zExt] at hQ2a
    rw [← ExtReg.width_grow data 1 hmod.data_canGrow_one] at hQ2a
    have hcarryPos : 1 ≤ (data.grow 1).width := by rw [hcarry]; omega
    have hsafe : rpowSafeRate γ (data.grow 1).width =
        Real.rpow ((data.grow 1).width : ℝ) (γ) := by
      simp [rpowSafeRate, max_eq_right hcarryPos]
    rw [hsafe] at hQ2a
    have hb :=
      hQ2a.trans (mul_le_mul_of_nonneg_left hscaleCarry (le_of_lt hCq))
    simpa [loweredGateCountFor, Policy.lowerGate, S, mul_assoc] using hb
  have hQ2bb :
      (loweredGateCountFor nm (Basis := Basis) P
        (Gate.QFT hmod.step2Workspace.zExt) hws2.2.2 : ℝ)
        ≤ Cq * S * Real.rpow (n : ℝ) γ := by
    rw [width_step2Workspace_zExt] at hQ2b
    rw [← ExtReg.width_grow data 1 hmod.data_canGrow_one] at hQ2b
    have hcarryPos : 1 ≤ (data.grow 1).width := by rw [hcarry]; omega
    have hsafe : rpowSafeRate γ (data.grow 1).width =
        Real.rpow ((data.grow 1).width : ℝ) (γ) := by
      simp [rpowSafeRate, max_eq_right hcarryPos]
    rw [hsafe] at hQ2b
    have hb :=
      hQ2b.trans (mul_le_mul_of_nonneg_left hscaleCarry (le_of_lt hCq))
    simpa [loweredGateCountFor, Policy.lowerGate, S, mul_assoc] using hb
  have hQ5b :
      (loweredGateCountFor nm (Basis := Basis) P
        (Gate.QFT hmod.step5Workspace.zExt) hws5.2.2 : ℝ)
        ≤ Cq * S * Real.rpow (n : ℝ) γ := by
    rw [width_step5Workspace_zExt] at hQ5
    have hsafe : rpowSafeRate γ work.width =
        Real.rpow (work.width : ℝ) (γ) := by
      simp [rpowSafeRate, max_eq_right (hworkLower.trans' hn1)]
    rw [hsafe] at hQ5
    have hb :=
      hQ5.trans (mul_le_mul_of_nonneg_left hscaleWork (le_of_lt hCq))
    simpa [loweredGateCountFor, Policy.lowerGate, S, mul_assoc] using hb
  have hP4b :
      (loweredGateCountFor nm (Basis := Basis) P
        (Gate.PhaseProdUsing
          ((2 * (N : ℚ)) /
            (ASize hstep4.mulWorkspace.zExt.active : ℚ))
          work.active scratch.active hstep4.mulWorkspace) hws4.1.2.1 : ℝ)
        ≤ Cp * S * Real.rpow (n : ℝ) γ := by
    have hb :=
      hP4'.trans
        (mul_le_mul_of_nonneg_left hscaleWorkScratch (le_of_lt hCp))
    simpa [loweredGateCountFor, S, mul_assoc] using hb
  have hQ4ab :
      (loweredGateCountFor nm (Basis := Basis) P
        (Gate.QFT hstep4.mulWorkspace.zExt) hws4.1.1 : ℝ)
        ≤ Cq * S * Real.rpow (n : ℝ) γ := by
    have hQ4a' :
        (LowGate.gateCount (shorGateCostModelFor nm)
          (Policy.lowerQFT P hstep4.mulWorkspace.zExt hws4.1.1) : ℝ) ≤
          Cq * rpowSafeRate γ scratch.width := by
      simpa only [hStep4ZExt] using hQ4a
    have hsafe : rpowSafeRate γ scratch.width =
        Real.rpow (scratch.width : ℝ) (γ) := by
      have hscratchOne : 1 ≤ scratch.width := hn1.trans hscratchLower
      simp [rpowSafeRate, max_eq_right hscratchOne]
    rw [hsafe] at hQ4a'
    have hb :=
      hQ4a'.trans
        (mul_le_mul_of_nonneg_left hscaleScratch (le_of_lt hCq))
    simpa [loweredGateCountFor, Policy.lowerGate, S, mul_assoc] using hb
  have hQ4bb :
      (loweredGateCountFor nm (Basis := Basis) P
        (Gate.QFT hstep4.mulWorkspace.zExt) hws4.1.2.2 : ℝ)
        ≤ Cq * S * Real.rpow (n : ℝ) γ := by
    have hQ4b' :
        (LowGate.gateCount (shorGateCostModelFor nm)
          (Policy.lowerQFT P hstep4.mulWorkspace.zExt hws4.1.2.2) : ℝ) ≤
          Cq * rpowSafeRate γ scratch.width := by
      simpa only [hStep4ZExt] using hQ4b
    have hsafe : rpowSafeRate γ scratch.width =
        Real.rpow (scratch.width : ℝ) (γ) := by
      have hscratchOne : 1 ≤ scratch.width := hn1.trans hscratchLower
      simp [rpowSafeRate, max_eq_right hscratchOne]
    rw [hsafe] at hQ4b'
    have hb :=
      hQ4b'.trans
        (mul_le_mul_of_nonneg_left hscaleScratch (le_of_lt hCq))
    simpa [loweredGateCountFor, Policy.lowerGate, S, mul_assoc] using hb
  have hH1 :
      (loweredGateCountFor nm (Basis := Basis) P
        (H_reg work.active) hws1.1 : ℝ) ≤ cWork * n := by
    rw [lowered_H_reg_gateCount]
    exact_mod_cast hworkUpper
  have hH5 :
      (loweredGateCountFor nm (Basis := Basis) P
        (H_reg work.active) hws5.1 : ℝ) ≤ cWork * n := by
    rw [lowered_H_reg_gateCount]
    exact_mod_cast hworkUpper
  have hbaseNonneg : 0 ≤ Real.rpow (n : ℝ) γ :=
    Real.rpow_nonneg (by positivity) _
  have hbaseOne : 1 ≤ Real.rpow (n : ℝ) γ := by
    have hα : 0 ≤ γ := by
      linarith [hγ]
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    simpa using Real.one_rpow γ ▸
      Real.rpow_le_rpow (by norm_num) hnR hα
  have hnRate : (n : ℝ) ≤ Real.rpow (n : ℝ) γ := by
    simpa using natCast_le_rpow_of_one_lt hγ hn1
  have hscratchSucc : scratch.width + 1 ≤ cMax * n := by
    have hcMaxSucc : cWork + 5 ≤ cMax := Nat.le_max_right _ _
    calc
      scratch.width + 1 ≤ (cWork + 4) * n + 1 :=
        Nat.add_le_add_right hscratchUpper 1
      _ ≤ (cWork + 5) * n := by
        calc
          (cWork + 4) * n + 1 ≤ (cWork + 4) * n + n :=
            Nat.add_le_add_left hn1 _
          _ = (cWork + 5) * n := by ring
      _ ≤ cMax * n := Nat.mul_le_mul_right n hcMaxSucc
  have hS3Nat := hS3 N (data.grow 1) scratch flag hws3
  have hS3Nat' :
      loweredGateCountFor nm (Basis := Basis) P
          (step3 N (data.grow 1) scratch flag) hws3 ≤
        s3 * (cMax * n) := by
    exact hS3Nat.trans
      (Nat.mul_le_mul_left s3 hscratchSucc)
  have hS3 :
      (loweredGateCountFor nm (Basis := Basis) P
        (step3 N (data.grow 1) scratch flag) hws3 : ℝ)
        ≤ (s3 : ℝ) * (cMax : ℝ) * Real.rpow (n : ℝ) γ := by
    have hS3R :
        (loweredGateCountFor nm (Basis := Basis) P
          (step3 N (data.grow 1) scratch flag) hws3 : ℝ) ≤
        (s3 * (cMax * n) : ℕ) := by
      exact_mod_cast hS3Nat'
    push_cast at hS3R
    calc
      _ ≤ (s3 : ℝ) * ((cMax : ℝ) * n) := hS3R
      _ = ((s3 : ℝ) * (cMax : ℝ)) * n := by ring
      _ ≤ ((s3 : ℝ) * (cMax : ℝ)) * Real.rpow (n : ℝ) γ :=
        mul_le_mul_of_nonneg_left hnRate (by positivity)
  have hDiffNat := hD (data.grow 1) work scratch hstep4.data_can_grow hws4.2.1
  have hDiff :
      (loweredGateCountFor nm (Basis := Basis) P
        (cmpLtNWDifference (data.grow 1) work scratch
          hstep4.data_can_grow) hws4.2.1 : ℝ)
        ≤ ((d4 : ℝ) * (cMax : ℝ) + 4) * n := by
    have hDiffR :
        (loweredGateCountFor nm (Basis := Basis) P
          (cmpLtNWDifference (data.grow 1) work scratch
            hstep4.data_can_grow) hws4.2.1 : ℝ)
          ≤ (d4 * scratch.width + 4 : ℕ) := by
      exact_mod_cast hDiffNat
    have hsR : (scratch.width : ℝ) ≤ (cMax : ℝ) * n := by
      have hsCast : (scratch.width : ℝ) ≤ ((cMax * n : ℕ) : ℝ) :=
        Nat.cast_le.mpr hscratchMax
      simpa only [Nat.cast_mul] using hsCast
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    push_cast at hDiffR
    have h20 : (0 : ℝ) ≤ (d4 : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ 4 := by norm_num
    have h4n : (4 : ℝ) ≤ 4 * n := by
      simpa using mul_le_mul_of_nonneg_left hnR h4
    calc
      _ ≤ (d4 : ℝ) * (scratch.width : ℝ) + 4 := hDiffR
      _ ≤ (d4 : ℝ) * ((cMax : ℝ) * n) + 4 := by
        simpa [add_comm] using
          add_le_add_right
            (mul_le_mul_of_nonneg_left hsR h20) 4
      _ ≤ (d4 : ℝ) * ((cMax : ℝ) * n) + 4 * n :=
        by
          simpa [add_comm] using
            add_le_add_left h4n ((d4 : ℝ) * ((cMax : ℝ) * n))
      _ = ((d4 : ℝ) * (cMax : ℝ) + 4) * n := by ring
  have hFast :
      (loweredGateCountFor nm (Basis := Basis) P
        (fastConstMulInto N work scratch hstep4.mulWorkspace)
          hws4.1 : ℝ)
        ≤ (Cp + 2 * Cq) * S * Real.rpow (n : ℝ) γ := by
    rw [fastConstMulInto_gateCount_decompose]
    push_cast
    calc
      _ ≤ Cq * S * Real.rpow (n : ℝ) γ +
          Cp * S * Real.rpow (n : ℝ) γ +
          Cq * S * Real.rpow (n : ℝ) γ := by
        gcongr
      _ = (Cp + 2 * Cq) * S * Real.rpow (n : ℝ) γ := by ring
  have hS4 :
      (loweredGateCountFor nm (Basis := Basis) P
        (step4 N (data.grow 1) work scratch flag hstep4) hws4 : ℝ)
        ≤ (2 * Cp + 4 * Cq) * S * Real.rpow (n : ℝ) γ +
          (2 * (d4 : ℝ) * (cMax : ℝ) + 9) *
            Real.rpow (n : ℝ) γ := by
    rw [step4_gateCount_decompose]
    push_cast
    calc
      _ ≤ 2 * ((Cp + 2 * Cq) * S * Real.rpow (n : ℝ) γ) +
          2 * (((d4 : ℝ) * (cMax : ℝ) + 4) * n) + 1 := by
        gcongr
      _ = (2 * Cp + 4 * Cq) * S * Real.rpow (n : ℝ) γ +
          (2 * (d4 : ℝ) * (cMax : ℝ) + 8) * n + 1 := by ring
      _ ≤ (2 * Cp + 4 * Cq) * S * Real.rpow (n : ℝ) γ +
          (2 * (d4 : ℝ) * (cMax : ℝ) + 9) *
            Real.rpow (n : ℝ) γ := by
        have hcNonneg : 0 ≤ (2 * (d4 : ℝ) * (cMax : ℝ) + 8) := by positivity
        have hlin := mul_le_mul_of_nonneg_left hnRate hcNonneg
        have htail :
            (2 * (d4 : ℝ) * (cMax : ℝ) + 8) * n + 1 ≤
              (2 * (d4 : ℝ) * (cMax : ℝ) + 9) *
                Real.rpow (n : ℝ) γ := by
          calc
            _ ≤ (2 * (d4 : ℝ) * (cMax : ℝ) + 8) *
                  Real.rpow (n : ℝ) γ +
                Real.rpow (n : ℝ) γ :=
              add_le_add hlin hbaseOne
            _ = _ := by ring
        simpa [add_comm, add_left_comm, add_assoc] using
          add_le_add_left htail
            ((2 * Cp + 4 * Cq) * S * Real.rpow (n : ℝ) γ)
  rw [test_core_expand nm (Basis := Basis) P c N ctrl data work scratch flag
    hmod hstep4 hworkspace]
  rw [step1_gateCount_decompose, step2_gateCount_decompose, step5_gateCount_decompose]
  push_cast
  dsimp [A, L] at hC1b hC5b hP2b hP4b
  dsimp [A, L] at hQ1b hQ2ab hQ2bb hQ5b hQ4ab hQ4bb
  dsimp [A, L] at hS3 hS4 hnRate hbaseNonneg ⊢
  calc
    _ ≤
        ((cWork : ℝ) * n +
            Cc * S * Real.rpow (n : ℝ) (γ) +
            Cq * S * Real.rpow (n : ℝ) (γ)) +
          (Cq * S * Real.rpow (n : ℝ) (γ) +
            Cp * S * Real.rpow (n : ℝ) (γ) +
            Cq * S * Real.rpow (n : ℝ) (γ)) +
          (s3 : ℝ) * (cMax : ℝ) *
            Real.rpow (n : ℝ) (γ) +
          ((2 * Cp + 4 * Cq) * S *
              Real.rpow (n : ℝ) (γ) +
            (2 * (d4 : ℝ) * (cMax : ℝ) + 9) *
              Real.rpow (n : ℝ) (γ)) +
          ((cWork : ℝ) * n +
            Cc * S * Real.rpow (n : ℝ) (γ) +
            Cq * S * Real.rpow (n : ℝ) (γ)) := by
      gcongr <;> assumption
    _ =
        (3 * Cp + 2 * Cc + 8 * Cq) * S *
            Real.rpow (n : ℝ) (γ) +
          (((s3 : ℝ) + 2 * (d4 : ℝ)) * (cMax : ℝ) + 9) *
            Real.rpow (n : ℝ) (γ) +
          2 * cWork * n := by
      ring
    _ ≤
        (3 * Cp + 2 * Cc + 8 * Cq) * S *
            Real.rpow (n : ℝ) (γ) +
          (((s3 : ℝ) + 2 * (d4 : ℝ) + 2) * (cMax : ℝ) + 9) *
            Real.rpow (n : ℝ) (γ) := by
      have hcWorkR : (cWork : ℝ) ≤ cMax := by exact_mod_cast hcMaxWork
      have hlin : (2 : ℝ) * cWork * n ≤
          (2 : ℝ) * cMax *
            Real.rpow (n : ℝ) (γ) := by
        calc
          (2 : ℝ) * cWork * n ≤ 2 * cMax * n := by
            gcongr
          _ ≤ 2 * cMax *
              Real.rpow (n : ℝ) (γ) := by
            exact mul_le_mul_of_nonneg_left hnRate (by positivity)
      nlinarith
    _ =
        ((3 * Cp + 2 * Cc + 8 * Cq) * S +
            (((s3 : ℝ) + 2 * (d4 : ℝ) + 2) * (cMax : ℝ) + 9)) *
          Real.rpow (n : ℝ) (γ) := by
      ring
    _ ≤
        ((3 * Cp + 2 * Cc + 8 * Cq) * S +
            ((κ : ℝ) * (cMax : ℝ) + 20)) *
          Real.rpow (n : ℝ) (γ) := by
      apply mul_le_mul_of_nonneg_right _ hbaseNonneg
      nlinarith
    _ ≤
        ((3 * Cp + 2 * Cc + 8 * Cq) * S +
            ((κ : ℝ) * (cMax : ℝ) + 20) + 1) *
          Real.rpow (n : ℝ) (γ) := by
      nlinarith

/-- The method-independent core bound, instantiated: `step3Slope`, `diffSlope` and `coreSlope` are
`200, 43, 300` for `oneQubit` and `100, 20, 150` (the pre-swap values) for `scratch`. -/
def coreSlope : NegationMethod → ℕ
  | .oneQubit => 300
  | .scratch => 150

theorem slopes_core_le : ∀ nm : NegationMethod, step3Slope nm + 2 * diffSlope nm + 2 ≤ coreSlope nm := by
  intro nm; cases nm <;> decide

/-- A full controlled modular-multiplication core costs one PhaseProduct-rate term at the data width, under
either negation method. -/
lemma cmodMulInPlaceCore_gateCount_phase_bound
    {Basis : Type u}
    [RegEncoding Basis]
    (cWork : ℕ)
    (P : ShorLoweringPolicy) (hγ : 1 < γ)
    (hPhase : Policy.PhaseProductGateCountBoundFor nm (Basis := Basis) P γ)
    (hCPhase : Policy.CPhaseProductGateCountBoundFor nm (Basis := Basis) P γ)
    (hQFT : Policy.QFTGateCountBoundFor nm (Basis := Basis) P γ) :
    ∃ A : ℝ, 0 < A ∧

    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (n c N ctrl : ℕ)
        (data work scratch : ExtReg)
        (flag : ℕ)
        (hmod : ModMulCircuitWorkspaceOK data work)
        (hstep4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag)
        (hworkspace :
          Policy.GateWorkspaceOK P
            (CmodMulInPlaceCore
              c N ctrl data work scratch flag hmod hstep4)),
        n₀ ≤ n →
        data.width = n →
        n ≤ work.width →
        work.width ≤ cWork * n →
        scratch.width ≤ (cWork + 4) * n →
        (loweredGateCountFor nm (Basis := Basis) P
          (CmodMulInPlaceCore
            c N ctrl data work scratch flag hmod hstep4) hworkspace : ℝ)
          ≤ A * Real.rpow (n : ℝ) (γ) :=
  cmodMulInPlaceCore_gateCount_phase_bound_of_slopes nm cWork P hγ hPhase hCPhase hQFT
    (step3Slope nm) (diffSlope nm) (coreSlope nm) (slopes_core_le nm)
    (fun N dataCarry scratch flag hws =>
      step3_gateCount_le nm (Basis := Basis) P N dataCarry scratch flag hws)
    (fun dataCarry work scratch hdata hws =>
      cmpLtNWDifference_gateCount_le nm (Basis := Basis) P dataCarry work scratch hdata hws)

end ModMulCoreBound

/-! ---------------------------------------------------------
    Modular exponentiation

A modular exponentiation circuit is a list recursion over controlled
modular-multiplication cores. This section turns the one-core estimate into the
loop estimate by summing over the control register.
--------------------------------------------------------- -/

section ModExpBound

set_option maxHeartbeats 800000 in
/--
If one controlled modular multiplication costs at most
`A * n^(γ)`, the loop over at most `2*n` controls costs
at most `2*A*n*n^(γ)`.
-/
lemma modExpApproxValid_gateCount_phase_bound_of_core
    {Basis : Type u}
    [RegEncoding Basis]
    (cWork : ℕ)
    (P : ShorLoweringPolicy)
    (A : ℝ)
    (hA : 0 < A)
    (nCore : ℕ)
    (hnCore : 1 ≤ nCore)
    (hCore :
      ∀ (n c N ctrl : ℕ)
        (data work scratch : ExtReg)
        (flag : ℕ)
        (hmod : ModMulCircuitWorkspaceOK data work)
        (hstep4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag)
        (hworkspace :
          Policy.GateWorkspaceOK P
            (CmodMulInPlaceCore
              c N ctrl data work scratch flag hmod hstep4)),
        nCore ≤ n →
        data.width = n →
        n ≤ work.width →
        work.width ≤ cWork * n →
        scratch.width ≤ (cWork + 4) * n →
        (loweredGateCountFor nm (Basis := Basis) P
          (CmodMulInPlaceCore
            c N ctrl data work scratch flag hmod hstep4) hworkspace : ℝ)
          ≤ A * Real.rpow (n : ℝ) (γ)) :
    ∃ B : ℝ, 0 < B ∧
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (n a N : ℕ)
        (x data work scratch : ExtReg)
        (flag : ℕ)
        (hmod : ModMulCircuitWorkspaceOK data work)
        (hstep4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag)
        (hworkspace :
          Policy.GateWorkspaceOK P
            (modExpApproxValid
              a N x.active data work scratch flag hmod hstep4)),
        n₀ ≤ n →
        ShorGateCountLayout cWork n
          x data work scratch flag →
        (loweredGateCountFor nm (Basis := Basis) P
          (modExpApproxValid
            a N x.active data work scratch flag hmod hstep4) hworkspace : ℝ)
          ≤ B * (n : ℝ) *
            Real.rpow (n : ℝ) (γ) := by
  refine ⟨2 * A, by positivity, nCore, hnCore, ?_⟩
  intro n a N x data work scratch flag hmod hstep4 hworkspace hn hLayout
  rcases hLayout with
    ⟨hDataSize, _hxLower, hxUpper,
      hworkLower, hworkUpper, hscratchUpper, _hRegisterLayout⟩
  let R : ℝ :=
    Real.rpow (n : ℝ) (γ)
  have hRNonneg : 0 ≤ R := by
    exact Real.rpow_nonneg (by positivity) _
  have hARNonneg : 0 ≤ A * R :=
    mul_nonneg (le_of_lt hA) hRNonneg
  have hSteps :
      ∀ (e : ℕ) (ctrls : List ℕ)
        (hws :
          Policy.GateWorkspaceOK P
            (modExpApproxStepsValid
              a N data work scratch flag hmod hstep4 e ctrls)),
        (loweredGateCountFor nm (Basis := Basis) P
          (modExpApproxStepsValid
            a N data work scratch flag hmod hstep4 e ctrls) hws : ℝ)
          ≤ (ctrls.length : ℝ) * (A * R) := by
    intro e ctrls
    induction ctrls generalizing e with
    | nil =>
        intro hws
        simp [modExpApproxStepsValid, loweredGateCountFor]
        rfl
    | cons ctrl ctrls ih =>
        intro hws
        let c : ℕ := (a ^ (2 ^ e)) % N
        have hHead :
            (loweredGateCountFor nm (Basis := Basis) P
              (CmodMulInPlaceCore
                c N ctrl data work scratch flag hmod hstep4) hws.1 : ℝ)
              ≤ A * R := by
          simpa [c, R] using
            hCore n c N ctrl data work scratch flag hmod hstep4 hws.1
              hn hDataSize hworkLower hworkUpper hscratchUpper
        have hTail :
            (loweredGateCountFor nm (Basis := Basis) P
              (modExpApproxStepsValid
                a N data work scratch flag hmod hstep4 (e + 1) ctrls) hws.2 : ℝ)
              ≤ (ctrls.length : ℝ) * (A * R) :=
          ih (e + 1) hws.2
        simp only [modExpApproxStepsValid, loweredGateCountFor_seq,
          List.length_cons]
        push_cast
        calc
          _ ≤ A * R + (ctrls.length : ℝ) * (A * R) :=
            add_le_add hHead hTail
          _ = ((ctrls.length : ℝ) + 1) * (A * R) := by
            ring
  have hAllSteps :=
    hSteps 0 x.active.qubits hworkspace
  have hxUpper' : x.active.qubits.length ≤ 2 * n := by
    simpa [regSize, Reg.width] using hxUpper
  have hxUpperR : (x.active.qubits.length : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast hxUpper'
  calc
    (loweredGateCountFor nm (Basis := Basis) P
        (modExpApproxValid
          a N x.active data work scratch flag hmod hstep4) hworkspace : ℝ)
        ≤ (x.active.qubits.length : ℝ) * (A * R) := by
          simpa [modExpApproxValid] using hAllSteps
    _ ≤ (2 * (n : ℝ)) * (A * R) :=
      mul_le_mul_of_nonneg_right hxUpperR hARNonneg
    _ =
        (2 * A) * (n : ℝ) *
          Real.rpow (n : ℝ) (γ) := by
      dsimp [R]
      ring

end ModExpBound

/-! ---------------------------------------------------------
    Order finding

The full approximate order-finding circuit wraps modular exponentiation with
input Hadamards, initialization of `y` to one, and the final inverse QFT. The
lemmas below add those costs to the modular-exponentiation estimate.
--------------------------------------------------------- -/

section OrderFindingBound

/-- Initializing the output register to `1` costs at most one primitive gate. -/
lemma lowered_initY1_gateCount_le
    {Basis : Type u}
    [RegEncoding Basis]
    (P : ShorLoweringPolicy)
    (y : Reg)
    (hworkspace : Policy.GateWorkspaceOK P (initY1 y)) :
    loweredGateCountFor nm (Basis := Basis) P
      (initY1 y) hworkspace ≤ 1 := by
  by_cases hnil : y.qubits = []
  · simp [initY1, hnil, loweredGateCountFor, Policy.lowerGate]
  · obtain ⟨q, tail, hcons⟩ := List.exists_cons_of_ne_nil hnil
    simp [initY1, hcons, loweredGateCountFor, Policy.lowerGate]

/-- Decomposes the order-finding circuit into Hadamards, initialization, modular exponentiation, and inverse-QFT. -/
lemma orderFindingApprox_gateCount_decompose
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    (P : ShorLoweringPolicy)
    (a N : ℕ)
    (x y work scratch : ExtReg)
    (flag : ℕ)
    (hmod : ModMulCircuitWorkspaceOK y work)
    (hstep4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hworkspace :
      Policy.GateWorkspaceOK P
        (orderFindingApprox a N x y work scratch flag hmod hstep4)) :
    loweredGateCountFor nm (Basis := qs.Basis) P
        (orderFindingApprox a N x y work scratch flag hmod hstep4) hworkspace
      =
    loweredGateCountFor nm (Basis := qs.Basis) P
        (H_reg x.active) hworkspace.1
      +
    loweredGateCountFor nm (Basis := qs.Basis) P
        (initY1 y.active) hworkspace.2.1
      +
    loweredGateCountFor nm (Basis := qs.Basis) P
        (modExpApproxValid
          a N x.active y work scratch flag hmod hstep4) hworkspace.2.2.1
      +
    loweredGateCountFor nm (Basis := qs.Basis) P
        (IQFT x) hworkspace.2.2.2 := by
  simp [orderFindingApprox, IQFT]
  omega

set_option maxHeartbeats 800000 in
/--
Add the initial Hadamards, initialization `X`, and final inverse QFT to the
modular-exponentiation estimate.
-/
lemma orderFindingApproxLow_gateCount_phase_bound
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    (P : ShorLoweringPolicy) (hγ : 1 < γ)
    (cWork : ℕ)
    (hQFT : Policy.QFTGateCountBoundFor nm (Basis := qs.Basis) P γ)
    (B : ℝ)
    (hB : 0 < B)
    (nModExp : ℕ)
    (hnModExp : 1 ≤ nModExp)
    (hModExp :
      ∀ (n a N : ℕ)
        (x y work scratch : ExtReg)
        (flag : ℕ)
        (hmod : ModMulCircuitWorkspaceOK y work)
        (hstep4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
        (hworkspace :
          Policy.GateWorkspaceOK P
            (modExpApproxValid
              a N x.active y work scratch flag hmod hstep4)),
        nModExp ≤ n →
        ShorGateCountLayout cWork n x y work scratch flag →
        (loweredGateCountFor nm (Basis := qs.Basis) P
          (modExpApproxValid
            a N x.active y work scratch flag hmod hstep4) hworkspace : ℝ)
          ≤ B * (n : ℝ) *
            Real.rpow (n : ℝ) (γ)) :
    ∃ C : ℝ, 0 < C ∧
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (n a N : ℕ)
        (x y work scratch : ExtReg)
        (flag : ℕ)
        (hmod : ModMulCircuitWorkspaceOK y work)
        (hstep4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
        (hworkspace :
          Policy.GateWorkspaceOK P
            (orderFindingApprox a N x y work scratch flag hmod hstep4)),
        n₀ ≤ n →
        ShorGateCountLayout cWork n x y work scratch flag →
        (shorOrderFindingGateCountFor nm qs P
          a N x y work scratch flag hmod hstep4 hworkspace : ℝ)
          ≤ C *
            Real.rpow (n : ℝ)
              (1 + γ) := by
  rcases Policy.qftGateCountBoundFor_safeRate nm hQFT with ⟨Cq, hCq, nq, hnq, hQFT⟩
  let S : ℝ := Real.rpow (2 : ℝ) γ
  let C : ℝ := B + Cq * S + 4
  have hC : 0 < C := by
    dsimp [C, S]
    positivity
  refine ⟨C, hC, max nModExp nq, by omega, ?_⟩
  intro n a N x y work scratch flag hmod hstep4 hworkspace hn hLayout
  rcases hLayout with
    ⟨hySize, hxLower, hxUpper,
      hworkLower, hworkUpper, hscratchUpper, hRegisterLayout⟩
  have hn1 : 1 ≤ n :=
    hnModExp.trans ((Nat.le_max_left _ _).trans hn)
  have hnModExp' : nModExp ≤ n :=
    (Nat.le_max_left _ _).trans hn
  have hnq' : nq ≤ n :=
    (Nat.le_max_right _ _).trans hn
  have hLayout' :
      ShorGateCountLayout cWork n x y work scratch flag :=
    ⟨hySize, hxLower, hxUpper,
      hworkLower, hworkUpper, hscratchUpper, hRegisterLayout⟩
  have hM :=
    hModExp n a N x y work scratch flag hmod hstep4 hworkspace.2.2.1
      hnModExp' hLayout'
  have hHNat :=
    lowered_H_reg_gateCount nm (Basis := qs.Basis) P x.active hworkspace.1
  have hH :
      (loweredGateCountFor nm (Basis := qs.Basis) P
        (H_reg x.active) hworkspace.1 : ℝ) ≤ 2 * n := by
    rw [hHNat]
    exact_mod_cast hxUpper
  have hInitNat :=
    lowered_initY1_gateCount_le nm (Basis := qs.Basis) P y.active hworkspace.2.1
  have hInit :
      (loweredGateCountFor nm (Basis := qs.Basis) P
        (initY1 y.active) hworkspace.2.1 : ℝ) ≤ 1 := by
    exact_mod_cast hInitNat
  have hQ := hQFT x hworkspace.2.2.2 (hnq'.trans hxLower)
  have hsafeX :
      rpowSafeRate γ x.width =
        Real.rpow (x.width : ℝ) (γ) := by
    have hxPos : 1 ≤ x.width := by
      exact hn1.trans hxLower
    simp [rpowSafeRate, max_eq_right hxPos]
  rw [hsafeX] at hQ
  have hscaleX :=
    rpow_le_constPow_mul_rpow γ 2 x.width n hγ hxUpper
  have hQScaled :=
    hQ.trans (mul_le_mul_of_nonneg_left hscaleX (le_of_lt hCq))
  have hQ' :
      (loweredGateCountFor nm (Basis := qs.Basis) P
        (IQFT x) hworkspace.2.2.2 : ℝ)
        ≤ Cq * S * Real.rpow (n : ℝ) γ := by
    simpa [loweredGateCountFor, Policy.lowerGate, IQFT, S,
      LowGate.gateCount, mul_assoc] using hQScaled
  have hrateNonneg :
      0 ≤ Real.rpow (n : ℝ) γ :=
    Real.rpow_nonneg (by positivity) _
  have hrateOne :
      1 ≤ Real.rpow (n : ℝ) γ := by
    have hα : 0 ≤ γ := by
      linarith [hγ]
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    simpa using Real.one_rpow γ ▸
      Real.rpow_le_rpow (by norm_num) hnR hα
  have hBigRate :
      (n : ℝ) ^ (1 + γ) =
        (n : ℝ) * ((n : ℝ) ^ γ) := by
    calc
      (n : ℝ) ^ (1 + γ) =
          (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ γ :=
        Real.rpow_add (by positivity) 1 γ
      _ = (n : ℝ) * ((n : ℝ) ^ γ) := by
        congr 1
        exact Real.rpow_one (n : ℝ)
  change
    (loweredGateCountFor nm (Basis := qs.Basis) P
      (orderFindingApprox a N x y work scratch flag hmod hstep4) hworkspace : ℝ)
      ≤ C * Real.rpow (n : ℝ) (1 + γ)
  rw [orderFindingApprox_gateCount_decompose]
  push_cast
  dsimp [C]
  rw [hBigRate]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hH' : (2 : ℝ) * n ≤
      2 * (n * Real.rpow (n : ℝ) γ) := by
    nlinarith
  have hInit' : (1 : ℝ) ≤ n * Real.rpow (n : ℝ) γ := by
    nlinarith
  calc
    _ ≤
        2 * n + 1 +
          B * n * Real.rpow (n : ℝ) γ +
          Cq * S * Real.rpow (n : ℝ) γ := by
      gcongr
    _ ≤
        2 * (n * Real.rpow (n : ℝ) γ) +
          n * Real.rpow (n : ℝ) γ +
          B * n * Real.rpow (n : ℝ) γ +
          Cq * S * (n * Real.rpow (n : ℝ) γ) := by
      gcongr
      · exact mul_nonneg (le_of_lt hCq) (by
          dsimp [S]
          positivity)
      · simpa using
          (mul_le_mul_of_nonneg_right hnR hrateNonneg)
    _ =
        (B + Cq * S + 3) *
          (n * Real.rpow (n : ℝ) γ) := by
      ring
    _ ≤
        (B + Cq * S + 4) *
          (n * Real.rpow (n : ℝ) γ) := by
      have hbigNonneg :
          0 ≤ (n : ℝ) * Real.rpow (n : ℝ) γ :=
        mul_nonneg (by positivity) hrateNonneg
      gcongr
      norm_num

end OrderFindingBound

/-! ---------------------------------------------------------
    Exponent and register-width conversions

The component bound is expressed with the exponent `γ` and concrete
register widths from Shor's setup. These lemmas convert that form to
`shorGateRate ε n` and show the work-register precision overhead is eventually
linear.
--------------------------------------------------------- -/

section ExponentAndWidthConversions

/-- Converts the bound `γ ≤ 1 + ε` on the exponent into the final Shor comparison rate. -/
lemma phaseProduct_succ_rate_le_shorGateRate
    (ε γ : ℝ)
    (n : ℕ)
    (hn : 1 ≤ n)
    (hExponent : γ ≤ 1 + ε) :
    Real.rpow (n : ℝ) (1 + γ)
      ≤ shorGateRate ε n := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hExp :
      1 + γ ≤ 2 + ε := by
    linarith
  have hpow :=
    Real.rpow_le_rpow_of_exponent_le hnR hExp
  simpa [shorGateRate, max_eq_right hn] using hpow

/-- Shor's exponent register is at least as wide as the data register. -/
lemma shor_y_width_le_x_width
    (N : ℕ)
    (x y : ExtReg)
    (hN : 1 < N)
    (hx : regSize x.active = Nat.log2 (2 * N^2))
    (hy : regSize y.active = Nat.log2 (2 * N)) :
    regSize y.active ≤ regSize x.active := by
  rw [hx, hy]
  have harg : 2 * N ≤ 2 * N^2 := by
    nlinarith
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right harg

/-- Shor's exponent register is at most twice as wide as the data register. -/
lemma shor_x_width_le_two_y_width
    (N : ℕ)
    (x y : ExtReg)
    (hN : 1 < N)
    (hx : regSize x.active = Nat.log2 (2 * N^2))
    (hy : regSize y.active = Nat.log2 (2 * N)) :
    regSize x.active ≤ 2 * regSize y.active := by
  have hNne : N ≠ 0 := by omega
  have hNsqne : N ^ 2 ≠ 0 := by positivity
  have hN_lt_pow :
      N < 2 ^ (Nat.log2 N + 1) :=
    (Nat.log2_lt hNne).mp (by omega)
  have hsq :
      N ^ 2 < (2 ^ (Nat.log2 N + 1)) ^ 2 := by
    nlinarith
  have hpow_eq :
      (2 ^ (Nat.log2 N + 1)) ^ 2 =
        2 ^ (2 * Nat.log2 N + 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have hsq' :
      N ^ 2 < 2 ^ (2 * Nat.log2 N + 2) := by
    calc
      N ^ 2 < (2 ^ (Nat.log2 N + 1)) ^ 2 := hsq
      _ = 2 ^ (2 * Nat.log2 N + 2) := hpow_eq
  have hlogSq :
      Nat.log2 (N ^ 2) < 2 * Nat.log2 N + 2 :=
    (Nat.log2_lt hNsqne).mpr hsq'
  rw [hx, hy]
  rw [Nat.log2_two_mul hNsqne]
  rw [Nat.log2_two_mul hNne]
  omega

/-- Algorithm 1 precision gives a linear work-width bound once the extra bits fit the chosen constant. -/
lemma Algorithm1Precision.work_width_le_mul
    {η : ℝ}
    {data work : Reg}
    {cWork : ℕ}
    (hcWork : 1 ≤ cWork)
    (h : Algorithm1Precision η data work)
    (hExtra :
      algorithm1ExtraBits η ≤
        (cWork - 1) * regSize data) :
    regSize work ≤ cWork * regSize data := by
  rw [work_width h]
  calc
    regSize data + algorithm1ExtraBits η
        ≤ regSize data + (cWork - 1) * regSize data :=
      Nat.add_le_add_left hExtra _
    _ = cWork * regSize data := by
      calc
        regSize data + (cWork - 1) * regSize data =
            (1 + (cWork - 1)) * regSize data := by
          rw [Nat.add_mul, one_mul]
        _ = cWork * regSize data := by
          rw [Nat.add_comm, Nat.sub_add_cancel hcWork]

/-- A polynomial eventually stays below `2^n`. -/
lemma eventually_two_add_mul_pow_le_two_pow (A : ℝ) (d : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 2 + A * (n : ℝ) ^ d ≤ (2 : ℝ) ^ n := by
  have hconst :
      Tendsto (fun n : ℕ => (2 : ℝ) / (2 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using!
      (tendsto_pow_const_div_const_pow_of_one_lt 0
        (show (1 : ℝ) < 2 by norm_num)).const_mul (2 : ℝ)
  have hpoly :
      Tendsto (fun n : ℕ => A * ((n : ℝ) ^ d / (2 : ℝ) ^ n)) atTop (nhds 0) := by
    simpa using
      (tendsto_pow_const_div_const_pow_of_one_lt d
        (show (1 : ℝ) < 2 by norm_num)).const_mul A
  have hsum :
      Tendsto (fun n : ℕ => (2 + A * (n : ℝ) ^ d) / (2 : ℝ) ^ n) atTop (nhds 0) := by
    have h := hconst.add hpoly
    simpa [zero_add] using
      h.congr' (by
        filter_upwards with n
        field_simp [pow_ne_zero _ (show (2 : ℝ) ≠ 0 by norm_num)])
  have hlt : ∀ᶠ n : ℕ in atTop, (2 + A * (n : ℝ) ^ d) / (2 : ℝ) ^ n < 1 :=
    hsum.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  rw [eventually_atTop] at hlt
  obtain ⟨N₀, hN₀⟩ := hlt
  refine ⟨N₀, fun n hn => ?_⟩
  have hden : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
  have h := hN₀ n hn
  rw [div_lt_one hden] at h
  exact le_of_lt h

/-- The inverse of `shorPrecision` is at most a constant times `n^4`, `n` the
data width: the exponent register is at most twice as wide, and the
`log(log₂ N + 1)` factor is at most `n`. -/
lemma shorPrecision_inv_le
    (N : ℕ)
    (x y : ExtReg)
    (hN : 1 < N)
    (hx : regSize x.active = Nat.log2 (2 * N^2))
    (hy : regSize y.active = Nat.log2 (2 * N)) :
    1 / (2 * shorPrecision N x.active)
      ≤ (102400 / κ ^ 2) * (regSize y.active : ℝ) ^ 4 := by
  set n := regSize y.active with hn
  set m := regSize x.active with hm
  have hNne : N ≠ 0 := by omega
  have hnN : n = Nat.log2 N + 1 := by rw [hy, Nat.log2_two_mul hNne]
  have hn1 : 1 ≤ n := by omega
  have hmn : (m : ℝ) ≤ 2 * n := by
    exact_mod_cast shor_x_width_le_two_y_width N x y hN hx hy
  have hκ : 0 < κ := κ_pos
  set L := Real.log ((Nat.log2 N : ℝ) + 1) with hL
  have hLn : L = Real.log (n : ℝ) := by
    rw [hL, hnN]; push_cast; ring_nf
  have hL0 : 0 ≤ L := by rw [hLn]; exact Real.log_nonneg (by exact_mod_cast hn1)
  have hLle : L ≤ n := by
    rw [hLn]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast hn1)
    linarith
  set D := 51200 * (m : ℝ) ^ 2 * L ^ 2 with hD
  have hinv : 1 / (2 * shorPrecision N x.active) = D / (2 * κ ^ 2) := by
    show 1 / (2 * (κ ^ 2 / (51200 * (m : ℝ) ^ 2 * L ^ 2))) = D / (2 * κ ^ 2)
    rcases eq_or_ne D 0 with h0 | h0
    · rw [← hD, h0]; simp
    · rw [← hD]; field_simp
  rw [hinv]
  have hm2 : (m : ℝ) ^ 2 ≤ (2 * n) ^ 2 := pow_le_pow_left₀ (by positivity) hmn 2
  have hL2 : L ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hL0 hLle 2
  have hDle : D ≤ 51200 * ((2 * n) ^ 2 * (n : ℝ) ^ 2) := by
    rw [hD, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hm2 hL2 (by positivity) (by positivity))
      (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  calc D ≤ 51200 * ((2 * n) ^ 2 * (n : ℝ) ^ 2) := hDle
    _ = 102400 / κ ^ 2 * (n : ℝ) ^ 4 * (2 * κ ^ 2) := by field_simp; ring

/-- At `shorPrecision`, the extra work bits are eventually at most twice the
data width. -/
lemma algorithm1ExtraBits_shorPrecision_eventually_linear :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      ∀ (N : ℕ) (x y : ExtReg), 1 < N →
        regSize x.active = Nat.log2 (2 * N^2) →
        regSize y.active = Nat.log2 (2 * N) →
        n₁ ≤ regSize y.active →
        algorithm1ExtraBits (shorPrecision N x.active) ≤ 2 * regSize y.active := by
  obtain ⟨N₀, hN₀⟩ := eventually_two_add_mul_pow_le_two_pow (102400 / κ ^ 2) 4
  refine ⟨max 1 N₀, by omega, fun N x y hN hx hy hn => ?_⟩
  set n := regSize y.active
  have hκ : 0 < κ := κ_pos
  have hinv := shorPrecision_inv_le N x y hN hx hy
  have hη0 : 0 ≤ 1 / (2 * shorPrecision N x.active) := by
    have : 0 ≤ shorPrecision N x.active := by unfold shorPrecision; positivity
    positivity
  have hpow : 2 + 1 / (2 * shorPrecision N x.active) ≤ (2 : ℝ) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    have h2 := hN₀ n (by omega)
    linarith
  have hlog : Real.logb 2 (2 + 1 / (2 * shorPrecision N x.active)) ≤ n :=
    (Real.logb_le_iff_le_rpow (show (1 : ℝ) < 2 by norm_num) (by positivity)).2 hpow
  unfold algorithm1ExtraBits
  exact Nat.ceil_le.mpr (by push_cast; linarith)

end ExponentAndWidthConversions

/-! ---------------------------------------------------------
    Public setup to counting layout

This section extracts the compact counting layout from the richer correctness
setup used by the approximate Shor circuit.
--------------------------------------------------------- -/

section SetupLayout

/-- A correctness setup satisfying the extra-bit bound also satisfies the counting layout. -/
lemma ShorApproxSetup.toShorGateCountLayout
    {qs : QSemantics}
    [RegEncoding qs.Basis]
    {η : ℝ}
    (cWork : ℕ)
    (hcWork : 1 ≤ cWork)
    (N : ℕ)
    (x y work scratch : ExtReg)
    (flag : ℕ)
    (b0 : qs.Basis)
    (hN : 1 < N)
    (hxWidth :
      regSize x.active = Nat.log2 (2 * N^2))
    (hyWidth :
      regSize y.active = Nat.log2 (2 * N))
    (hsetup : ShorApproxSetup qs η N x y work scratch flag b0)
    (hExtra :
      algorithm1ExtraBits η
        ≤ (cWork - 1) * regSize y.active) :
    ShorGateCountLayout cWork (regSize y.active)
      x y work scratch flag := by
  have hxLower :
      regSize y.active ≤ regSize x.active :=
    shor_y_width_le_x_width
      N x y hN hxWidth hyWidth

  have hxUpper :
      regSize x.active ≤ 2 * regSize y.active :=
    shor_x_width_le_two_y_width
      N x y hN hxWidth hyWidth

  have hworkLower :
      regSize y.active ≤ regSize work.active :=
    data_width_le_work_width hsetup.work_precision

  have hworkUpper :
      regSize work.active ≤ cWork * regSize y.active :=
    Algorithm1Precision.work_width_le_mul
      hcWork hsetup.work_precision hExtra

  have hyLower : 1 ≤ regSize y.active := by
    have harg_ne : 2 * N ≠ 0 := by omega
    have hle_log : 1 ≤ Nat.log2 (2 * N) := by
      rw [Nat.le_log2 harg_ne]
      omega
    simpa [hyWidth] using hle_log

  have hcarryWidth :
      regSize (y.grow 1).active = regSize y.active + 1 := by
    simpa [ExtReg.width] using
      ExtReg.width_grow y 1 hsetup.circuit_workspace.data_canGrow_one

  have hlogBound :
      Nat.log2 (N + 1) ≤ regSize y.active := by
    rw [hyWidth, Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)

  have hscratchUpper :
      regSize scratch.active ≤
        (cWork + 4) * regSize y.active := by
    rw [hsetup.step4_workspace.scratch_width]
    unfold cmpLtNWWidth
    rw [hcarryWidth]
    have hmax :
        max
            (regSize y.active + 1 + regSize work.active)
            (Nat.log2 (N + 1) + 1 + regSize work.active)
          ≤ regSize y.active + 1 + regSize work.active := by
      apply max_le
      · exact le_rfl
      · omega
    have hsum :
        2 +
            max
              (regSize y.active + 1 + regSize work.active)
              (Nat.log2 (N + 1) + 1 + regSize work.active)
          ≤ 2 + (regSize y.active + 1 + regSize work.active) :=
      Nat.add_le_add_left hmax 2
    nlinarith

  exact
    ⟨rfl, hxLower, hxUpper,
      hworkLower, hworkUpper, hscratchUpper, hsetup.register_layout⟩

end SetupLayout

/-! ---------------------------------------------------------
    Final component assembly

The final assembly theorem threads the modular-multiplication, modular
exponentiation, order-finding, QFT, and PhaseProduct component bounds together
and converts the resulting exponent to `2 + ε`.
--------------------------------------------------------- -/

section ComponentAssembly

/-- Complete Shor gate-count bound from the PhaseProduct, controlled PhaseProduct, and QFT component bounds. -/
theorem Policy.shorGateCountBoundSetupFor_of_components
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    (ε : ℝ)
    (P : ShorLoweringPolicy) (hγ : 1 < γ)
    (hExponent : γ ≤ 1 + ε)
    (hPhase :
      Policy.PhaseProductGateCountBoundFor nm (Basis := qs.Basis) P γ)
    (hCPhase :
      Policy.CPhaseProductGateCountBoundFor nm (Basis := qs.Basis) P γ)
    (hQFT :
      Policy.QFTGateCountBoundFor nm (Basis := qs.Basis) P γ) :
    Policy.ShorGateCountBoundSetupFor nm qs ε P := by
  intro cWork hcWork
  rcases cmodMulInPlaceCore_gateCount_phase_bound nm
      (Basis := qs.Basis)
      cWork P hγ hPhase hCPhase hQFT with
    ⟨A, hA, nCore, hnCore, hCore⟩
  rcases modExpApproxValid_gateCount_phase_bound_of_core nm
      (Basis := qs.Basis)
      cWork P A hA nCore hnCore hCore with
    ⟨B, hB, nModExp, hnModExp, hModExp⟩
  rcases orderFindingApproxLow_gateCount_phase_bound nm
      qs P hγ cWork hQFT
      B hB nModExp hnModExp hModExp with
    ⟨C, hC, nOrder, hnOrder, hOrderFinding⟩
  refine ⟨C, hC, nOrder, hnOrder, ?_⟩
  intro inst x y work scratch hxWidth hyWidth flag b0 η hsetup
  dsimp
  intro hn hExtra hLowerWorkspace

  let n : ℕ := y.width

  have hnOrder' : nOrder ≤ n := by
    dsimp [n] at hn ⊢
    omega

  have hnOne : 1 ≤ n :=
    hnOrder.trans hnOrder'

  have hN : 1 < inst.N := by
    rcases inst.range with ⟨ha0, haN⟩
    omega

  have hLayout : ShorGateCountLayout cWork n
        x y work scratch flag := by
    dsimp [n]
    simpa [ExtReg.width] using
      ShorApproxSetup.toShorGateCountLayout
        cWork hcWork inst.N x y work scratch flag b0
        hN hxWidth hyWidth hsetup hExtra

  have hPreliminary :
      (shorOrderFindingGateCountFor nm qs P
          inst.a inst.N x y work scratch flag
          hsetup.circuit_workspace hsetup.step4_workspace hLowerWorkspace : ℝ)
        ≤ C *
          Real.rpow (n : ℝ)
            (1 + γ) :=
    hOrderFinding n inst.a inst.N
      x y work scratch flag hsetup.circuit_workspace hsetup.step4_workspace
      hLowerWorkspace hnOrder' hLayout

  have hRate :
      Real.rpow (n : ℝ) (1 + γ)
        ≤ shorGateRate ε n :=
    phaseProduct_succ_rate_le_shorGateRate
      ε γ n hnOne hExponent

  exact hPreliminary.trans (mul_le_mul_of_nonneg_left hRate (le_of_lt hC))
/-- Complete Shor gate-count bound from the PhaseProduct, controlled PhaseProduct, and QFT component bounds. -/
theorem shorGateCountBoundFor_of_components
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    (ε : ℝ)
    (k : ℕ)
    (hk : 1 < k)
    (ops : Prog k)
    (pts : List Point)
    (hpts : pts.length = q k)
    (hExponent : phaseProductExponent k ≤ 1 + ε)
    (hPhase :
      PhaseProductGateCountBoundFor nm (Basis := qs.Basis) k hk ops pts hpts)
    (hCPhase :
      CPhaseProductGateCountBoundFor nm (Basis := qs.Basis) k hk ops pts hpts)
    (hQFT :
      QFTGateCountBoundFor nm (Basis := qs.Basis) k hk ops pts hpts) :
    ShorGateCountBoundFor nm qs ε k hk ops pts hpts :=
  Policy.shorGateCountBoundFor_of_setupFor nm
    (Policy.shorGateCountBoundSetupFor_of_components nm qs ε
      (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
      (one_lt_phaseProductExponent k hk) hExponent hPhase hCPhase hQFT)

/-- Complete Shor gate-count bound for any PhaseProduct program satisfying the generated-program contract. -/
theorem shorGateCountBoundFor_of_programOK
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    (ε : ℝ)
    (k : ℕ)
    (hk : 1 < k)
    (hExponent : phaseProductExponent k ≤ 1 + ε) :
    ∀ (ops : Prog k) (pts : List Point) (hpts : pts.length = q k),
      PhaseProductProgramOK k hk pts hpts ops →
      ShorGateCountBoundFor nm qs ε k hk ops pts hpts := by
  intro ops pts hpts hops
  exact
    shorGateCountBoundFor_of_components nm
      qs ε k hk ops pts hpts hExponent
      (phaseProductGateCountBoundFor_of_programOK nm
        (Basis := qs.Basis) k hk ops pts hpts hops)
      (CPhaseProductReduction.cPhaseProductGateCountBoundFor_of_programOK nm
        (Basis := qs.Basis) k hk ops pts hpts hops)
      (qftGateCountBoundFor_of_phaseProduct nm
        (Basis := qs.Basis) k hk ops pts hpts
        (unsignedPhaseProductBoundFor_of_programOK nm (Basis := qs.Basis) k hk ops pts hpts hops))

end ComponentAssembly

/-! ---------------------------------------------------------
    Existence of a suitable recursion parameter and program

These final theorems choose a large enough interpolation arity `k`, instantiate
the generated interpolation program, and package the existential version of the
complete Shor gate-count bound.
--------------------------------------------------------- -/

section ExistenceResults

/-- For every positive `ε`, some arity `k` makes the PhaseProduct exponent at most `1 + ε`. -/
lemma exists_k_phaseProductExponent_le
    (ε : ℝ)
    (hε : 0 < ε) :
    ∃ k : ℕ,
      1 < k ∧
      phaseProductExponent k ≤ 1 + ε := by
  obtain ⟨m : ℕ, hm⟩ :=
    exists_nat_gt (1 / ε)
  let k : ℕ := 2 ^ (m + 1)
  have hpowpos : 0 < 2 ^ m := by positivity
  have hk : 1 < k := by
    dsimp [k]
    rw [pow_succ]
    omega
  have hkR : (1 : ℝ) < (k : ℝ) := by
    exact_mod_cast hk
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos hkR
  have hm_succ :
      1 / ε < ((m + 1 : ℕ) : ℝ) := by
    calc
      1 / ε < (m : ℝ) := hm
      _ < ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_self m
  have hmε :
      1 < ((m + 1 : ℕ) : ℝ) * ε :=
    (div_lt_iff₀ hε).mp hm_succ
  have hk_cast :
      (k : ℝ) = (2 : ℝ) ^ (m + 1) := by
    simp [k]
  have hlogk :
      Real.log (k : ℝ) =
        ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [hk_cast, Real.log_pow]
  have hlog2_pos :
      0 < Real.log (2 : ℝ) :=
    Real.log_pos (by norm_num)
  have hlog2_le :
      Real.log 2 ≤ ε * Real.log (k : ℝ) := by
    have hmε_le :
        (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ε :=
      le_of_lt hmε
    calc
      Real.log 2 = 1 * Real.log 2 := by ring
      _ ≤ (((m + 1 : ℕ) : ℝ) * ε) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hmε_le (le_of_lt hlog2_pos)
      _ = ε * Real.log (k : ℝ) := by
        rw [hlogk]
        ring
  have hq_pos_nat : 0 < q k := by
    unfold q
    omega
  have hq_lt_nat : q k < 2 * k := by
    unfold q
    omega
  have hq_pos : 0 < (q k : ℝ) := by
    exact_mod_cast hq_pos_nat
  have hq_lt : (q k : ℝ) < 2 * (k : ℝ) := by
    exact_mod_cast hq_lt_nat
  have hlogq_le :
      Real.log (q k : ℝ) ≤
        Real.log (2 * (k : ℝ)) :=
    le_of_lt (Real.log_lt_log hq_pos hq_lt)
  refine ⟨k, hk, ?_⟩
  unfold phaseProductExponent
  rw [div_le_iff₀ hlogk_pos]
  calc
    Real.log (q k : ℝ)
        ≤ Real.log (2 * (k : ℝ)) := hlogq_le
    _ = Real.log 2 + Real.log (k : ℝ) := by
      rw [Real.log_mul
        (by norm_num : (2 : ℝ) ≠ 0)
        (by positivity : (k : ℝ) ≠ 0)]
    _ ≤ (1 + ε) * Real.log (k : ℝ) := by
      nlinarith [hlog2_le]

/-- The generated interpolation program satisfies the PhaseProduct program contract for every valid arity. -/
theorem exists_phaseProductProgramOK
    (k : ℕ)
    (hk : 1 < k) :
    ∃ ops : Prog k,
      PhaseProductProgramOK k hk
        (genInterpolationPoints k) (generatedInterpolationPoints_length k) ops := by
  have hk0 : 0 < k := by omega
  refine
    ⟨genOpsWithProduct (k := k) hk0
      (genInterpolationPoints k), ?_⟩
  unfold PhaseProductProgramOK
  exact
    ⟨by simpa using genInterpolationPoints_good k,
      genOpsWithProduct_ProgConsumesPtsSafe
        (k := k) hk0 (genInterpolationPoints k),
      genOpsWithProduct_returns_to_original
        (k := k) hk0 (genInterpolationPoints k)⟩

/-- The precision `shorPrecision` satisfies a work-width budget, so the bound
specialises to the circuit `ShorCorrectApproxLowered` is about. -/
theorem shorGateCountBoundAtShorPrecisionFor_of_bound
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    (ε : ℝ)
    (k : ℕ)
    (hk : 1 < k)
    (ops : Prog k)
    (pts : List Point)
    (hpts : pts.length = q k)
    (hbound : ShorGateCountBoundFor nm qs ε k hk ops pts hpts) :
    ShorGateCountBoundAtShorPrecisionFor nm qs ε k hk ops pts hpts := by
  obtain ⟨n₁, hn₁, hExtraFits⟩ := algorithm1ExtraBits_shorPrecision_eventually_linear
  obtain ⟨C, hC, n₀, hn₀, hmain⟩ := hbound 3 (by norm_num)
  refine ⟨C, hC, max n₀ n₁, by omega, ?_⟩
  intro inst x y work scratch flag b0 hm hn hready hws
  dsimp only
  intro hle
  have hN : 1 < inst.N := by have := inst.range; omega
  have hExtra :
      algorithm1ExtraBits (shorPrecision inst.N x.active) ≤ (3 - 1) * regSize y.active :=
    hExtraFits inst.N x y hN hm hn (le_trans (Nat.le_max_right _ _) hle)
  exact hmain inst x y work scratch flag b0 hm hn (shorPrecision inst.N x.active) hready hws
    (le_trans (Nat.le_max_left _ _) hle) hExtra

end ExistenceResults

/-! ---------------------------------------------------------
    The `oneQubit` instances under the original names

`Shor/Main.lean` and the `PhaseProduct`, `QFT` heads state the `oneQubit` case (`shorGateCostModel`); these
are the generic theorems above at `.oneQubit`.
--------------------------------------------------------- -/

section OneQubitInstances

/-- The unsigned phase-product gate count bound, `oneQubit` model. -/
def PhaseProductGateCountBound
    {Basis : Type u} [RegEncoding Basis] (k : ℕ) (hk : 1 < k) (ops : Prog k)
    (pts : List Point) (hpts : pts.length = q k) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z)
      (hworkspace : Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) (Gate.PhaseProdUsing φ x z ws)),
      let n := max (regSize x) (regSize z)
      n₀ ≤ n →
      (LowGate.gateCount shorGateCostModel
          (Policy.lowerGate (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) (Gate.PhaseProdUsing φ x z ws) hworkspace) : ℝ)
        ≤ C * Real.rpow n (phaseProductExponent k)

/-- The controlled unsigned phase-product gate count bound, `oneQubit` model. -/
def CPhaseProductGateCountBound
    {Basis : Type u} [RegEncoding Basis] (k : ℕ) (hk : 1 < k) (ops : Prog k)
    (pts : List Point) (hpts : pts.length = q k) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (ctrl : ℕ) (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z)
      (hworkspace : Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) (Gate.CPhaseProdUsing ctrl φ x z ws)),
      let n := max (regSize x) (regSize z)
      n₀ ≤ n →
      (LowGate.gateCount shorGateCostModel
          (Policy.lowerGate (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) (Gate.CPhaseProdUsing ctrl φ x z ws) hworkspace) : ℝ)
        ≤ C * phaseProductSafeRate k n

theorem PhaseProductGateCountBoundFor_oneQubit
    {Basis : Type u} [RegEncoding Basis] (k : ℕ) (hk : 1 < k) (ops : Prog k)
    (pts : List Point) (hpts : pts.length = q k) :
    PhaseProductGateCountBoundFor .oneQubit (Basis := Basis) k hk ops pts hpts
      = PhaseProductGateCountBound (Basis := Basis) k hk ops pts hpts := rfl

theorem CPhaseProductGateCountBoundFor_oneQubit
    {Basis : Type u} [RegEncoding Basis] (k : ℕ) (hk : 1 < k) (ops : Prog k)
    (pts : List Point) (hpts : pts.length = q k) :
    CPhaseProductGateCountBoundFor .oneQubit (Basis := Basis) k hk ops pts hpts
      = CPhaseProductGateCountBound (Basis := Basis) k hk ops pts hpts := rfl

/-- Concrete low-gate count of one high-level gate after PhaseProduct-aware lowering, `oneQubit` model. -/
noncomputable def loweredGateCount
    {Basis : Type u}
    [RegEncoding Basis]
    (k : ℕ) (hk : 1 < k) (ops : Prog k) (pts : List Point) (hpts : pts.length = q k)
    (G : Gate) (hworkspace : Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) G) : ℕ :=
  LowGate.gateCount shorGateCostModel
    (Policy.lowerGate (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) G hworkspace)

/-- Gate count of a fully lowered approximate order-finding circuit, `oneQubit` model. -/
noncomputable def shorOrderFindingGateCount
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    (k : ℕ)
    (hk : 1 < k)
    (ops : Prog k)
    (pts : List Point)
    (hpts : pts.length = q k)
    (a N : ℕ)
    (x y work scratch : ExtReg)
    (flag : ℕ)
    (hmodWorkspace : ModMulCircuitWorkspaceOK y work)
    (hstep4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hLowerWorkspace :
      Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
        (orderFindingApprox a N x y work scratch flag
          hmodWorkspace hstep4)) : ℕ :=
  shorOrderFindingGateCountFor .oneQubit qs (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) a N x y work scratch flag
    hmodWorkspace hstep4 hLowerWorkspace

theorem phaseProductGateCountBound_of_programOK
    {Basis : Type u}
    [RegEncoding Basis]
    (k : ℕ)
    (hk : 1 < k)
    (ops : Prog k)
    (pts : List Point)
    (hpts : pts.length = q k)
    (hops : PhaseProductProgramOK k hk pts hpts ops) :
    PhaseProductGateCountBound (Basis := Basis) k hk ops pts hpts :=
  phaseProductGateCountBoundFor_of_programOK .oneQubit (Basis := Basis) k hk ops pts hpts hops

theorem CPhaseProductReduction.cPhaseProductGateCountBound_of_programOK
    {Basis : Type u}
    [RegEncoding Basis]
    (k : ℕ)
    (hk : 1 < k)
    (ops : Prog k)
    (pts : List Point)
    (hpts : pts.length = q k)
    (hops : PhaseProductProgramOK k hk pts hpts ops) :
    CPhaseProductGateCountBound (Basis := Basis) k hk ops pts hpts :=
  CPhaseProductReduction.cPhaseProductGateCountBoundFor_of_programOK .oneQubit
    (Basis := Basis) k hk ops pts hpts hops

/-- The `oneQubit` instance of `shorGateCountBoundFor_of_components`. -/
theorem shorGateCountBound_of_components
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    (ε : ℝ)
    (k : ℕ)
    (hk : 1 < k)
    (ops : Prog k)
    (pts : List Point)
    (hpts : pts.length = q k)
    (hExponent : phaseProductExponent k ≤ 1 + ε)
    (hPhase :
      PhaseProductGateCountBound (Basis := qs.Basis) k hk ops pts hpts)
    (hCPhase :
      CPhaseProductGateCountBound (Basis := qs.Basis) k hk ops pts hpts)
    (hQFT :
      QFTGateCountBound (Basis := qs.Basis) k hk ops pts hpts) :
    ShorGateCountBound qs ε k hk ops pts hpts :=
  shorGateCountBoundFor_of_components .oneQubit qs ε k hk ops pts hpts hExponent hPhase hCPhase hQFT

/-- Complete Shor gate-count bound for any PhaseProduct program satisfying the generated-program contract
(`oneQubit` model). -/
theorem shorGateCountBound_of_programOK
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    (ε : ℝ)
    (k : ℕ)
    (hk : 1 < k)
    (hExponent : phaseProductExponent k ≤ 1 + ε) :
    ∀ (ops : Prog k) (pts : List Point) (hpts : pts.length = q k),
      PhaseProductProgramOK k hk pts hpts ops →
      ShorGateCountBound qs ε k hk ops pts hpts :=
  fun ops pts hpts hops =>
    shorGateCountBoundFor_of_programOK .oneQubit qs ε k hk hExponent ops pts hpts hops

/-- The precision `shorPrecision` satisfies a work-width budget, so the bound specialises to the circuit
`ShorCorrectApproxLowered` is about (`oneQubit` model). -/
theorem shorGateCountBoundAtShorPrecision_of_bound
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    (ε : ℝ)
    (k : ℕ)
    (hk : 1 < k)
    (ops : Prog k)
    (pts : List Point)
    (hpts : pts.length = q k)
    (hbound : ShorGateCountBound qs ε k hk ops pts hpts) :
    ShorGateCountBoundAtShorPrecision qs ε k hk ops pts hpts :=
  shorGateCountBoundAtShorPrecisionFor_of_bound .oneQubit qs ε k hk ops pts hpts hbound

/-- For every `ε > 0`, the generated table at some arity satisfies C1–C4 and has the
`O(n^(2 + ε))` bound. -/
theorem exists_shorGateCountBound_generated
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    (ε : ℝ)
    (hε : 0 < ε) :
    ∃ k : ℕ,
    ∃ hk : 1 < k,
    ∃ ops : Prog k,
      PhaseProductProgramOK k hk
          (genInterpolationPoints k) (generatedInterpolationPoints_length k) ops ∧
      ShorGateCountBound qs ε k hk ops
        (genInterpolationPoints k) (generatedInterpolationPoints_length k) := by
  rcases exists_k_phaseProductExponent_le ε hε with ⟨k, hk, hExponent⟩
  rcases exists_phaseProductProgramOK k hk with ⟨ops, hops⟩
  exact ⟨k, hk, ops, hops,
    shorGateCountBound_of_programOK qs ε k hk hExponent ops
      (genInterpolationPoints k) (generatedInterpolationPoints_length k) hops⟩

end OneQubitInstances

/-! ---------------------------------------------------------
    Anchors: `scratch` is the pre-swap model, `oneQubit` the current one

The slopes below are what the proofs above use. Under `scratch` they are the numbers of the proofs before
modular swap 001 (Step 3 `100 (w + 1)`, Step 4 difference `20 w + 4`, modular-multiplication core `150`);
under `oneQubit` they are the numbers of swap 001 (`200 (w + 1)`, `43 w + 4`, `300`).
--------------------------------------------------------- -/

section Anchors

theorem step3Slope_scratch : step3Slope .scratch = 100 := rfl
theorem diffSlope_scratch : diffSlope .scratch = 20 := rfl
theorem coreSlope_scratch : coreSlope .scratch = 150 := rfl
theorem step3Slope_oneQubit : step3Slope .oneQubit = 200 := rfl
theorem diffSlope_oneQubit : diffSlope .oneQubit = 43 := rfl
theorem coreSlope_oneQubit : coreSlope .oneQubit = 300 := rfl

/-- The pre-swap Step 3 bound, verbatim, under `scratch`. -/
lemma step3_gateCount_le_scratch
    {Basis : Type u} [RegEncoding Basis]
    (k : ℕ) (hk : 1 < k) (ops : Prog k) (pts : List Point) (hpts : pts.length = q k)
    (N : ℕ) (dataCarry scratch : ExtReg) (flag : ℕ)
    (hworkspace : Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
      (step3 N dataCarry scratch flag)) :
    loweredGateCountFor .scratch (Basis := Basis) (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
        (step3 N dataCarry scratch flag) hworkspace ≤ 100 * (scratch.width + 1) :=
  step3_gateCount_le .scratch (Basis := Basis) (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) N dataCarry scratch flag hworkspace

/-- The pre-swap Step 4 difference bound, verbatim, under `scratch`. -/
lemma cmpLtNWDifference_gateCount_le_scratch
    {Basis : Type u} [RegEncoding Basis]
    (k : ℕ) (hk : 1 < k) (ops : Prog k) (pts : List Point) (hpts : pts.length = q k)
    (dataCarry work scratch : ExtReg) (hdata : dataCarry.CanGrow 1)
    (hworkspace : Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
      (cmpLtNWDifference dataCarry work scratch hdata)) :
    loweredGateCountFor .scratch (Basis := Basis) (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
        (cmpLtNWDifference dataCarry work scratch hdata) hworkspace ≤ 20 * scratch.width + 4 :=
  cmpLtNWDifference_gateCount_le .scratch (Basis := Basis) (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) dataCarry work scratch
    hdata hworkspace

/-- The swap-001 Step 3 bound, verbatim, under `oneQubit`. -/
lemma step3_gateCount_le_oneQubit
    {Basis : Type u} [RegEncoding Basis]
    (k : ℕ) (hk : 1 < k) (ops : Prog k) (pts : List Point) (hpts : pts.length = q k)
    (N : ℕ) (dataCarry scratch : ExtReg) (flag : ℕ)
    (hworkspace : Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
      (step3 N dataCarry scratch flag)) :
    loweredGateCount (Basis := Basis) k hk ops pts hpts
        (step3 N dataCarry scratch flag) hworkspace ≤ 200 * (scratch.width + 1) :=
  step3_gateCount_le .oneQubit (Basis := Basis) (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) N dataCarry scratch flag hworkspace

/-- The swap-001 Step 4 difference bound, verbatim, under `oneQubit`. -/
lemma cmpLtNWDifference_gateCount_le_oneQubit
    {Basis : Type u} [RegEncoding Basis]
    (k : ℕ) (hk : 1 < k) (ops : Prog k) (pts : List Point) (hpts : pts.length = q k)
    (dataCarry work scratch : ExtReg) (hdata : dataCarry.CanGrow 1)
    (hworkspace : Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
      (cmpLtNWDifference dataCarry work scratch hdata)) :
    loweredGateCount (Basis := Basis) k hk ops pts hpts
        (cmpLtNWDifference dataCarry work scratch hdata) hworkspace ≤ 43 * scratch.width + 4 :=
  cmpLtNWDifference_gateCount_le .oneQubit (Basis := Basis) (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) dataCarry work scratch
    hdata hworkspace

end Anchors

/-! ---------------------------------------------------------
    The statement for a policy, priced by its own resource model
--------------------------------------------------------- -/

section PolicyLevel

/-- The Shor gate-count bound for the table `⟨k, hk, pts, hpts, ops⟩`, priced by an arbitrary cost model `M`
(the lowering is the table's; the cost model only prices the lowered gates). -/
def ShorGateCountBoundPricedBy (M : LowGateCostModel) (qs : QSemantics) [RegEncoding qs.Basis] (ε : ℝ)
    (k : ℕ) (hk : 1 < k) (ops : Prog k) (pts : List Point) (hpts : pts.length = q k) : Prop :=
  ∀ cWork : ℕ, 1 ≤ cWork → ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (inst : ShorOrderFindingInstance) (x y work scratch : ExtReg) (flag : ℕ) (b0 : qs.Basis)
      (_hm : regSize x.active = Nat.log2 (2 * inst.N^2))
      (_hn : regSize y.active = Nat.log2 (2 * inst.N)) (η : ℝ)
      (hready : LoweredShorReady qs (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
        η inst.a inst.N x y work scratch flag b0)
      (hws : Policy.GateWorkspaceOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
        hready.circuit),
      let n := y.width
      n₀ ≤ n → algorithm1ExtraBits η ≤ (cWork - 1) * regSize y.active →
      (LowGate.gateCount M
          (Policy.lowerGate (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩)
            hready.circuit hws) : ℝ)
        ≤ C * Real.rpow (((max 1 n : ℕ) : ℝ)) (2 + ε)

theorem shorGateCountBoundFor_iff_pricedBy (qs : QSemantics) [RegEncoding qs.Basis] (ε : ℝ) (k : ℕ)
    (hk : 1 < k) (ops : Prog k) (pts : List Point) (hpts : pts.length = q k) :
    ShorGateCountBoundFor nm qs ε k hk ops pts hpts
      ↔ ShorGateCountBoundPricedBy (shorGateResourceModelFor nm).toCostModel qs ε k hk ops pts hpts :=
  Iff.rfl

/-- **The gate-count bound, priced under a policy's negation method.** The circuit counted is the one lowered
from the constant table `(k, ops, pts)` (as in `ShorGateCountBound`); `P` supplies only the cost model
`P.resourceModel.toCostModel`, so its bands and width rule play no part. Whatever negation method `P` carries,
that circuit has `O(n^(2+ε))` gates when priced so. -/
theorem shorGateCountBound_resourceModel
    (qs : QSemantics) [RegEncoding qs.Basis] (ε : ℝ) (k : ℕ) (hk : 1 < k)
    (hExponent : phaseProductExponent k ≤ 1 + ε)
    (ops : Prog k) (pts : List Point) (hpts : pts.length = q k)
    (hops : PhaseProductProgramOK k hk pts hpts ops) (P : ShorLoweringPolicy) :
    ShorGateCountBoundPricedBy P.resourceModel.toCostModel qs ε k hk ops pts hpts :=
  shorGateCountBoundFor_of_programOK P.negation qs ε k hk hExponent ops pts hpts hops

end PolicyLevel

/-! ---------------------------------------------------------
    The bound for an admissible policy

The three component bounds at `γ = P.gateExponent`, from the policy phase-product and QFT
bounds, and the assembly above applied to them.
--------------------------------------------------------- -/

section PolicyBound

/-- The unsigned phase-product gate lowered through `P` costs the signed product on the two
operands, each grown by one qubit. -/
lemma Policy.lowerGate_PhaseProdUsing_gateCount_eq_signed (P : ShorLoweringPolicy)
    (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z)
    (hworkspace : Policy.GateWorkspaceOK P (Gate.PhaseProdUsing φ x z ws)) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (Policy.lowerGate P (Gate.PhaseProdUsing φ x z ws) hworkspace)
      = Policy.signedPhaseProductGateCountFor nm P φ (ws.xExt.grow 1) (ws.zExt.grow 1) := by
  simp [Policy.lowerGate, Gate.PhaseProdUsing, Policy.signedPhaseProductGateCountFor,
    Policy.lowerSignedPhaseProd, LowGate.gateCount, shorGateCostModelFor,
    LowGateResourceModel.toCostModel, shorGateResourceModelFor, shorGateResourceModel,
    GateResources.totalGates]

/-- The controlled twin. -/
lemma Policy.lowerGate_CPhaseProdUsing_gateCount_eq_cSigned (P : ShorLoweringPolicy)
    (ctrl : ℕ) (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z)
    (hworkspace : Policy.GateWorkspaceOK P (Gate.CPhaseProdUsing ctrl φ x z ws)) :
    LowGate.gateCount (shorGateCostModelFor nm)
        (Policy.lowerGate P (Gate.CPhaseProdUsing ctrl φ x z ws) hworkspace)
      = Policy.cSignedPhaseProductGateCountFor nm P ctrl φ (ws.xExt.grow 1) (ws.zExt.grow 1) := by
  simp [Policy.lowerGate, Gate.CPhaseProdUsing, Policy.cSignedPhaseProductGateCountFor,
    Policy.lowerCSignedPhaseProd, LowGate.gateCount, shorGateCostModelFor,
    LowGateResourceModel.toCostModel, shorGateResourceModelFor, shorGateResourceModel,
    GateResources.totalGates]

/-- The signed product on two registers each grown by one qubit, in terms of the wider register's
width before growing. -/
lemma Policy.signedPhaseProductGateCountFor_grown_bound (P : ShorLoweringPolicy)
    (hP : P.Admissible) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (φ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z),
        Policy.WorkspaceOK P (ws.xExt.grow 1) (ws.zExt.grow 1) →
        n₀ ≤ max (regSize x) (regSize z) →
        (Policy.signedPhaseProductGateCountFor nm P φ (ws.xExt.grow 1) (ws.zExt.grow 1) : ℝ)
          ≤ C * Real.rpow ((max (regSize x) (regSize z) : ℕ) : ℝ) P.gateExponent := by
  obtain ⟨C, hC, n₀, hn₀, h⟩ := Policy.signedPhaseProductGateCountFor_gateExponent_bound nm P hP
  have hγ0 : 0 ≤ P.gateExponent := le_of_lt (lt_trans zero_lt_one P.one_lt_gateExponent)
  refine ⟨C * Real.rpow 2 P.gateExponent, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _),
    n₀, hn₀, fun φ x z ws hws hn => ?_⟩
  have hw : max (ExtReg.width (ws.xExt.grow 1)) (ExtReg.width (ws.zExt.grow 1))
      = max (regSize x) (regSize z) + 1 := phaseInputSize_phaseProdUsing ws
  have hb := h φ _ _ hws (by rw [hw]; omega)
  rw [hw] at hb
  have hn1 : 1 ≤ max (regSize x) (regSize z) := hn₀.trans hn
  have hgrow : Real.rpow ((max (regSize x) (regSize z) + 1 : ℕ) : ℝ) P.gateExponent
      ≤ Real.rpow 2 P.gateExponent
        * Real.rpow ((max (regSize x) (regSize z) : ℕ) : ℝ) P.gateExponent := by
    have hle : ((max (regSize x) (regSize z) + 1 : ℕ) : ℝ)
        ≤ 2 * ((max (regSize x) (regSize z) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : max (regSize x) (regSize z) + 1 ≤ 2 * max (regSize x) (regSize z))
    calc Real.rpow ((max (regSize x) (regSize z) + 1 : ℕ) : ℝ) P.gateExponent
        ≤ Real.rpow (2 * ((max (regSize x) (regSize z) : ℕ) : ℝ)) P.gateExponent :=
          Real.rpow_le_rpow (by positivity) hle hγ0
      _ = _ := Real.mul_rpow (by norm_num) (by positivity)
  calc (Policy.signedPhaseProductGateCountFor nm P φ (ws.xExt.grow 1) (ws.zExt.grow 1) : ℝ)
      ≤ C * Real.rpow ((max (regSize x) (regSize z) + 1 : ℕ) : ℝ) P.gateExponent := hb
    _ ≤ C * (Real.rpow 2 P.gateExponent
          * Real.rpow ((max (regSize x) (regSize z) : ℕ) : ℝ) P.gateExponent) :=
        mul_le_mul_of_nonneg_left hgrow hC.le
    _ = _ := by ring

/-- The unsigned phase-product gate under an admissible policy. -/
theorem Policy.phaseProductGateCountBoundFor_of_admissible
    {Basis : Type u} [RegEncoding Basis] (P : ShorLoweringPolicy) (hP : P.Admissible) :
    Policy.PhaseProductGateCountBoundFor nm (Basis := Basis) P P.gateExponent := by
  obtain ⟨C, hC, n₀, hn₀, h⟩ := Policy.signedPhaseProductGateCountFor_grown_bound nm P hP
  refine ⟨C, hC, n₀, hn₀, ?_⟩
  intro φ x z ws hworkspace
  dsimp only
  intro hn
  rw [Policy.lowerGate_PhaseProdUsing_gateCount_eq_signed nm P φ x z ws hworkspace]
  exact h φ x z ws (phaseProdUsing_signedWorkspace P φ x z ws hworkspace) hn

/-- The controlled phase-product gate under an admissible policy. -/
theorem Policy.cPhaseProductGateCountBoundFor_of_admissible
    {Basis : Type u} [RegEncoding Basis] (P : ShorLoweringPolicy) (hP : P.Admissible) :
    Policy.CPhaseProductGateCountBoundFor nm (Basis := Basis) P P.gateExponent := by
  obtain ⟨C, hC, n₀, hn₀, h⟩ := Policy.signedPhaseProductGateCountFor_grown_bound nm P hP
  refine ⟨5 * C, by positivity, n₀, hn₀, ?_⟩
  intro ctrl φ x z ws hworkspace
  dsimp only
  intro hn
  have hc : Policy.CWorkspaceOK P ctrl (ws.xExt.grow 1) (ws.zExt.grow 1) := by
    simpa [Policy.GateWorkspaceOK, Gate.CPhaseProdUsing] using hworkspace
  rw [Policy.lowerGate_CPhaseProdUsing_gateCount_eq_cSigned nm P ctrl φ x z ws hworkspace]
  have h5 : (Policy.cSignedPhaseProductGateCountFor nm P ctrl φ (ws.xExt.grow 1)
        (ws.zExt.grow 1) : ℝ)
      ≤ 5 * (Policy.signedPhaseProductGateCountFor nm P φ (ws.xExt.grow 1)
        (ws.zExt.grow 1) : ℝ) := by
    exact_mod_cast Policy.cSignedPhaseProductGateCountFor_le_five_signed nm P ctrl φ _ _ hc
  have hb := h φ x z ws hc.toWorkspaceOK hn
  have hsafe : rpowSafeRate P.gateExponent (max (regSize x) (regSize z))
      = Real.rpow ((max (regSize x) (regSize z) : ℕ) : ℝ) P.gateExponent := by
    simp [rpowSafeRate, max_eq_right (hn₀.trans hn)]
  rw [hsafe]
  linarith

/-- The QFT under an admissible policy. -/
theorem Policy.qftGateCountBoundFor_of_admissible
    {Basis : Type u} [RegEncoding Basis] (P : ShorLoweringPolicy) (hP : P.Admissible) :
    Policy.QFTGateCountBoundFor nm (Basis := Basis) P P.gateExponent :=
  Policy.lowerQFT_gateCountFor_bound nm P hP

/-- **The order-finding gate count under an admissible policy** whose exponent is at most
`1 + ε`: `O(n^(2 + ε))`. -/
theorem Policy.shorGateCountBoundFor_of_admissible
    (qs : QSemantics) [RegEncoding qs.Basis] (ε : ℝ) (P : ShorLoweringPolicy)
    (hP : P.Admissible) (hExponent : P.gateExponent ≤ 1 + ε) :
    Policy.ShorGateCountBoundFor nm qs ε P :=
  Policy.shorGateCountBoundFor_of_setupFor nm
    (Policy.shorGateCountBoundSetupFor_of_components nm qs ε P P.one_lt_gateExponent hExponent
      (Policy.phaseProductGateCountBoundFor_of_admissible nm (Basis := qs.Basis) P hP)
      (Policy.cPhaseProductGateCountBoundFor_of_admissible nm (Basis := qs.Basis) P hP)
      (Policy.qftGateCountBoundFor_of_admissible nm (Basis := qs.Basis) P hP))

/-- The precision `shorPrecision` satisfies a work-width budget, so the bound specialises to the
circuit `ShorCorrectApproxLowered` is about. -/
theorem Policy.shorGateCountBoundAtShorPrecisionFor_of_bound
    (qs : QSemantics) [RegEncoding qs.Basis] (ε : ℝ) (P : ShorLoweringPolicy)
    (hbound : Policy.ShorGateCountBoundFor nm qs ε P) :
    Policy.ShorGateCountBoundAtShorPrecisionFor nm qs ε P := by
  obtain ⟨n₁, hn₁, hExtraFits⟩ := algorithm1ExtraBits_shorPrecision_eventually_linear
  obtain ⟨C, hC, n₀, hn₀, hmain⟩ := hbound 3 (by norm_num)
  refine ⟨C, hC, max n₀ n₁, by omega, ?_⟩
  intro inst x y work scratch flag b0 hm hn hready hws
  dsimp only
  intro hle
  have hN : 1 < inst.N := by have := inst.range; omega
  have hExtra :
      algorithm1ExtraBits (shorPrecision inst.N x.active) ≤ (3 - 1) * regSize y.active :=
    hExtraFits inst.N x y hN hm hn (le_trans (Nat.le_max_right _ _) hle)
  exact hmain inst x y work scratch flag b0 hm hn (shorPrecision inst.N x.active) hready hws
    (le_trans (Nat.le_max_left _ _) hle) hExtra

end PolicyBound

end Shor
