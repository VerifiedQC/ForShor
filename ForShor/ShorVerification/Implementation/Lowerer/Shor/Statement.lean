import ForShor.ShorVerification.Implementation.Lowerer.Statement
import ForShor.ShorVerification.Implementation.Lowerer.QFT
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Shor.Statement

/-!
# Shor over an abstract phase-product lowerer: the statement

The policy-parameterized definitions of `Shor/Statement.lean` with
`L : PhaseProductLowerer` in place of the policy: the workspace budget, the
readiness package, the lowered circuit, and the correctness statements. The
budget recursion (`shorWorkspaceNeedOf`), the order-finding circuit
(`orderFindingApprox`) and everything else not parameterized by the policy are
upstream's.
-/

namespace Shor

namespace PhaseProductLowerer

/-- Spare qubits needed to lower a QFT of width `n` through `L`. -/
abbrev qftReserveNeed (L : PhaseProductLowerer) (n : ℕ) : ℕ :=
  qftReserveNeedOf L.qftWorkspaceNeed n

/-- `shorWorkspaceNeedOf` under the lowerer `L`. -/
abbrev shorWorkspaceNeed (L : PhaseProductLowerer) (x data work scratch : ExtReg) :
    ShorWorkspaceNeed :=
  shorWorkspaceNeedOf L.qftWorkspaceNeed L.need x data work scratch

/-- `ShorWorkspaceLargeEnoughOf` under the lowerer `L`. -/
abbrev ShorWorkspaceLargeEnough (L : PhaseProductLowerer) (x data work scratch : ExtReg) :
    Prop :=
  ShorWorkspaceLargeEnoughOf (L.shorWorkspaceNeed x data work scratch) x data work scratch

/-- The hypotheses of the lowered-circuit claims: the approximate setup, the
workspace budget, and clean spare qubits. -/
structure LoweredShorReady (qs : QSemantics) [RegEncoding qs.Basis] (L : PhaseProductLowerer)
    (η : ℝ) (a N : ℕ) (x y work scratch : ExtReg) (flag : ℕ) (b0 : qs.Basis) : Type where
  approx : ShorApproxSetupMinimal qs η N x y work scratch flag b0
  workspace_large_enough : L.ShorWorkspaceLargeEnough x y work scratch
  workspace_isolated : ShorWorkspaceIsolation x work scratch flag
  workspace_initially_zero : ShorWorkspaceCleanInput x y work scratch b0

section
open Operations

variable {qs : QSemantics} [RegEncoding qs.Basis] {L : PhaseProductLowerer} {η : ℝ} {a N : ℕ}
  {x y work scratch : ExtReg} {flag : ℕ} {b0 : qs.Basis}

/-- The workspace the modular multiplications need, from the budget and the
comparator layout. -/
theorem LoweredShorReady.modMulWorkspace
    (h : LoweredShorReady qs L η a N x y work scratch flag b0) : ModMulCircuitWorkspaceOK y work := by
  have hd := h.workspace_large_enough.data_large_enough
  have hw := h.workspace_large_enough.auxiliary_large_enough
  simp only [shorWorkspaceNeed, shorWorkspaceNeedOf] at hd hw
  refine ⟨by unfold ExtReg.CanGrow; omega, by unfold ExtReg.CanGrow; omega, ?_⟩
  have hown : ∀ (e : ExtReg) (n : ℕ), (e.grow n).ownedQubits = e.ownedQubits := by
    intro e n
    simp [ExtReg.ownedQubits, ExtReg.grow, Reg.append, ExtReg.newBits,
      ExtReg.remainingReserve, Reg.take, Reg.drop, List.append_assoc]
  simpa [ExtReg.OwnedDisjoint, hown] using
    h.approx.step4_workspace.data_work_disjoint

/-- The approximate order-finding circuit on a readiness package's registers. -/
def LoweredShorReady.circuit (h : LoweredShorReady qs L η a N x y work scratch flag b0) : Gate :=
  orderFindingApprox a N x y work scratch flag h.modMulWorkspace h.approx.step4_workspace

end

/-! =========================================================
    Correctness
========================================================= -/

section
variable {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]

/-- The lowered approximate circuit at any precision `η`, with loss
`2 · regSize x · √(2Kη)` for some constant `K ≤ 1600`, for every phase-product
lowerer whose policy is admissible. -/
def ShorCorrectApproxLoweredUniform [GateSemanticsFacts qs] [LowerGateClass qs] (T : ℕ → ℕ)
    (_hT : ContinuedFractionSearchComplete T) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
    ∀ (inst : ShorOrderFindingInstance) (L : PhaseProductLowerer) (_hP : L.policy.Admissible)
      (x y work scratch : ExtReg) (flag : ℕ) (b0 : qs.Basis)
      (_hm : regSize x.active = Nat.log2 (2 * inst.N^2))
      (_hn : regSize y.active = Nat.log2 (2 * inst.N)) (η : ℝ)
      (hready : LoweredShorReady qs L η inst.a inst.N x y work scratch flag b0)
      (hws : L.GateWorkspaceOK hready.circuit),
      probability_of_success (qs := qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := x.active) (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
        (evalC := LowerGateClass.evalL (qs := qs)) (C := L.lowerGate hready.circuit hws)
        (ψ := qs.ket b0)
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
        - 2 * (regSize x.active : ℝ) * Real.sqrt (2 * (K * η))

/-- The lowered approximate circuit at any precision `η ≤ shorPrecision N x`
keeps at least half of the ideal success bound, for every phase-product
lowerer whose policy is admissible. -/
def ShorCorrectApproxLowered [GateSemanticsFacts qs] [LowerGateClass qs] (T : ℕ → ℕ)
    (_hT : ContinuedFractionSearchComplete T) : Prop :=
  ∀ (inst : ShorOrderFindingInstance) (L : PhaseProductLowerer) (_hP : L.policy.Admissible)
    (x y work scratch : ExtReg) (flag : ℕ) (b0 : qs.Basis)
    (_hm : regSize x.active = Nat.log2 (2 * inst.N^2))
    (_hn : regSize y.active = Nat.log2 (2 * inst.N)) (η : ℝ)
    (_hη : η ≤ shorPrecision inst.N x.active)
    (hready : LoweredShorReady qs L η inst.a inst.N x y work scratch flag b0)
    (hws : L.GateWorkspaceOK hready.circuit),
    probability_of_success (qs := qs) (T := T)
      (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
      (x := x.active) (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
      (evalC := LowerGateClass.evalL (qs := qs)) (C := L.lowerGate hready.circuit hws)
      (ψ := qs.ket b0)
    ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1))

end

/-! =========================================================
    The lowered circuit
========================================================= -/

section
open Operations

/-- The lowered approximate order-finding circuit. -/
def orderFindingApproxLow (L : PhaseProductLowerer) (a N : ℕ) (x y work scratch : ExtReg)
    (flag : ℕ) (hmodWorkspace : ModMulCircuitWorkspaceOK y work)
    (hstep4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hLowerWorkspace : L.GateWorkspaceOK
      (orderFindingApprox a N x y work scratch flag hmodWorkspace hstep4)) :=
  L.lowerGate (orderFindingApprox a N x y work scratch flag hmodWorkspace hstep4)
    hLowerWorkspace

end

end PhaseProductLowerer

end Shor
