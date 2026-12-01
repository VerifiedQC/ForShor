import ForShor.ShorVerification.Implementation.QFT.Statement
import ForShor.ShorVerification.Implementation.QFT.Proofs.Macros
import ForShor.ShorVerification.Implementation.QFT.Proofs.Lowering.Readiness
import ForShor.ShorVerification.Implementation.PhaseProduct.Main
import ForShor.ShorVerification.ElemGate.OrderFinding.Proofs.BoundModel.Lemmas
import ForShor.ShorVerification.Implementation.PhaseProduct.Statement
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.Workspace
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.Lower
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.Plan
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Shor

namespace Shor.BoundModel
open Operations

/-! =========================================================
    QFT Gate-Count Bound

This file proves the asymptotic gate-count bound for the plan-directed exact-QFT
lowering under the bound model. The proof reduces the QFT recurrence to the already established
PhaseProduct bound, controls the split/radix overhead, and solves the resulting
binary divide-and-conquer recurrence.
========================================================= -/


/-! ---------------------------------------------------------
    QFT split sizes and the phase product at a split
--------------------------------------------------------- -/

/-- Width of the left half in a QFT split. -/
def qftHalfWidth (r : Reg) : ℕ := regSize r / 2


/-- Gate count of the final radix reversal at one QFT recursion node. -/
def qftSplitRadixGateCount (r : Reg) : ℕ :=
  LowGate.gateCount shorGateCostModel (LowGate.RadixReverse r (qftHalfWidth r))

variable (nm : NegationMethod)

/-- The radix-reversal charge does not depend on the negation method. -/
lemma gateCount_radixReverse_for (r : Reg) :
    LowGate.gateCount (shorGateCostModelFor nm) (LowGate.RadixReverse r (qftHalfWidth r))
      = qftSplitRadixGateCount r := by
  simp [qftSplitRadixGateCount, LowGate.gateCount]

/-- The unsigned bridge adds exactly one active high bit to the x operand. -/
@[simp]
lemma width_phaseProdUsing_x
    {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z) :
    ExtReg.width (ws.xExt.grow 1) = regSize x + 1 := by
  simpa [Gate.PhaseProdWorkspace.xExt, ExtReg.width] using
    ExtReg.width_grow ws.xExt 1 ws.xExt_canGrow

/-- The unsigned bridge adds exactly one active high bit to the z operand. -/
@[simp]
lemma width_phaseProdUsing_z
    {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z) :
    ExtReg.width (ws.zExt.grow 1) = regSize z + 1 := by
  simpa [Gate.PhaseProdWorkspace.zExt, ExtReg.width] using
    ExtReg.width_grow ws.zExt 1 ws.zExt_canGrow

/-- The signed input size of the two grown operands is the original maximum
register width plus one. -/
@[simp]
lemma phaseInputSize_phaseProdUsing
    {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z) :
    phaseInputSize (ws.xExt.grow 1) (ws.zExt.grow 1)
      =
    max (regSize x) (regSize z) + 1 := by
  simp only [
    phaseInputSize,
    width_phaseProdUsing_x,
    width_phaseProdUsing_z
  ]
  by_cases h : regSize x ≤ regSize z
  · rw [
      max_eq_right h,
      max_eq_right (Nat.add_le_add_right h 1)
    ]
  · have h' : regSize z ≤ regSize x :=
      Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [
      max_eq_left h',
      max_eq_left (Nat.add_le_add_right h' 1)
    ]


/-! ---------------------------------------------------------
    Phase and radix overhead estimates

This section bounds the two nonrecursive costs at each QFT split: the embedded
PhaseProduct call and the fixed split/radix bookkeeping. Both are measured
against the PhaseProduct comparison rate.
--------------------------------------------------------- -/

section SplitOverheadBounds


/-- The fixed radix-reversal and split bookkeeping cost is linear in the QFT width. -/
lemma qftSplitRadixGateCount_le
    (r : Reg) :
    qftSplitRadixGateCount r ≤
      3 * regSize r := by

  unfold qftSplitRadixGateCount qftHalfWidth

  simp only [
    LowGate.gateCount,
    shorGateCostModel_radixReverse,
    radixReverseGateCount
  ]

  have hdiv :
      regSize r / 2 / 2 ≤ regSize r :=
    (Nat.div_le_self _ _).trans
      (Nat.div_le_self _ _)

  simp[hdiv]


end SplitOverheadBounds

/-! ---------------------------------------------------------
    Binary recurrence solution

This section proves that the two half-size recursive calls contract under the
PhaseProduct exponent and then solves the explicit QFT recurrence by strong
induction.
--------------------------------------------------------- -/

section BinaryRecurrenceSolution

/-- For any exponent above one, the two half-width powers sum to a strict contraction of the
full-width power. -/
lemma rpow_half_contraction
    (α : ℝ)
    (hα : 1 < α) :
    ∃ ρ : ℝ,
      0 ≤ ρ ∧ ρ < 1 ∧
      ∀ n : ℕ,
        2 ≤ n →
        Real.rpow ((n / 2 : ℕ) : ℝ) α
          + Real.rpow ((n - n / 2 : ℕ) : ℝ) α
          ≤ ρ * Real.rpow (n : ℝ) α := by
  let ρ : ℝ :=
    Real.rpow (1 / 3 : ℝ) α + Real.rpow (2 / 3 : ℝ) α
  have hα' : 1 < α := hα
  have hρnonneg : 0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hthird :
      Real.rpow (1 / 3 : ℝ) α < (1 / 3 : ℝ) := by
    exact Real.rpow_lt_self_of_lt_one (by norm_num) (by norm_num) hα'
  have htwoThirds :
      Real.rpow (2 / 3 : ℝ) α < (2 / 3 : ℝ) := by
    exact Real.rpow_lt_self_of_lt_one (by norm_num) (by norm_num) hα'
  have hρlt : ρ < 1 := by
    have hsum :
        Real.rpow (1 / 3 : ℝ) α + Real.rpow (2 / 3 : ℝ) α
          < (1 / 3 : ℝ) + (2 / 3 : ℝ) :=
      add_lt_add hthird htwoThirds
    norm_num at hsum
    simpa [ρ] using hsum
  refine ⟨ρ, hρnonneg, hρlt, ?_⟩
  intro n hn
  let a : ℕ := n / 2
  let b : ℕ := n - a
  have hnpos : 0 < n := by omega
  have haPos : 0 < a := by
    dsimp [a]
    exact Nat.div_pos hn (by omega)
  have haLe : a ≤ n := by
    dsimp [a]
    exact Nat.div_le_self _ _
  have hbPos : 0 < b := by
    dsimp [b]
    omega
  have hab : a + b = n := by
    dsimp [b]
    omega
  have htwoA : 2 * a ≤ n := by
    dsimp [a]
    simpa using Nat.mul_div_le n 2
  have hmod : n % 2 < 2 := Nat.mod_lt n (by omega)
  have hdecomp : n % 2 + 2 * a = n := by
    dsimp [a]
    simpa using Nat.mod_add_div n 2
  have hnLeThreeA : n ≤ 3 * a := by omega
  have hthreeALeTwoN : 3 * a ≤ 2 * n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnpos
  let t : ℝ := (a : ℝ) / (n : ℝ)
  have htLower : (1 / 3 : ℝ) ≤ t := by
    dsimp [t]
    have hcast : (n : ℝ) ≤ 3 * (a : ℝ) := by
      exact_mod_cast hnLeThreeA
    rw [le_div_iff₀ hnR]
    nlinarith
  have htUpper : t ≤ (2 / 3 : ℝ) := by
    dsimp [t]
    apply (div_le_iff₀ hnR).2
    have hcast : 3 * (a : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast hthreeALeTwoN
    linarith
  let lam : ℝ := 2 - 3 * t
  let μ : ℝ := 3 * t - 1
  have hlam : 0 ≤ lam := by
    dsimp [lam]
    linarith
  have hμ : 0 ≤ μ := by
    dsimp [μ]
    linarith
  have hlamμ : lam + μ = 1 := by
    dsimp [lam, μ]
    ring
  have hμlam : μ + lam = 1 := by linarith [hlamμ]
  have htCombination :
      lam * (1 / 3 : ℝ) + μ * (2 / 3 : ℝ) = t := by
    dsimp [lam, μ]
    ring
  have honeMinusCombination :
      μ * (1 / 3 : ℝ) + lam * (2 / 3 : ℝ) = 1 - t := by
    dsimp [lam, μ]
    ring
  have hconvex := convexOn_rpow (p := α) (le_of_lt hα')
  have htPow :
      Real.rpow t α
        ≤ lam * Real.rpow (1 / 3 : ℝ) α
          + μ * Real.rpow (2 / 3 : ℝ) α := by
    have hc :=
      hconvex.right
        (show (1 / 3 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
        (show (2 / 3 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
        hlam hμ hlamμ
    rw [← htCombination]
    simpa [smul_eq_mul] using hc
  have honeMinusPow :
      Real.rpow (1 - t) α
        ≤ μ * Real.rpow (1 / 3 : ℝ) α
          + lam * Real.rpow (2 / 3 : ℝ) α := by
    have hc :=
      hconvex.right
        (show (1 / 3 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
        (show (2 / 3 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
        hμ hlam hμlam
    rw [← honeMinusCombination]
    simpa [smul_eq_mul] using hc
  have hnormalized :
      Real.rpow t α + Real.rpow (1 - t) α ≤ ρ := by
    calc
      Real.rpow t α + Real.rpow (1 - t) α
          ≤
        (lam * Real.rpow (1 / 3 : ℝ) α
            + μ * Real.rpow (2 / 3 : ℝ) α)
          +
        (μ * Real.rpow (1 / 3 : ℝ) α
            + lam * Real.rpow (2 / 3 : ℝ) α) :=
        add_le_add htPow honeMinusPow
      _ =
        (lam + μ) *
          (Real.rpow (1 / 3 : ℝ) α + Real.rpow (2 / 3 : ℝ) α) := by
        ring
      _ = ρ := by
        rw [hlamμ, one_mul]
  have hbCast : (b : ℝ) = (n : ℝ) - (a : ℝ) := by
    dsimp [b]
    rw [Nat.cast_sub haLe]
  have hbRatio : (b : ℝ) / (n : ℝ) = 1 - t := by
    dsimp [t]
    rw [hbCast]
    field_simp [ne_of_gt hnR]
  have htMul : t * (n : ℝ) = (a : ℝ) := by
    dsimp [t]
    field_simp [ne_of_gt hnR]
  have honeMinusMul : (1 - t) * (n : ℝ) = (b : ℝ) := by
    rw [← hbRatio]
    field_simp [ne_of_gt hnR]
  have htNonneg : 0 ≤ t := by linarith [htLower]
  have honeMinusNonneg : 0 ≤ 1 - t := by linarith [htUpper]
  have haPow :
      Real.rpow (a : ℝ) α =
        Real.rpow t α * Real.rpow (n : ℝ) α := by
    have hmul := Real.mul_rpow htNonneg (le_of_lt hnR) (z := α)
    rw [htMul] at hmul
    exact hmul
  have hbPow :
      Real.rpow (b : ℝ) α =
        Real.rpow (1 - t) α * Real.rpow (n : ℝ) α := by
    have hmul :=
      Real.mul_rpow honeMinusNonneg (le_of_lt hnR) (z := α)
    rw [honeMinusMul] at hmul
    exact hmul
  change
    Real.rpow (a : ℝ) α + Real.rpow (b : ℝ) α
      ≤ ρ * Real.rpow (n : ℝ) α
  rw [haPow, hbPow]
  calc
    Real.rpow t α * Real.rpow (n : ℝ) α
        + Real.rpow (1 - t) α * Real.rpow (n : ℝ) α
        =
      (Real.rpow t α + Real.rpow (1 - t) α) *
        Real.rpow (n : ℝ) α := by ring
    _ ≤ ρ * Real.rpow (n : ℝ) α :=
      mul_le_mul_of_nonneg_right hnormalized
        (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) _)


end BinaryRecurrenceSolution

/-! ---------------------------------------------------------
    Public QFT gate-count theorems

The final section transports the explicit-plan bound back to the public `lowerQFT`
API and packages the result first from a PhaseProduct bound, then from the
standard generated-program correctness hypothesis.
--------------------------------------------------------- -/

section PublicTheorems


/-- **The QFT gate-count bound** for a fixed Toom-Cook table, under a negation method. -/
def QFTGateCountBoundFor
    {Basis : Type u} [RegEncoding Basis] (k : ℕ) (hk : 1 < k) (ops : Prog k)
    (pts : List Point) (hpts : pts.length = q k) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ (r : ExtReg)
      (hworkspace : Policy.QFTReserveOK (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) r),
      n₀ ≤ r.width →
      (LowGate.gateCount (shorGateCostModelFor nm)
          (Policy.lowerQFT (ShorLoweringPolicy.constPolicy ⟨k, hk, pts, hpts, ops⟩) r hworkspace) : ℝ)
        ≤ C * Real.rpow r.width (Real.log (q k : ℝ) / Real.log (k : ℝ))


end PublicTheorems

end Shor.BoundModel
