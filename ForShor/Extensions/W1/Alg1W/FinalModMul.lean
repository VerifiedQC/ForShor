/-
Provenance (W1 Alg-1 fork, free window). Mechanical fork of ForShor `ShorVerification/Implementation/ModularExponentiation/Proofs/FinalModMul.lean` (ForShor 7cbf0752d) into
namespace `Shor.W1.Alg1W`, over the fork's `Algorithm1Precision` (window `0 < η < 1/2`, `1 < 2^|work|·η/2^|data|`; the work
width is no longer tied to η). Edits beyond the namespace are marked `-- W1 fork:`.
-/
import ForShor.Extensions.W1.Alg1W.Step34Exact
import ForShor.Extensions.W1.Alg1W.Step2Bound
import ForShor.Extensions.W1.Alg1W.Model
import ForShor.ShorVerification.Implementation.ModularExponentiation.Statement
import ForShor.Extensions.W1.Alg1W.Support
import Mathlib.Analysis.Real.Pi.Bounds
import ForShor.ShorVerification.Implementation.ModularExponentiation.Proofs.FinalModMul

namespace Shor.W1.Alg1W

open Shor

universe v

/-!
# Final Modular-Multiplication Bound

Focus theorem: `modMul_approx_valid_dist_uniform`.

This file combines the Step 1, Step 2, and Step 5 approximation budgets into
the final Algorithm-1 modular-multiplication distance bound. Steps 3 and 4 are
exact, so they contribute no additional approximation error.
-/

/-! =========================================================
    Error-budget and norm inequalities

    Scalar `stepErr` budget arithmetic and the three-term triangle inequality
    used to bound the composed modular-multiplication error.
========================================================= -/

/--
Combines three square-root error budgets into one `stepErr` budget.

The factor `3` follows from the estimate
`(√a + √b + √c)² ≤ 3 * (a + b + c)` for nonnegative `a`, `b`, and `c`.
-/
lemma three_stepErr_le
    {K₁ K₂ K₅ η : ℝ} (hη : 0 ≤ η) (hK₁ : 0 ≤ K₁)
    (hK₂ : 0 ≤ K₂) (hK₅ : 0 ≤ K₅) :
    stepErr K₁ η + stepErr K₂ η + stepErr K₅ η ≤ stepErr (3 * (K₁ + K₂ + K₅)) η := by
  unfold stepErr
  let a : ℝ := 2 * (K₁ * η)
  let b : ℝ := 2 * (K₂ * η)
  let c : ℝ := 2 * (K₅ * η)
  have ha : 0 ≤ a := by
    dsimp [a]
    nlinarith [mul_nonneg hK₁ hη]
  have hb : 0 ≤ b := by
    dsimp [b]
    nlinarith [mul_nonneg hK₂ hη]
  have hc : 0 ≤ c := by
    dsimp [c]
    nlinarith [mul_nonneg hK₅ hη]
  have htarget : 2 * ((3 * (K₁ + K₂ + K₅)) * η) = 3 * (a + b + c) := by
    dsimp [a, b, c]
    ring
  change Real.sqrt a + Real.sqrt b + Real.sqrt c ≤ Real.sqrt (2 * ((3 * (K₁ + K₂ + K₅)) * η))
  rw [htarget]
  apply Real.le_sqrt_of_sq_le
  have hsqa : (Real.sqrt a) ^ 2 = a := by
    simpa [pow_two] using Real.sq_sqrt ha
  have hsqb : (Real.sqrt b) ^ 2 = b := by
    simpa [pow_two] using Real.sq_sqrt hb
  have hsqc : (Real.sqrt c) ^ 2 = c := by
    simpa [pow_two] using Real.sq_sqrt hc
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b),
    sq_nonneg (Real.sqrt a - Real.sqrt c),
    sq_nonneg (Real.sqrt b - Real.sqrt c)]

/--
Three-link triangle inequality for a chain `x₀ → x₁ → x₂ → x₃`.
-/
lemma norm_chain_three {E : Type*} [NormedAddCommGroup E] (x₀ x₁ x₂ x₃ : E) :
    ‖x₀ - x₃‖ ≤ ‖x₀ - x₁‖ + ‖x₁ - x₂‖ + ‖x₂ - x₃‖ := by
  calc
    ‖x₀ - x₃‖ = ‖(x₀ - x₁) + (x₁ - x₂) + (x₂ - x₃)‖ := by
      congr 1
      abel
    _ ≤ ‖(x₀ - x₁) + (x₁ - x₂)‖ + ‖x₂ - x₃‖ := by
      simpa using norm_add_le ((x₀ - x₁) + (x₁ - x₂)) (x₂ - x₃)
    _ ≤ (‖x₀ - x₁‖ + ‖x₁ - x₂‖) + ‖x₂ - x₃‖ := by
      gcongr
      exact norm_add_le _ _
    _ = ‖x₀ - x₁‖ + ‖x₁ - x₂‖ + ‖x₂ - x₃‖ := by ring

/-! =========================================================
    Uniform modular-multiplication approximation bound

    The public per-core bound: the approximate controlled modular multiplier is
    uniformly close to its ideal on valid unit states.
========================================================= -/

/-- The sharp per-multiplication error at window `η`: `2√(1/(2(L − 1))) + 2πη`, `L = 2^|work| · η / 2^|data|`. -/
noncomputable def sharpErr {η : ℝ} (cfg : ModMulConfig η) : ℝ :=
  2 * Real.sqrt (alg1Beta cfg) + 2 * Real.pi * η

lemma norm_le_sqrt_of_sq_le {E : Type*} [NormedAddCommGroup E] {x : E} {B : ℝ} (h : ‖x‖ ^ 2 ≤ B) :
    ‖x‖ ≤ Real.sqrt B := by
  have := Real.abs_le_sqrt h
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-- **The sharp modular-multiplication bound (W1 fork).** Every valid unit input is within
`sharpErr cfg = 2√(1/(2(L − 1))) + 2πη` of the ideal controlled modular multiplication, for the free window `η`. -/
theorem modMul_approx_valid_dist_sharp
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] :
    ∀ (η : ℝ) (cfg : ModMulConfig η) (ψ : qs.State),
      ModMulConfig.ValidUnitState qs cfg ψ →
      ‖qs.eval (ModMulConfig.approxGate cfg) ψ - qs.eval (ModMulConfig.idealGate cfg) ψ‖ ≤ sharpErr cfg := by
  classical
  obtain ⟨_hTail, hStep1Sq, hStep5Sq⟩ := alg1_qpe_tail_uniform qs
  have hStep2Sq := alg1_step2_trace_sharp qs
  intro η cfg ψ hψ
  rcases hψ with ⟨hValid, hNorm⟩
  have hUnit : cfg.ValidUnitState qs ψ := ⟨hValid, hNorm⟩
  have hη : 0 ≤ η := le_of_lt cfg.env.precision.1
  rcases alg1_trace_of_valid qs cfg ψ hValid with ⟨tr, _⟩
  have hStep1Bound : ‖qs.eval (ModMulConfig.U1 (Basis := qs.Basis) cfg) ψ - tr.goodStep1‖ ≤
      Real.sqrt (alg1Beta cfg) := norm_le_sqrt_of_sq_le (hStep1Sq η cfg ψ tr hUnit)
  have hStep2Bound : ‖qs.eval (ModMulConfig.U2 (Basis := qs.Basis) cfg) tr.goodStep1 - tr.afterStep2Ref‖ ≤
      2 * Real.pi * η := by
    have := norm_le_sqrt_of_sq_le (hStep2Sq η cfg ψ tr hUnit)
    rwa [Real.sqrt_sq (by positivity)] at this
  have hStep5Bound : ‖qs.eval (ModMulConfig.U5 (Basis := qs.Basis) cfg) tr.afterStep34Ref -
      qs.eval (ModMulConfig.idealGate cfg) ψ‖ ≤ Real.sqrt (alg1Beta cfg) :=
    norm_le_sqrt_of_sq_le (hStep5Sq η cfg ψ tr hUnit)
  let U1 := ModMulConfig.U1 (Basis := qs.Basis) cfg
  let U2 := ModMulConfig.U2 (Basis := qs.Basis) cfg
  let U34 := ModMulConfig.U34 (Basis := qs.Basis) cfg
  let U5 := ModMulConfig.U5 (Basis := qs.Basis) cfg
  let post1 : Gate := U2 ;; U34 ;; U5
  let post2 : Gate := U34 ;; U5
  let ψ0 : qs.State := qs.eval post1 (qs.eval U1 ψ)
  let ψ1 : qs.State := qs.eval post1 tr.goodStep1
  let ψ2 : qs.State := qs.eval post2 tr.afterStep2Ref
  let ψI : qs.State := qs.eval (ModMulConfig.idealGate cfg) ψ
  have h1 : ‖ψ0 - ψ1‖ ≤ Real.sqrt (alg1Beta cfg) := by
    have hIso :
        ‖qs.eval post1 (qs.eval U1 ψ) - qs.eval post1 tr.goodStep1‖ = ‖qs.eval U1 ψ - tr.goodStep1‖ :=
      eval_isometry qs post1 (by intro φ χ; simpa using qs.inner_preserved post1 φ χ) (qs.eval U1 ψ) tr.goodStep1
    calc ‖ψ0 - ψ1‖ = ‖qs.eval U1 ψ - tr.goodStep1‖ := by simpa [ψ0, ψ1] using hIso
      _ ≤ _ := by simpa [U1] using hStep1Bound
  have h2 : ‖ψ1 - ψ2‖ ≤ 2 * Real.pi * η := by
    have hIso :
        ‖qs.eval post2 (qs.eval U2 tr.goodStep1) - qs.eval post2 tr.afterStep2Ref‖ =
          ‖qs.eval U2 tr.goodStep1 - tr.afterStep2Ref‖ :=
      eval_isometry qs post2 (by intro φ χ; simpa using qs.inner_preserved post2 φ χ)
        (qs.eval U2 tr.goodStep1) tr.afterStep2Ref
    calc ‖ψ1 - ψ2‖ = ‖qs.eval post2 (qs.eval U2 tr.goodStep1) - qs.eval post2 tr.afterStep2Ref‖ := by
          simp [ψ1, ψ2, post1, post2, qs.eval_seq]
      _ = ‖qs.eval U2 tr.goodStep1 - tr.afterStep2Ref‖ := hIso
      _ ≤ _ := by simpa [U2] using hStep2Bound
  have h34 : qs.eval U34 tr.afterStep2Ref = tr.afterStep34Ref := by
    simpa [U34] using alg1_step34_reference_exact qs cfg ψ tr
  have h3 : ‖ψ2 - ψI‖ ≤ Real.sqrt (alg1Beta cfg) := by
    calc ‖ψ2 - ψI‖ = ‖qs.eval U5 tr.afterStep34Ref - qs.eval (ModMulConfig.idealGate cfg) ψ‖ := by
          simp [ψ2, ψI, post2, qs.eval_seq, h34]
      _ ≤ _ := by simpa [U5] using hStep5Bound
  have hCore : qs.eval (ModMulConfig.approxGate cfg) ψ = ψ0 := by
    rw [ModMulConfig.eval_approxGate_eq_staged qs cfg ψ]
    simp [ModMulConfig.stagedGate, ψ0, post1, U1, U2, U34, U5, qs.eval_seq]
  calc ‖qs.eval (ModMulConfig.approxGate cfg) ψ - qs.eval (ModMulConfig.idealGate cfg) ψ‖ = ‖ψ0 - ψI‖ := by
        rw [hCore]
    _ ≤ ‖ψ0 - ψ1‖ + ‖ψ1 - ψ2‖ + ‖ψ2 - ψI‖ := norm_chain_three ψ0 ψ1 ψ2 ψI
    _ ≤ Real.sqrt (alg1Beta cfg) + 2 * Real.pi * η + Real.sqrt (alg1Beta cfg) := by gcongr
    _ = sharpErr cfg := by unfold sharpErr; ring

end Shor.W1.Alg1W
