/-
Provenance (VE-2, the signed U4 comparator's arithmetic; by hand, statement layer). IF source: U4 DERIVATION.md
(`IFV/validation/variant_e_of_t_gate_levers.2026-10-11T073330/u4_signed/`), PR "Signed NAF U4", OB:38–41, 95.
-/
import ForShor.ShorVerification.Framework.CmaBound

/-!
# Signed U4: the comparator's arithmetic (VE-P7 targets)

IF's signed U4 compares `B_g(t) = Σ_i d_i ⌊t·2^(i+g−m)⌋` (over the non-adjacent form `N = Σ d_i 2^i`, digits `±1`,
ForShor's `Cma.naf`) with `dc · 2^g` and XORs `[B_g(t) > dc · 2^g]` into the flag. `q₊`/`q₋` count the positive /
negative digits whose shift truncates (`i + g < m`).

* `U4Residual` (VE-P7, C1): `−q₋/2^g ≤ N t / 2^m − B_g(t)/2^g ≤ q₊/2^g`.
* `U4Correct` (VE-P7, C2, main): on a good label (`|N t/2^m − β| ≤ ε`), for `1 ≤ x < N`, `β < N` and the margin
  `ε + (q₊ + q₋)/2^g < 1`, the predicate at `dc = (x + β) mod N` is the overflow flag `[x + β ≥ N]`.
-/

namespace Shor.VE2.U4

open Shor.Cma

/-- `B_g(t) = Σ_i d_i ⌊t · 2^(i+g) / 2^m⌋` over the NAF of `N`. -/
def Bg (N m g t : ℕ) : ℤ := ((naf N).map fun x => x.2 * (((t * 2 ^ (x.1 + g)) / 2 ^ m : ℕ) : ℤ)).sum

/-- Positive NAF digits whose shift truncates. -/
def qPlus (N m g : ℕ) : ℕ := ((naf N).filter fun x => decide (x.1 + g < m) && decide (0 < x.2)).length

/-- Negative NAF digits whose shift truncates. -/
def qMinus (N m g : ℕ) : ℕ := ((naf N).filter fun x => decide (x.1 + g < m) && decide (x.2 < 0)).length

/-- The signed comparator predicate `[B_g(t) > dc · 2^g]`. -/
def u4Pred (N m g dc t : ℕ) : Bool := decide ((dc : ℤ) * 2 ^ g < Bg N m g t)

/-- **C1: the residual bound.** -/
def U4Residual : Prop :=
  ∀ N m g t : ℕ,
    -((qMinus N m g : ℚ) / 2 ^ g) ≤ (N : ℚ) * t / 2 ^ m - (Bg N m g t : ℚ) / 2 ^ g ∧
      (N : ℚ) * t / 2 ^ m - (Bg N m g t : ℚ) / 2 ^ g ≤ (qPlus N m g : ℚ) / 2 ^ g

/-- **C2 (main): the comparator is the overflow flag on the good subspace.** -/
def U4Correct : Prop :=
  ∀ (N m g x β t : ℕ) (ε : ℚ), 1 ≤ x → x < N → β < N → 0 ≤ ε →
    |(N : ℚ) * t / 2 ^ m - β| ≤ ε → ε + ((qPlus N m g : ℚ) + qMinus N m g) / 2 ^ g < 1 →
      u4Pred N m g ((x + β) % N) t = decide (N ≤ x + β)

/-- At `t = 0` the predicate is false (IF's `x = 0`, `β = 0` case). -/
theorem u4Pred_zero (N m g dc : ℕ) : u4Pred N m g dc 0 = false := by
  unfold u4Pred Bg
  simp only [zero_mul, Nat.zero_div, Nat.cast_zero, mul_zero, List.map_const', List.sum_replicate, nsmul_eq_mul]
  simp only [decide_eq_false_iff_not, not_lt]
  positivity

end Shor.VE2.U4
