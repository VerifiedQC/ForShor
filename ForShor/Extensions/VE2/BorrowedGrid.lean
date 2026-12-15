import ForShor.Extensions.VE2.Proofs.Leaf
import ForShor.Extensions.VE2.Gradient

/-! Exact dyadic interface between the N2 rounded arithmetic and a signed
gradient addend. In particular a 32-bit row with half weight needs 33 bits. -/
namespace Shor.VE2.Native.Borrowed
open Leaf Grad

def Grid (w : ℕ) (t : ℚ) : Prop := ∃ z : ℤ, t * 2 ^ w = (z : ℚ)

private theorem round_grid (A Y i b : ℕ) : Grid b (rowRound A b i (fpart A Y i)) := by
  unfold rowRound
  split
  · refine ⟨⌊fpart A Y i * 2 ^ b + 1 / 2⌋, ?_⟩
    exact div_mul_cancel₀ _ (by positivity)
  · rename_i h
    unfold fpart
    split
    · have he : (2 : ℚ) ^ i * 2 ^ b = 2 ^ (i + b - A) * 2 ^ A := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
      refine ⟨2 ^ (i + b - A) * (Y : ℤ) - ⌊((2 : ℚ) ^ i * Y) / 2 ^ A⌋ * 2 ^ b, ?_⟩
      rw [Int.fract, sub_mul]
      push_cast
      congr 1
      field_simp
      linear_combination (Y : ℚ) * he
    · exact ⟨0, by simp⟩

private theorem half_grid {b : ℕ} {t : ℚ} (h : Grid b t) (s : ℤ) :
    Grid (b + 1) (1 / 2 * (s : ℚ) * t) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨s * z, ?_⟩
  rw [Int.cast_mul, ← hz, pow_succ]
  ring

private theorem sum_grid {w : ℕ} (l : List ℕ) (f : ℕ → ℚ) (hf : ∀ i, Grid w (f i)) :
    Grid w (l.map f).sum := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons i l ih =>
    obtain ⟨x, hx⟩ := hf i
    obtain ⟨y, hy⟩ := ih
    exact ⟨x + y, by rw [List.map_cons, List.sum_cons, add_mul, hx, hy, Int.cast_add]⟩

theorem leaf_grid (τ : ℚ) (wx wz A b : ℕ) (x z : ℕ → Bool) :
    Grid (b + 1) (leafTurn τ wx wz A b x z) := by
  let Y := encY τ wz A z
  let f (i : ℕ) : ℚ := (1 / 2) * rowSign wx i * (2 * (if x i then 1 else 0) - 1) *
    rowRound A b i (fpart A Y i)
  have hf (i : ℕ) : Grid (b + 1) (f i) := by
    let s : ℤ := (if i + 1 = wx then -1 else 1) * (2 * (if x i then 1 else 0) - 1)
    have eq : f i = 1 / 2 * (s : ℚ) * rowRound A b i (fpart A Y i) := by
      unfold f s rowSign
      split_ifs <;> norm_num
    rw [eq]
    exact half_grid (round_grid A Y i b) s
  obtain ⟨n, hn⟩ := sum_grid (List.range (min wx A)) f hf
  obtain ⟨m, hm⟩ := round_grid A Y 0 b
  let p := ((List.range (wx - 1)).map fun i => qbit A Y i).sum % 2
  refine ⟨n - m + (p : ℤ) * 2 ^ b, ?_⟩
  change (((List.range (min wx A)).map f).sum - 1 / 2 * rowRound A b 0 (fpart A Y 0) +
    (p : ℚ) / 2) * 2 ^ (b + 1) = _
  push_cast
  rw [← hn, ← hm, pow_succ]
  ring

/-- Signed word before reduction modulo `2^w`. On the grid the floor is exact. -/
def word (w : ℕ) (t : ℚ) : ℤ := ⌊t * 2 ^ w⌋

theorem kick_word {w : ℕ} {t : ℚ} (h : Grid w t) {v : ℤ}
    (matchWord : v ≡ word w t [ZMOD (2 : ℤ)^w]) :
    kick w v = Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) := by
  obtain ⟨z, hz⟩ := h
  have e : word w t = z := by rw [word, hz, Int.floor_intCast]
  rw [e] at matchWord
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp matchWord.symm
  have ev : (v : ℝ) = (t : ℝ) * 2 ^ w + 2 ^ w * (k : ℝ) := by
    have eq : (v : ℝ) = (z : ℝ) + 2 ^ w * (k : ℝ) := by
      exact_mod_cast (show v = z + 2 ^ w * k by omega)
    have ez := congrArg (fun q : ℚ => (q : ℝ)) hz
    push_cast at ez
    rw [eq, ez]
  unfold kick
  rw [ev, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  push_cast
  field_simp

theorem selected_precision : ∀ r ∈ selected31Records, r.b = 32 := by decide +kernel

end Shor.VE2.Native.Borrowed
