import ForShor.Extensions.VE2.Proofs.Grad

namespace Shor.VE2.Native.Borrowed.PhaseFuse

open Shor.VE2

/-- The low register after adding the unsigned word and the carry-in. -/
def low (B a : ℕ) (cin : Bool) : ℕ :=
  (B + a % 2 ^ 30 + cin.toNat) % 2 ^ 30

def carry (B a : ℕ) (cin : Bool) : ℕ :=
  (B + a % 2 ^ 30 + cin.toNat) / 2 ^ 30

/-- Exponent in eighths of a turn, including the carry out of the low register. -/
def eighth (B a : ℕ) (cin : Bool) : ℕ :=
  (a / 2 ^ 30 + carry B a cin) % 8

theorem split_mod (B a : ℕ) (cin : Bool) :
    (B + a + cin.toNat) % 2 ^ 33 = low B a cin + 2 ^ 30 * eighth B a cin := by
  let s := B + a % 2 ^ 30 + cin.toNat
  let q := a / 2 ^ 30 + s / 2 ^ 30
  have split : B + a + cin.toNat =
      s % 2 ^ 30 + 2 ^ 30 * (q % 8) + 2 ^ 33 * (q / 8) := by
    calc
      B + a + cin.toNat = B + (a % 2 ^ 30 + 2 ^ 30 * (a / 2 ^ 30)) + cin.toNat := by
        rw [Nat.mod_add_div]
      _ = s + 2 ^ 30 * (a / 2 ^ 30) := by unfold s; ring
      _ = (s % 2 ^ 30 + 2 ^ 30 * (s / 2 ^ 30)) + 2 ^ 30 * (a / 2 ^ 30) := by
        rw [Nat.mod_add_div]
      _ = s % 2 ^ 30 + 2 ^ 30 * q := by unfold q; ring
      _ = _ := by
        rw [show (2 ^ 33 : ℕ) = 2 ^ 30 * 8 by norm_num, Nat.mul_assoc (2 ^ 30) 8,
          Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div]
  have bound : s % 2 ^ 30 + 2 ^ 30 * (q % 8) < 2 ^ 33 := by
    have hs := Nat.mod_lt s (show 0 < 2 ^ 30 by norm_num)
    have hq := Nat.mod_lt q (show 0 < 8 by norm_num)
    norm_num at hs ⊢
    omega
  rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]
  rfl

theorem kick_add (w : ℕ) (x y : ℤ) :
    Grad.kick w (x + y) = Grad.kick w x * Grad.kick w y := by
  unfold Grad.kick
  rw [← Complex.exp_add, Int.cast_add, mul_add, add_div, Complex.ofReal_add, add_mul]

theorem kick_zero (w : ℕ) : Grad.kick w 0 = 1 := by
  simp [Grad.kick]

/-- Congruent signed addends yield the same gradient phase. -/
theorem kick_modEq {w : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (2 : ℤ) ^ w]) :
    Grad.kick w x = Grad.kick w y := by
  have hxy := Shor.Model.tcModWidth_congr (w := w) (z₁ := x) (z₂ := y) h
  have hx := Grad.sf_phase_shift w 0 x (by positivity)
  have hy := Grad.sf_phase_shift w 0 y (by positivity)
  simp only [Nat.cast_zero, zero_add, hxy] at hx hy
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hx.symm.trans hy)

/-- Factor the positive character of a packed low word and high digit. -/
theorem kick_pack (L e : ℕ) :
    Grad.kick 33 (↑(L + 2 ^ 30 * e : ℕ) : ℤ) =
      Grad.kick 33 (L : ℤ) * Grad.kick 3 (e : ℤ) := by
  rw [Nat.cast_add, kick_add]
  congr 1
  unfold Grad.kick
  apply congrArg Complex.exp
  push_cast
  ring

/-- The ideal gradient coefficient is negative in the basis index. The common
normalization and the unchanged high-index factor are suppressed. -/
theorem phaseFuse (B a : ℕ) (cin : Bool) (hB : B < 2 ^ 30) (ha : a < 2 ^ 33) :
    Grad.kick 33 (-(B : ℤ)) * Grad.kick 3 (eighth B a cin : ℤ) =
      Grad.kick 33 (↑(a + cin.toNat : ℕ) : ℤ) * Grad.kick 33 (-(low B a cin : ℤ)) := by
  -- The wire bounds specify the domain; the character identity is periodic.
  have _ := hB
  have _ := ha
  have hp : Grad.kick 33 (↑(B + (a + cin.toNat) : ℕ) : ℤ) =
      Grad.kick 33 (low B a cin : ℤ) * Grad.kick 3 (eighth B a cin : ℤ) := by
    rw [← kick_pack]
    apply kick_modEq
    have hs := congrArg (fun n : ℕ => n % 2 ^ 33) (split_mod B a cin)
    simp only [Nat.mod_mod, Nat.add_assoc B a] at hs
    unfold Int.ModEq
    simpa only [Int.natCast_emod, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ℤ)) hs
  rw [Nat.cast_add] at hp
  calc
    _ = Grad.kick 33 (-(B : ℤ)) *
        (Grad.kick 33 (low B a cin : ℤ) * Grad.kick 3 (eighth B a cin : ℤ)) *
        Grad.kick 33 (-(low B a cin : ℤ)) := by
      rw [mul_assoc, mul_comm (Grad.kick 33 (low B a cin : ℤ)), mul_assoc,
        ← kick_add, add_neg_cancel, kick_zero, mul_one]
    _ = _ := by rw [← hp, ← kick_add, neg_add_cancel_left]

/-- Each input is an unsigned word and its own carry-in. Thread only the low
register; accumulate the actual eighth-turn factors in execution order. -/
noncomputable def run (B : ℕ) : List (ℕ × Bool) → ℕ × ℂ
  | [] => (B, 1)
  | (a, cin) :: xs =>
    let tail := run (low B a cin) xs
    (tail.1, Grad.kick 3 (eighth B a cin : ℤ) * tail.2)

theorem phaseFuse_list (B : ℕ) (xs : List (ℕ × Bool)) (hB : B < 2 ^ 30)
    (hxs : ∀ x ∈ xs, x.1 < 2 ^ 33) :
    (run B xs).1 = (B + (xs.map fun x => x.1 + x.2.toNat).sum) % 2 ^ 30 ∧
    Grad.kick 33 (-(B : ℤ)) * (run B xs).2 =
      Grad.kick 33 (↑((xs.map fun x => x.1 + x.2.toNat).sum : ℕ) : ℤ) *
        Grad.kick 33 (-((run B xs).1 : ℤ)) := by
  induction xs generalizing B with
  | nil =>
    constructor
    · simpa only [run, List.map_nil, List.sum_nil, Nat.add_zero] using (Nat.mod_eq_of_lt hB).symm
    · simp [run, kick_zero]
  | cons x xs ih =>
    obtain ⟨a, cin⟩ := x
    have ha : a < 2 ^ 33 := hxs (a, cin) (by simp)
    have hL : low B a cin < 2 ^ 30 := Nat.mod_lt _ (by positivity)
    obtain ⟨hfinal, hphase⟩ := ih (low B a cin) hL
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    simp only [run, List.map_cons, List.sum_cons]
    constructor
    · have hl : low B a cin = (B + (a + cin.toNat)) % 2 ^ 30 := by
        unfold low
        rw [← Nat.add_assoc, ← Nat.mod_add_mod (B + a % 2 ^ 30) (2 ^ 30) cin.toNat,
          Nat.add_mod_mod, Nat.mod_add_mod]
      rw [hfinal, hl, Nat.mod_add_mod, Nat.add_assoc B]
    · rw [Nat.cast_add (a + cin.toNat), ← mul_assoc, phaseFuse B a cin hB ha,
        mul_assoc, hphase, ← mul_assoc, ← kick_add]

private theorem sum_inputs (xs : List (ℕ × Bool)) (n : ℕ) (hlen : xs.length = n) :
    (xs.map fun x => x.1 + x.2.toNat).sum =
      ∑ i : Fin n, ((xs.get (Fin.cast hlen.symm i)).1 + (xs.get (Fin.cast hlen.symm i)).2.toNat) := by
  subst n
  rw [← List.sum_ofFn]
  apply congrArg (fun l : List ℕ => l.sum)
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

/-- Fixed-length specialization with the sum indexed by the 78 input slots. -/
theorem phaseFuse_78 (B : ℕ) (xs : List (ℕ × Bool)) (hB : B < 2 ^ 30)
    (hxs : ∀ x ∈ xs, x.1 < 2 ^ 33) (hlen : xs.length = 78) :
    let input := fun i : Fin 78 => xs.get (Fin.cast hlen.symm i)
    Grad.kick 33 (-(B : ℤ)) * (run B xs).2 =
      Grad.kick 33 (↑(∑ i : Fin 78, ((input i).1 + (input i).2.toNat) : ℕ) : ℤ) *
        Grad.kick 33 (-((run B xs).1 : ℤ)) := by
  have h := (phaseFuse_list B xs hB hxs).2
  rw [sum_inputs xs 78 hlen] at h
  exact h

end Shor.VE2.Native.Borrowed.PhaseFuse
