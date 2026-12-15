/-
Provenance (VE-P4 promotion). `sf_runs/VE-P4/run1/lean/Final.lean` (route B v2 sketch-first run on `wb-frozen-W1c`
at 52a5cc792; check-final PASS, C1 `ve_p4_majorant`, C2 `ve_p4_kernel`, C3 `ve_p4_ordinary` kernel-checked, axioms
[propext, Classical.choice, Quot.sound]; sf-judge and both reference judges faithful 3/3; $1.14). Verbatim, wrapped in
`namespace Shor.W1.QPESharp`, plus reference-name aliases and pinned axioms.
-/
import ForShor.ShorVerification.Implementation.ModularExponentiation.Proofs.QPETail

/-!
# Sharp QPE tail (VE-P4)

The finite phase-estimation kernel's mass outside a circular window of half-width `δ` is at most `1/(2(Mδ − 1))`
when `Mδ > 1` (ForShor: `128/(Mδ)` under `Mδ ≥ 4`). C3 is the ordinary-window form Algorithm 1 uses. Slack factor S4
of `scope/ERROR_TERM.md`.
-/

namespace Shor.W1.QPESharp

open Complex

theorem sf_N1a (b : ℝ) (hb : 1 < b) (L : ℕ) :
    ∑ k ∈ Finset.range L, 1 / (b + (k:ℝ))^2 ≤ 1 / (b - 1) - 1 / (b + (L:ℝ) - 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hL : (0:ℝ) ≤ L := Nat.cast_nonneg L
    have h1 : 0 < b + (L:ℝ) - 1 := by linarith
    have h2 : 0 < b + (L:ℝ) := by linarith
    have key : 1 / (b + (L:ℝ))^2 ≤ 1 / (b + (L:ℝ) - 1) - 1 / (b + ((L+1:ℕ):ℝ) - 1) := by
      have : b + ((L+1:ℕ):ℝ) - 1 = b + (L:ℝ) := by push_cast; ring
      rw [this, div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [h1, h2, mul_pos h1 h2]
    linarith

theorem sf_N1_telescope (c a : ℝ) (ha : 1 < a) (T : Finset ℤ) (hT : ∀ n ∈ T, a ≤ c + n) :
    ∑ n ∈ T, 1 / (c + (n:ℝ))^2 ≤ 1 / (a - 1) := by
  have hpos : 0 < a - 1 := by linarith
  rcases T.eq_empty_or_nonempty with h | hne
  · subst h; rw [Finset.sum_empty]; exact div_nonneg zero_le_one hpos.le
  · set m := T.min' hne with hm
    set K := T.max' hne with hK
    have hmT : m ∈ T := Finset.min'_mem T hne
    have hsub : T ⊆ (Finset.range ((K - m).toNat + 1)).image (fun k : ℕ => m + (k:ℤ)) := by
      intro n hn
      have h1 : m ≤ n := Finset.min'_le T n hn
      have h2 : n ≤ K := Finset.le_max' T n hn
      rw [Finset.mem_image]
      refine ⟨(n - m).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    have hinj : Set.InjOn (fun k : ℕ => m + (k:ℤ)) (↑(Finset.range ((K - m).toNat + 1))) := by
      intro x _ y _ hxy
      simp only at hxy
      omega
    have hbm : a ≤ c + m := hT m hmT
    calc ∑ n ∈ T, 1 / (c + (n:ℝ))^2
        ≤ ∑ n ∈ (Finset.range ((K - m).toNat + 1)).image (fun k : ℕ => m + (k:ℤ)),
            1 / (c + (n:ℝ))^2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ k ∈ Finset.range ((K - m).toNat + 1), 1 / ((c + m) + (k:ℝ))^2 := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          push_cast; ring_nf
      _ ≤ 1 / ((c + m) - 1) - 1 / ((c + m) + (((K - m).toNat + 1 : ℕ):ℝ) - 1) :=
          sf_N1a (c + m) (by linarith) _
      _ ≤ 1 / (a - 1) := by
          have h3 : 0 < (c + m) + (((K - m).toNat + 1 : ℕ):ℝ) - 1 := by
            have : (0:ℝ) ≤ (((K - m).toNat + 1 : ℕ):ℝ) := Nat.cast_nonneg _
            linarith
          have h4 : 1 / ((c + m) - 1) ≤ 1 / (a - 1) :=
            one_div_le_one_div_of_le hpos (by linarith)
          have h5 : 0 < 1 / ((c + m) + (((K - m).toNat + 1 : ℕ):ℝ) - 1) := by positivity
          linarith


theorem sf_N2a (M : ℕ) (θ : ℝ) (t : Fin M) (hM : 0 < (M:ℝ)) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) : ∃ k : ℤ, |(M:ℝ)*θ - (t.1:ℝ) + (k:ℝ)*(M:ℝ)| = (M:ℝ) * qpeCircularDistance M θ t := by
  unfold qpeCircularDistance
  set x : ℝ := (M:ℝ)*θ - (t.1:ℝ) with hx
  have hd : θ - (t.1:ℝ)/(M:ℝ) = x / M := by
    rw [hx]; field_simp
  rw [hd]
  have h1 : (M:ℝ) * |x / M| = |x| := by
    rw [abs_div, abs_of_pos hM]; field_simp
  have h2 : (M:ℝ) * abs (1 - |x / M|) = abs ((M:ℝ) - |x|) := by
    have : (M:ℝ) - |x| = M * (1 - |x/M|) := by
      rw [mul_sub, h1]; ring
    rw [this, abs_mul, abs_of_pos hM]
  rw [mul_min_of_nonneg _ _ hM.le, h1, h2]
  have ht : (t.1:ℝ) + 1 ≤ M := by exact_mod_cast t.2
  have ht0 : (0:ℝ) ≤ t.1 := Nat.cast_nonneg _
  have hxlt : x < M := by
    rw [hx]; nlinarith
  have hxgt : -(M:ℝ) < x := by
    rw [hx]; nlinarith
  by_cases hc : |x| ≤ M/2
  · refine ⟨0, ?_⟩
    have : |x| ≤ abs ((M:ℝ) - |x|) := by
      rw [abs_of_nonneg (show (0:ℝ) ≤ (M:ℝ) - |x| by linarith)]; linarith
    rw [min_eq_left this]; simp
  · rw [not_le] at hc
    have : abs ((M:ℝ) - |x|) ≤ |x| := by
      rw [abs_of_nonneg (show (0:ℝ) ≤ (M:ℝ) - |x| by have := abs_lt.2 ⟨hxgt, hxlt⟩; linarith)]; linarith
    rw [min_eq_right this]
    rcases le_or_gt 0 x with h | h
    · refine ⟨-1, ?_⟩
      rw [abs_of_nonneg h] at hc ⊢
      have e : (M:ℝ)*θ - t.1 + ((-1:ℤ):ℝ)*M = x - M := by rw [hx]; push_cast; ring
      rw [e, abs_of_neg (by linarith), abs_of_nonneg (by have := abs_lt.2 ⟨hxgt, hxlt⟩; rw [abs_of_nonneg h] at this; linarith)]
      ring
    · refine ⟨1, ?_⟩
      rw [abs_of_neg h] at hc ⊢
      have e : (M:ℝ)*θ - t.1 + ((1:ℤ):ℝ)*M = x + M := by rw [hx]; push_cast; ring
      rw [e, abs_of_pos (by linarith), abs_of_nonneg (by linarith)]
      ring


theorem ve_p4_majorant (M : ℕ) (θ δ : ℝ) (hM : 0 < (M : ℝ)) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (hδ : 0 < δ) → (hL : 1 < (M : ℝ) * δ) →
    ∑ t ∈ qpeCircularTail M θ δ, 1 / (4 * (((M : ℝ) * qpeCircularDistance M θ t) ^ 2)) ≤
      1 / (2 * ((M : ℝ) * δ - 1)) := by
  intro _ hL
  classical
  choose k hk using fun t : Fin M => sf_N2a M θ t hM hθ0 hθ1
  set c : ℝ := Int.fract ((M:ℝ) * θ) with hc
  set n : Fin M → ℤ := fun t => ⌊(M:ℝ) * θ⌋ - (t.1 : ℤ) + k t * (M:ℤ) with hn
  have hu : ∀ t, c + (n t : ℝ) = (M:ℝ)*θ - (t.1:ℝ) + (k t:ℝ)*(M:ℝ) := by
    intro t
    simp only [hc, hn, Int.fract]
    push_cast
    ring
  have hd : ∀ t, |c + (n t : ℝ)| = (M:ℝ) * qpeCircularDistance M θ t := by
    intro t; rw [hu]; exact hk t
  have hinj : Function.Injective n := by
    intro s t hst
    have h1 : ((M:ℤ)) ∣ ((t.1:ℤ) - (s.1:ℤ)) := by
      refine ⟨k t - k s, ?_⟩
      simp only [hn] at hst
      linarith
    have h2 : |((t.1:ℤ) - (s.1:ℤ))| < (M:ℤ) := by
      have := t.2; have := s.2
      rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd h1 h2
    exact Fin.ext (by omega)
  set a : ℝ := (M:ℝ) * δ with ha
  have hta : ∀ t ∈ qpeCircularTail M θ δ, a ≤ |c + (n t : ℝ)| := by
    intro t ht
    have htail : δ ≤ qpeCircularDistance M θ t := by
      simpa [qpeCircularTail] using (Finset.mem_filter.mp ht).2
    rw [hd]
    exact mul_le_mul_of_nonneg_left htail hM.le
  have hterm : ∀ t, 1 / (4 * (((M : ℝ) * qpeCircularDistance M θ t) ^ 2))
      = (1/4) * (1 / (c + (n t : ℝ))^2) := by
    intro t
    rw [← hd t, sq_abs]
    field_simp
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (qpeCircularTail M θ δ) (fun t => 0 < c + (n t : ℝ))]
  have hP : ∑ t ∈ (qpeCircularTail M θ δ).filter (fun t => 0 < c + (n t : ℝ)),
      1 / (c + (n t : ℝ))^2 ≤ 1 / (a - 1) := by
    rw [← Finset.sum_image (f := fun m : ℤ => 1 / (c + (m:ℝ))^2) (g := n)
      (fun x _ y _ h => hinj h)]
    apply sf_N1_telescope c a hL
    intro m hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    have := hta t ht1
    rwa [abs_of_pos ht2] at this
  have hQ : ∑ t ∈ (qpeCircularTail M θ δ).filter (fun t => ¬ 0 < c + (n t : ℝ)),
      1 / (c + (n t : ℝ))^2 ≤ 1 / (a - 1) := by
    have hinj' : Function.Injective (fun t => - n t) := fun s t h => hinj (neg_injective h)
    have : ∀ t ∈ (qpeCircularTail M θ δ).filter (fun t => ¬ 0 < c + (n t : ℝ)),
        1 / (c + (n t : ℝ))^2 = 1 / ((-c) + ((-n t : ℤ):ℝ))^2 := by
      intro t _
      push_cast
      rw [show -c + -(n t : ℝ) = -(c + n t) by ring, neg_sq]
    rw [Finset.sum_congr rfl this]
    rw [← Finset.sum_image (f := fun m : ℤ => 1 / ((-c) + (m:ℝ))^2) (g := fun t => - n t)
      (fun x _ y _ h => hinj' h)]
    apply sf_N1_telescope (-c) a hL
    intro m hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    have := hta t ht1
    rw [abs_of_nonpos (not_lt.mp ht2)] at this
    push_cast
    linarith
  have hpos : 0 < a - 1 := by linarith
  calc 1 / 4 * (∑ t ∈ (qpeCircularTail M θ δ).filter (fun t => 0 < c + (n t : ℝ)),
          1 / (c + (n t : ℝ))^2 + ∑ t ∈ (qpeCircularTail M θ δ).filter (fun t => ¬ 0 < c + (n t : ℝ)),
          1 / (c + (n t : ℝ))^2)
      ≤ 1 / 4 * (1 / (a - 1) + 1 / (a - 1)) := by gcongr
    _ = 1 / (2 * (a - 1)) := by field_simp; ring


theorem ve_p4_kernel (M : ℕ) (θ δ : ℝ) (hM : 0 < (M : ℝ)) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hδ : 0 < δ) (hL : 1 < (M : ℝ) * δ) :
    ∑ t ∈ qpeCircularTail M θ δ, ‖qpeKernel M θ t‖ ^ 2 ≤ 1 / (2 * ((M : ℝ) * δ - 1)) := by
  classical
  calc ∑ t ∈ qpeCircularTail M θ δ, ‖qpeKernel M θ t‖ ^ 2
      ≤ ∑ t ∈ qpeCircularTail M θ δ, 1 / (4 * (((M : ℝ) * qpeCircularDistance M θ t) ^ 2)) := by
        apply Finset.sum_le_sum
        intro t ht
        have htail : δ ≤ qpeCircularDistance M θ t := by
          simpa [qpeCircularTail] using (Finset.mem_filter.mp ht).2
        exact qpeKernel_norm_sq_le_circular_majorant M θ t hM hθ0 hθ1 (lt_of_lt_of_le hδ htail)
    _ ≤ _ := ve_p4_majorant M θ δ hM hθ0 hθ1 hδ hL


theorem ve_p4_ordinary (η : ℝ) (N D M r : ℕ) (hη : 0 < η) (hηhalf : η < (1 / 2 : ℝ))
    (hN : 0 < (N : ℝ)) (hD : 0 < (D : ℝ)) (hM : 0 < (M : ℝ)) (hND : N ≤ D) (hr : r < N)
    (hL : 1 < (M : ℝ) * (η / (D : ℝ))) :
    ∑ t ∈ Finset.univ.filter
        (fun t : Fin M => ¬ |((r : ℝ) / (N : ℝ)) - ((t.1 : ℝ) / (M : ℝ))| < η / (D : ℝ)),
      ‖qpeKernel M ((r : ℝ) / (N : ℝ)) t‖ ^ 2 ≤ 1 / (2 * ((M : ℝ) * (η / (D : ℝ)) - 1)) := by
  classical
  have hδ : 0 < η / (D : ℝ) := div_pos hη hD
  by_cases hrzero : r = 0
  · subst r
    have hzero :
        ∑ t ∈ Finset.univ.filter
            (fun t : Fin M => ¬ |(0 : ℝ) - ((t.1 : ℝ) / (M : ℝ))| < η / (D : ℝ)),
          ‖qpeKernel M 0 t‖ ^ 2 = 0 :=
      qpeKernel_zero_phase_bad_mass_zero M (η / (D : ℝ)) hM hδ
    have hpos : 0 < 1 / (2 * ((M : ℝ) * (η / (D : ℝ)) - 1)) := by
      apply div_pos one_pos; linarith
    calc
      ∑ t ∈ Finset.univ.filter
          (fun t : Fin M => ¬ |((((0:ℕ)) : ℝ) / (N : ℝ)) - ((t.1 : ℝ) / (M : ℝ))| < η / (D : ℝ)),
        ‖qpeKernel M (((0:ℕ) : ℝ) / (N : ℝ)) t‖ ^ 2 = 0 := by simpa using hzero
      _ ≤ _ := hpos.le
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hrzero
    have hr_real : (r : ℝ) < (N : ℝ) := by exact_mod_cast hr
    have hθ0 : 0 ≤ (r : ℝ) / (N : ℝ) := div_nonneg (by positivity) (le_of_lt hN)
    have hθ1 : (r : ℝ) / (N : ℝ) < 1 := (div_lt_one hN).2 hr_real
    calc
      ∑ t ∈ Finset.univ.filter
          (fun t : Fin M => ¬ |((r : ℝ) / (N : ℝ)) - ((t.1 : ℝ) / (M : ℝ))| < η / (D : ℝ)),
        ‖qpeKernel M ((r : ℝ) / (N : ℝ)) t‖ ^ 2
          ≤ ∑ t ∈ qpeCircularTail M ((r : ℝ) / (N : ℝ)) (η / (D : ℝ)),
              ‖qpeKernel M ((r : ℝ) / (N : ℝ)) t‖ ^ 2 :=
        qpe_ordinary_bad_mass_le_circular_tail η N D M r hηhalf hN hD hND hrpos hr
      _ ≤ _ := ve_p4_kernel M ((r : ℝ) / (N : ℝ)) (η / (D : ℝ)) hM hθ0 hθ1 hδ hL

end Shor.W1.QPESharp

namespace Shor.W1.Reference

export Shor.W1.QPESharp (ve_p4_majorant ve_p4_kernel ve_p4_ordinary)

end Shor.W1.Reference

/-- info: 'Shor.W1.QPESharp.ve_p4_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.QPESharp.ve_p4_ordinary

/-- info: 'Shor.W1.QPESharp.ve_p4_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.QPESharp.ve_p4_majorant
