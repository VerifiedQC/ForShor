import ForShor.ShorVerification.Implementation.AF.KickForm
import ForShor.ShorVerification.Implementation.AF.Proofs.Node
import ForShor.ShorVerification.Implementation.AF.Proofs.Transport
import ForShor.ShorVerification.Implementation.Reference.Standard.Main

/-!
# P-AF11 proofs: the catalytic kicks (promoted from `sf_runs/P-AF11/run1`)

Promoted 2026-12-10 from `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF11/run1` (`lean/Final.lean`; 7/8 kernel-checked
and judged faithful, $21.76). Run declarations verbatim, wrapped in `namespace Shor.AF11` (the run's `SF`, `SFA`, `SFB`,
`SFS` sat at the root); one docstring reworded. The last section gives the reference names of
`build_scope/packages/P-AF11/_judge/Reference.lean` in `Shor.AF`.

Proved: `thm:site` (`Kick.SiteKickStmt`), `thm:ands`, `thm:node`, `thm:leaf`, `thm:round`, `thm:flag`, `lem:nv`, and the
A-chain node lemmas of the site and AND paths (A1–A6, A9, A11–A13: `SFS.sf_A*`, `SFA.sf_A*`), available to P-AF11b.
**Not proved:** `thm:reg`. As first stated it was false (`signed = true`, `V` of width 0: the sign-extension fallback is
physical qubit `0`; `build_scope/packages/P-AF11/REFUTE_reg.md`); `Kick.RegKickStmt` now carries `signed = true → 0 < V.width`,
and its proof is P-AF11b's.
-/

namespace Shor
namespace AF11

open Shor Shor.AF Shor.AF.KickForm Shor.AF.Kick

namespace SF

/-- Positions are `≥ a`, strictly increasing with gaps `≥ 2`. -/
def sf_Gap (a : ℕ) : List ℕ → Prop
  | [] => True
  | h :: t => a ≤ h ∧ sf_Gap (h + 2) t


/-- The register value of `Q` on bits `b`: the explicit sum inside `stepOn`'s local `valZ`. -/
def sf_valZ (b : ℕ → Bool) (Q : List ℕ) (sg : Bool) : ℤ :=
  ((List.range Q.length).map fun i => if b (qAt Q i) then (wts Q.length sg).getD i 0 else 0).sum

/-- Error budget of one op (units of `π`). -/
noncomputable def sf_err (W G : ℕ) : KOp → ℚ
  | .kick _ _ => 2 * (1 / 2) / 2 ^ W
  | .kreg Q sg _ => 2 * unitsStar Q.length sg G / 2 ^ W
  | _ => 0

/-! ## C1: circDist calculus -/

theorem sf_circDist_sub (a b : ℚ) : circDist a b = circDist (a - b) 0 := by
  unfold circDist
  simp

theorem sf_circDist_nonneg (a b : ℚ) : 0 ≤ circDist a b := by
  unfold circDist
  exact abs_nonneg _

theorem sf_circDist_le_int (a b : ℚ) (n : ℤ) : circDist a b ≤ |a - b - 2 * (n : ℚ)| := by
  unfold circDist
  set x := a - b with hx
  set r : ℤ := ⌊x / 2 + 1 / 2⌋ with hr
  have h1 : (r : ℚ) ≤ x / 2 + 1 / 2 := Int.floor_le _
  have h2 : x / 2 + 1 / 2 < (r : ℚ) + 1 := Int.lt_floor_add_one _
  set y := x - 2 * (r : ℚ) with hy
  have hy1 : -1 ≤ y := by rw [hy]; linarith
  have hy2 : y < 1 := by rw [hy]; linarith
  have e : x - 2 * (n : ℚ) = y + 2 * ((r - n : ℤ) : ℚ) := by
    rw [hy]; push_cast; ring
  rw [e]
  rcases lt_trichotomy (r - n) 0 with h | h | h
  · have : ((r - n : ℤ) : ℚ) ≤ -1 := by exact_mod_cast (by omega : r - n ≤ -1)
    have hb : |y| ≤ 1 := abs_le.mpr ⟨hy1, hy2.le⟩
    have hc : -(y + 2 * ((r - n : ℤ) : ℚ)) ≤ |y + 2 * ((r - n : ℤ) : ℚ)| := neg_le_abs _
    linarith
  · rw [h]; simp
  · have : (1 : ℚ) ≤ ((r - n : ℤ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ r - n)
    have hb : |y| ≤ 1 := abs_le.mpr ⟨hy1, hy2.le⟩
    have hc : (y + 2 * ((r - n : ℤ) : ℚ)) ≤ |y + 2 * ((r - n : ℤ) : ℚ)| := le_abs_self _
    linarith

theorem sf_circDist_add (p q y x : ℚ) : circDist (p + y) (q + x) ≤ circDist p q + circDist y x := by
  have h := sf_circDist_le_int (p + y) (q + x) (⌊(p - q) / 2 + 1 / 2⌋ + ⌊(y - x) / 2 + 1 / 2⌋)
  refine h.trans ?_
  unfold circDist
  have e : p + y - (q + x) - 2 * (((⌊(p - q) / 2 + 1 / 2⌋ + ⌊(y - x) / 2 + 1 / 2⌋ : ℤ)) : ℚ) =
      ((p - q) - 2 * ((⌊(p - q) / 2 + 1 / 2⌋ : ℤ) : ℚ)) +
        ((y - x) - 2 * ((⌊(y - x) / 2 + 1 / 2⌋ : ℤ) : ℚ)) := by
    push_cast; ring
  rw [e]
  exact abs_add_le _ _

theorem sf_circDist_self (a : ℚ) : circDist a a = 0 := by
  unfold circDist
  simp; norm_num

/-! ## C2: one site kick -/

theorem sf_kick_step (W : ℕ) (th : ℚ) :
    circDist (2 * roundTurn W (th / 2)) th ≤ 2 * (1 / 2) / 2 ^ W := by
  have hp : (0 : ℚ) < 2 ^ W := by positivity
  refine (sf_circDist_le_int _ _ (-⌊th / 2⌋)).trans ?_
  unfold roundTurn
  simp only []
  have h1 : ((⌊(th / 2 - (⌊th / 2⌋ : ℚ)) * 2 ^ W + 1 / 2⌋ : ℤ) : ℚ) ≤
      (th / 2 - (⌊th / 2⌋ : ℚ)) * 2 ^ W + 1 / 2 := Int.floor_le _
  have h2 : (th / 2 - (⌊th / 2⌋ : ℚ)) * 2 ^ W + 1 / 2 <
      ((⌊(th / 2 - (⌊th / 2⌋ : ℚ)) * 2 ^ W + 1 / 2⌋ : ℤ) : ℚ) + 1 := Int.lt_floor_add_one _
  generalize ((⌊(th / 2 - (⌊th / 2⌋ : ℚ)) * 2 ^ W + 1 / 2⌋ : ℤ) : ℚ) = n at h1 h2 ⊢
  have e : 2 * (n / 2 ^ W) - th - 2 * (((-⌊th / 2⌋ : ℤ)) : ℚ) =
      2 * (n - (th / 2 - (⌊th / 2⌋ : ℚ)) * 2 ^ W) / 2 ^ W := by
    push_cast
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hp, abs_mul, abs_two]
  rw [div_le_div_iff_of_pos_right hp]
  have : |n - (th / 2 - (⌊th / 2⌋ : ℚ)) * 2 ^ W| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-! ## C3: NAF value and digits -/

theorem sf_naf_aux_sum (fuel : ℕ) (k : ℤ) (j : ℕ) (hk : 0 ≤ k) (hf : k < fuel) :
    ((nafDigitsAux fuel k j).map fun r => r.2 * 2 ^ r.1).sum = k * 2 ^ j := by
  induction fuel generalizing k j with
  | zero => omega
  | succ fuel ih =>
    rw [nafDigitsAux]
    by_cases h0 : k = 0
    · simp [h0]
    · rw [ite_eq_right h0]
      by_cases h1 : k % 2 = 1
      · rw [ite_eq_left h1]
        have h4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
        have hk' : 0 ≤ (k - (2 - k % 4)) / 2 := by omega
        have hf' : (k - (2 - k % 4)) / 2 < fuel := by push_cast at hf; omega
        have hm : (k - (2 - k % 4)) / 2 * 2 = k - (2 - k % 4) := by omega
        simp only [List.map_cons, List.sum_cons]
        rw [ih _ _ hk' hf', pow_succ]
        linear_combination (2 ^ j : ℤ) * hm
      · rw [ite_eq_right h1]
        have hk' : 0 ≤ k / 2 := by omega
        have hf' : k / 2 < fuel := by push_cast at hf; omega
        have hm : k / 2 * 2 = k := by omega
        rw [ih _ _ hk' hf', pow_succ]
        linear_combination (2 ^ j : ℤ) * hm

theorem sf_naf_sum (k : ℕ) : ((nafDigits k).map fun r => r.2 * 2 ^ r.1).sum = (k : ℤ) := by
  unfold nafDigits
  have := sf_naf_aux_sum (k + 2) (k : ℤ) 0 (by positivity) (by push_cast; omega)
  simpa using this

theorem sf_naf_aux_digits (fuel : ℕ) (k : ℤ) (j : ℕ) :
    ∀ r ∈ nafDigitsAux fuel k j, r.2 = 1 ∨ r.2 = -1 := by
  induction fuel generalizing k j with
  | zero => simp [nafDigitsAux]
  | succ fuel ih =>
    intro r hr
    rw [nafDigitsAux] at hr
    by_cases h0 : k = 0
    · simp [h0] at hr
    · rw [ite_eq_right h0] at hr
      by_cases h1 : k % 2 = 1
      · rw [ite_eq_left h1] at hr
        rcases List.mem_cons.mp hr with h | h
        · subst h
          show 2 - k % 4 = 1 ∨ 2 - k % 4 = -1
          omega
        · exact ih _ _ r h
      · rw [ite_eq_right h1] at hr
        exact ih _ _ r hr

/-! ## C4: NAF non-adjacency -/

theorem sf_Gap_mono (a a' : ℕ) (l : List ℕ) (h : a ≤ a') (hl : sf_Gap a' l) : sf_Gap a l := by
  cases l with
  | nil => trivial
  | cons x t => exact ⟨le_trans h hl.1, hl.2⟩

theorem sf_naf_aux_gap_strong (fuel : ℕ) : ∀ (k : ℤ) (j : ℕ), 0 ≤ k →
    sf_Gap j ((nafDigitsAux fuel k j).map (·.1)) ∧
      (k % 2 = 0 → sf_Gap (j + 1) ((nafDigitsAux fuel k j).map (·.1))) := by
  induction fuel with
  | zero => intro k j _; simp [nafDigitsAux, sf_Gap]
  | succ fuel ih =>
    intro k j hk
    rw [nafDigitsAux]
    by_cases h0 : k = 0
    · simp [h0, sf_Gap]
    · rw [ite_eq_right h0]
      by_cases h1 : k % 2 = 1
      · rw [ite_eq_left h1]
        have h4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
        have hk' : 0 ≤ (k - (2 - k % 4)) / 2 := by omega
        have he : (k - (2 - k % 4)) / 2 % 2 = 0 := by omega
        have := (ih ((k - (2 - k % 4)) / 2) (j + 1) hk').2 he
        refine ⟨?_, fun h => by omega⟩
        simp only [List.map_cons, sf_Gap]
        exact ⟨le_refl _, this⟩
      · rw [ite_eq_right h1]
        have hk' : 0 ≤ k / 2 := by omega
        have := (ih (k / 2) (j + 1) hk').1
        exact ⟨sf_Gap_mono _ _ _ (by omega) this, fun _ => this⟩

theorem sf_naf_aux_gap (fuel : ℕ) (k : ℤ) (j : ℕ) (hk : 0 ≤ k) :
    sf_Gap j ((nafDigitsAux fuel k j).map (·.1)) :=
  (sf_naf_aux_gap_strong fuel k j hk).1

theorem sf_naf_gap (k : ℕ) : sf_Gap 0 ((nafDigits k).map (·.1)) :=
  sf_naf_aux_gap _ _ _ (by positivity)

/-! ## C5: live low rows -/

theorem sf_gap_count (l : List ℕ) (a G : ℕ) (h : sf_Gap a l) :
    (l.filter fun p => p < G).length ≤ (G - a + 1) / 2 := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih =>
    obtain ⟨hax, ht⟩ := h
    have := ih (x + 2) ht
    by_cases hx : x < G
    · rw [List.filter_cons_of_pos (by simpa using hx)]
      simp only [List.length_cons]
      omega
    · rw [List.filter_cons_of_neg (by simpa using hx)]
      omega

theorem sf_naf_live_count (K G : ℕ) :
    ((nafDigits K).filter fun r => r.1 < G).length ≤ (G + 1) / 2 := by
  have h := sf_gap_count _ 0 G (sf_naf_gap K)
  rw [List.filter_map, List.length_map] at h
  rw [Nat.sub_zero] at h
  exact h

theorem sf_rows_live_count (K W G : ℕ) :
    ((rowsOfK K W G).filter fun r => r.1 < G).length ≤ (G + 1) / 2 := by
  refine le_trans (List.Sublist.length_le ?_) (sf_naf_live_count K G)
  exact (List.filter_sublist).filter _


/-! ## C6: register value range -/

theorem sf_wts_getD (m : ℕ) (sg : Bool) (i : ℕ) (hi : i < m) :
    (wts m sg).getD i 0 = if sg && decide (i + 1 = m) then -((2 : ℤ) ^ i) else (2 : ℤ) ^ i := by
  unfold wts
  rw [List.getD_eq_getElem?_getD]
  simp [List.getElem?_range hi]

theorem sf_sum_pos (T : ℕ → ℤ) (n : ℕ) (h : ∀ i < n, T i = 0 ∨ T i = 2 ^ i) :
    0 ≤ ((List.range n).map T).sum ∧ ((List.range n).map T).sum ≤ 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (by omega))
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rcases h n (by omega) with h3 | h3 <;> rw [h3] <;> constructor <;> (try rw [pow_succ]) <;> linarith

theorem sf_valZ_range (b : ℕ → Bool) (Q : List ℕ) (sg : Bool) :
    (Q.length = 0 → sf_valZ b Q sg = 0) ∧
    (sg = false → 0 ≤ sf_valZ b Q sg ∧ sf_valZ b Q sg ≤ 2 ^ Q.length - 1) ∧
    (sg = true → 0 < Q.length →
      -(2 : ℤ) ^ (Q.length - 1) ≤ sf_valZ b Q sg ∧ sf_valZ b Q sg ≤ 2 ^ (Q.length - 1) - 1) := by
  refine ⟨fun h => by simp [sf_valZ, h], ?_, ?_⟩
  · intro hsg
    subst hsg
    unfold sf_valZ
    apply sf_sum_pos
    intro i hi
    rw [sf_wts_getD _ _ _ hi]
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    split_ifs <;> simp
  · intro hsg hl
    subst hsg
    obtain ⟨m, hm⟩ : ∃ m, Q.length = m + 1 := ⟨Q.length - 1, by omega⟩
    unfold sf_valZ
    rw [hm, Nat.add_sub_cancel]
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 := sf_sum_pos (fun i => if b (qAt Q i) then (wts (m + 1) true).getD i 0 else 0) m (by
      intro i hi
      rw [sf_wts_getD _ _ _ (by omega)]
      have : decide (i + 1 = m + 1) = false := by simp; omega
      simp only [Bool.true_and, this, Bool.false_eq_true, ite_false]
      split_ifs <;> simp)
    rw [sf_wts_getD _ _ _ (by omega)]
    simp only [Bool.true_and, decide_true, ite_true]
    have hp : (0 : ℤ) < 2 ^ m := by positivity
    split_ifs <;> constructor <;> linarith [h1.1, h1.2]

/-- `sf_valZ` is the `valZ` of `stepOn` (so `stepOn`'s `kreg` case reads `sf_valZ`). -/
theorem sf_stepOn_kreg {σ : Type} (get : σ → ℕ → Bool) (fl : ℕ → σ → σ) (kp : ℚ → ℚ)
    (kg : List ℕ → Bool → ℚ → ℤ → ℚ) (s : σ) (ph : ℚ) (Q : List ℕ) (sg : Bool) (coef : ℚ) :
    stepOn get fl kp kg (s, ph) (.kreg Q sg coef) = (s, ph + kg Q sg coef (sf_valZ (get s) Q sg)) := rfl

/-! ## C7: realised turns of one register kick (core) -/

theorem sf_foldl_add {α : Type} (f : α → ℤ) (l : List α) (a : ℤ) :
    l.foldl (fun acc r => acc + f r) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

/-- One row's contribution to `tot` in `realisedTurns`. -/
def sf_T (v : ℤ) (G : ℕ) (r : ℕ × ℤ) : ℤ :=
  r.2 * (if 0 ≤ (r.1 : ℤ) - G then v * 2 ^ ((r.1 : ℤ) - G).toNat else v / 2 ^ (-((r.1 : ℤ) - G)).toNat)

theorem sf_realised_eq (v : ℤ) (rows : List (ℕ × ℤ)) (W G : ℕ) :
    realisedTurns v rows W G = ((((rows.map (sf_T v G)).sum) % 2 ^ W : ℤ) : ℚ) / 2 ^ W := by
  have h := sf_foldl_add (sf_T v G) rows 0
  show (((rows.foldl (fun acc r => acc + sf_T v G r) 0) % 2 ^ W : ℤ) : ℚ) / 2 ^ W = _
  rw [h, zero_add]

theorem sf_row_core (v : ℤ) (G j : ℕ) :
    ∃ e : ℚ, 0 ≤ e ∧ e ≤ (if j < G then 1 else 0) ∧
      (((if 0 ≤ (j : ℤ) - G then v * 2 ^ ((j : ℤ) - G).toNat
        else v / 2 ^ (-((j : ℤ) - G)).toNat : ℤ)) : ℚ) = (v : ℚ) * 2 ^ j / 2 ^ G - e := by
  by_cases h : G ≤ j
  · refine ⟨0, le_refl _, by simp [Nat.not_lt.mpr h], ?_⟩
    have hc : 0 ≤ (j : ℤ) - G := by omega
    rw [ite_eq_left hc]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have : ((((G + k : ℕ) : ℤ)) - G).toNat = k := by omega
    rw [this]
    push_cast
    rw [pow_add]
    field_simp
    ring
  · push Not at h
    have hc : ¬ (0 ≤ (j : ℤ) - G) := by omega
    rw [ite_eq_right hc]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have : (-(((j : ℤ)) - ((j + t : ℕ) : ℤ))).toNat = t := by omega
    rw [this]
    have hp : (0 : ℤ) < 2 ^ t := by positivity
    have hq : 2 ^ t * (v / 2 ^ t) + v % 2 ^ t = v := by rw [Int.emod_def]; ring
    have hq' : (2 : ℚ) ^ t * ((v / 2 ^ t : ℤ) : ℚ) + ((v % 2 ^ t : ℤ) : ℚ) = v := by exact_mod_cast hq
    have hr0 : (0 : ℚ) ≤ ((v % 2 ^ t : ℤ) : ℚ) := by exact_mod_cast Int.emod_nonneg _ hp.ne'
    have hr1 : ((v % 2 ^ t : ℤ) : ℚ) < 2 ^ t := by exact_mod_cast Int.emod_lt_of_pos _ hp
    have hp' : (0 : ℚ) < 2 ^ t := by positivity
    refine ⟨((v % 2 ^ t : ℤ) : ℚ) / 2 ^ t, by positivity, ?_, ?_⟩
    · rw [ite_eq_left (by omega), div_le_one hp']
      exact hr1.le
    · rw [pow_add]
      have h2 : (2 : ℚ) ^ j ≠ 0 := by positivity
      have h3 : (2 : ℚ) ^ t ≠ 0 := by positivity
      rw [eq_sub_iff_add_eq, ← hq']
      field_simp

theorem sf_rows_ind (v : ℤ) (G : ℕ) (rows : List (ℕ × ℤ))
    (hd : ∀ r ∈ rows, r.2 = 1 ∨ r.2 = -1) :
    ∃ eta : ℚ, |eta| ≤ ((rows.filter fun r => r.1 < G).length : ℚ) ∧
      (((rows.map (sf_T v G)).sum : ℤ) : ℚ) =
        (rows.map fun r => (r.2 : ℚ) * 2 ^ r.1).sum * v / 2 ^ G - eta := by
  induction rows with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons r t ih =>
    obtain ⟨eta', h1, h2⟩ := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    obtain ⟨e, he0, he1, he2⟩ := sf_row_core v G r.1
    have hdr := hd r (List.mem_cons_self)
    have hdabs : |(r.2 : ℚ)| = 1 := by rcases hdr with h | h <;> simp [h]
    have hT : ((sf_T v G r : ℤ) : ℚ) = (r.2 : ℚ) * ((v : ℚ) * 2 ^ r.1 / 2 ^ G - e) := by
      rw [sf_T, Int.cast_mul, he2]
    have hab : |(r.2 : ℚ) * e| ≤ (if r.1 < G then 1 else 0) := by
      rw [abs_mul, hdabs, one_mul, abs_of_nonneg he0]; exact he1
    refine ⟨(r.2 : ℚ) * e + eta', ?_, ?_⟩
    · by_cases hlt : r.1 < G
      · rw [List.filter_cons_of_pos (by simpa using hlt)]
        simp only [List.length_cons]
        rw [ite_eq_left hlt] at hab
        push_cast
        linarith [abs_add_le ((r.2 : ℚ) * e) eta']
      · rw [List.filter_cons_of_neg (by simpa using hlt)]
        rw [ite_eq_right hlt] at hab
        linarith [abs_add_le ((r.2 : ℚ) * e) eta']
    · simp only [List.map_cons, List.sum_cons]
      rw [Int.cast_add, hT, h2]
      ring

/-- Row sum with floor errors: `tot = Σ d·v·2^j / 2^G − η`, `|η| ≤ #live low rows`. -/
theorem sf_realised_rows (v : ℤ) (rows : List (ℕ × ℤ)) (W G : ℕ)
    (hd : ∀ r ∈ rows, r.2 = 1 ∨ r.2 = -1) :
    ∃ (N : ℤ) (eta : ℚ), |eta| ≤ ((rows.filter fun r => r.1 < G).length : ℚ) ∧
      realisedTurns v rows W G =
        (((rows.map fun r => (r.2 : ℚ) * 2 ^ r.1).sum * v / 2 ^ G) - eta) / 2 ^ W - N := by
  obtain ⟨eta, h1, h2⟩ := sf_rows_ind v G rows hd
  rw [sf_realised_eq]
  generalize (rows.map (sf_T v G)).sum = tot at h2 ⊢
  refine ⟨tot / 2 ^ W, eta, h1, ?_⟩
  have hp : (0 : ℚ) < 2 ^ W := by positivity
  have e : ((tot % 2 ^ W : ℤ) : ℚ) = (tot : ℚ) - 2 ^ W * ((tot / 2 ^ W : ℤ) : ℚ) := by
    rw [Int.emod_def]; push_cast; ring
  rw [e, h2]
  field_simp

theorem sf_naf_sum_Q (K : ℕ) :
    ((nafDigits K).map fun r => (r.2 : ℚ) * 2 ^ r.1).sum = (K : ℚ) := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (sf_naf_sum K)
  have e : ∀ l : List (ℕ × ℤ), (((l.map fun r => r.2 * 2 ^ r.1).sum : ℤ) : ℚ) =
      (l.map fun r => (r.2 : ℚ) * 2 ^ r.1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih => simp [ih]
  simp only [e] at h
  simpa using h

theorem sf_filter_sum (F : ℕ) (l : List (ℕ × ℤ)) :
    ∃ N : ℤ, (l.map fun r => (r.2 : ℚ) * 2 ^ r.1).sum =
      ((l.filter fun r => r.1 < F).map fun r => (r.2 : ℚ) * 2 ^ r.1).sum + 2 ^ F * (N : ℚ) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons r t ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : r.1 < F
    · refine ⟨N, ?_⟩
      rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [List.map_cons, List.sum_cons]
      rw [hN]; ring
    · refine ⟨N + r.2 * 2 ^ (r.1 - F), ?_⟩
      rw [List.filter_cons_of_neg (by simpa using h)]
      simp only [List.map_cons, List.sum_cons]
      rw [hN]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
      rw [hk, Nat.add_sub_cancel_left]
      push_cast
      ring

/-- Dropped NAF rows (`j ≥ W+G`) are multiples of `2^(W+G)`. -/
theorem sf_rowsOfK_sum (K W G : ℕ) :
    ∃ N : ℤ, ((rowsOfK K W G).map fun r => (r.2 : ℚ) * 2 ^ r.1).sum = (K : ℚ) - 2 ^ (W + G) * N := by
  obtain ⟨N, hN⟩ := sf_filter_sum (W + G) (nafDigits K)
  rw [sf_naf_sum_Q] at hN
  exact ⟨N, by unfold rowsOfK; linarith⟩

/-- The rounded constant. -/
theorem sf_kConst_spec (tau : ℚ) (W G : ℕ) :
    ∃ (eps : ℚ) (n : ℤ), |eps| ≤ 1 / 2 ∧
      (kConst tau W G : ℚ) = (tau - (⌊tau⌋ : ℚ)) * 2 ^ (W + G) + eps - 2 ^ (W + G) * n := by
  have hfr0 : 0 ≤ tau - (⌊tau⌋ : ℚ) := by linarith [Int.floor_le tau]
  have hx0 : 0 ≤ ⌊(tau - (⌊tau⌋ : ℚ)) * 2 ^ (W + G) + 1 / 2⌋ := by
    apply Int.floor_nonneg.mpr; positivity
  have h1 := Int.floor_le ((tau - (⌊tau⌋ : ℚ)) * 2 ^ (W + G) + 1 / 2)
  have h2 := Int.lt_floor_add_one ((tau - (⌊tau⌋ : ℚ)) * 2 ^ (W + G) + 1 / 2)
  have hK : ((kConst tau W G : ℕ) : ℤ) = ⌊(tau - (⌊tau⌋ : ℚ)) * 2 ^ (W + G) + 1 / 2⌋ -
      2 ^ (W + G) * (⌊(tau - (⌊tau⌋ : ℚ)) * 2 ^ (W + G) + 1 / 2⌋ / 2 ^ (W + G)) := by
    have e : kConst tau W G = (⌊(tau - (⌊tau⌋ : ℚ)) * 2 ^ (W + G) + 1 / 2⌋).toNat % 2 ^ (W + G) := rfl
    rw [e]
    have := Int.toNat_of_nonneg hx0
    push_cast
    rw [this, Int.emod_def]
  generalize ⌊(tau - (⌊tau⌋ : ℚ)) * 2 ^ (W + G) + 1 / 2⌋ = x at *
  refine ⟨(x : ℚ) - (tau - (⌊tau⌋ : ℚ)) * 2 ^ (W + G), x / 2 ^ (W + G), ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · have : (kConst tau W G : ℚ) = (((kConst tau W G : ℕ) : ℤ) : ℚ) := by simp
    rw [this, hK]
    push_cast
    ring

theorem sf_realised_err (tau : ℚ) (W G : ℕ) (v : ℤ) :
    circDist (2 * realisedTurns v (rowsOfK (kConst tau W G) W G) W G) (2 * tau * v) ≤
      2 * (|(v : ℚ)| / 2 ^ (G + 1) + (((G + 1) / 2 : ℕ) : ℚ)) / 2 ^ W := by
  have hd : ∀ r ∈ rowsOfK (kConst tau W G) W G, r.2 = 1 ∨ r.2 = -1 := fun r hr =>
    sf_naf_aux_digits _ _ _ r (List.mem_filter.mp hr).1
  obtain ⟨N1, eta, he, hreal⟩ := sf_realised_rows v (rowsOfK (kConst tau W G) W G) W G hd
  obtain ⟨N2, hS⟩ := sf_rowsOfK_sum (kConst tau W G) W G
  obtain ⟨eps, n, heps, hKs⟩ := sf_kConst_spec tau W G
  have hcnt : ((((rowsOfK (kConst tau W G) W G).filter fun r => r.1 < G).length : ℕ) : ℚ) ≤
      (((G + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast sf_rows_live_count _ W G
  rw [hreal, hS, hKs]
  have hp : (0 : ℚ) < 2 ^ W := by positivity
  have hq : (0 : ℚ) < 2 ^ G := by positivity
  refine (sf_circDist_le_int _ _
    (-⌊tau⌋ * v - (n + N2) * v - N1)).trans ?_
  have e : 2 * ((((tau - (⌊tau⌋ : ℚ)) * 2 ^ (W + G) + eps - 2 ^ (W + G) * n - 2 ^ (W + G) * N2) * v / 2 ^ G
      - eta) / 2 ^ W - N1) - 2 * tau * v -
      2 * (((-⌊tau⌋ * v - (n + N2) * v - N1 : ℤ)) : ℚ) = 2 * (eps * v / 2 ^ G - eta) / 2 ^ W := by
    rw [pow_add]
    push_cast
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hp, abs_mul, abs_two]
  rw [div_le_div_iff_of_pos_right hp]
  have h3 : |eps * v / 2 ^ G| ≤ |(v : ℚ)| / 2 ^ (G + 1) := by
    rw [abs_div, abs_mul, abs_of_pos hq, pow_succ]
    calc |eps| * |(v : ℚ)| / 2 ^ G ≤ (1 / 2 * |(v : ℚ)|) / 2 ^ G := by
          gcongr
      _ = |(v : ℚ)| / (2 ^ G * 2) := by field_simp
  have h4 := abs_sub (eps * v / 2 ^ G) eta
  have : (0 : ℚ) ≤ ((G + 1) / 2 : ℕ) := by positivity
  linarith


/-! ## C8: register kick single step -/

theorem sf_two_zpow (G : ℕ) (z : ℤ) (a : ℕ) (h : z + ((G + 1 : ℕ) : ℤ) = a) :
    (2 : ℚ) ^ z * 2 ^ (G + 1) = 2 ^ a := by
  rw [← zpow_natCast (2 : ℚ) (G + 1), ← zpow_add₀ (by norm_num), h, zpow_natCast]

theorem sf_kreg_step (W G : ℕ) (b : ℕ → Bool) (Q : List ℕ) (sg : Bool) (coef : ℚ) :
    circDist
      (2 * realisedTurns (sf_valZ b Q sg) (rowsOfK (kConst (coef / 2) W G) W G) W G)
      (coef * (sf_valZ b Q sg : ℚ)) ≤ 2 * unitsStar Q.length sg G / 2 ^ W := by
  have h := sf_realised_err (coef / 2) W G (sf_valZ b Q sg)
  have e : 2 * (coef / 2) * (sf_valZ b Q sg : ℚ) = coef * (sf_valZ b Q sg : ℚ) := by ring
  rw [e] at h
  refine h.trans ?_
  have hp : (0 : ℚ) < 2 ^ W := by positivity
  rw [div_le_div_iff_of_pos_right hp]
  have hq : (0 : ℚ) < 2 ^ (G + 1) := by positivity
  obtain ⟨h0, hu, hs⟩ := sf_valZ_range b Q sg
  have hz : |(sf_valZ b Q sg : ℚ)| / 2 ^ (G + 1) ≤
      (2 : ℚ) ^ (if sg then (Q.length : ℤ) - 2 - G else (Q.length : ℤ) - 1 - G) := by
    rcases Nat.eq_zero_or_pos Q.length with hl | hl
    · rw [h0 hl]
      simp only [Int.cast_zero, abs_zero, zero_div]
      positivity
    · cases sg
      · obtain ⟨hv0, hv1⟩ := hu rfl
        have hv1' : (sf_valZ b Q false : ℚ) ≤ 2 ^ Q.length - 1 := by exact_mod_cast hv1
        have hv0' : (0 : ℚ) ≤ (sf_valZ b Q false : ℚ) := by exact_mod_cast hv0
        simp only [Bool.false_eq_true, ite_false]
        rw [div_le_iff₀ hq, sf_two_zpow G _ Q.length (by push_cast; ring), abs_of_nonneg hv0']
        linarith
      · obtain ⟨m, hm⟩ : ∃ m, Q.length = m + 1 := ⟨Q.length - 1, by omega⟩
        obtain ⟨hv0, hv1⟩ := hs rfl hl
        rw [hm, Nat.add_sub_cancel] at hv0 hv1
        have hv1' : (sf_valZ b Q true : ℚ) ≤ 2 ^ m - 1 := by exact_mod_cast hv1
        have hv0' : -(2 : ℚ) ^ m ≤ (sf_valZ b Q true : ℚ) := by exact_mod_cast hv0
        simp only [ite_true]
        rw [div_le_iff₀ hq, sf_two_zpow G _ m (by rw [hm]; push_cast; ring), abs_le]
        constructor <;> linarith
  unfold unitsStar
  linarith

/-! ## C9: bits and phase increments of `stepOn` -/

theorem sf_stepOn_bits {σ : Type} (get : σ → ℕ → Bool) (fl : ℕ → σ → σ)
    (kp kp' : ℚ → ℚ) (kg kg' : List ℕ → Bool → ℚ → ℤ → ℚ) (s : σ) (p p' : ℚ) (o : KOp) :
    (stepOn get fl kp kg (s, p) o).1 = (stepOn get fl kp' kg' (s, p') o).1 := by
  cases o <;> rfl

theorem sf_stepOn_shift {σ : Type} (get : σ → ℕ → Bool) (fl : ℕ → σ → σ)
    (kp : ℚ → ℚ) (kg : List ℕ → Bool → ℚ → ℤ → ℚ) (s : σ) (p : ℚ) (o : KOp) :
    stepOn get fl kp kg (s, p) o =
      ((stepOn get fl kp kg (s, 0) o).1, p + (stepOn get fl kp kg (s, 0) o).2) := by
  cases o <;> simp only [stepOn] <;> (try split_ifs) <;> simp

/-! ## C10: per-op error -/

theorem sf_op_err {σ : Type} (get : σ → ℕ → Bool) (fl : ℕ → σ → σ) (W G : ℕ) (s : σ) (o : KOp) :
    circDist
      (stepOn get fl (fun θ => 2 * roundTurn W (θ / 2))
        (fun _ _ coef v => 2 * realisedTurns v (rowsOfK (kConst (coef / 2) W G) W G) W G) (s, 0) o).2
      (stepOn get fl id (fun _ _ coef v => coef * (v : ℚ)) (s, 0) o).2 ≤ sf_err W G o := by
  have hp : (0 : ℚ) ≤ 2 * (1 / 2) / 2 ^ W := by positivity
  cases o with
  | cnot c t => simp [stepOn, sf_err, sf_circDist_self]
  | tof a c t => simp [stepOn, sf_err, sf_circDist_self]
  | kick q θ =>
    simp only [stepOn, sf_err]
    split_ifs
    · simp only [zero_add, id]
      exact sf_kick_step W θ
    · rw [sf_circDist_self]; exact hp
  | kreg Q sg coef =>
    rw [sf_stepOn_kreg, sf_stepOn_kreg]
    simp only [zero_add, sf_err]
    exact sf_kreg_step W G _ Q sg coef
  | child θ X Z => simp [stepOn, sf_err, sf_circDist_self]
  | cchild c θ X Z =>
    simp only [stepOn, sf_err]
    split_ifs <;> simp [sf_circDist_self]

/-! ## C11: stream accumulation -/

theorem sf_stream_aux {σ : Type} (get : σ → ℕ → Bool) (fl : ℕ → σ → σ) (W G : ℕ) (ops : List KOp) :
    ∀ (s : σ) (p1 p2 : ℚ),
    (ops.foldl (stepOn get fl (fun θ => 2 * roundTurn W (θ / 2))
        (fun _ _ coef v => 2 * realisedTurns v (rowsOfK (kConst (coef / 2) W G) W G) W G)) (s, p2)).1 =
      (ops.foldl (stepOn get fl id (fun _ _ coef v => coef * (v : ℚ))) (s, p1)).1 ∧
    circDist
      (ops.foldl (stepOn get fl (fun θ => 2 * roundTurn W (θ / 2))
        (fun _ _ coef v => 2 * realisedTurns v (rowsOfK (kConst (coef / 2) W G) W G) W G)) (s, p2)).2
      (ops.foldl (stepOn get fl id (fun _ _ coef v => coef * (v : ℚ))) (s, p1)).2 ≤
      circDist p2 p1 + 2 * (((ops.filter fun o => match o with | .kick _ _ => true | _ => false).length : ℚ) / 2 +
        (ops.filterMap fun o => match o with
          | .kreg Q sg _ => some (unitsStar Q.length sg G) | _ => none).sum) / 2 ^ W := by
  induction ops with
  | nil =>
    intro s p1 p2
    simp
  | cons o t ih =>
    intro s p1 p2
    rw [List.foldl_cons, List.foldl_cons]
    set R := stepOn get fl (fun θ => 2 * roundTurn W (θ / 2))
        (fun _ _ coef v => 2 * realisedTurns v (rowsOfK (kConst (coef / 2) W G) W G) W G) with hR
    set E := stepOn get fl id (fun _ _ coef v => coef * (v : ℚ)) with hE
    have hRs := sf_stepOn_shift get fl (fun θ => 2 * roundTurn W (θ / 2))
        (fun _ _ coef v => 2 * realisedTurns v (rowsOfK (kConst (coef / 2) W G) W G) W G) s p2 o
    have hEs := sf_stepOn_shift get fl id (fun _ _ coef v => coef * (v : ℚ)) s p1 o
    have hb := sf_stepOn_bits get fl (fun θ => 2 * roundTurn W (θ / 2))
        (id) (fun _ _ coef v => 2 * realisedTurns v (rowsOfK (kConst (coef / 2) W G) W G) W G)
        (fun _ _ coef v => coef * (v : ℚ)) s 0 0 o
    have hoe := sf_op_err get fl W G s o
    rw [← hR] at hRs
    rw [← hE] at hEs
    rw [hRs, hEs, ← hb]
    obtain ⟨ih1, ih2⟩ := ih (R (s, 0) o).1 (p1 + (E (s, 0) o).2) (p2 + (R (s, 0) o).2)
    refine ⟨ih1, ?_⟩
    have hc := sf_circDist_add p2 p1 (R (s, 0) o).2 (E (s, 0) o).2
    have hp : (0 : ℚ) < 2 ^ W := by positivity
    have key : sf_err W G o + 2 * (((t.filter fun o => match o with | .kick _ _ => true | _ => false).length : ℚ) / 2 +
        (t.filterMap fun o => match o with
          | .kreg Q sg _ => some (unitsStar Q.length sg G) | _ => none).sum) / 2 ^ W =
        2 * ((((o :: t).filter fun o => match o with | .kick _ _ => true | _ => false).length : ℚ) / 2 +
        ((o :: t).filterMap fun o => match o with
          | .kreg Q sg _ => some (unitsStar Q.length sg G) | _ => none).sum) / 2 ^ W := by
      cases o <;> simp [sf_err] <;> field_simp <;> ring
    linarith

theorem sf_stream {σ : Type} (get : σ → ℕ → Bool) (fl : ℕ → σ → σ) (W G : ℕ) (ops : List KOp)
    (s : σ) (p1 p2 : ℚ) :
    let sites := (ops.filter fun o => match o with | .kick _ _ => true | _ => false).length
    let units := (ops.filterMap fun o => match o with
      | .kreg Q sg _ => some (unitsStar Q.length sg G) | _ => none).sum
    (ops.foldl (stepOn get fl (fun θ => 2 * roundTurn W (θ / 2))
        (fun _ _ coef v => 2 * realisedTurns v (rowsOfK (kConst (coef / 2) W G) W G) W G)) (s, p2)).1 =
      (ops.foldl (stepOn get fl id (fun _ _ coef v => coef * (v : ℚ))) (s, p1)).1 ∧
    circDist
      (ops.foldl (stepOn get fl (fun θ => 2 * roundTurn W (θ / 2))
        (fun _ _ coef v => 2 * realisedTurns v (rowsOfK (kConst (coef / 2) W G) W G) W G)) (s, p2)).2
      (ops.foldl (stepOn get fl id (fun _ _ coef v => coef * (v : ℚ))) (s, p1)).2 ≤
      circDist p2 p1 + 2 * ((sites : ℚ) / 2 + units) / 2 ^ W :=
  sf_stream_aux get fl W G ops s p1 p2

/-! ## C12: the theorem -/

theorem sf_rounding : AF.KickForm.RoundingStmt := by
  intro W G ops s
  have h := (sf_stream_aux id flip W G ops s 0 0).2
  rw [sf_circDist_self, zero_add] at h
  exact h

end SF

open Shor Shor.AF Shor.AF.KickForm

namespace SF

/-! ## B13: thm:flag -/

theorem sf_flag1 (c N ctrl : ℕ) (data work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK data work)
    (hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) (hcf : ctrl ≠ flag) :
    flag ∉ (step1 c N ctrl data work hw).qubitSupport := by
  have nD : flag ∉ data.ownedQubits := by
    have := hs4.flag_not_data
    rwa [Gate.ExtReg.ownedQubits_grow] at this
  have nW := hs4.flag_not_work
  have nDa : flag ∉ data.active.qubits := fun h => nD (List.mem_append_left _ h)
  have nDr : flag ∉ (data.reserve.drop 1).qubits := fun h =>
    nD (List.mem_append_right _ (List.mem_of_mem_drop h))
  have nWa : flag ∉ work.active.qubits := fun h => nW (List.mem_append_left _ h)
  have nWr : flag ∉ work.reserve.qubits := fun h => nW (List.mem_append_right _ h)
  have nH : flag ∉ (H_reg work.active).qubitSupport := fun h =>
    nWa (Readout.H_reg_qubitSupport _ h)
  intro hq
  simp only [step1, IQFT, Gate.CPhaseProdUsing, Gate.qubitSupport,
    Set.mem_union, Set.mem_ofPred_eq] at hq
  simp only [ModMulCircuitWorkspaceOK.step1Workspace, Gate.PhaseProdWorkspace.xExt,
    Gate.PhaseProdWorkspace.zExt, Gate.PhaseProdWorkspace.ofExtRegs,
    Gate.ExtReg.ownedQubits_grow, Readout.ownedQubits_withReserve, List.mem_append] at hq
  simp [nH, nDa, nDr, nWa, nWr, hcf.symm] at hq

theorem sf_flag2 (_c N ctrl : ℕ) (data work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK data work)
    (hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) (_hcf : ctrl ≠ flag) :
    flag ∉ (step2 N data work hw).qubitSupport := by
  have nD : flag ∉ data.ownedQubits := by
    have := hs4.flag_not_data
    rwa [Gate.ExtReg.ownedQubits_grow] at this
  have nW := hs4.flag_not_work
  have nDa : flag ∉ data.active.qubits := fun h => nD (List.mem_append_left _ h)
  have nDr : flag ∉ data.reserve.qubits := fun h => nD (List.mem_append_right _ h)
  have nWa : flag ∉ work.active.qubits := fun h => nW (List.mem_append_left _ h)
  have nWr : flag ∉ work.reserve.qubits := fun h => nW (List.mem_append_right _ h)
  have nGa : flag ∉ (data.grow 1).active.qubits := fun h =>
    hs4.flag_not_data (List.mem_append_left _ h)
  have nGr : flag ∉ (data.grow 1).reserve.qubits := fun h =>
    hs4.flag_not_data (List.mem_append_right _ h)
  intro hq
  simp only [step2, IQFT, Gate.PhaseProdUsing, Gate.qubitSupport,
    Set.mem_union, Set.mem_ofPred_eq] at hq
  simp only [ModMulCircuitWorkspaceOK.step2Workspace, Gate.PhaseProdWorkspace.xExt,
    Gate.PhaseProdWorkspace.zExt, Gate.PhaseProdWorkspace.ofExtRegs,
    Gate.ExtReg.ownedQubits_grow, Readout.ownedQubits_withReserve, List.mem_append] at hq
  simp [nWa, nWr, nGa, nGr] at hq

theorem sf_flag5 (c N ctrl : ℕ) (data work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK data work)
    (hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) (hcf : ctrl ≠ flag) :
    flag ∉ (step5 (step5Constant c N) N ctrl data work hw).qubitSupport := by
  have nD : flag ∉ data.ownedQubits := by
    have := hs4.flag_not_data
    rwa [Gate.ExtReg.ownedQubits_grow] at this
  have nW := hs4.flag_not_work
  have nDa : flag ∉ data.active.qubits := fun h => nD (List.mem_append_left _ h)
  have nDr : flag ∉ data.reserve.qubits := fun h => nD (List.mem_append_right _ h)
  have nWa : flag ∉ work.active.qubits := fun h => nW (List.mem_append_left _ h)
  have nWr : flag ∉ work.reserve.qubits := fun h => nW (List.mem_append_right _ h)
  have nH : flag ∉ (H_reg work.active).qubitSupport := fun h =>
    nWa (Readout.H_reg_qubitSupport _ h)
  have nGa : flag ∉ (data.grow 1).active.qubits := fun h =>
    hs4.flag_not_data (List.mem_append_left _ h)
  have nGr : flag ∉ (data.grow 1).reserve.qubits := fun h =>
    hs4.flag_not_data (List.mem_append_right _ h)
  intro hq
  simp only [step5, IQFT, Gate.CPhaseProdUsing, Gate.qubitSupport,
    Set.mem_union, Set.mem_ofPred_eq] at hq
  simp only [ModMulCircuitWorkspaceOK.step5Workspace, Gate.PhaseProdWorkspace.xExt,
    Gate.PhaseProdWorkspace.zExt, Gate.PhaseProdWorkspace.ofExtRegs,
    Gate.ExtReg.ownedQubits_grow, Readout.ownedQubits_withReserve, List.mem_append] at hq
  simp [nH, nWa, nWr, nGa, nGr, hcf.symm] at hq

theorem sf_flag : FlagHostStmt := fun c N ctrl data work scratch flag hw hs4 hcf =>
  ⟨sf_flag1 c N ctrl data work scratch flag hw hs4 hcf,
   sf_flag2 c N ctrl data work scratch flag hw hs4 hcf,
   sf_flag5 c N ctrl data work scratch flag hw hs4 hcf⟩


/-! ## B14: lem:nv (proved) -/

theorem sf_nv1 : formOf .catalyticB2 .defaultLeaf = some .b2u := rfl
theorem sf_nv2 : formOf .rossSelinger .uniform = some .b2u := rfl
theorem sf_nv3 : formOf .adaptiveB3 .defaultLeaf = some .b3 := rfl

theorem sf_nv4 :
    (realise { mstar := 2 } none
      (nodeOpsK (standardLoweringSetup 2 (by decide)).table.k (standardLoweringSetup 2 (by decide)).table.pts
        (weight (standardLoweringSetup 2 (by decide)).table (ExtReg.ofReg (Reg.interval 0 4))
          (ExtReg.ofReg (Reg.interval 4 4))) none (3 / 7)
        (ExtReg.ofReg (Reg.interval 0 4)).active (ExtReg.ofReg (Reg.interval 4 4)).active
        (phaseLimbWidth (ExtReg.ofReg (Reg.interval 0 4)) (ExtReg.ofReg (Reg.interval 4 4))
          (standardLoweringSetup 2 (by decide)).table.k))).any
      (fun o => match o with | .kreg _ _ _ => true | _ => false) = true := by
  decide +kernel

end SF

namespace SFA

/-!
# Skeleton A, AND-count path: nodes A9, A11, A12, A13, A14

Fidelity fix: `sf_A11b_palindrome` carries the hypothesis `S.Nodup` (false without it:
`S = [a, a]`, `T = [a]`, `n = 0`).
-/

open Shor Shor.AF Shor.AF.Kick

/-! ## Definitions (copied from the skeleton) -/

/-- The addend wire function of a register kick row (`some V[i+t]`, sign wire, or `none`). -/
def sf_addend (V : List ℕ) (signed : Bool) (t i : ℕ) : Option ℕ :=
  if i + t < V.length then some (V.getD (i + t) 0)
  else if signed then some (V.getD (V.length - 1) 0) else none

/-- One row of `regKickOps`. -/
def sf_regRow (V : List ℕ) (signed : Bool) (W G : ℕ) (g c : ℕ → ℕ) (r : ℕ × ℤ) : List KG :=
  let s : ℤ := (r.1 : ℤ) - G
  let lo := s.toNat
  rowOps (sf_addend V signed (-s).toNat) (W - lo) r.2 (fun i => g (lo + i)) c

/-- NAF gap invariant: positions `≥ p`, consecutive gap `≥ 2`. -/
def sf_Pgap : List (ℕ × ℤ) → ℕ → Prop
  | [], _ => True
  | r :: l, p => p ≤ r.1 ∧ sf_Pgap l (r.1 + 2)

/-- Targets of carry Toffolis, in order. -/
def sf_tofTargets (isCarry : ℕ → Bool) (ops : List KG) : List ℕ :=
  ops.filterMap fun o => match o with | .tof _ _ t => if isCarry t then some t else none | _ => none

/-- The toggle of `andCount`'s fold. -/
def sf_toggle (st : List ℕ × ℕ) (t : ℕ) : List ℕ × ℕ :=
  if st.1.contains t then (st.1.erase t, st.2) else (t :: st.1, st.2 + 1)

/-- `∑_{i<W+G+1} f(p+2i)`, `f(j) = W - (j - G) - 2` (Nat subtraction). -/
def sf_S (W G p : ℕ) : ℕ := ∑ i ∈ Finset.range (W + G + 1), (W - ((p + 2 * i) - G) - 2)

/-! ## A9. NAF -/

theorem sf_A9_digits (fuel : ℕ) (k : ℤ) (j : ℕ) :
    ∀ r ∈ nafDigitsAux fuel k j, r.2 = 1 ∨ r.2 = -1 := by
  induction fuel generalizing k j with
  | zero => simp [nafDigitsAux]
  | succ n ih =>
    intro r hr
    simp only [nafDigitsAux] at hr
    by_cases h0 : k = 0
    · simp [h0] at hr
    · by_cases h1 : k % 2 = 1
      · simp only [h0, h1, ite_true, ite_false] at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · show 2 - k % 4 = 1 ∨ 2 - k % 4 = -1
          omega
        · exact ih _ _ r hr
      · simp only [h0, h1, ite_false] at hr
        exact ih _ _ r hr

theorem sf_Pgap_mono : ∀ (l : List (ℕ × ℤ)) (p q : ℕ), sf_Pgap l p → q ≤ p → sf_Pgap l q
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, hq => ⟨le_trans hq h.1, h.2⟩

theorem sf_A9_gap_aux (fuel : ℕ) : ∀ (k : ℤ) (j : ℕ),
    sf_Pgap (nafDigitsAux fuel k j) j ∧ (k % 2 = 0 → sf_Pgap (nafDigitsAux fuel k j) (j + 1)) := by
  induction fuel with
  | zero => intro k j; simp [nafDigitsAux, sf_Pgap]
  | succ n ih =>
    intro k j
    simp only [nafDigitsAux]
    by_cases h0 : k = 0
    · simp [h0, sf_Pgap]
    · by_cases h1 : k % 2 = 1
      · simp only [h0, h1, ite_true, ite_false]
        refine ⟨⟨le_refl _, ?_⟩, fun h => by omega⟩
        exact (ih ((k - (2 - k % 4)) / 2) (j + 1)).2 (by omega)
      · simp only [h0, h1, ite_false]
        exact ⟨sf_Pgap_mono _ _ _ (ih (k / 2) (j + 1)).1 (by omega), fun _ => (ih (k / 2) (j + 1)).1⟩

theorem sf_A9_gap (fuel : ℕ) (k : ℤ) (j : ℕ) : sf_Pgap (nafDigitsAux fuel k j) j :=
  (sf_A9_gap_aux fuel k j).1

theorem sf_Pgap_filter (f : ℕ × ℤ → Bool) : ∀ (l : List (ℕ × ℤ)) (p : ℕ),
    sf_Pgap l p → sf_Pgap (l.filter f) p
  | [], _, _ => trivial
  | r :: l, p, h => by
    rw [List.filter_cons]
    split_ifs
    · exact ⟨h.1, sf_Pgap_filter f l _ h.2⟩
    · exact sf_Pgap_filter f l _ (sf_Pgap_mono l _ _ h.2 (by have := h.1; omega))

theorem sf_A9_rows (K W G : ℕ) :
    sf_Pgap (rowsOfK K W G) 0 ∧ ∀ r ∈ rowsOfK K W G, r.1 < W + G ∧ (r.2 = 1 ∨ r.2 = -1) := by
  refine ⟨sf_Pgap_filter _ _ _ (sf_A9_gap _ _ _), ?_⟩
  intro r hr
  unfold rowsOfK at hr
  rw [List.mem_filter] at hr
  exact ⟨by simpa using hr.2, sf_A9_digits _ _ _ r hr.1⟩

/-! ## A11. andCount as a toggle fold -/

theorem sf_tt_append (isCarry : ℕ → Bool) (l₁ l₂ : List KG) :
    sf_tofTargets isCarry (l₁ ++ l₂) = sf_tofTargets isCarry l₁ ++ sf_tofTargets isCarry l₂ := by
  simp [sf_tofTargets]

/-- The step of `andCount`'s fold. -/
def sf_andStep (isCarry : ℕ → Bool) (st : List ℕ × ℕ) (o : KG) : List ℕ × ℕ :=
  match o with
  | .tof _ _ t =>
      if isCarry t then (if st.1.contains t then (st.1.erase t, st.2) else (t :: st.1, st.2 + 1)) else st
  | _ => st

theorem sf_A11a_andCount_eq (isCarry : ℕ → Bool) (ops : List KG) :
    andCount isCarry ops = ((sf_tofTargets isCarry ops).foldl sf_toggle ([], 0)).2 := by
  have hdef : andCount isCarry ops = (ops.foldl (sf_andStep isCarry) ([], 0)).2 := rfl
  rw [hdef]
  congr 1
  have key : ∀ (ops : List KG) (st : List ℕ × ℕ),
      ops.foldl (sf_andStep isCarry) st = (sf_tofTargets isCarry ops).foldl sf_toggle st := by
    intro ops
    induction ops with
    | nil => intro st; simp [sf_tofTargets]
    | cons o ops ih =>
      intro st
      have e : sf_tofTargets isCarry (o :: ops) =
          (match o with | .tof _ _ t => if isCarry t then [t] else [] | _ => []) ++
            sf_tofTargets isCarry ops := by
        have := sf_tt_append isCarry [o] ops
        simp only [List.singleton_append] at this
        rw [this]
        congr 1
        cases o <;> simp [sf_tofTargets]; split <;> simp_all
      rw [e, List.foldl_cons]
      cases o with
      | tof a b t =>
        by_cases h : isCarry t = true
        · have h1 : sf_andStep isCarry st (.tof a b t) = sf_toggle st t := by
            simp [sf_andStep, sf_toggle, h]
          rw [h1, ih]
          simp [h]
        · have h1 : sf_andStep isCarry st (.tof a b t) = st := by simp [sf_andStep, h]
          rw [h1, ih]
          simp [h]
      | cnot _ _ => rw [show sf_andStep isCarry st (.cnot _ _) = st from rfl, ih]; simp
      | x _ => rw [show sf_andStep isCarry st (.x _) = st from rfl, ih]; simp
      | z _ => rw [show sf_andStep isCarry st (.z _) = st from rfl, ih]; simp
      | cz _ _ => rw [show sf_andStep isCarry st (.cz _ _) = st from rfl, ih]; simp
      | ph _ _ => rw [show sf_andStep isCarry st (.ph _ _) = st from rfl, ih]; simp
  exact key ops ([], 0)

/-- A11b: a palindromic block of toggles restores the set (up to permutation) and counts its length.
(Fixed: needs `S.Nodup`.) -/
theorem sf_A11b_palindrome (T S : List ℕ) (n : ℕ) (hS : S.Nodup) :
    ∃ S' : List ℕ, S'.Perm S ∧ (T ++ T.reverse).foldl sf_toggle (S, n) = (S', n + T.length) := by
  induction T generalizing S n with
  | nil => exact ⟨S, List.Perm.refl _, by simp⟩
  | cons t T ih =>
    have hsplit : (t :: T) ++ (t :: T).reverse = t :: ((T ++ T.reverse) ++ [t]) := by simp
    rw [hsplit, List.foldl_cons, List.foldl_append]
    by_cases ht : t ∈ S
    · have e1 : sf_toggle (S, n) t = (S.erase t, n) := by simp [sf_toggle, ht]
      rw [e1]
      obtain ⟨S1, hp, hf⟩ := ih (S.erase t) n (hS.erase t)
      rw [hf]
      have hn : t ∉ S1 := fun h => (hS.not_mem_erase) (hp.mem_iff.mp h)
      have e2 : sf_toggle (S1, n + T.length) t = (t :: S1, n + T.length + 1) := by
        simp [sf_toggle, hn]
      simp only [List.foldl_cons, List.foldl_nil, e2]
      refine ⟨t :: S1, ?_, by simp; omega⟩
      exact ((hp.cons t).trans (List.perm_cons_erase ht).symm)
    · have e1 : sf_toggle (S, n) t = (t :: S, n + 1) := by simp [sf_toggle, ht]
      rw [e1]
      obtain ⟨S1, hp, hf⟩ := ih (t :: S) (n + 1) (hS.cons ht)
      rw [hf]
      have hm : t ∈ S1 := hp.mem_iff.mpr (List.mem_cons_self ..)
      have e2 : sf_toggle (S1, n + 1 + T.length) t = (S1.erase t, n + 1 + T.length) := by
        simp [sf_toggle, hm]
      simp only [List.foldl_cons, List.foldl_nil, e2]
      refine ⟨S1.erase t, ?_, by simp; omega⟩
      have := hp.erase t
      simpa using this

theorem sf_A11c_andCount_flatMap {α : Type*} (isCarry : ℕ → Bool) (rows : List α) (f : α → List KG)
    (B : α → ℕ)
    (h : ∀ r ∈ rows, ∃ T : List ℕ, sf_tofTargets isCarry (f r) = T ++ T.reverse ∧ T.length ≤ B r) :
    andCount isCarry (rows.flatMap f) ≤ (rows.map B).sum := by
  rw [sf_A11a_andCount_eq]
  have key : ∀ (rows : List α), (∀ r ∈ rows, ∃ T : List ℕ, sf_tofTargets isCarry (f r) = T ++ T.reverse ∧ T.length ≤ B r) →
      ∀ (S : List ℕ) (n : ℕ), S.Nodup →
      ∃ S' m, S'.Nodup ∧ (sf_tofTargets isCarry (rows.flatMap f)).foldl sf_toggle (S, n) = (S', m) ∧
        m ≤ n + (rows.map B).sum := by
    intro rows
    induction rows with
    | nil => intro _ S n hS; exact ⟨S, n, hS, by simp [sf_tofTargets], by simp⟩
    | cons r rows ih =>
      intro h S n hS
      obtain ⟨T, hT, hl⟩ := h r (List.mem_cons_self ..)
      obtain ⟨S1, hp, hf⟩ := sf_A11b_palindrome T S n hS
      obtain ⟨S', m, hnd, hf2, hm⟩ :=
        ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')) S1 (n + T.length) (hp.nodup_iff.mpr hS)
      refine ⟨S', m, hnd, ?_, ?_⟩
      · rw [List.flatMap_cons, sf_tt_append, hT, List.foldl_append, hf, hf2]
      · simp only [List.map_cons, List.sum_cons]
        omega
  obtain ⟨S', m, _, hf, hm⟩ := key rows h [] 0 List.nodup_nil
  rw [hf]
  simpa using hm

/-! ## A12. shapes -/

theorem sf_tt_rev1 (l : List ℕ) (hl : l.length ≤ 1) : l.reverse = l := by
  match l, hl with
  | [], _ => rfl
  | [_], _ => rfl

theorem sf_tt_pal (isCarry : ℕ → Bool) : ∀ (steps : List (List KG × List KG)),
    (∀ p ∈ steps, sf_tofTargets isCarry p.1 = sf_tofTargets isCarry p.2 ∧
        (sf_tofTargets isCarry p.1).length ≤ 1) →
    sf_tofTargets isCarry (steps.reverse.flatMap (·.2)) =
        (sf_tofTargets isCarry (steps.flatMap (·.1))).reverse ∧
      (sf_tofTargets isCarry (steps.flatMap (·.1))).length ≤ steps.length
  | [], _ => by simp [sf_tofTargets]
  | p :: ps, h => by
    obtain ⟨ih1, ih2⟩ := sf_tt_pal isCarry ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    obtain ⟨e, hl⟩ := h p (List.mem_cons_self ..)
    have hr := sf_tt_rev1 _ hl
    constructor
    · rw [List.reverse_cons, List.flatMap_append, sf_tt_append, ih1]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sf_tt_append, List.reverse_append]
      rw [← e, hr]
    · rw [List.flatMap_cons, sf_tt_append, List.length_append, List.length_cons]
      omega

theorem sf_shape_core (isCarry : ℕ → Bool) (steps : List (List KG × List KG)) (mid post pre : List KG)
    (n : ℕ) (hn : steps.length ≤ n) (hm : sf_tofTargets isCarry mid = [])
    (hp : sf_tofTargets isCarry post = []) (hpre : sf_tofTargets isCarry pre = [])
    (h : ∀ p ∈ steps, sf_tofTargets isCarry p.1 = sf_tofTargets isCarry p.2 ∧
        (sf_tofTargets isCarry p.1).length ≤ 1) :
    ∃ T, sf_tofTargets isCarry
        (pre ++ (steps.flatMap (·.1) ++ mid ++ steps.reverse.flatMap (·.2)) ++ post) = T ++ T.reverse ∧
      T.length ≤ n := by
  obtain ⟨h1, h2⟩ := sf_tt_pal isCarry steps h
  refine ⟨sf_tofTargets isCarry (steps.flatMap (·.1)), ?_, by omega⟩
  simp only [sf_tt_append, hm, hp, hpre, h1, List.nil_append, List.append_nil]

theorem sf_shape_core0 (isCarry : ℕ → Bool) (steps : List (List KG × List KG)) (mid post : List KG)
    (n : ℕ) (hn : steps.length ≤ n) (hm : sf_tofTargets isCarry mid = [])
    (hp : sf_tofTargets isCarry post = [])
    (h : ∀ p ∈ steps, sf_tofTargets isCarry p.1 = sf_tofTargets isCarry p.2 ∧
        (sf_tofTargets isCarry p.1).length ≤ 1) :
    ∃ T, sf_tofTargets isCarry
        (steps.flatMap (·.1) ++ mid ++ steps.reverse.flatMap (·.2) ++ post) = T ++ T.reverse ∧
      T.length ≤ n := by
  have := sf_shape_core isCarry steps mid post [] n hn hm hp rfl h
  simpa only [List.nil_append] using this

@[simp] theorem sf_tt_nil (isCarry : ℕ → Bool) : sf_tofTargets isCarry [] = [] := rfl
@[simp] theorem sf_tt_tof (isCarry : ℕ → Bool) (a b t : ℕ) (l : List KG) :
    sf_tofTargets isCarry (.tof a b t :: l) = (if isCarry t then [t] else []) ++ sf_tofTargets isCarry l := by
  unfold sf_tofTargets
  rw [List.filterMap_cons]
  by_cases h : isCarry t = true <;> simp [h]
@[simp] theorem sf_tt_cnot (isCarry : ℕ → Bool) (a b : ℕ) (l : List KG) :
    sf_tofTargets isCarry (.cnot a b :: l) = sf_tofTargets isCarry l := rfl
@[simp] theorem sf_tt_x (isCarry : ℕ → Bool) (a : ℕ) (l : List KG) :
    sf_tofTargets isCarry (.x a :: l) = sf_tofTargets isCarry l := rfl
@[simp] theorem sf_tt_z (isCarry : ℕ → Bool) (a : ℕ) (l : List KG) :
    sf_tofTargets isCarry (.z a :: l) = sf_tofTargets isCarry l := rfl
@[simp] theorem sf_tt_cz (isCarry : ℕ → Bool) (a b : ℕ) (l : List KG) :
    sf_tofTargets isCarry (.cz a b :: l) = sf_tofTargets isCarry l := rfl
@[simp] theorem sf_tt_ph (isCarry : ℕ → Bool) (a b : ℕ) (l : List KG) :
    sf_tofTargets isCarry (.ph a b :: l) = sf_tofTargets isCarry l := rfl

theorem sf_A12_site_shape (isCarry : ℕ → Bool) (q K W : ℕ) (g c : ℕ → ℕ) :
    ∃ T : List ℕ, sf_tofTargets isCarry (siteKickOps q K W g c) = T ++ T.reverse ∧ T.length ≤ W - 3 := by
  unfold siteKickOps
  dsimp only
  refine sf_shape_core0 isCarry _ _ _ (W - 3) ?_ ?_ ?_ ?_
  · simp
  · split_ifs <;> simp
  · split_ifs <;> simp
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨i, _, rfl⟩ := hp
    split_ifs <;> simp <;> split_ifs <;> simp

theorem sf_tt_flip (isCarry : ℕ → Bool) (L : ℕ) (d : ℤ) (x : ℕ → ℕ) :
    sf_tofTargets isCarry (if d < 0 then (List.range (L - 1)).map (fun i => KG.x (x i)) else []) = [] := by
  split_ifs <;> simp [sf_tofTargets]

theorem sf_A12_row_shape (isCarry : ℕ → Bool) (a : ℕ → Option ℕ) (L : ℕ) (d : ℤ) (x c : ℕ → ℕ) :
    ∃ T : List ℕ, sf_tofTargets isCarry (rowOps a L d x c) = T ++ T.reverse ∧ T.length ≤ L - 2 := by
  unfold rowOps
  dsimp only
  by_cases hL : L = 1
  · rw [ite_eq_left hL]
    refine ⟨[], ?_, by simp⟩
    rw [sf_tt_append, sf_tt_append, sf_tt_flip]
    cases a 0 <;> simp [sf_tofTargets]
  · rw [ite_eq_right hL]
    refine sf_shape_core isCarry _ _ _ _ (L - 2) ?_ ?_ ?_ ?_ ?_
    · simp
    · split_ifs <;> cases a (L - 2) <;> cases a (L - 1) <;> simp
    · exact sf_tt_flip isCarry L d x
    · exact sf_tt_flip isCarry L d x
    · intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨i, _, rfl⟩ := hp
      cases a i <;> (try split_ifs) <;> simp <;> split_ifs <;> simp

/-! ## A13. counting -/

theorem sf_A13a_aux (W G : ℕ) : ∀ (l : List (ℕ × ℤ)) (p N : ℕ), sf_Pgap l p → W + G ≤ p + 2 * N →
    (l.map fun r => W - (r.1 - G) - 2).sum ≤ ∑ i ∈ Finset.range N, (W - ((p + 2 * i) - G) - 2)
  | [], p, N, _, _ => by simp
  | r :: l, p, N, h, hN => by
    obtain ⟨h1, h2⟩ := h
    simp only [List.map_cons, List.sum_cons]
    cases N with
    | zero =>
      have := sf_A13a_aux W G l (r.1 + 2) 0 h2 (by omega)
      rw [Finset.sum_range_zero] at this ⊢
      omega
    | succ n =>
      rw [Finset.sum_range_succ']
      have ih := sf_A13a_aux W G l (r.1 + 2) n h2 (by omega)
      have h3 : ∑ i ∈ Finset.range n, (W - ((r.1 + 2 + 2 * i) - G) - 2) ≤
          ∑ i ∈ Finset.range n, (W - ((p + 2 * (i + 1)) - G) - 2) :=
        Finset.sum_le_sum fun i _ => by omega
      omega

theorem sf_A13a_gap_sum (W G : ℕ) (l : List (ℕ × ℤ)) (p : ℕ) (hl : sf_Pgap l p) :
    (l.map fun r => W - (r.1 - G) - 2).sum ≤ sf_S W G p :=
  sf_A13a_aux W G l p (W + G + 1) hl (by omega)

theorem sf_tail_sum : ∀ (v n : ℕ), (v + 1) / 2 ≤ n →
    ∑ r ∈ Finset.range n, (v - 2 * r) + (v + 1) / 2 * ((v + 1) / 2 - 1) = (v + 1) / 2 * v
  | 0, n, _ => by simp
  | 1, n, h => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.reduceAdd, Nat.reduceDiv]
    have : ∑ r ∈ Finset.range n', (1 - 2 * (r + 1)) = 0 :=
      Finset.sum_eq_zero fun r _ => by omega
    rw [this]
  | w + 2, n, h => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have e : ∑ r ∈ Finset.range n', (w + 2 - 2 * (r + 1)) = ∑ r ∈ Finset.range n', (w - 2 * r) :=
      Finset.sum_congr rfl fun r _ => by omega
    rw [e]
    have ih := sf_tail_sum w n' (by omega)
    have ht : (w + 2 + 1) / 2 = (w + 1) / 2 + 1 := by omega
    rw [ht]
    have hle : (w + 1) / 2 ≤ w := by omega
    obtain ⟨t, hT⟩ : ∃ t, (w + 1) / 2 = t := ⟨_, rfl⟩
    rw [hT] at ih hle ⊢
    rcases t with _ | u
    · have : w = 0 := by omega
      subst this
      simp
    · simp only [Nat.add_sub_cancel, Nat.mul_zero, Nat.sub_zero] at ih ⊢
      nlinarith [ih]

theorem sf_A13b_S_le (W G : ℕ) : sf_S W G 0 ≤ andsStar W G := by
  by_cases hW : W < 3
  · have : sf_S W G 0 = 0 := Finset.sum_eq_zero (fun i _ => by omega)
    rw [this]; exact Nat.zero_le _
  · obtain ⟨n, hn⟩ : ∃ n, W + G + 1 = (G / 2 + 1) + n := ⟨W + G - G / 2, by omega⟩
    unfold sf_S
    rw [hn, Finset.sum_range_add]
    have h1 : ∑ i ∈ Finset.range (G / 2 + 1), (W - ((0 + 2 * i) - G) - 2) = (G / 2 + 1) * (W - 2) := by
      rw [Finset.sum_congr rfl (g := fun _ => W - 2) (fun i hi => by
        simp only [Finset.mem_range] at hi; omega)]
      simp
    have h2 : ∑ x ∈ Finset.range n, (W - ((0 + 2 * (G / 2 + 1 + x)) - G) - 2) ≤
        ∑ r ∈ Finset.range n, ((W - 4 + G % 2) - 2 * r) :=
      Finset.sum_le_sum (fun r _ => by omega)
    rw [h1]
    refine le_trans (Nat.add_le_add_left h2 _) ?_
    have hn2 : (W - 4 + G % 2 + 1) / 2 ≤ n := by omega
    have key := sf_tail_sum (W - 4 + G % 2) n hn2
    unfold andsStar
    simp only [show ¬ W < 3 from hW, ite_false]
    by_cases hv : W - 4 + G % 2 = 0
    · rw [hv]; simp
    · rw [ite_eq_right hv, Nat.eq_sub_of_add_eq key]

/-! ## A14 -/

theorem sf_regKick_flatMap (V : List ℕ) (signed : Bool) (rows : List (ℕ × ℤ)) (W G : ℕ) (g c : ℕ → ℕ) :
    regKickOps V signed rows W G g c = rows.flatMap (sf_regRow V signed W G g c) := rfl

theorem sf_ands : AF.Kick.SiteKickAndsStmt ∧ AF.Kick.RegKickAndsStmt := by
  constructor
  · intro q K W g c isCarry
    rw [sf_A11a_andCount_eq]
    obtain ⟨T, hT, hl⟩ := sf_A12_site_shape isCarry q K W g c
    obtain ⟨S', hp, hf⟩ := sf_A11b_palindrome T [] 0 List.nodup_nil
    rw [hT, hf]
    simpa using hl
  · intro V signed K W G g c isCarry
    rw [sf_regKick_flatMap]
    obtain ⟨hgap, hrows⟩ := sf_A9_rows K W G
    refine le_trans (sf_A11c_andCount_flatMap isCarry (rowsOfK K W G) (sf_regRow V signed W G g c)
      (fun r => W - (r.1 - G) - 2) ?_) ?_
    · intro r _
      obtain ⟨T, hT, hl⟩ := sf_A12_row_shape isCarry (sf_addend V signed (-((r.1 : ℤ) - G)).toNat)
        (W - ((r.1 : ℤ) - G).toNat) r.2 (fun i => g (((r.1 : ℤ) - G).toNat + i)) c
      exact ⟨T, hT, by omega⟩
    · exact le_trans (sf_A13a_gap_sum W G _ 0 hgap) (sf_A13b_S_le W G)

end SFA


/-!
# Skeleton B (P-AF11): thm:node, thm:leaf, thm:flag, lem:nv

All problem objects are the workbench ones (`Shor.AF.KickForm.*`, `Shor.AF.*`). New declarations are prefixed
`sf_`: ghost definitions (`sf_valZ`, `sf_pend`, `sf_Pend`, `sf_evRun`, the accumulator-threaded `sf_realiseFrom`
tied to `KickForm.realise` by `rfl`) and the nodes B1 .. B14 (stubbed in the skeleton, all proved here).

Strategy for the node: `run (realise (nodeOpsK ..)) s = AF.run (opsGate (nodeOps ..)) s` (simulation, bits and
phase), then `AF.body_run` / `AF.cbody_run`. REFUTE_B fix applied: the control/transient hypotheses of the
segment lemma (B5) are conditional (`c` facts only when `ctrl = some c`, `t` facts only when also
`cfg.ctlAnd`), so the leaf (`ctrl = none`, `cfg.t` arbitrary) can use it.
-/

open Shor Shor.AF Shor.AF.KickForm

namespace SFB

/-! ## Ghost definitions -/

/-- `stepOn`'s local `valZ`: the (signed or unsigned) value of the register `Q` read from `s`. -/
def sf_valZ (Q : List ℕ) (sg : Bool) (s : ℕ → Bool) : ℤ :=
  ((List.range Q.length).map fun i => if s (qAt Q i) then (wts Q.length sg).getD i 0 else 0).sum

/-- Deferred phase of an accumulator list. -/
def sf_pend (d : List Part) (s : ℕ → Bool) : ℚ :=
  (d.map fun e => e.2.2 * (sf_valZ e.1 e.2.1 s : ℚ)).sum

/-- Deferred phase of both accumulators (`cacc` counted when the control is set). -/
def sf_Pend (ctrl : Option ℕ) (A : Acc) (s : ℕ → Bool) : ℚ :=
  sf_pend A.acc s + (match ctrl with | some c => if s c then sf_pend A.cacc s else 0 | none => 0)

/-- One step of `realise`'s fold (a copy of the lambda in `realise`, tied to it by `sf_realise_eq : rfl`). -/
def sf_realiseStep (cfg : Cfg) (ctrl : Option ℕ) (st : List KOp × Acc) (e : Ev) : List KOp × Acc :=
  match e with
  | .op o =>
    (st.1 ++ (match o with
      | .cnot c t => [KOp.cnot c t]
      | .tof a b t => [.tof a b t]
      | .tap θ a b => [.cnot a b, .kick b (-θ / 2), .cnot a b, .kick a (θ / 2), .kick b (θ / 2)]
      | .ctap θ c a b => [.tof c a cfg.t, .cnot cfg.t b, .kick b (-θ / 2), .cnot cfg.t b, .kick cfg.t (θ / 2),
          .kick b (θ / 2), .tof c a cfg.t]
      | .child _ θ X Z => [.child θ X Z]
      | .cchild _ c θ X Z => [.cchild c θ X Z]), st.2)
  | .blk b regs => let r := block cfg ctrl b regs st.2; (st.1 ++ r.1, r.2)
  | .fl => (st.1 ++ flush cfg ctrl st.2, {})

/-- `realise` with an explicit starting state (ops so far, accumulators). -/
def sf_realiseFrom (cfg : Cfg) (ctrl : Option ℕ) (evs : List Ev) (st : List KOp × Acc) : List KOp × Acc :=
  evs.foldl (sf_realiseStep cfg ctrl) st

/-- Plain `AF.run` of one op, as a (bits, phase) step. -/
def sf_evStep (ctrl : Option ℕ) (e : Ev) (s : ℕ → Bool) : (ℕ → Bool) × ℚ :=
  match e with
  | .op o => AF.run (opsGate [o]) s
  | .blk b regs =>
      (s, sdCtrl ctrl s * (if s b then 1 else 0) *
        (regs.map fun R => R.2.2 * (sf_valZ R.1 R.2.1 s : ℚ)).sum)
  | .fl => (s, 0)

/-- The reference semantics of an event stream: ops by `AF.run`, a block by its phase `[c]·[b]·Σ coef·val`,
a flush is silent. -/
def sf_evRun (ctrl : Option ℕ) : List Ev → (ℕ → Bool) → (ℕ → Bool) × ℚ
  | [], s => (s, 0)
  | e :: es, s =>
      let r := sf_evStep ctrl e s
      let r2 := sf_evRun ctrl es r.1
      (r2.1, r.2 + r2.2)

/-- The wires an op writes. -/
def sf_targets : Op → List ℕ
  | .cnot _ t => [t]
  | .tof _ _ t => [t]
  | _ => []

/-- Event stream hypotheses for the frame lemma: no flush; ops are `cnot/tof/child/cchild` that write outside
`F`; every block has partner registers inside `F`, `Nodup`, and bit/control/transient outside `F`
(control facts only if `ctrl = some c`, transient facts only if moreover `cfg.ctlAnd`; ops never write the control). -/
def sf_EvOK (cfg : Cfg) (ctrl : Option ℕ) (F : List ℕ) (evs : List Ev) : Prop :=
  ∀ e ∈ evs, match e with
    | .fl => False
    | .op o => (match o with
        | .cnot _ t => t ∉ F
        | .tof _ _ t => t ∉ F
        | .child _ _ _ _ => True
        | .cchild _ _ _ _ _ => True
        | .tap _ _ _ => False
        | .ctap _ _ _ _ => False) ∧
        (ctrl.isSome → cfg.ctlAnd = true → ∀ t ∈ sf_targets o, t ≠ cfg.t) ∧
        (∀ c, ctrl = some c → ∀ t ∈ sf_targets o, t ≠ c)
    | .blk b regs => b ∉ F ∧ (∀ R ∈ regs, (∀ q ∈ R.1, q ∈ F) ∧ R.1.Nodup) ∧
        (∀ c, ctrl = some c → c ∉ F ∧ c ≠ b ∧
          (cfg.ctlAnd = true → cfg.t ∉ F ∧ cfg.t ≠ b ∧ c ≠ cfg.t))

/-- Same register carries the same sign flag, across a stream and an accumulator. -/
def sf_FlagCons (evs : List Ev) (A : Acc) : Prop :=
  (∀ e ∈ evs, ∀ b regs, e = Ev.blk b regs →
      ∀ R ∈ regs, ∀ R' ∈ regs, R.1 = R'.1 → R.2.1 = R'.2.1) ∧
  (∀ e ∈ evs, ∀ e' ∈ evs, ∀ b regs b' regs', e = Ev.blk b regs → e' = Ev.blk b' regs' →
      ∀ R ∈ regs, ∀ R' ∈ regs', R.1 = R'.1 → R.2.1 = R'.2.1) ∧
  (∀ e ∈ evs, ∀ b regs, e = Ev.blk b regs → ∀ R ∈ regs, ∀ d ∈ A.acc ++ A.cacc, d.1 = R.1 → d.2.1 = R.2.1) ∧
  (∀ d ∈ A.acc ++ A.cacc, ∀ d' ∈ A.acc ++ A.cacc, d.1 = d'.1 → d.2.1 = d'.2.1)


/-! ## B1: run bookkeeping -/

theorem sf_realise_eq (cfg : Cfg) (ctrl : Option ℕ) (evs : List Ev) :
    realise cfg ctrl evs = (sf_realiseFrom cfg ctrl evs ([], {})).1 := rfl

/-- The step function of `KickForm.run`. -/
def sf_stp : (ℕ → Bool) × ℚ → KOp → (ℕ → Bool) × ℚ :=
  stepOn id AF.flip id (fun _ _ coef v => coef * (v : ℚ))

theorem sf_run_eq (l : List KOp) (s : ℕ → Bool) : KickForm.run l s = l.foldl sf_stp (s, 0) := rfl

theorem sf_stp_shift (st : (ℕ → Bool) × ℚ) (o : KOp) :
    sf_stp st o = ((sf_stp (st.1, 0) o).1, st.2 + (sf_stp (st.1, 0) o).2) := by
  obtain ⟨s, ph⟩ := st
  cases o <;> simp only [sf_stp, stepOn] <;> (try split_ifs) <;> simp

theorem sf_foldl_shift (l : List KOp) (st : (ℕ → Bool) × ℚ) :
    l.foldl sf_stp st = ((l.foldl sf_stp (st.1, 0)).1, st.2 + (l.foldl sf_stp (st.1, 0)).2) := by
  induction l generalizing st with
  | nil => simp
  | cons o l ih =>
    simp only [List.foldl_cons]
    rw [ih (sf_stp st o), ih (sf_stp (st.1, 0) o), sf_stp_shift st o]
    simp only [add_assoc]

/-- B1a: `run` is compositional. -/
theorem sf_run_append (l₁ l₂ : List KOp) (s : ℕ → Bool) :
    KickForm.run (l₁ ++ l₂) s =
      ((KickForm.run l₂ (KickForm.run l₁ s).1).1, (KickForm.run l₁ s).2 + (KickForm.run l₂ (KickForm.run l₁ s).1).2) := by
  simp only [sf_run_eq, List.foldl_append]
  rw [sf_foldl_shift l₂]

theorem sf_run_nil (s : ℕ → Bool) : KickForm.run [] s = (s, 0) := rfl

/-- B1b: the realised op of `cnot/tof/child/cchild` behaves as `AF.run` of the op. -/
theorem sf_realiseOp_run (cfg : Cfg) (ctrl : Option ℕ) (o : Op)
    (ho : match o with | .tap _ _ _ => False | .ctap _ _ _ _ => False | _ => True) (s : ℕ → Bool) :
    KickForm.run (sf_realiseStep cfg ctrl ([], {}) (Ev.op o)).1 s = AF.run (opsGate [o]) s := by
  cases o with
  | cnot c t =>
    by_cases h : c = t
    · subst h; simp [sf_realiseStep, sf_run_eq, sf_stp, stepOn, opsGate, Op.gate, AF.run]
    · by_cases hs : s c <;> simp [sf_realiseStep, sf_run_eq, sf_stp, stepOn, opsGate, Op.gate, AF.run, h, hs]
  | tof a b t =>
    by_cases h : a = b ∨ a = t ∨ b = t
    · rcases h with h | h | h <;> subst h <;> simp [sf_realiseStep, sf_run_eq, sf_stp, stepOn, opsGate, Op.gate, AF.run]
    · have h1 : a ≠ b := fun e => h (Or.inl e)
      have h2 : a ≠ t := fun e => h (Or.inr (Or.inl e))
      have h3 : b ≠ t := fun e => h (Or.inr (Or.inr e))
      by_cases ha : s a <;> by_cases hb : s b <;>
        simp [sf_realiseStep, sf_run_eq, sf_stp, stepOn, opsGate, Op.gate, AF.run, h1, h2, h3, ha, hb]
  | tap _ _ _ => exact ho.elim
  | ctap _ _ _ _ => exact ho.elim
  | child l θ X Z =>
    simp [sf_realiseStep, sf_run_eq, sf_stp, stepOn, opsGate, Op.gate, AF.run]
  | cchild l c θ X Z =>
    by_cases hs : s c <;> simp [sf_realiseStep, sf_run_eq, sf_stp, stepOn, opsGate, Op.gate, AF.run, hs]

/-- B1c: `sf_evRun` of a concatenation. -/
theorem sf_evRun_append (ctrl : Option ℕ) (e₁ e₂ : List Ev) (s : ℕ → Bool) :
    sf_evRun ctrl (e₁ ++ e₂) s =
      ((sf_evRun ctrl e₂ (sf_evRun ctrl e₁ s).1).1,
        (sf_evRun ctrl e₁ s).2 + (sf_evRun ctrl e₂ (sf_evRun ctrl e₁ s).1).2) := by
  induction e₁ generalizing s with
  | nil => simp [sf_evRun]
  | cons e es ih =>
    simp only [List.cons_append, sf_evRun]
    rw [ih]
    simp [add_assoc]

/-! ## B2: register kicks and fan-out -/

/-- Fan-out image of the bits. -/
def sf_flipQ (b : ℕ) (Q : List ℕ) (s : ℕ → Bool) : ℕ → Bool :=
  fun q => if q ∈ Q then xor (s q) (s b) else s q

/-- B2a: `valZ` is `Lam` of the zipped weights. -/
theorem sf_valZ_eq_Lam (Q : List ℕ) (sg : Bool) (s : ℕ → Bool) :
    sf_valZ Q sg s = Lam (Q.zip (wts Q.length sg)) s := by
  rw [pl_Lam_eq, pl_Wt_zip s Q _ (by simp [wts])]
  rfl

theorem sf_run_single (o : KOp) (s : ℕ → Bool) : KickForm.run [o] s = sf_stp (s, 0) o := rfl

theorem sf_run_kicks (P : List (ℕ × ℤ)) (coef : ℚ) (s : ℕ → Bool) :
    KickForm.run (P.map fun qw => KOp.kick qw.1 (coef * (qw.2 : ℚ))) s =
      (s, (P.map fun qw => if s qw.1 then coef * (qw.2 : ℚ) else 0).sum) := by
  induction P with
  | nil => simp [sf_run_nil]
  | cons p P ih =>
    have : (p :: P).map (fun qw => KOp.kick qw.1 (coef * (qw.2 : ℚ))) =
        [KOp.kick p.1 (coef * (p.2 : ℚ))] ++ P.map fun qw => KOp.kick qw.1 (coef * (qw.2 : ℚ)) := rfl
    rw [this, sf_run_append, sf_run_single]
    have h1 : sf_stp (s, 0) (KOp.kick p.1 (coef * (p.2 : ℚ))) =
        (s, if s p.1 then coef * (p.2 : ℚ) else 0) := by
      by_cases hs : s p.1 <;> simp [sf_stp, stepOn, hs]
    rw [h1]
    simp only
    rw [ih]
    simp

theorem sf_coef_Lam (P : List (ℕ × ℤ)) (coef : ℚ) (s : ℕ → Bool) :
    coef * (Lam P s : ℚ) = (P.map fun qw => if s qw.1 then coef * (qw.2 : ℚ) else 0).sum := by
  induction P with
  | nil => simp [Lam]
  | cons p P ih =>
    simp only [Lam, List.map_cons, List.sum_cons] at ih ⊢
    rw [Int.cast_add, mul_add, ih]
    split_ifs <;> simp

/-- B2b: a register kick adds `coef · valZ` (whole or bit by bit), bits unchanged. -/
theorem sf_kreg'_run (cfg : Cfg) (Q : List ℕ) (sg : Bool) (coef : ℚ) (s : ℕ → Bool) :
    KickForm.run (kreg' cfg Q sg coef) s = (s, coef * (sf_valZ Q sg s : ℚ)) := by
  unfold kreg'
  split_ifs with h
  · rw [sf_run_single]
    simp [sf_stp, stepOn, sf_valZ]
  · rw [sf_run_kicks, sf_valZ_eq_Lam, sf_coef_Lam]

theorem sf_flipQ_cons (b q : ℕ) (Q : List ℕ) (hbq : b ≠ q) (hqQ : q ∉ Q) (s : ℕ → Bool) :
    sf_flipQ b (q :: Q) s = sf_flipQ b Q (if s b then AF.flip q s else s) := by
  funext x
  by_cases hxq : x = q
  · subst hxq
    by_cases hs : s b <;> simp [sf_flipQ, AF.flip, hqQ, hs]
  · by_cases hs : s b <;> by_cases hx : x ∈ Q <;>
      simp [sf_flipQ, AF.flip, hs, hx, hxq, hbq]

/-- B2c: the fan-out `CNOT(b → Q)` flips exactly `Q` by `s b`. -/
theorem sf_fan_run (b : ℕ) (Q : List ℕ) (hQ : Q.Nodup) (hb : b ∉ Q) (s : ℕ → Bool) :
    KickForm.run (Q.map (KOp.cnot b)) s = (sf_flipQ b Q s, 0) := by
  induction Q generalizing s with
  | nil =>
    have : sf_flipQ b [] s = s := by funext x; simp [sf_flipQ]
    simp [sf_run_nil, this]
  | cons q Q ih =>
    have hbq : b ≠ q := fun e => hb (e ▸ List.mem_cons_self)
    have hbQ : b ∉ Q := fun e => hb (List.mem_cons_of_mem _ e)
    have hqQ : q ∉ Q := (List.nodup_cons.1 hQ).1
    have hQ' : Q.Nodup := (List.nodup_cons.1 hQ).2
    have : (q :: Q).map (KOp.cnot b) = [KOp.cnot b q] ++ Q.map (KOp.cnot b) := rfl
    rw [this, sf_run_append, sf_run_single]
    have h1 : sf_stp (s, 0) (KOp.cnot b q) = ((if s b then AF.flip q s else s), 0) := by
      by_cases hs : s b <;> simp [sf_stp, stepOn, hbq, hs]
    rw [h1]
    simp only
    rw [ih hQ' hbQ, sf_flipQ_cons b q Q hbq hqQ s]
    simp

theorem sf_flipQ_flipQ (b : ℕ) (Q : List ℕ) (hb : b ∉ Q) (s : ℕ → Bool) :
    sf_flipQ b Q (sf_flipQ b Q s) = s := by
  funext q
  by_cases hq : q ∈ Q
  · have hbq : b ≠ q := fun e => hb (e ▸ hq)
    simp [sf_flipQ, hq, hb]
  · simp [sf_flipQ, hq]

/-! ## B3: the parity block -/

theorem sf_pend_cons (e : Part) (d : List Part) (s : ℕ → Bool) :
    sf_pend (e :: d) s = e.2.2 * (sf_valZ e.1 e.2.1 s : ℚ) + sf_pend d s := by
  simp [sf_pend]

theorem sf_pend_append (d₁ d₂ : List Part) (s : ℕ → Bool) :
    sf_pend (d₁ ++ d₂) s = sf_pend d₁ s + sf_pend d₂ s := by
  simp [sf_pend]

/-- Keys of an accumulator are distinct. -/
def sf_KeyND (d : List Part) : Prop := (d.map (·.1)).Nodup

theorem sf_addAcc_pend_aux (Q : List ℕ) (sg : Bool) (c : ℚ) (s : ℕ → Bool) :
    ∀ d : List Part, sf_KeyND d → (∀ e ∈ d, e.1 = Q → e.2.1 = sg) → d.any (·.1 == Q) = true →
      sf_pend (d.map fun e => if e.1 == Q then (e.1, e.2.1, e.2.2 + c) else e) s =
        sf_pend d s + c * (sf_valZ Q sg s : ℚ) := by
  intro d
  induction d with
  | nil => intro _ _ h; simp at h
  | cons e d ih =>
    intro hk hc hany
    have hk' : (e.1 :: d.map (·.1)).Nodup := hk
    rw [List.nodup_cons] at hk'
    by_cases heQ : e.1 = Q
    · have hnone : ∀ x ∈ d, x.1 ≠ Q := by
        intro x hx hxQ
        exact hk'.1 (List.mem_map.2 ⟨x, hx, hxQ.trans heQ.symm⟩)
      have hmap : d.map (fun e => if e.1 == Q then (e.1, e.2.1, e.2.2 + c) else e) = d := by
        refine (List.map_congr_left (fun x hx => ?_)).trans (List.map_id d)
        have := hnone x hx
        simp [this]
      simp only [List.map_cons]
      rw [hmap]
      have hf : e.2.1 = sg := hc e (List.mem_cons_self) heQ
      simp only [heQ, beq_self_eq_true, ite_true, sf_pend_cons]
      rw [← heQ, hf]
      subst heQ
      ring
    · have hany' : d.any (·.1 == Q) = true := by
        simpa [heQ] using hany
      simp only [List.map_cons]
      have : (if e.1 == Q then (e.1, e.2.1, e.2.2 + c) else e) = e := by simp [heQ]
      rw [this, sf_pend_cons, sf_pend_cons, ih hk'.2 (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hany']
      ring

/-- B3a: accumulator addition is additive in the pending value (under flag consistency and distinct keys;
the key hypothesis `sf_KeyND d` is added: with duplicate keys the statement is false). -/
theorem sf_pend_addAcc (d : List Part) (Q : List ℕ) (sg : Bool) (c : ℚ)
    (hkey : sf_KeyND d)
    (hcons : ∀ e ∈ d, e.1 = Q → e.2.1 = sg) (s : ℕ → Bool) :
    sf_pend (addAcc d Q sg c) s = sf_pend d s + c * (sf_valZ Q sg s : ℚ) := by
  unfold addAcc
  by_cases h : d.any (·.1 == Q) = true
  · rw [ite_eq_left h]
    exact sf_addAcc_pend_aux Q sg c s d hkey hcons h
  · rw [ite_eq_right h, sf_pend_append]
    simp [sf_pend]

theorem sf_addAcc_keys (d : List Part) (Q : List ℕ) (sg : Bool) (c : ℚ) (hkey : sf_KeyND d) :
    sf_KeyND (addAcc d Q sg c) := by
  unfold addAcc
  by_cases h : d.any (·.1 == Q) = true
  · rw [ite_eq_left h]
    unfold sf_KeyND
    have : (d.map fun e => if e.1 == Q then (e.1, e.2.1, e.2.2 + c) else e).map (·.1) = d.map (·.1) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro e _
      simp only [Function.comp]
      split_ifs <;> rfl
    rw [this]; exact hkey
  · rw [ite_eq_right h]
    unfold sf_KeyND
    rw [List.map_append, List.nodup_append]
    refine ⟨hkey, by simp, ?_⟩
    intro x hx y hy
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hy
    intro hxy
    apply h
    simp only [List.any_eq_true, beq_iff_eq]
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact ⟨e, he, hxy⟩

theorem sf_addAcc_mem (d : List Part) (Q : List ℕ) (sg : Bool) (c : ℚ) (e : Part)
    (he : e ∈ addAcc d Q sg c) :
    (∃ e0 ∈ d, e.1 = e0.1 ∧ e.2.1 = e0.2.1) ∨ (e.1 = Q ∧ e.2.1 = sg) := by
  unfold addAcc at he
  by_cases h : d.any (·.1 == Q) = true
  · rw [ite_eq_left h] at he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    left
    refine ⟨e0, he0, ?_, ?_⟩ <;> split_ifs <;> rfl
  · rw [ite_eq_right h] at he
    rcases List.mem_append.1 he with h1 | h1
    · exact Or.inl ⟨e, h1, rfl, rfl⟩
    · simp at h1; subst h1; exact Or.inr ⟨rfl, rfl⟩

theorem sf_foldAcc (g : Part → ℚ) (s : ℕ → Bool) : ∀ (regs acc : List Part),
    sf_KeyND acc →
    (∀ R ∈ regs, ∀ R' ∈ regs, R.1 = R'.1 → R.2.1 = R'.2.1) →
    (∀ R ∈ regs, ∀ d ∈ acc, d.1 = R.1 → d.2.1 = R.2.1) →
    sf_KeyND (regs.foldl (fun d R => addAcc d R.1 R.2.1 (g R)) acc) ∧
    sf_pend (regs.foldl (fun d R => addAcc d R.1 R.2.1 (g R)) acc) s =
      sf_pend acc s + (regs.map fun R => g R * (sf_valZ R.1 R.2.1 s : ℚ)).sum := by
  intro regs
  induction regs with
  | nil => intro acc hk _ _; simp [hk]
  | cons R regs ih =>
    intro acc hk hc hc'
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hR : ∀ e ∈ acc, e.1 = R.1 → e.2.1 = R.2.1 := fun e he h => hc' R List.mem_cons_self e he h
    have hk1 := sf_addAcc_keys acc R.1 R.2.1 (g R) hk
    have hp1 := sf_pend_addAcc acc R.1 R.2.1 (g R) hk hR s
    obtain ⟨ihk, ihp⟩ := ih (addAcc acc R.1 R.2.1 (g R)) hk1
      (fun R1 h1 R2 h2 => hc R1 (List.mem_cons_of_mem _ h1) R2 (List.mem_cons_of_mem _ h2))
      (by
        intro R' hR' e he h
        rcases sf_addAcc_mem acc R.1 R.2.1 (g R) e he with ⟨e0, he0, h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2]
          exact hc' R' (List.mem_cons_of_mem _ hR') e0 he0 (h1.symm.trans h)
        · rw [h2]
          exact hc R List.mem_cons_self R' (List.mem_cons_of_mem _ hR') (h1.symm.trans h))
    refine ⟨ihk, ?_⟩
    rw [ihp, hp1]
    ring

theorem sf_half_sum (l : List Part) (f : Part → ℚ) :
    (l.map fun R => R.2.2 / 2 * f R).sum = (l.map fun R => R.2.2 * f R).sum / 2 := by
  induction l with
  | nil => simp
  | cons R l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sf_ub_fold (cfg : Cfg) (b : ℕ) (regs : List Part) :
    ∀ (ops0 : List KOp) (ph0 : ℚ) (acc0 : List Part),
    regs.foldl (fun (st : List KOp × ℚ × List Part) R =>
      let (Q, s, coef) := R
      let fan := Q.map fun q => KOp.cnot b q
      (st.1 ++ fan ++ kreg' cfg Q s (-coef / 2) ++ fan, st.2.1 + coef / 2 * sumw Q.length s,
        addAcc st.2.2 Q s (coef / 2))) (ops0, ph0, acc0) =
    (ops0 ++ regs.flatMap (fun R => R.1.map (KOp.cnot b) ++ kreg' cfg R.1 R.2.1 (-R.2.2 / 2) ++ R.1.map (KOp.cnot b)),
     ph0 + (regs.map fun R => R.2.2 / 2 * sumw R.1.length R.2.1).sum,
     regs.foldl (fun d R => addAcc d R.1 R.2.1 (R.2.2 / 2)) acc0) := by
  induction regs with
  | nil => intro ops0 ph0 acc0; simp
  | cons R regs ih =>
    intro ops0 ph0 acc0
    obtain ⟨Q, sg, coef⟩ := R
    simp only [List.foldl_cons, List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [ih]
    simp [List.append_assoc, add_assoc]

theorem sf_ublock_ops (cfg : Cfg) (b : ℕ) (regs acc : List Part) :
    (ublock cfg b regs acc).1 =
      regs.flatMap (fun R => R.1.map (KOp.cnot b) ++ kreg' cfg R.1 R.2.1 (-R.2.2 / 2) ++ R.1.map (KOp.cnot b)) ++
        [KOp.kick b ((regs.map fun R => R.2.2 / 2 * sumw R.1.length R.2.1).sum)] := by
  unfold ublock
  rw [sf_ub_fold]
  simp

theorem sf_ublock_acc (cfg : Cfg) (b : ℕ) (regs acc : List Part) :
    (ublock cfg b regs acc).2 = regs.foldl (fun d R => addAcc d R.1 R.2.1 (R.2.2 / 2)) acc := by
  unfold ublock
  rw [sf_ub_fold]

theorem sf_reg_run (cfg : Cfg) (b : ℕ) (Q : List ℕ) (sg : Bool) (coef : ℚ) (hQ : Q.Nodup) (hb : b ∉ Q)
    (s : ℕ → Bool) :
    KickForm.run (Q.map (KOp.cnot b) ++ kreg' cfg Q sg coef ++ Q.map (KOp.cnot b)) s =
      (s, coef * (sf_valZ Q sg (sf_flipQ b Q s) : ℚ)) := by
  rw [sf_run_append, sf_run_append, sf_fan_run b Q hQ hb s, sf_kreg'_run, sf_fan_run b Q hQ hb,
    sf_flipQ_flipQ b Q hb]
  simp

theorem sf_ub_ops_run (cfg : Cfg) (b : ℕ) : ∀ (regs : List Part), (∀ R ∈ regs, R.1.Nodup ∧ b ∉ R.1) → ∀ s,
    KickForm.run (regs.flatMap fun R => R.1.map (KOp.cnot b) ++ kreg' cfg R.1 R.2.1 (-R.2.2 / 2) ++ R.1.map (KOp.cnot b)) s =
      (s, (regs.map fun R => (-R.2.2 / 2) * (sf_valZ R.1 R.2.1 (sf_flipQ b R.1 s) : ℚ)).sum) := by
  intro regs
  induction regs with
  | nil => intro _ s; simp [sf_run_nil]
  | cons R regs ih =>
    intro h s
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [sf_run_append, sf_reg_run cfg b R.1 R.2.1 _ (h R List.mem_cons_self).1 (h R List.mem_cons_self).2 s,
      ih (fun R' hR' => h R' (List.mem_cons_of_mem _ hR'))]

theorem sf_geom (n : ℕ) : ((List.range n).map fun i => (2 : ℤ) ^ i).sum = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [pow_succ]; ring

theorem sf_wts_succ (n : ℕ) (sg : Bool) :
    wts (n + 1) sg = (List.range n).map (fun i => (2 : ℤ) ^ i) ++ [if sg then -((2 : ℤ) ^ n) else (2 : ℤ) ^ n] := by
  unfold wts
  rw [List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have : i ≠ n := by have := List.mem_range.1 hi; omega
    simp [this]
  · simp

theorem sf_wts_sum (n : ℕ) (sg : Bool) : (((wts (n + 1) sg).sum : ℤ) : ℚ) = sumw (n + 1) sg := by
  rw [sf_wts_succ, List.sum_append, sf_geom]
  cases sg <;> simp [sumw] <;> ring

theorem sf_wts_getD_range (n : ℕ) (sg : Bool) :
    (List.range n).map (fun i => (wts n sg).getD i 0) = wts n sg := by
  conv_rhs => unfold wts
  apply List.map_congr_left
  intro i hi
  rw [pl_wts_getD _ _ _ (List.mem_range.1 hi)]

theorem sf_flip_ident (b : ℕ) (Q : List ℕ) (sg : Bool) (hne : Q ≠ []) (s : ℕ → Bool) :
    (sf_valZ Q sg (sf_flipQ b Q s) : ℚ) =
      (if s b then 1 else 0) * sumw Q.length sg + (sf_valZ Q sg s : ℚ) -
        2 * ((if s b then 1 else 0) * (sf_valZ Q sg s : ℚ)) := by
  obtain ⟨m, hm⟩ : ∃ m, Q.length = m + 1 := ⟨Q.length - 1, by
    have := List.length_pos_iff.2 hne; omega⟩
  let l : List (ℤ × Bool) := (List.range Q.length).map fun i => ((wts Q.length sg).getD i 0, s (qAt Q i))
  have hdot : dot l = sf_valZ Q sg s := by
    unfold dot sf_valZ
    simp only [l, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    split_ifs <;> simp
  have hdot2 : dot (l.map fun p => (p.1, xor (s b) p.2)) = sf_valZ Q sg (sf_flipQ b Q s) := by
    unfold dot sf_valZ
    simp only [l, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi' : i < Q.length := List.mem_range.1 hi
    have hmem : qAt Q i ∈ Q := by
      simp only [qAt]
      rw [List.getD_eq_getElem _ _ hi']
      exact List.getElem_mem _
    have hx : xor (s b) (s (qAt Q i)) = xor (s (qAt Q i)) (s b) := Bool.xor_comm _ _
    simp only [Function.comp, sf_flipQ, hmem, ite_true, hx]
    by_cases h : xor (s (qAt Q i)) (s b) = true <;> simp [h]
  have hsum : (l.map (·.1)).sum = (wts Q.length sg).sum := by
    simp only [l, List.map_map, Function.comp_def]
    rw [sf_wts_getD_range]
  have key := xor_identity (s b) l
  rw [hdot, hdot2, hsum] at key
  have hw : (((wts Q.length sg).sum : ℤ) : ℚ) = sumw Q.length sg := by rw [hm]; exact sf_wts_sum m sg
  generalize (wts Q.length sg).sum = W at key hw
  have key' := congrArg (Int.cast : ℤ → ℚ) key
  push_cast at key'
  rw [hw] at key'
  by_cases hs : s b <;> simp only [hs, ite_true, ite_false, Bool.false_eq_true] at key' ⊢ <;> linarith

theorem sf_term_ident (c sw v vf : ℚ) (bs : Bool) (h : vf = (if bs then 1 else 0) * sw + v - 2 * ((if bs then 1 else 0) * v)) :
    -c / 2 * vf + (if bs then c / 2 * sw else 0) = (if bs then 1 else 0) * (c * v) - c * v / 2 := by
  subst h
  cases bs <;> simp <;> ring

theorem sf_ub_sum (b : ℕ) (s : ℕ → Bool) (_cfg : Cfg) : ∀ (regs : List Part),
    (∀ R ∈ regs, R.1 ≠ []) →
    (regs.map fun R => (-R.2.2 / 2) * (sf_valZ R.1 R.2.1 (sf_flipQ b R.1 s) : ℚ)).sum +
      (if s b then (regs.map fun R => R.2.2 / 2 * sumw R.1.length R.2.1).sum else 0) =
    (if s b then 1 else 0) * (regs.map fun R => R.2.2 * (sf_valZ R.1 R.2.1 s : ℚ)).sum -
      (regs.map fun R => R.2.2 * (sf_valZ R.1 R.2.1 s : ℚ)).sum / 2 := by
  intro regs
  induction regs with
  | nil => intro _; simp
  | cons R regs ih =>
    intro h
    have ih' := ih (fun R' hR' => h R' (List.mem_cons_of_mem _ hR'))
    have hT := sf_term_ident R.2.2 (sumw R.1.length R.2.1) (sf_valZ R.1 R.2.1 s) (sf_valZ R.1 R.2.1 (sf_flipQ b R.1 s)) (s b)
      (sf_flip_ident b R.1 R.2.1 (h R List.mem_cons_self) s)
    simp only [List.map_cons, List.sum_cons]
    by_cases hs : s b
    · simp only [hs, ite_true] at hT ih' ⊢
      linarith
    · simp only [hs, ite_false, Bool.false_eq_true] at hT ih' ⊢
      linarith

/-- B3b: `ublock` restores the bits and adds `[s b] P - P/2`, `P = Σ coef · valZ`, to the accumulator's
pending value. (Added hypothesis: `sf_KeyND acc`.) -/
theorem sf_ublock_run (cfg : Cfg) (b : ℕ) (regs acc : List Part)
    (hreg : ∀ R ∈ regs, R.1 ≠ [] ∧ R.1.Nodup ∧ b ∉ R.1)
    (hcons : ∀ R ∈ regs, ∀ R' ∈ regs, R.1 = R'.1 → R.2.1 = R'.2.1)
    (hcons' : ∀ R ∈ regs, ∀ d ∈ acc, d.1 = R.1 → d.2.1 = R.2.1)
    (hkey : sf_KeyND acc) (s : ℕ → Bool) :
    KickForm.run (ublock cfg b regs acc).1 s =
      (s, (if s b then 1 else 0) * (regs.map fun R => R.2.2 * (sf_valZ R.1 R.2.1 s : ℚ)).sum
          - (regs.map fun R => R.2.2 * (sf_valZ R.1 R.2.1 s : ℚ)).sum / 2) ∧
    sf_pend (ublock cfg b regs acc).2 s =
      sf_pend acc s + (regs.map fun R => R.2.2 * (sf_valZ R.1 R.2.1 s : ℚ)).sum / 2 := by
  constructor
  · rw [sf_ublock_ops, sf_run_append, sf_ub_ops_run cfg b regs (fun R hR => ⟨(hreg R hR).2.1, (hreg R hR).2.2⟩) s,
      sf_run_single]
    have h1 : sf_stp (s, 0) (KOp.kick b ((regs.map fun R => R.2.2 / 2 * sumw R.1.length R.2.1).sum)) =
        (s, if s b then (regs.map fun R => R.2.2 / 2 * sumw R.1.length R.2.1).sum else 0) := by
      by_cases hs : s b <;> simp [sf_stp, stepOn, hs]
    rw [h1]
    simp only
    rw [← sf_ub_sum b s cfg regs (fun R hR => (hreg R hR).1)]
  · rw [sf_ublock_acc]
    have := (sf_foldAcc (fun R => R.2.2 / 2) s regs acc hkey hcons hcons').2
    rw [this]
    have h2 : (regs.map fun R => R.2.2 / 2 * (sf_valZ R.1 R.2.1 s : ℚ)).sum =
        (regs.map fun R => R.2.2 * (sf_valZ R.1 R.2.1 s : ℚ)).sum / 2 := by
      exact sf_half_sum _ _
    rw [h2]

/-! ## B4: block and flush -/

def sf_P (regs : List Part) (s : ℕ → Bool) : ℚ :=
  (regs.map fun R => R.2.2 * (sf_valZ R.1 R.2.1 s : ℚ)).sum

theorem sf_pend_eq_P (d : List Part) (s : ℕ → Bool) : sf_pend d s = sf_P d s := rfl

theorem sf_qAt_mem (Q : List ℕ) (i : ℕ) (hi : i < Q.length) : qAt Q i ∈ Q := by
  simp only [qAt]; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _

theorem sf_valZ_congr (Q : List ℕ) (sg : Bool) (s s' : ℕ → Bool) (h : ∀ q ∈ Q, s' q = s q) :
    sf_valZ Q sg s' = sf_valZ Q sg s := by
  unfold sf_valZ
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [h _ (sf_qAt_mem Q i (List.mem_range.1 hi))]

theorem sf_P_congr (regs : List Part) (s s' : ℕ → Bool) (h : ∀ R ∈ regs, ∀ q ∈ R.1, s' q = s q) :
    sf_P regs s' = sf_P regs s := by
  unfold sf_P; congr 1; apply List.map_congr_left; intro R hR
  rw [sf_valZ_congr _ _ _ _ (h R hR)]

theorem sf_P_filter (regs : List Part) (s : ℕ → Bool) :
    sf_P (regs.filter (·.1 ≠ [])) s = sf_P regs s := by
  induction regs with
  | nil => simp [sf_P]
  | cons R regs ih =>
    by_cases h : R.1 = []
    · have hv : sf_valZ R.1 R.2.1 s = 0 := by rw [h]; simp [sf_valZ]
      rw [List.filter_cons_of_neg (by simp [h])]
      simp only [sf_P, List.map_cons, List.sum_cons, hv] at ih ⊢
      simpa using ih
    · rw [List.filter_cons_of_pos (by simp [h])]
      simp only [sf_P, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

theorem sf_flip_ne (t x : ℕ) (s : ℕ → Bool) (h : x ≠ t) : AF.flip t s x = s x := by
  simp [AF.flip, h]

theorem sf_flip_self (t : ℕ) (s : ℕ → Bool) : AF.flip t s t = !s t := by simp [AF.flip]

theorem sf_flip_flip (t : ℕ) (s : ℕ → Bool) : AF.flip t (AF.flip t s) = s := by
  funext x
  by_cases h : x = t
  · subst h; simp [AF.flip]
  · simp [AF.flip, h]

theorem sf_run_cnot (c t : ℕ) (h : c ≠ t) (s : ℕ → Bool) :
    KickForm.run [KOp.cnot c t] s = ((if s c then AF.flip t s else s), 0) := by
  rw [sf_run_single]; by_cases hs : s c <;> simp [sf_stp, stepOn, h, hs]

theorem sf_run_tof (a b t : ℕ) (h1 : a ≠ b) (h2 : a ≠ t) (h3 : b ≠ t) (s : ℕ → Bool) :
    KickForm.run [KOp.tof a b t] s = ((if s a && s b then AF.flip t s else s), 0) := by
  rw [sf_run_single]
  by_cases ha : s a <;> by_cases hb : s b <;> simp [sf_stp, stepOn, h1, h2, h3, ha, hb]

theorem sf_block_empty (cfg : Cfg) (ctrl : Option ℕ) (b : ℕ) (regs : List Part) (A : Acc)
    (h : (regs.filter (·.1 ≠ [])).isEmpty = true) : block cfg ctrl b regs A = ([], A) := by
  unfold block; dsimp only; rw [ite_eq_left h]

theorem sf_block_none (cfg : Cfg) (b : ℕ) (regs : List Part) (A : Acc)
    (h : ¬ (regs.filter (·.1 ≠ [])).isEmpty = true) :
    block cfg none b regs A =
      ((ublock cfg b (regs.filter (·.1 ≠ [])) A.acc).1,
        { A with acc := (ublock cfg b (regs.filter (·.1 ≠ [])) A.acc).2 }) := by
  unfold block; dsimp only; rw [ite_eq_right h]

theorem sf_block_and (cfg : Cfg) (c b : ℕ) (regs : List Part) (A : Acc)
    (h : ¬ (regs.filter (·.1 ≠ [])).isEmpty = true) (hand : cfg.ctlAnd = true) :
    block cfg (some c) b regs A =
      ([KOp.tof c b cfg.t] ++ (ublock cfg cfg.t (regs.filter (·.1 ≠ [])) A.acc).1 ++ [KOp.tof c b cfg.t],
        { A with acc := (ublock cfg cfg.t (regs.filter (·.1 ≠ [])) A.acc).2 }) := by
  unfold block; dsimp only; rw [ite_eq_right h, ite_eq_left hand]

theorem sf_block_cnot (cfg : Cfg) (c b : ℕ) (regs : List Part) (A : Acc)
    (h : ¬ (regs.filter (·.1 ≠ [])).isEmpty = true) (hand : ¬ cfg.ctlAnd = true) :
    block cfg (some c) b regs A =
      ((ublock cfg b ((regs.filter (·.1 ≠ [])).map fun R => (R.1, R.2.1, R.2.2 / 2)) A.acc).1 ++ [KOp.cnot c b] ++
        (ublock cfg b ((regs.filter (·.1 ≠ [])).map fun R => (R.1, R.2.1, -R.2.2 / 2))
          (ublock cfg b ((regs.filter (·.1 ≠ [])).map fun R => (R.1, R.2.1, R.2.2 / 2)) A.acc).2).1 ++ [KOp.cnot c b],
        { acc := (ublock cfg b ((regs.filter (·.1 ≠ [])).map fun R => (R.1, R.2.1, -R.2.2 / 2))
            (ublock cfg b ((regs.filter (·.1 ≠ [])).map fun R => (R.1, R.2.1, R.2.2 / 2)) A.acc).2).2,
          cacc := (regs.filter (·.1 ≠ [])).foldl (fun d R => addAcc d R.1 R.2.1 (R.2.2 / 2)) A.cacc }) := by
  unfold block; dsimp only; rw [ite_eq_right h, ite_eq_right hand]

theorem sf_foldAcc_key (g : Part → ℚ) : ∀ (regs acc : List Part), sf_KeyND acc →
    sf_KeyND (regs.foldl (fun d R => addAcc d R.1 R.2.1 (g R)) acc) := by
  intro regs
  induction regs with
  | nil => intro acc h; simpa using h
  | cons R regs ih => intro acc h; exact ih _ (sf_addAcc_keys _ _ _ _ h)

theorem sf_foldAcc_mem (g : Part → ℚ) : ∀ (regs acc : List Part) (d : Part),
    d ∈ regs.foldl (fun d R => addAcc d R.1 R.2.1 (g R)) acc →
    (∃ e0 ∈ acc, d.1 = e0.1 ∧ d.2.1 = e0.2.1) ∨ (∃ R ∈ regs, d.1 = R.1 ∧ d.2.1 = R.2.1) := by
  intro regs
  induction regs with
  | nil => intro acc d h; exact Or.inl ⟨d, by simpa using h, rfl, rfl⟩
  | cons R regs ih =>
    intro acc d h
    simp only [List.foldl_cons] at h
    rcases ih _ d h with ⟨e0, he0, h1, h2⟩ | ⟨R', hR', h1, h2⟩
    · rcases sf_addAcc_mem acc R.1 R.2.1 (g R) e0 he0 with ⟨e1, he1, h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨e1, he1, h1.trans h3, h2.trans h4⟩
      · exact Or.inr ⟨R, List.mem_cons_self, h1.trans h3, h2.trans h4⟩
    · exact Or.inr ⟨R', List.mem_cons_of_mem _ hR', h1, h2⟩

theorem sf_ublock_keys (cfg : Cfg) (b : ℕ) (regs acc : List Part) (h : sf_KeyND acc) :
    sf_KeyND (ublock cfg b regs acc).2 := by
  rw [sf_ublock_acc]; exact sf_foldAcc_key (fun R => R.2.2 / 2) regs acc h

theorem sf_ublock_mem (cfg : Cfg) (b : ℕ) (regs acc : List Part) (d : Part)
    (h : d ∈ (ublock cfg b regs acc).2) :
    (∃ e0 ∈ acc, d.1 = e0.1 ∧ d.2.1 = e0.2.1) ∨ (∃ R ∈ regs, d.1 = R.1 ∧ d.2.1 = R.2.1) := by
  rw [sf_ublock_acc] at h; exact sf_foldAcc_mem (fun R => R.2.2 / 2) regs acc d h

/-- Invariants of one block: keys stay distinct, and every new/old entry has an old or block origin. -/
theorem sf_block_inv (cfg : Cfg) (ctrl : Option ℕ) (b : ℕ) (regs : List Part) (A : Acc)
    (hkey : sf_KeyND A.acc ∧ sf_KeyND A.cacc) :
    sf_KeyND (block cfg ctrl b regs A).2.acc ∧ sf_KeyND (block cfg ctrl b regs A).2.cacc ∧
    ∀ d ∈ (block cfg ctrl b regs A).2.acc ++ (block cfg ctrl b regs A).2.cacc,
      (∃ e0 ∈ A.acc ++ A.cacc, d.1 = e0.1 ∧ d.2.1 = e0.2.1) ∨
      (∃ R ∈ regs, R.1 ≠ [] ∧ d.1 = R.1 ∧ d.2.1 = R.2.1) := by
  have hf : ∀ R ∈ regs.filter (·.1 ≠ []), R ∈ regs ∧ R.1 ≠ [] := by
    intro R hR; simpa [List.mem_filter] using hR
  by_cases hE : (regs.filter (·.1 ≠ [])).isEmpty = true
  · rw [sf_block_empty cfg ctrl b regs A hE]
    refine ⟨hkey.1, hkey.2, fun d hd => Or.inl ⟨d, hd, rfl, rfl⟩⟩
  · rcases ctrl with _ | c
    · rw [sf_block_none cfg b regs A hE]
      refine ⟨sf_ublock_keys _ _ _ _ hkey.1, hkey.2, fun d hd => ?_⟩
      simp only [List.mem_append] at hd
      rcases hd with hd | hd
      · rcases sf_ublock_mem _ _ _ _ _ hd with ⟨e0, h0, h1, h2⟩ | ⟨R, hR, h1, h2⟩
        · exact Or.inl ⟨e0, List.mem_append_left _ h0, h1, h2⟩
        · exact Or.inr ⟨R, (hf R hR).1, (hf R hR).2, h1, h2⟩
      · exact Or.inl ⟨d, List.mem_append_right _ hd, rfl, rfl⟩
    · by_cases hand : cfg.ctlAnd = true
      · rw [sf_block_and cfg c b regs A hE hand]
        refine ⟨sf_ublock_keys _ _ _ _ hkey.1, hkey.2, fun d hd => ?_⟩
        simp only [List.mem_append] at hd
        rcases hd with hd | hd
        · rcases sf_ublock_mem _ _ _ _ _ hd with ⟨e0, h0, h1, h2⟩ | ⟨R, hR, h1, h2⟩
          · exact Or.inl ⟨e0, List.mem_append_left _ h0, h1, h2⟩
          · exact Or.inr ⟨R, (hf R hR).1, (hf R hR).2, h1, h2⟩
        · exact Or.inl ⟨d, List.mem_append_right _ hd, rfl, rfl⟩
      · rw [sf_block_cnot cfg c b regs A hE hand]
        refine ⟨sf_ublock_keys _ _ _ _ (sf_ublock_keys _ _ _ _ hkey.1),
          sf_foldAcc_key (fun R => R.2.2 / 2) _ _ hkey.2, fun d hd => ?_⟩
        simp only [List.mem_append] at hd
        rcases hd with hd | hd
        · rcases sf_ublock_mem _ _ _ _ _ hd with ⟨e0, h0, h1, h2⟩ | ⟨R, hR, h1, h2⟩
          · rcases sf_ublock_mem _ _ _ _ _ h0 with ⟨e1, h3, h4, h5⟩ | ⟨R, hR, h4, h5⟩
            · exact Or.inl ⟨e1, List.mem_append_left _ h3, h1.trans h4, h2.trans h5⟩
            · obtain ⟨R0, hR0, rfl⟩ := List.mem_map.1 hR
              exact Or.inr ⟨R0, (hf R0 hR0).1, (hf R0 hR0).2, h1.trans h4, h2.trans h5⟩
          · obtain ⟨R0, hR0, rfl⟩ := List.mem_map.1 hR
            exact Or.inr ⟨R0, (hf R0 hR0).1, (hf R0 hR0).2, h1, h2⟩
        · rcases sf_foldAcc_mem (fun R => R.2.2 / 2) _ _ d hd with ⟨e0, h0, h1, h2⟩ | ⟨R, hR, h1, h2⟩
          · exact Or.inl ⟨e0, List.mem_append_right _ h0, h1, h2⟩
          · exact Or.inr ⟨R, (hf R hR).1, (hf R hR).2, h1, h2⟩

theorem sf_P_half (F : List Part) (s : ℕ → Bool) :
    sf_P (F.map fun R => (R.1, R.2.1, R.2.2 / 2)) s = sf_P F s / 2 := by
  induction F with
  | nil => simp [sf_P]
  | cons R F ih =>
    simp only [sf_P, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem sf_P_neghalf (F : List Part) (s : ℕ → Bool) :
    sf_P (F.map fun R => (R.1, R.2.1, -R.2.2 / 2)) s = -(sf_P F s) / 2 := by
  induction F with
  | nil => simp [sf_P]
  | cons R F ih =>
    simp only [sf_P, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

/-- B4a: one realised block: bits restored (the transient included), phase
`sdCtrl · [b] · P − (Pend' − Pend)`. (Added hypothesis: `A`'s accumulators have distinct keys.) -/
theorem sf_block_run (cfg : Cfg) (ctrl : Option ℕ) (b : ℕ) (regs : List Part) (A : Acc)
    (hreg : ∀ R ∈ regs, R.1.Nodup ∧ b ∉ R.1)
    (hc : ∀ c, ctrl = some c → c ≠ b ∧ (∀ R ∈ regs, c ∉ R.1) ∧
      (cfg.ctlAnd = true → cfg.t ≠ b ∧ c ≠ cfg.t ∧ (∀ R ∈ regs, cfg.t ∉ R.1)))
    (hcons : ∀ R ∈ regs, ∀ R' ∈ regs, R.1 = R'.1 → R.2.1 = R'.2.1)
    (hcons' : ∀ R ∈ regs, ∀ d ∈ A.acc ++ A.cacc, d.1 = R.1 → d.2.1 = R.2.1)
    (_hAcons : ∀ d ∈ A.acc ++ A.cacc, ∀ d' ∈ A.acc ++ A.cacc, d.1 = d'.1 → d.2.1 = d'.2.1)
    (hkey : sf_KeyND A.acc ∧ sf_KeyND A.cacc)
    (s : ℕ → Bool) (ht : ctrl.isSome → cfg.ctlAnd = true → s cfg.t = false) :
    KickForm.run (block cfg ctrl b regs A).1 s =
      (s, sdCtrl ctrl s * (if s b then 1 else 0) * (regs.map fun R => R.2.2 * (sf_valZ R.1 R.2.1 s : ℚ)).sum
        - (sf_Pend ctrl (block cfg ctrl b regs A).2 s - sf_Pend ctrl A s)) := by
  have hf : ∀ R ∈ regs.filter (·.1 ≠ []), R ∈ regs ∧ R.1 ≠ [] := by
    intro R hR; simpa [List.mem_filter] using hR
  have hP : sf_P (regs.filter (·.1 ≠ [])) s = sf_P regs s := sf_P_filter regs s
  change _ = (s, sdCtrl ctrl s * (if s b then 1 else 0) * sf_P regs s - _)
  by_cases hE : (regs.filter (·.1 ≠ [])).isEmpty = true
  · rw [sf_block_empty cfg ctrl b regs A hE]
    have : regs.filter (·.1 ≠ []) = [] := List.isEmpty_iff.1 hE
    rw [this] at hP
    simp only [sf_P, List.map_nil, List.sum_nil] at hP
    have h0 : sf_P regs s = 0 := hP.symm
    rw [h0]
    simp [sf_run_nil]
  · have hreg' : ∀ R ∈ regs.filter (·.1 ≠ []), R.1 ≠ [] ∧ R.1.Nodup ∧ b ∉ R.1 :=
      fun R hR => ⟨(hf R hR).2, (hreg R (hf R hR).1).1, (hreg R (hf R hR).1).2⟩
    have hcons1 : ∀ R ∈ regs.filter (·.1 ≠ []), ∀ R' ∈ regs.filter (·.1 ≠ []), R.1 = R'.1 → R.2.1 = R'.2.1 :=
      fun R hR R' hR' => hcons R (hf R hR).1 R' (hf R' hR').1
    have hcons1' : ∀ R ∈ regs.filter (·.1 ≠ []), ∀ d ∈ A.acc, d.1 = R.1 → d.2.1 = R.2.1 :=
      fun R hR d hd => hcons' R (hf R hR).1 d (List.mem_append_left _ hd)
    rcases ctrl with _ | c
    · rw [sf_block_none cfg b regs A hE]
      obtain ⟨h1, h2⟩ := sf_ublock_run cfg b _ A.acc hreg' hcons1 hcons1' hkey.1 s
      have hPl : (List.map (fun R => R.2.2 * (sf_valZ R.1 R.2.1 s : ℚ)) (regs.filter (·.1 ≠ []))).sum =
          sf_P regs s := hP
      rw [h1]
      refine Prod.ext rfl ?_
      simp only [sf_Pend, sdCtrl]
      rw [h2, hPl]
      ring
    · obtain ⟨hcb, hcQ, hct⟩ := hc c rfl
      by_cases hand : cfg.ctlAnd = true
      · obtain ⟨htb, hct', htQ⟩ := hct hand
        have hst : s cfg.t = false := ht rfl hand
        rw [sf_block_and cfg c b regs A hE hand]
        generalize hFdef : regs.filter (·.1 ≠ []) = F at *
        generalize htdef : cfg.t = t at *
        obtain ⟨s1, hs1def⟩ : ∃ s1 : ℕ → Bool, s1 = if s c && s b then AF.flip t s else s := ⟨_, rfl⟩
        have hs1ne : ∀ x, x ≠ t → s1 x = s x := by
          intro x hx; rw [hs1def]; by_cases h : s c && s b <;> simp [h, sf_flip_ne t x s hx]
        have hs1t : s1 t = (s c && s b) := by
          rw [hs1def]
          by_cases h : s c && s b
          · simp [h, sf_flip_self, hst]
          · simp [h, hst]
        have hs1c : s1 c = s c := hs1ne c hct'
        have hs1b : s1 b = s b := hs1ne b (Ne.symm htb)
        have hreg'' : ∀ R ∈ F, R.1 ≠ [] ∧ R.1.Nodup ∧ t ∉ R.1 :=
          fun R hR => ⟨(hf R hR).2, (hreg R (hf R hR).1).1, htQ R (hf R hR).1⟩
        obtain ⟨h1, -⟩ := sf_ublock_run cfg t F A.acc hreg'' hcons1 hcons1' hkey.1 s1
        obtain ⟨-, h2⟩ := sf_ublock_run cfg t F A.acc hreg'' hcons1 hcons1' hkey.1 s
        have hPs1 : sf_P F s1 = sf_P F s :=
          sf_P_congr _ _ _ (fun R hR q hq => hs1ne q (fun e => htQ R (hf R hR).1 (e ▸ hq)))
        have h1' : KickForm.run (ublock cfg t F A.acc).1 s1 =
            (s1, (if s1 t then 1 else 0) * sf_P F s1 - sf_P F s1 / 2) := h1
        rw [hPs1] at h1'
        have h2' : sf_pend (ublock cfg t F A.acc).2 s = sf_pend A.acc s + sf_P F s / 2 := h2
        have hs3 : (if s1 c && s1 b then AF.flip t s1 else s1) = s := by
          rw [hs1c, hs1b]
          by_cases h : s c && s b
          · rw [hs1def]; simp only [h, ite_true]; exact sf_flip_flip t s
          · rw [hs1def]; simp only [h]; simp
        have hA1 : KickForm.run [KOp.tof c b t] s = (s1, 0) := by
          rw [sf_run_tof c b t hcb hct' htb.symm s, hs1def]
        have hA3 : KickForm.run [KOp.tof c b t] s1 = (s, 0) := by
          rw [sf_run_tof c b t hcb hct' htb.symm s1, hs3]
        simp only [sf_run_append, hA1, h1', hA3]
        refine Prod.ext rfl ?_
        simp only [sf_Pend, sdCtrl]
        rw [h2', hs1t, ← hP]
        by_cases hc1 : s c <;> by_cases hb1 : s b <;> simp [hc1, hb1]
      · rw [sf_block_cnot cfg c b regs A hE hand]
        generalize hFdef : regs.filter (·.1 ≠ []) = F at *
        have hreg2 : ∀ R ∈ F.map (fun R => (R.1, R.2.1, R.2.2 / 2)), R.1 ≠ [] ∧ R.1.Nodup ∧ b ∉ R.1 := by
          intro R hR; obtain ⟨R0, h0, rfl⟩ := List.mem_map.1 hR; exact hreg' R0 h0
        have hreg3 : ∀ R ∈ F.map (fun R => (R.1, R.2.1, -R.2.2 / 2)), R.1 ≠ [] ∧ R.1.Nodup ∧ b ∉ R.1 := by
          intro R hR; obtain ⟨R0, h0, rfl⟩ := List.mem_map.1 hR; exact hreg' R0 h0
        have hcons2 : ∀ R ∈ F.map (fun R => (R.1, R.2.1, R.2.2 / 2)),
            ∀ R' ∈ F.map (fun R => (R.1, R.2.1, R.2.2 / 2)), R.1 = R'.1 → R.2.1 = R'.2.1 := by
          intro R hR R' hR'
          obtain ⟨R0, h0, rfl⟩ := List.mem_map.1 hR; obtain ⟨R1, h1, rfl⟩ := List.mem_map.1 hR'
          exact hcons1 R0 h0 R1 h1
        have hcons3 : ∀ R ∈ F.map (fun R => (R.1, R.2.1, -R.2.2 / 2)),
            ∀ R' ∈ F.map (fun R => (R.1, R.2.1, -R.2.2 / 2)), R.1 = R'.1 → R.2.1 = R'.2.1 := by
          intro R hR R' hR'
          obtain ⟨R0, h0, rfl⟩ := List.mem_map.1 hR; obtain ⟨R1, h1, rfl⟩ := List.mem_map.1 hR'
          exact hcons1 R0 h0 R1 h1
        have hcons2' : ∀ R ∈ F.map (fun R => (R.1, R.2.1, R.2.2 / 2)), ∀ d ∈ A.acc, d.1 = R.1 → d.2.1 = R.2.1 := by
          intro R hR d hd; obtain ⟨R0, h0, rfl⟩ := List.mem_map.1 hR; exact hcons1' R0 h0 d hd
        obtain ⟨h1, h1p⟩ := sf_ublock_run cfg b _ A.acc hreg2 hcons2 hcons2' hkey.1 s
        have hk1 := sf_ublock_keys cfg b (F.map fun R => (R.1, R.2.1, R.2.2 / 2)) A.acc hkey.1
        have hcons3' : ∀ R ∈ F.map (fun R => (R.1, R.2.1, -R.2.2 / 2)),
            ∀ d ∈ (ublock cfg b (F.map fun R => (R.1, R.2.1, R.2.2 / 2)) A.acc).2, d.1 = R.1 → d.2.1 = R.2.1 := by
          intro R hR d hd hdR
          obtain ⟨R0, h0, rfl⟩ := List.mem_map.1 hR
          rcases sf_ublock_mem _ _ _ _ _ hd with ⟨e0, he0, h1', h2'⟩ | ⟨R1, hR1, h1', h2'⟩
          · rw [h2']; exact hcons1' R0 h0 e0 he0 (h1'.symm.trans hdR)
          · obtain ⟨R2, h2, rfl⟩ := List.mem_map.1 hR1
            rw [h2']; exact hcons1 R2 h2 R0 h0 (h1'.symm.trans hdR)
        obtain ⟨s', hs'def⟩ : ∃ s' : ℕ → Bool, s' = if s c then AF.flip b s else s := ⟨_, rfl⟩
        have hs'ne : ∀ x, x ≠ b → s' x = s x := by
          intro x hx; rw [hs'def]; by_cases h : s c <;> simp [h, sf_flip_ne b x s hx]
        have hs'b : s' b = xor (s c) (s b) := by
          rw [hs'def]; by_cases h : s c <;> simp [h, sf_flip_self]
        have hs'c : s' c = s c := hs'ne c hcb
        obtain ⟨h2, -⟩ := sf_ublock_run cfg b _ _ hreg3 hcons3 hcons3' hk1 s'
        obtain ⟨-, h2p⟩ := sf_ublock_run cfg b _ _ hreg3 hcons3 hcons3' hk1 s
        have hP3 : sf_P (F.map fun R => (R.1, R.2.1, -R.2.2 / 2)) s' = -(sf_P F s) / 2 := by
          rw [sf_P_congr _ s s' (fun R hR q hq => by
            obtain ⟨R0, h0, rfl⟩ := List.mem_map.1 hR
            exact hs'ne q (fun e => (hreg' R0 h0).2.2 (e ▸ hq))), sf_P_neghalf]
        have h1' : KickForm.run (ublock cfg b (F.map fun R => (R.1, R.2.1, R.2.2 / 2)) A.acc).1 s =
            (s, (if s b then 1 else 0) * (sf_P F s / 2) - (sf_P F s / 2) / 2) := by
          rw [← sf_P_half]; exact h1
        have h2' : KickForm.run (ublock cfg b (F.map fun R => (R.1, R.2.1, -R.2.2 / 2))
            (ublock cfg b (F.map fun R => (R.1, R.2.1, R.2.2 / 2)) A.acc).2).1 s' =
            (s', (if s' b then 1 else 0) * (-(sf_P F s) / 2) - (-(sf_P F s) / 2) / 2) := by
          rw [← hP3]; exact h2
        have hp1 : sf_pend (ublock cfg b (F.map fun R => (R.1, R.2.1, R.2.2 / 2)) A.acc).2 s =
            sf_pend A.acc s + (sf_P F s / 2) / 2 := by
          have := h1p
          change _ = sf_pend A.acc s + sf_P (F.map fun R => (R.1, R.2.1, R.2.2 / 2)) s / 2 at this
          rw [this, sf_P_half]
        have hp2 : sf_pend (ublock cfg b (F.map fun R => (R.1, R.2.1, -R.2.2 / 2))
            (ublock cfg b (F.map fun R => (R.1, R.2.1, R.2.2 / 2)) A.acc).2).2 s =
            sf_pend A.acc s := by
          have := h2p
          change _ = _ + sf_P (F.map fun R => (R.1, R.2.1, -R.2.2 / 2)) s / 2 at this
          rw [this, sf_P_neghalf, hp1]
          ring
        have hcacc : sf_pend (F.foldl (fun d R => addAcc d R.1 R.2.1 (R.2.2 / 2)) A.cacc) s =
            sf_pend A.cacc s + sf_P F s / 2 := by
          have := (sf_foldAcc (fun R => R.2.2 / 2) s F A.cacc hkey.2 hcons1
            (fun R hR d hd => hcons' R (hf R hR).1 d (List.mem_append_right _ hd))).2
          rw [this]
          have h3 := sf_half_sum F (fun R => (sf_valZ R.1 R.2.1 s : ℚ))
          change _ + (F.map fun R => R.2.2 / 2 * (sf_valZ R.1 R.2.1 s : ℚ)).sum = _
          rw [h3]; rfl
        have hA1 : KickForm.run [KOp.cnot c b] s = (s', 0) := by
          rw [sf_run_cnot c b hcb s, hs'def]
        have hA2 : KickForm.run [KOp.cnot c b] s' = (s, 0) := by
          rw [sf_run_cnot c b hcb s', hs'c]
          by_cases h : s c
          · rw [ite_eq_left h, hs'def, ite_eq_left h]; exact congrArg (·, (0:ℚ)) (sf_flip_flip b s)
          · rw [ite_eq_right h, hs'def, ite_eq_right h]
        simp only [sf_run_append, h1', hA1, h2', hA2]
        refine Prod.ext rfl ?_
        simp only [sf_Pend, sdCtrl]
        rw [hp2, hcacc, hs'b, ← hP]
        by_cases hc1 : s c <;> by_cases hb1 : s b <;> simp [hc1, hb1] <;> ring

theorem sf_flush_regs (cfg : Cfg) (s : ℕ → Bool) : ∀ l : List Part,
    KickForm.run (l.flatMap fun R => kreg' cfg R.1 R.2.1 R.2.2) s = (s, sf_pend l s) := by
  intro l
  induction l with
  | nil => simp [sf_run_nil, sf_pend]
  | cons R l ih =>
    simp only [List.flatMap_cons]
    rw [sf_run_append, sf_kreg'_run, ih, sf_pend_cons]

/-- B4b: the flush kicks exactly the pending value. (Added hypothesis: `A.acc` has distinct keys.) -/
theorem sf_flush_run (cfg : Cfg) (ctrl : Option ℕ) (A : Acc)
    (hnd : ∀ d ∈ A.acc ++ A.cacc, d.1.Nodup)
    (hc : ∀ c, ctrl = some c → ∀ d ∈ A.acc ++ A.cacc, c ∉ d.1)
    (hAcons : ∀ d ∈ A.acc ++ A.cacc, ∀ d' ∈ A.acc ++ A.cacc, d.1 = d'.1 → d.2.1 = d'.2.1)
    (hne : ∀ d ∈ A.acc ++ A.cacc, d.1 ≠ []) (hkey : sf_KeyND A.acc) (s : ℕ → Bool) :
    KickForm.run (flush cfg ctrl A) s = (s, sf_Pend ctrl A s) := by
  rcases ctrl with _ | c
  · have : flush cfg none A = A.acc.flatMap fun R => kreg' cfg R.1 R.2.1 R.2.2 := by simp [flush]
    rw [this, sf_flush_regs]
    simp [sf_Pend]
  · rcases hcc : A.cacc with _ | ⟨x, xs⟩
    · have : flush cfg (some c) A = A.acc.flatMap fun R => kreg' cfg R.1 R.2.1 R.2.2 := by simp [flush, hcc]
      rw [this, sf_flush_regs]
      simp [sf_Pend, hcc, sf_pend]
    · have : flush cfg (some c) A = (ublock cfg c A.cacc A.acc).1 ++
          (ublock cfg c A.cacc A.acc).2.flatMap fun R => kreg' cfg R.1 R.2.1 R.2.2 := by
        simp [flush, hcc]
      rw [this, sf_run_append]
      have hreg : ∀ R ∈ A.cacc, R.1 ≠ [] ∧ R.1.Nodup ∧ c ∉ R.1 := fun R hR =>
        ⟨hne R (List.mem_append_right _ hR), hnd R (List.mem_append_right _ hR),
          hc c rfl R (List.mem_append_right _ hR)⟩
      obtain ⟨h1, h2⟩ := sf_ublock_run cfg c A.cacc A.acc hreg
        (fun R hR R' hR' => hAcons R (List.mem_append_right _ hR) R' (List.mem_append_right _ hR'))
        (fun R hR d hd => hAcons d (List.mem_append_left _ hd) R (List.mem_append_right _ hR))
        hkey s
      rw [h1, sf_flush_regs, h2]
      refine Prod.ext rfl ?_
      simp only [sf_Pend]
      change _ = sf_pend A.acc s + (if s c then sf_P A.cacc s else 0)
      have : sf_P A.cacc s = (A.cacc.map fun R => R.2.2 * (sf_valZ R.1 R.2.1 s : ℚ)).sum := rfl
      rw [← this]
      by_cases hs : s c <;> simp [hs]; ring

/-! ## B5: the segment (frame) lemma -/

/-- Invariants of an accumulator state inside a segment with frame `F`. -/
def sf_AccInv (ctrl : Option ℕ) (F : List ℕ) (A : Acc) : Prop :=
  (∀ d ∈ A.acc ++ A.cacc, (∀ q ∈ d.1, q ∈ F) ∧ d.1.Nodup ∧ d.1 ≠ []) ∧
  (∀ c, ctrl = some c → ∀ d ∈ A.acc ++ A.cacc, c ∉ d.1) ∧
  sf_KeyND A.acc ∧ sf_KeyND A.cacc ∧
  (∀ d ∈ A.acc ++ A.cacc, ∀ d' ∈ A.acc ++ A.cacc, d.1 = d'.1 → d.2.1 = d'.2.1)

def sf_evRegs : Ev → List Part
  | .blk _ regs => regs
  | _ => []

theorem sf_realiseStep_ops (cfg : Cfg) (ctrl : Option ℕ) (ops0 : List KOp) (A : Acc) (e : Ev) :
    sf_realiseStep cfg ctrl (ops0, A) e =
      (ops0 ++ (sf_realiseStep cfg ctrl ([], A) e).1, (sf_realiseStep cfg ctrl ([], A) e).2) := by
  cases e with
  | op o => cases o <;> simp [sf_realiseStep]
  | blk b regs => simp [sf_realiseStep]
  | fl => simp [sf_realiseStep]

theorem sf_realiseFrom_ops (cfg : Cfg) (ctrl : Option ℕ) (evs : List Ev) :
    ∀ st : List KOp × Acc, sf_realiseFrom cfg ctrl evs st =
      (st.1 ++ (sf_realiseFrom cfg ctrl evs ([], st.2)).1, (sf_realiseFrom cfg ctrl evs ([], st.2)).2) := by
  induction evs with
  | nil => intro st; simp [sf_realiseFrom]
  | cons e es ih =>
    intro st
    have h1 : sf_realiseFrom cfg ctrl (e :: es) st = sf_realiseFrom cfg ctrl es (sf_realiseStep cfg ctrl st e) := rfl
    have h2 : sf_realiseFrom cfg ctrl (e :: es) ([], st.2) =
        sf_realiseFrom cfg ctrl es (sf_realiseStep cfg ctrl ([], st.2) e) := rfl
    rw [h1, h2, ih (sf_realiseStep cfg ctrl st e), ih (sf_realiseStep cfg ctrl ([], st.2) e),
      sf_realiseStep_ops cfg ctrl st.1 st.2 e]
    simp [List.append_assoc]

/-- B6 (first half): `realiseFrom` of a concatenation. -/
theorem sf_realiseFrom_append (cfg : Cfg) (ctrl : Option ℕ) (e₁ e₂ : List Ev) (st : List KOp × Acc) :
    sf_realiseFrom cfg ctrl (e₁ ++ e₂) st = sf_realiseFrom cfg ctrl e₂ (sf_realiseFrom cfg ctrl e₁ st) := by
  unfold sf_realiseFrom; rw [List.foldl_append]

theorem sf_FlagCons_mono {evs evs' : List Ev} (h : ∀ x ∈ evs', x ∈ evs) {A : Acc}
    (hc : sf_FlagCons evs A) : sf_FlagCons evs' A :=
  ⟨fun e he => hc.1 e (h e he), fun e he e' he' => hc.2.1 e (h e he) e' (h e' he'),
    fun e he => hc.2.2.1 e (h e he), hc.2.2.2⟩

theorem sf_op_bits (o : Op)
    (ho : match o with | .tap _ _ _ => False | .ctap _ _ _ _ => False | _ => True) (s : ℕ → Bool)
    (x : ℕ) (hx : x ∉ sf_targets o) : (AF.run (opsGate [o]) s).1 x = s x := by
  cases o with
  | cnot c t =>
    have hx' : x ≠ t := by simpa [sf_targets] using hx
    by_cases h : c = t <;> by_cases hs : s c <;>
      simp [opsGate, Op.gate, AF.run, h, hs, sf_flip_ne t x s hx']
  | tof a b t =>
    have hx' : x ≠ t := by simpa [sf_targets] using hx
    by_cases h : a = b ∨ a = t ∨ b = t <;> by_cases ha : s a <;> by_cases hb : s b <;>
      simp [opsGate, Op.gate, AF.run, h, ha, hb, sf_flip_ne t x s hx']
  | tap _ _ _ => exact ho.elim
  | ctap _ _ _ _ => exact ho.elim
  | child l θ X Z => simp [opsGate, Op.gate, AF.run]
  | cchild l c θ X Z => by_cases hs : s c <;> simp [opsGate, Op.gate, AF.run, hs]

theorem sf_Pend_frame (ctrl : Option ℕ) (A : Acc) (F : List ℕ) (s s' : ℕ → Bool)
    (hA : ∀ d ∈ A.acc ++ A.cacc, ∀ q ∈ d.1, q ∈ F) (h : ∀ q ∈ F, s' q = s q)
    (hc : ∀ c, ctrl = some c → s' c = s c) : sf_Pend ctrl A s' = sf_Pend ctrl A s := by
  have h1 : sf_pend A.acc s' = sf_pend A.acc s :=
    sf_P_congr _ _ _ (fun R hR q hq => h q (hA R (List.mem_append_left _ hR) q hq))
  have h2 : sf_pend A.cacc s' = sf_pend A.cacc s :=
    sf_P_congr _ _ _ (fun R hR q hq => h q (hA R (List.mem_append_right _ hR) q hq))
  unfold sf_Pend
  rw [h1]
  cases ctrl with
  | none => simp
  | some c => simp only [hc c rfl, h2]

/-- The invariants pass through one event. -/
theorem sf_inv_step (cfg : Cfg) (ctrl : Option ℕ) (F : List ℕ) (e : Ev) (es : List Ev) (A A' : Acc)
    (hev : sf_EvOK cfg ctrl F [e])
    (hflag : sf_FlagCons (e :: es) A) (hinv : sf_AccInv ctrl F A)
    (hk : sf_KeyND A'.acc ∧ sf_KeyND A'.cacc)
    (horig : ∀ d ∈ A'.acc ++ A'.cacc,
      (∃ e0 ∈ A.acc ++ A.cacc, d.1 = e0.1 ∧ d.2.1 = e0.2.1) ∨
      (∃ R ∈ sf_evRegs e, R.1 ≠ [] ∧ d.1 = R.1 ∧ d.2.1 = R.2.1)) :
    sf_FlagCons es A' ∧ sf_AccInv ctrl F A' := by
  have hRF : ∀ R ∈ sf_evRegs e, (∀ q ∈ R.1, q ∈ F) ∧ R.1.Nodup ∧ (∀ c, ctrl = some c → c ∉ R.1) := by
    intro R hR
    cases e with
    | op o => simp [sf_evRegs] at hR
    | fl => simp [sf_evRegs] at hR
    | blk b regs =>
      have h := hev (Ev.blk b regs) (List.mem_singleton_self _)
      obtain ⟨hbF, hregs, hcc⟩ := h
      exact ⟨(hregs R hR).1, (hregs R hR).2, fun c hc hcm => (hcc c hc).1 ((hregs R hR).1 c hcm)⟩
  have hf1 : ∀ R ∈ sf_evRegs e, ∀ R' ∈ sf_evRegs e, R.1 = R'.1 → R.2.1 = R'.2.1 := by
    intro R hR R' hR'
    cases e with
    | op o => simp [sf_evRegs] at hR
    | fl => simp [sf_evRegs] at hR
    | blk b regs => exact hflag.1 (Ev.blk b regs) List.mem_cons_self b regs rfl R hR R' hR'
  have hf3 : ∀ R ∈ sf_evRegs e, ∀ d ∈ A.acc ++ A.cacc, d.1 = R.1 → d.2.1 = R.2.1 := by
    intro R hR
    cases e with
    | op o => simp [sf_evRegs] at hR
    | fl => simp [sf_evRegs] at hR
    | blk b regs => exact hflag.2.2.1 (Ev.blk b regs) List.mem_cons_self b regs rfl R hR
  have hf2 : ∀ e' ∈ es, ∀ b' regs', e' = Ev.blk b' regs' → ∀ R ∈ sf_evRegs e, ∀ R' ∈ regs',
      R.1 = R'.1 → R.2.1 = R'.2.1 := by
    intro e' he' b' regs' he'eq R hR
    cases e with
    | op o => simp [sf_evRegs] at hR
    | fl => simp [sf_evRegs] at hR
    | blk b regs =>
      exact hflag.2.1 (Ev.blk b regs) List.mem_cons_self e' (List.mem_cons_of_mem _ he') b regs b' regs' rfl
        he'eq R hR
  refine ⟨⟨fun e' he' => hflag.1 e' (List.mem_cons_of_mem _ he'),
    fun e' he' e'' he'' => hflag.2.1 e' (List.mem_cons_of_mem _ he') e'' (List.mem_cons_of_mem _ he''),
    ?_, ?_⟩, ?_, ?_, hk.1, hk.2, ?_⟩
  · intro e' he' b' regs' he'eq R hR d hd hdR
    rcases horig d hd with ⟨e0, he0, h1, h2⟩ | ⟨R0, hR0, hne, h1, h2⟩
    · rw [h2]
      exact hflag.2.2.1 e' (List.mem_cons_of_mem _ he') b' regs' he'eq R hR e0 he0 (h1.symm.trans hdR)
    · rw [h2]
      exact hf2 e' he' b' regs' he'eq R0 hR0 R hR (h1.symm.trans hdR)
  · intro d hd d' hd' hdd
    rcases horig d hd with ⟨e0, he0, h1, h2⟩ | ⟨R0, hR0, hne, h1, h2⟩ <;>
    rcases horig d' hd' with ⟨e1, he1, h1', h2'⟩ | ⟨R1, hR1, hne', h1', h2'⟩
    · rw [h2, h2']; exact hinv.2.2.2.2 e0 he0 e1 he1 (h1.symm.trans (hdd.trans h1'))
    · rw [h2, h2']; exact hf3 R1 hR1 e0 he0 (h1.symm.trans (hdd.trans h1'))
    · rw [h2, h2']; exact (hf3 R0 hR0 e1 he1 (h1'.symm.trans (hdd.symm.trans h1))).symm
    · rw [h2, h2']; exact hf1 R0 hR0 R1 hR1 (h1.symm.trans (hdd.trans h1'))
  · intro d hd
    rcases horig d hd with ⟨e0, he0, h1, h2⟩ | ⟨R0, hR0, hne, h1, h2⟩
    · rw [h1]; exact hinv.1 e0 he0
    · rw [h1]; exact ⟨(hRF R0 hR0).1, (hRF R0 hR0).2.1, hne⟩
  · intro c hc d hd
    rcases horig d hd with ⟨e0, he0, h1, h2⟩ | ⟨R0, hR0, hne, h1, h2⟩
    · rw [h1]; exact hinv.2.1 c hc e0 he0
    · rw [h1]; exact (hRF R0 hR0).2.2 c hc
  · intro d hd d' hd' hdd
    rcases horig d hd with ⟨e0, he0, h1, h2⟩ | ⟨R0, hR0, hne, h1, h2⟩ <;>
    rcases horig d' hd' with ⟨e1, he1, h1', h2'⟩ | ⟨R1, hR1, hne', h1', h2'⟩
    · rw [h2, h2']; exact hinv.2.2.2.2 e0 he0 e1 he1 (h1.symm.trans (hdd.trans h1'))
    · rw [h2, h2']; exact hf3 R1 hR1 e0 he0 (h1.symm.trans (hdd.trans h1'))
    · rw [h2, h2']; exact (hf3 R0 hR0 e1 he1 (h1'.symm.trans (hdd.symm.trans h1))).symm
    · rw [h2, h2']; exact hf1 R0 hR0 R1 hR1 (h1.symm.trans (hdd.trans h1'))

def sf_noTap : Op → Prop
  | .tap _ _ _ => False
  | .ctap _ _ _ _ => False
  | _ => True

theorem sf_noTap_iff (o : Op) :
    (match o with | .tap _ _ _ => False | .ctap _ _ _ _ => False | _ => True) ↔ sf_noTap o := by
  cases o <;> simp [sf_noTap]

theorem sf_op_ok (cfg : Cfg) (ctrl : Option ℕ) (F : List ℕ) (o : Op)
    (h : sf_EvOK cfg ctrl F [Ev.op o]) :
    sf_noTap o ∧
    (∀ t ∈ sf_targets o, t ∉ F) ∧
    (ctrl.isSome → cfg.ctlAnd = true → ∀ t ∈ sf_targets o, t ≠ cfg.t) ∧
    (∀ c, ctrl = some c → ∀ t ∈ sf_targets o, t ≠ c) := by
  have h' := h (Ev.op o) (List.mem_singleton_self _)
  cases o with
  | cnot c t => obtain ⟨h1, h2, h3⟩ := h'; exact ⟨by simp [sf_noTap], by simpa [sf_targets] using h1, h2, h3⟩
  | tof a b t => obtain ⟨h1, h2, h3⟩ := h'; exact ⟨by simp [sf_noTap], by simpa [sf_targets] using h1, h2, h3⟩
  | tap _ _ _ => exact (h'.1 : False).elim
  | ctap _ _ _ _ => exact (h'.1 : False).elim
  | child l θ X Z => obtain ⟨h1, h2, h3⟩ := h'; exact ⟨by simp [sf_noTap], by simp [sf_targets], h2, h3⟩
  | cchild l c θ X Z => obtain ⟨h1, h2, h3⟩ := h'; exact ⟨by simp [sf_noTap], by simp [sf_targets], h2, h3⟩

theorem sf_step_spec (cfg : Cfg) (ctrl : Option ℕ) (F : List ℕ) (e : Ev) (es : List Ev) (A : Acc)
    (s : ℕ → Bool)
    (hev : sf_EvOK cfg ctrl F [e]) (hflag : sf_FlagCons (e :: es) A) (hinv : sf_AccInv ctrl F A)
    (ht : ctrl.isSome → cfg.ctlAnd = true → s cfg.t = false) :
    KickForm.run (sf_realiseStep cfg ctrl ([], A) e).1 s =
      ((sf_evStep ctrl e s).1, (sf_evStep ctrl e s).2 + sf_Pend ctrl A s
        - sf_Pend ctrl (sf_realiseStep cfg ctrl ([], A) e).2 (sf_evStep ctrl e s).1) ∧
    (∀ q ∈ F, (sf_evStep ctrl e s).1 q = s q) ∧
    (ctrl.isSome → cfg.ctlAnd = true → (sf_evStep ctrl e s).1 cfg.t = false) ∧
    sf_KeyND (sf_realiseStep cfg ctrl ([], A) e).2.acc ∧ sf_KeyND (sf_realiseStep cfg ctrl ([], A) e).2.cacc ∧
    (∀ d ∈ (sf_realiseStep cfg ctrl ([], A) e).2.acc ++ (sf_realiseStep cfg ctrl ([], A) e).2.cacc,
      (∃ e0 ∈ A.acc ++ A.cacc, d.1 = e0.1 ∧ d.2.1 = e0.2.1) ∨
      (∃ R ∈ sf_evRegs e, R.1 ≠ [] ∧ d.1 = R.1 ∧ d.2.1 = R.2.1)) := by
  cases e with
  | fl => exact ((hev Ev.fl (List.mem_singleton_self _)) : False).elim
  | op o =>
    obtain ⟨ho0, hF, htt, htc⟩ := sf_op_ok cfg ctrl F o hev
    have ho := (sf_noTap_iff o).2 ho0
    have hA : (sf_realiseStep cfg ctrl ([], A) (Ev.op o)).2 = A := by cases o <;> rfl
    have hops : (sf_realiseStep cfg ctrl ([], A) (Ev.op o)).1 = (sf_realiseStep cfg ctrl ([], {}) (Ev.op o)).1 := by
      cases o <;> rfl
    have hbits := sf_op_bits o ho s
    have hF2 : ∀ q ∈ F, (AF.run (opsGate [o]) s).1 q = s q := fun q hq => hbits q (fun hm => hF q hm hq)
    have hc : ∀ c, ctrl = some c → (AF.run (opsGate [o]) s).1 c = s c := fun c hc => hbits c (fun hm => htc c hc c hm rfl)
    have hevs : sf_evStep ctrl (Ev.op o) s = AF.run (opsGate [o]) s := rfl
    rw [hA, hevs]
    refine ⟨?_, hF2, ?_, hinv.2.2.1, hinv.2.2.2.1, fun d hd => Or.inl ⟨d, hd, rfl, rfl⟩⟩
    · rw [hops, sf_realiseOp_run cfg ctrl o ho s,
        sf_Pend_frame ctrl A F s _ (fun d hd => (hinv.1 d hd).1) hF2 hc]
      refine Prod.ext rfl ?_
      simp
    · intro h1 h2
      rw [hbits _ (fun hm => htt h1 h2 _ hm rfl)]
      exact ht h1 h2
  | blk b regs =>
    have h := hev (Ev.blk b regs) (List.mem_singleton_self _)
    obtain ⟨hbF, hregs, hcc⟩ := h
    have hstep : sf_realiseStep cfg ctrl ([], A) (Ev.blk b regs) = block cfg ctrl b regs A := by
      simp [sf_realiseStep]
    have hevs : sf_evStep ctrl (Ev.blk b regs) s =
        (s, sdCtrl ctrl s * (if s b then 1 else 0) * (regs.map fun R => R.2.2 * (sf_valZ R.1 R.2.1 s : ℚ)).sum) := rfl
    rw [hstep, hevs]
    obtain ⟨hk1, hk2, horig⟩ := sf_block_inv cfg ctrl b regs A ⟨hinv.2.2.1, hinv.2.2.2.1⟩
    refine ⟨?_, fun q _ => rfl, ht, hk1, hk2, horig⟩
    rw [sf_block_run cfg ctrl b regs A
      (fun R hR => ⟨(hregs R hR).2, fun hb => hbF ((hregs R hR).1 b hb)⟩)
      (fun c hc => ⟨(hcc c hc).2.1, fun R hR hcm => (hcc c hc).1 ((hregs R hR).1 c hcm),
        fun hand => ⟨((hcc c hc).2.2 hand).2.1, ((hcc c hc).2.2 hand).2.2,
          fun R hR htm => ((hcc c hc).2.2 hand).1 ((hregs R hR).1 _ htm)⟩⟩)
      (fun R hR R' hR' => hflag.1 (Ev.blk b regs) List.mem_cons_self b regs rfl R hR R' hR')
      (fun R hR d hd => hflag.2.2.1 (Ev.blk b regs) List.mem_cons_self b regs rfl R hR d hd)
      hinv.2.2.2.2 ⟨hinv.2.2.1, hinv.2.2.2.1⟩ s ht]
    refine Prod.ext rfl ?_
    dsimp only
    ring

theorem sf_segment_aux (cfg : Cfg) (ctrl : Option ℕ) (F : List ℕ) : ∀ (evs : List Ev) (A : Acc) (s : ℕ → Bool),
    sf_EvOK cfg ctrl F evs → sf_FlagCons evs A → sf_AccInv ctrl F A →
    (ctrl.isSome → cfg.ctlAnd = true → s cfg.t = false) →
    KickForm.run (sf_realiseFrom cfg ctrl evs ([], A)).1 s =
      ((sf_evRun ctrl evs s).1, (sf_evRun ctrl evs s).2 + sf_Pend ctrl A s -
        sf_Pend ctrl (sf_realiseFrom cfg ctrl evs ([], A)).2 (sf_evRun ctrl evs s).1) ∧
    (∀ q ∈ F, (sf_evRun ctrl evs s).1 q = s q) ∧
    (ctrl.isSome → cfg.ctlAnd = true → (sf_evRun ctrl evs s).1 cfg.t = false) ∧
    sf_AccInv ctrl F (sf_realiseFrom cfg ctrl evs ([], A)).2 := by
  intro evs
  induction evs with
  | nil =>
    intro A s _ _ hinv ht
    refine ⟨?_, fun _ _ => rfl, ht, hinv⟩
    simp [sf_realiseFrom, sf_evRun, sf_run_nil]
  | cons e es ih =>
    intro A s hev hflag hinv ht
    have hev1 : sf_EvOK cfg ctrl F [e] := fun x hx => hev x (by
      rw [List.mem_singleton] at hx; rw [hx]; exact List.mem_cons_self)
    have hevs : sf_EvOK cfg ctrl F es := fun x hx => hev x (List.mem_cons_of_mem _ hx)
    obtain ⟨hrun, hF, ht', hk1, hk2, horig⟩ := sf_step_spec cfg ctrl F e es A s hev1 hflag hinv ht
    obtain ⟨hfl', hinv'⟩ := sf_inv_step cfg ctrl F e es A _ hev1 hflag hinv ⟨hk1, hk2⟩ horig
    obtain ⟨ihrun, ihF, iht, ihinv⟩ := ih _ (sf_evStep ctrl e s).1 hevs hfl' hinv' ht'
    have hrf := sf_realiseFrom_ops cfg ctrl es (sf_realiseStep cfg ctrl ([], A) e)
    have hcons : sf_realiseFrom cfg ctrl (e :: es) ([], A) =
        sf_realiseFrom cfg ctrl es (sf_realiseStep cfg ctrl ([], A) e) := rfl
    have hev' : sf_evRun ctrl (e :: es) s = ((sf_evRun ctrl es (sf_evStep ctrl e s).1).1,
        (sf_evStep ctrl e s).2 + (sf_evRun ctrl es (sf_evStep ctrl e s).1).2) := rfl
    rw [hcons, hrf, hev']
    refine ⟨?_, fun q hq => (ihF q hq).trans (hF q hq), iht, ihinv⟩
    · rw [sf_run_append, hrun]
      dsimp only
      rw [ihrun]
      refine Prod.ext rfl ?_
      dsimp only
      ring

/-- B5: simulation of a flush-free segment started from accumulators `A` whose pending registers lie in `F`.
(Added hypothesis: `A`'s accumulators have distinct keys.) -/
theorem sf_segment (cfg : Cfg) (ctrl : Option ℕ) (F : List ℕ) (evs : List Ev) (A : Acc)
    (hev : sf_EvOK cfg ctrl F evs) (hcons : sf_FlagCons evs A)
    (hA : ∀ d ∈ A.acc ++ A.cacc, (∀ q ∈ d.1, q ∈ F) ∧ d.1.Nodup ∧ d.1 ≠[])
    (hAc : ∀ c, ctrl = some c → ∀ d ∈ A.acc ++ A.cacc, c ∉ d.1)
    (hkey : sf_KeyND A.acc ∧ sf_KeyND A.cacc)
    (s : ℕ → Bool) (ht : ctrl.isSome → cfg.ctlAnd = true → s cfg.t = false) :
    let r := sf_evRun ctrl evs s
    let R := sf_realiseFrom cfg ctrl evs ([], A)
    KickForm.run R.1 s = (r.1, r.2 + sf_Pend ctrl A s - sf_Pend ctrl R.2 r.1) ∧
    (∀ q ∈ F, r.1 q = s q) ∧
    (ctrl.isSome → cfg.ctlAnd = true → r.1 cfg.t = false) := by
  obtain ⟨h1, h2, h3, -⟩ := sf_segment_aux cfg ctrl F evs A s hev hcons
    ⟨hA, hAc, hkey.1, hkey.2, hcons.2.2.2⟩ ht
  exact ⟨h1, h2, h3⟩

/-! ## B6: interval splitting and clean concatenation -/

/-- B6a: a flush-free segment closed by a flush is exactly `sf_evRun` (the pending value cancels). -/
theorem sf_segment_flush (cfg : Cfg) (ctrl : Option ℕ) (F : List ℕ) (evs : List Ev)
    (hev : sf_EvOK cfg ctrl F evs) (hcons : sf_FlagCons evs {})
    (s : ℕ → Bool) (ht : ctrl.isSome → cfg.ctlAnd = true → s cfg.t = false) :
    KickForm.run (sf_realiseFrom cfg ctrl (evs ++ [Ev.fl]) ([], {})).1 s = sf_evRun ctrl evs s ∧
    (sf_realiseFrom cfg ctrl (evs ++ [Ev.fl]) ([], {})).2 = {} := by
  have hA0 : sf_AccInv ctrl F ({} : Acc) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [sf_KeyND]
  obtain ⟨h1, h2, h3, hinv⟩ := sf_segment_aux cfg ctrl F evs {} s hev hcons hA0 ht
  have hend : sf_realiseFrom cfg ctrl (evs ++ [Ev.fl]) ([], {}) =
      ((sf_realiseFrom cfg ctrl evs ([], {})).1 ++ flush cfg ctrl (sf_realiseFrom cfg ctrl evs ([], {})).2, {}) := by
    rw [sf_realiseFrom_append]; rfl
  rw [hend]
  refine ⟨?_, rfl⟩
  dsimp only
  rw [sf_run_append, h1]
  dsimp only
  rw [sf_flush_run cfg ctrl _ (fun d hd => (hinv.1 d hd).2.1) hinv.2.1 hinv.2.2.2.2
    (fun d hd => (hinv.1 d hd).2.2) hinv.2.2.1]
  refine Prod.ext rfl ?_
  dsimp only
  cases ctrl <;> simp [sf_Pend, sf_pend]

/-- B6b: concatenation of clean streams (accumulators empty at the seam). -/
theorem sf_realise_append (cfg : Cfg) (ctrl : Option ℕ) (e₁ e₂ : List Ev)
    (h₁ : (sf_realiseFrom cfg ctrl e₁ ([], {})).2 = {}) :
    realise cfg ctrl (e₁ ++ e₂) = realise cfg ctrl e₁ ++ realise cfg ctrl e₂ := by
  rw [sf_realise_eq, sf_realise_eq, sf_realise_eq, sf_realiseFrom_append,
    sf_realiseFrom_ops cfg ctrl e₂ (sf_realiseFrom cfg ctrl e₁ ([], {})), h₁]

/-! ## B12: the leaf -/

theorem sf_evRun_blks (Z : List ℕ) (sz : Bool) (g : ℕ → ℕ) (c : ℕ → ℚ) (s : ℕ → Bool) : ∀ l : List ℕ,
    sf_evRun none (l.map fun i => Ev.blk (g i) [(Z, sz, c i)]) s =
      (s, (l.map fun i => (if s (g i) then 1 else 0) * (c i * (sf_valZ Z sz s : ℚ))).sum) := by
  intro l
  induction l with
  | nil => simp [sf_evRun]
  | cons i l ih =>
    simp only [List.map_cons, sf_evRun]
    have h : sf_evStep none (Ev.blk (g i) [(Z, sz, c i)]) s =
        (s, (if s (g i) then 1 else 0) * (c i * (sf_valZ Z sz s : ℚ))) := by
      simp [sf_evStep, sdCtrl]
    rw [h]
    dsimp only
    rw [ih]
    simp

theorem sf_leaf_sum (X : List ℕ) (a v : ℚ) (w : ℕ → ℤ) (s : ℕ → Bool) : ∀ l : List ℕ,
    (l.map fun i => (if s (qAt X i) then 1 else 0) * (a * (w i : ℚ) * v)).sum =
      a * (l.map fun i => if s (qAt X i) then (w i : ℚ) else 0).sum * v := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h : s (qAt X i) <;> simp [h]; ring

/-- B12: the leaf is one flush-closed segment with `F = Z.qubits`, `ctrl = none` (no `t`/`c` facts needed). -/
theorem sf_leaf_run (cfg : Cfg) (a : Angle) (X Z : Reg) (sx sz : Bool) (hXZ : Disjoint X Z)
    (s : ℕ → Bool) :
    KickForm.run (realise cfg none (leafK a X Z sx sz)) s =
      (s, a * ((List.range X.width).map fun i =>
          if s (qAt X.qubits i) then ((wts X.width sx).getD i 0 : ℚ) else 0).sum *
        (sf_valZ Z.qubits sz s : ℚ)) := by
  let evs : List Ev := (List.range X.width).map fun i =>
    Ev.blk (qAt X.qubits i) [(Z.qubits, sz, a * ((wts X.width sx).getD i 0 : ℚ))]
  have hsz : ∀ e ∈ evs, ∀ b regs, e = Ev.blk b regs → ∀ R ∈ regs, R.2.1 = sz ∧ R.1 = Z.qubits := by
    intro e he b regs he' R hR
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
    injection he' with h1 h2
    subst h2
    simp at hR
    subst hR
    exact ⟨rfl, rfl⟩
  have hev : sf_EvOK cfg none Z.qubits evs := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    refine ⟨?_, ?_, ?_⟩
    · intro hb
      exact hXZ (sf_qAt_mem X.qubits i (List.mem_range.1 hi)) hb
    · intro R hR
      simp only [List.mem_singleton] at hR
      subst hR
      exact ⟨fun q hq => hq, Z.nodup⟩
    · intro c h; exact absurd h (by simp)
  have hcons : sf_FlagCons evs {} := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he b regs he' R hR R' hR' _
      rw [(hsz e he b regs he' R hR).1, (hsz e he b regs he' R' hR').1]
    · intro e he e' he' b regs b' regs' h1 h2 R hR R' hR' _
      rw [(hsz e he b regs h1 R hR).1, (hsz e' he' b' regs' h2 R' hR').1]
    · intro e he b regs _ R hR d hd; simp at hd
    · intro d hd; simp at hd
  have hF := sf_segment_flush cfg none Z.qubits evs hev hcons s (by simp)
  have hl : leafK a X Z sx sz = evs ++ [Ev.fl] := rfl
  rw [sf_realise_eq, hl, hF.1]
  have hb := sf_evRun_blks Z.qubits sz (fun i => qAt X.qubits i)
    (fun i => a * ((wts X.width sx).getD i 0 : ℚ)) s (List.range X.width)
  change sf_evRun none _ s = _ at hb
  rw [show sf_evRun none evs s = _ from hb]
  refine Prod.ext rfl ?_
  dsimp only
  exact sf_leaf_sum X.qubits a (sf_valZ Z.qubits sz s : ℚ) (fun i => (wts X.width sx).getD i 0) s _


/-! # B7–B11 (merged from B_point.lean) -/

/-! ## Helpers for B8 .. B11 (`sf_` prefix) -/


theorem sf_evRun_nil (ctrl : Option ℕ) (s : ℕ → Bool) : sf_evRun ctrl [] s = (s, 0) := rfl

theorem sf_evRun_mapOp (ctrl : Option ℕ) (l : List Op) (s : ℕ → Bool) :
    sf_evRun ctrl (l.map Ev.op) s = AF.run (opsGate l) s := by
  induction l generalizing s with
  | nil => rw [List.map_nil, sf_evRun_nil, alg_run_nil]
  | cons o l ih =>
    rw [List.map_cons, alg_run_cons]
    show ((sf_evRun ctrl (l.map Ev.op) (AF.run (opsGate [o]) s).1).1,
      (AF.run (opsGate [o]) s).2 + (sf_evRun ctrl (l.map Ev.op) (AF.run (opsGate [o]) s).1).2) = _
    rw [ih, alg_run_cons, alg_run_nil]
    simp

/-- Simulation of an event list by an op list. -/
def sf_Sim (ctrl : Option ℕ) (evs : List Ev) (ops : List Op) : Prop :=
  ∀ s, sf_evRun ctrl evs s = AF.run (opsGate ops) s

theorem sf_Sim_append (ctrl : Option ℕ) (e₁ e₂ : List Ev) (o₁ o₂ : List Op)
    (h₁ : sf_Sim ctrl e₁ o₁) (h₂ : sf_Sim ctrl e₂ o₂) : sf_Sim ctrl (e₁ ++ e₂) (o₁ ++ o₂) := by
  intro s
  rw [sf_evRun_append, alg_run_append, h₁ s, h₂]

theorem sf_Sim_flatMap {N : Type} (ctrl : Option ℕ) (F : N → List Ev) (G : N → List Op) (xs : List N)
    (h : ∀ x ∈ xs, sf_Sim ctrl (F x) (G x)) : sf_Sim ctrl (xs.flatMap F) (xs.flatMap G) := by
  induction xs with
  | nil => intro s; simp only [List.flatMap_nil]; rw [sf_evRun_nil, alg_run_nil]
  | cons a t ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact sf_Sim_append ctrl _ _ _ _ (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem sf_Sim_mapOp (ctrl : Option ℕ) (l : List Op) : sf_Sim ctrl (l.map Ev.op) (l.map id) := by
  intro s; rw [List.map_id]; exact sf_evRun_mapOp ctrl l s

/-! ### B10 -/

theorem sf_Lam_append (P Q : List (ℕ × ℤ)) (s : ℕ → Bool) : Lam (P ++ Q) s = Lam P s + Lam Q s := by
  simp [Lam, List.map_append, List.sum_append]

theorem sf_Lam_scale (P : List (ℕ × ℤ)) (c : ℤ) (s : ℕ → Bool) :
    Lam (P.map fun qw => (qw.1, c * qw.2)) s = c * Lam P s := by
  induction P with
  | nil => simp [Lam]
  | cons p P ih =>
    simp only [Lam, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; split_ifs <;> ring

theorem sf_regs_lam (r : List ℤ) (L : List Reg) (f : List Bool) (l : List ℕ) (s : ℕ → Bool) :
    ((l.filterMap fun j => if r.getD j 0 = 0 then none else
        some ((L.getD j Reg.empty).qubits, f.getD j false, r.getD j 0)).map
      fun R => ((R.2.2 : ℤ) : ℚ) * (sf_valZ R.1 R.2.1 s : ℚ)).sum =
    ((Lam (l.flatMap fun j => if r.getD j 0 = 0 then [] else
        ((L.getD j Reg.empty).qubits.zip (wts (L.getD j Reg.empty).width (f.getD j false))).map
          fun qw => (qw.1, r.getD j 0 * qw.2)) s : ℤ) : ℚ) := by
  induction l with
  | nil => simp [Lam]
  | cons j l ih =>
    rw [List.flatMap_cons, sf_Lam_append, List.filterMap_cons]
    by_cases h0 : r.getD j 0 = 0
    · simp only [h0, ite_true]; rw [ih]; simp [Lam]
    · simp only [h0, ite_false, List.map_cons, List.sum_cons]
      rw [ih, sf_Lam_scale, sf_valZ_eq_Lam]
      push_cast; rfl

theorem sf_regsOf_lam (spec : Spec) (s : ℕ → Bool) :
    ((regsOf spec).map fun R => ((R.2.2 : ℤ) : ℚ) * (sf_valZ R.1 R.2.1 s : ℚ)).sum =
      ((Lam (lin spec) s : ℤ) : ℚ) := by
  cases spec with
  | reg R sg => simp [regsOf, lin, sf_valZ_eq_Lam, Reg.width]
  | row r L f => exact sf_regs_lam r L f _ s

/-- B10a: a tap block against a spec has the phase of `tapsAgainst`. -/
theorem sf_blocks_run (ctrl : Option ℕ) (spec : Spec) (a : Angle) (b : ℕ) (γ : ℤ) (s : ℕ → Bool) :
    sf_evRun ctrl (blocksAgainst (regsOf spec) a b γ) s =
      (s, (AF.run (opsGate (tapsAgainst ctrl a (lin spec) b γ)) s).2) := by
  rw [sd_taps_phase, ← sf_regsOf_lam]
  show (s, sdCtrl ctrl s * (if s b then 1 else 0) * _ + 0) = _
  simp only [List.map_map, add_zero, Function.comp_def]
  congr 2
  rw [← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro R _; ring

/-- B10b: naturality of `departWith` for event/op lifts. -/
theorem sf_departWith_run (ctrl : Option ℕ) (sp : SidePlan) (onK : ℕ → ℤ → List Ev)
    (onP : ℕ → ℤ → List Op)
    (h : ∀ q v s, sf_evRun ctrl (onK q v) s = AF.run (opsGate (onP q v)) s) (s : ℕ → Bool) :
    sf_evRun ctrl (departWith Ev.op sp onK) s = AF.run (opsGate (departWith id sp onP)) s := by
  have hon : ∀ q v, sf_Sim ctrl (onK q v) (onP q v) := fun q v s => h q v s
  refine sf_Sim_append ctrl _ _ _ _ (sf_Sim_flatMap ctrl _ _ _ fun e _ => hon _ _)
    (sf_Sim_flatMap ctrl _ _ _ fun ad _ => ?_) s
  split
  · exact sf_Sim_append ctrl _ _ _ _ (sf_Sim_append ctrl _ _ _ _ (sf_Sim_mapOp _ _) (hon _ _))
      (sf_Sim_mapOp _ _)
  · exact sf_Sim_append ctrl _ _ _ _ (sf_Sim_append ctrl _ _ _ _ (sf_Sim_mapOp _ _) (hon _ _))
      (sf_Sim_mapOp _ _)

/-! ### B8b: cleanliness -/

/-- A stream that, started with empty accumulators, ends with empty accumulators. -/
def sf_Clean (cfg : Cfg) (ctrl : Option ℕ) (evs : List Ev) : Prop :=
  ∀ st : List KOp × Acc, st.2 = {} → (sf_realiseFrom cfg ctrl evs st).2 = {}

theorem sf_Clean_nil (cfg : Cfg) (ctrl : Option ℕ) : sf_Clean cfg ctrl [] := fun _ h => h

theorem sf_Clean_append (cfg : Cfg) (ctrl : Option ℕ) (e₁ e₂ : List Ev)
    (h₁ : sf_Clean cfg ctrl e₁) (h₂ : sf_Clean cfg ctrl e₂) : sf_Clean cfg ctrl (e₁ ++ e₂) := by
  intro st hst
  rw [sf_realiseFrom_append]
  exact h₂ _ (h₁ _ hst)

theorem sf_Clean_op (cfg : Cfg) (ctrl : Option ℕ) (o : Op) (e : List Ev) (h : sf_Clean cfg ctrl e) :
    sf_Clean cfg ctrl (Ev.op o :: e) := by
  intro st hst
  exact h _ hst

theorem sf_Clean_mapOp (cfg : Cfg) (ctrl : Option ℕ) (l : List Op) : sf_Clean cfg ctrl (l.map Ev.op) := by
  induction l with
  | nil => exact sf_Clean_nil cfg ctrl
  | cons o l ih => exact sf_Clean_op cfg ctrl o _ ih

theorem sf_Clean_fl (cfg : Cfg) (ctrl : Option ℕ) (e : List Ev) : sf_Clean cfg ctrl (e ++ [Ev.fl]) := by
  intro st _
  rw [sf_realiseFrom_append]
  rfl

theorem sf_Clean_callChildK (cfg : Cfg) (ctrl : Option ℕ) (l : ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    sf_Clean cfg ctrl (callChildK l ctrl a X Z sx sz) := by
  unfold callChildK
  split
  · exact sf_Clean_nil cfg ctrl
  · exact sf_Clean_append _ _ _ _ (sf_Clean_fl _ _ _) (sf_Clean_op _ _ _ _ (sf_Clean_nil _ _))

theorem sf_Clean_evalPPzK (cfg : Cfg) (ctrl : Option ℕ) (l : ℕ) (a : Angle) (xs zs : Spec) :
    sf_Clean cfg ctrl (evalPPzK l ctrl a xs zs) := by
  unfold evalPPzK
  split
  · split
    · exact sf_Clean_nil cfg ctrl
    · exact sf_Clean_append _ _ _ _ (sf_Clean_append _ _ _ _ (sf_Clean_fl _ _ _)
        (sf_Clean_callChildK _ _ _ _ _ _ _ _)) (sf_Clean_mapOp _ _ _)
  · exact sf_Clean_callChildK _ _ _ _ _ _ _ _
  · exact sf_Clean_nil cfg ctrl

theorem sf_Clean_evalPPK (cfg : Cfg) (ctrl : Option ℕ) (l : ℕ) (α : Angle) (xs zs : Spec) :
    sf_Clean cfg ctrl (evalPPK l ctrl α xs zs) := by
  unfold evalPPK
  dsimp only
  split
  · split
    · exact sf_Clean_nil cfg ctrl
    · exact sf_Clean_append _ _ _ _ (sf_Clean_append _ _ _ _ (sf_Clean_fl _ _ _)
        (sf_Clean_evalPPzK _ _ _ _ _ _)) (sf_Clean_mapOp _ _ _)
  · exact sf_Clean_evalPPzK _ _ _ _ _ _

/-- B8b: the point stream leaves no pending accumulator. -/
theorem sf_point_clean (cfg : Cfg) (ctrl : Option ℕ) (l : ℕ) (α : Angle) (xs zs : Spec) :
    (sf_realiseFrom cfg ctrl (evalPPK l ctrl α xs zs) ([], {})).2 = {} :=
  sf_Clean_evalPPK cfg ctrl l α xs zs _ rfl

/-! ### B9 helpers -/

theorem sf_blk_sim (ctrl : Option ℕ) (b : ℕ) (Q : List ℕ) (sg : Bool) (coef : ℚ) (lst : List (ℕ × Angle))
    (h : ∀ s, (lst.map fun pθ => pθ.2 * (if s pθ.1 then 1 else 0)).sum = coef * (sf_valZ Q sg s : ℚ)) :
    sf_Sim ctrl [Ev.blk b [(Q, sg, coef)]] (tapBlock ctrl b lst) := by
  intro s
  have hfix := alg_diag_fix (alg_tapBlock_diag ctrl b lst) s
  refine Prod.ext ?_ ?_
  · rw [hfix]; rfl
  · show sdCtrl ctrl s * (if s b then 1 else 0) * ([(Q, sg, coef)].map
      fun R => R.2.2 * (sf_valZ R.1 R.2.1 s : ℚ)).sum + 0 = _
    rw [sd_tapBlock_phase, h]; simp

theorem sf_tap_valZ (Q : List ℕ) (sg : Bool) (c : ℚ) (s : ℕ → Bool) :
    (((List.range Q.length).map fun j => (qAt Q j, c * (((wts Q.length sg).getD j 0 : ℤ) : ℚ))).map
      fun pθ => pθ.2 * (if s pθ.1 then (1 : ℚ) else 0)).sum = c * (sf_valZ Q sg s : ℚ) := by
  simp only [sf_valZ, List.map_map]
  push_cast
  rw [← List.sum_map_mul_left, List.map_map]
  congr 1; apply List.map_congr_left; intro j _
  simp only [Function.comp_apply]
  split_ifs <;> simp

theorem sf_qAt_take (l : List ℕ) (n j : ℕ) (hj : j < n) : qAt (l.take n) j = qAt l j := by
  simp only [qAt, List.getD_eq_getElem?_getD, List.getElem?_take, hj, ite_true]

theorem sf_tap_take (Z : List ℕ) (n : ℕ) (hn : n ≤ Z.length) (c : ℚ) :
    ((List.range n).map fun j => (qAt Z j, c * (2 : ℚ) ^ j)) =
      ((List.range (Z.take n).length).map fun j =>
        (qAt (Z.take n) j, c * (((wts (Z.take n).length false).getD j 0 : ℤ) : ℚ))) := by
  have hl : (Z.take n).length = n := by simp [hn]
  rw [hl]
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.1 hj
  rw [sf_qAt_take _ _ _ hj', pl_wts_getD _ _ _ hj']
  simp

theorem sf_lastQ_mem (X : Reg) (h : X.width ≠ 0) : lastQ X ∈ X.qubits := by
  have : X.width - 1 < X.qubits.length := by simp only [Reg.width] at h ⊢; omega
  simp only [lastQ, qAt, List.getD_eq_getElem _ _ this]
  exact List.getElem_mem this

theorem sf_lastQ_not_take (X : Reg) (h : X.width ≠ 0) : lastQ X ∉ X.qubits.take (X.width - 1) := by
  have hlt : X.width - 1 < X.qubits.length := by simp only [Reg.width] at h ⊢; omega
  have hd : lastQ X ∈ X.qubits.drop (X.width - 1) := by
    rw [List.drop_eq_getElem_cons hlt]
    show X.qubits.getD (X.width - 1) 0 ∈ _
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.mem_cons_self
  exact fun hm => List.disjoint_take_drop X.nodup le_rfl hm hd

theorem sf_EvOK_append (cfg : Cfg) (ctrl : Option ℕ) (F : List ℕ) (e₁ e₂ : List Ev)
    (h₁ : sf_EvOK cfg ctrl F e₁) (h₂ : sf_EvOK cfg ctrl F e₂) : sf_EvOK cfg ctrl F (e₁ ++ e₂) := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact h₁ e h
  · exact h₂ e h

theorem sf_EvOK_blk (cfg : Cfg) (ctrl : Option ℕ) (F : List ℕ) (b : ℕ) (Q : List ℕ) (sg : Bool) (coef : ℚ)
    (hb : b ∉ F) (hQ : ∀ q ∈ Q, q ∈ F) (hnd : Q.Nodup)
    (hc : ∀ c, ctrl = some c → c ∉ F ∧ c ≠ b ∧
      (cfg.ctlAnd = true → cfg.t ∉ F ∧ cfg.t ≠ b ∧ c ≠ cfg.t)) :
    sf_EvOK cfg ctrl F [Ev.blk b [(Q, sg, coef)]] := by
  intro e he
  rw [List.mem_singleton] at he
  subst he
  refine ⟨hb, ?_, hc⟩
  intro R hR
  rw [List.mem_singleton] at hR
  subst hR
  exact ⟨hQ, hnd⟩

theorem sf_FlagCons_const (evs : List Ev) (g : Bool)
    (h : ∀ e ∈ evs, ∀ b regs, e = Ev.blk b regs → ∀ R ∈ regs, R.2.1 = g) : sf_FlagCons evs {} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he b regs hb' R hR R' hR' _
    rw [h e he b regs hb' R hR, h e he b regs hb' R' hR']
  · intro e he e' he' b regs b' regs' h1 h2 R hR R' hR' _
    rw [h e he b regs h1 R hR, h e' he' b' regs' h2 R' hR']
  · intro e _ b regs _ R _ d hd; simp at hd
  · intro d hd; simp at hd

theorem sf_callChild_core (cfg : Cfg) (ctrl : Option ℕ) (F : List ℕ) (comp : List Ev) (compO : List Op)
    (o : Op) (ho : match o with | .tap _ _ _ => False | .ctap _ _ _ _ => False | _ => True)
    (hev : sf_EvOK cfg ctrl F comp) (hcons : sf_FlagCons comp {}) (hsim : sf_Sim ctrl comp compO)
    (s : ℕ → Bool) (ht : ctrl.isSome → cfg.ctlAnd = true → s cfg.t = false) :
    KickForm.run (realise cfg ctrl (comp ++ [Ev.fl] ++ [Ev.op o])) s = AF.run (opsGate (compO ++ [o])) s := by
  rw [sf_realise_append cfg ctrl _ _ (sf_Clean_fl cfg ctrl comp _ rfl), sf_run_append, alg_run_append,
    sf_realise_eq cfg ctrl (comp ++ [Ev.fl]), (sf_segment_flush cfg ctrl F comp hev hcons s ht).1, hsim s]
  have h2 : ∀ s', KickForm.run (realise cfg ctrl [Ev.op o]) s' = AF.run (opsGate [o]) s' :=
    fun s' => sf_realiseOp_run cfg ctrl o ho s'
  rw [h2]

/-- B9: the compensation blocks and child (`callChildK`) agree with `callChild`. -/
theorem sf_callChild_run (cfg : Cfg) (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool)
    (hXZ : Disjoint X Z) (hc : ∀ c, ctrl = some c → c ∉ X.qubits ∧ c ∉ Z.qubits)
    (s : ℕ → Bool) (ht : ctrl.isSome → cfg.ctlAnd = true → s cfg.t = false)
    (htX : ctrl.isSome → cfg.ctlAnd = true → cfg.t ∉ X.qubits ∧ cfg.t ∉ Z.qubits ∧ ∀ c, ctrl = some c → c ≠ cfg.t) :
    KickForm.run (realise cfg ctrl (callChildK l ctrl a X Z sx sz)) s =
      AF.run (opsGate (callChild l ctrl a X Z sx sz)) s := by
  unfold callChildK callChild
  by_cases h0 : X.width = 0 ∨ Z.width = 0
  · rw [ite_eq_left h0, ite_eq_left h0, alg_run_nil]; rfl
  rw [ite_eq_right h0, ite_eq_right h0]
  have hx0 : X.width ≠ 0 := fun h => h0 (Or.inl h)
  have hz0 : Z.width ≠ 0 := fun h => h0 (Or.inr h)
  have hdj : List.Disjoint X.qubits Z.qubits := hXZ
  have hxX := sf_lastQ_mem X hx0
  have hzZ := sf_lastQ_mem Z hz0
  have hho : match (match ctrl with | none => Op.child l a X Z | some c => Op.cchild l c a X Z) with
      | .tap _ _ _ => False | .ctap _ _ _ _ => False | _ => True := by cases ctrl <;> trivial
  -- generic control facts for a frame `F ⊆ X ∪ Z` and a bit `b ∈ X ∪ Z`
  have hcF : ∀ (F : List ℕ) (b : ℕ), (∀ q ∈ F, q ∈ X.qubits ∨ q ∈ Z.qubits) →
      (b ∈ X.qubits ∨ b ∈ Z.qubits) → ∀ c, ctrl = some c → c ∉ F ∧ c ≠ b ∧
        (cfg.ctlAnd = true → cfg.t ∉ F ∧ cfg.t ≠ b ∧ c ≠ cfg.t) := by
    intro F b hF hb c hcc
    have hcs : ctrl.isSome := by rw [hcc]; rfl
    obtain ⟨h1, h2⟩ := hc c hcc
    refine ⟨fun h => (hF c h).elim h1 h2, fun h => by subst h; exact hb.elim h1 h2, fun ha => ?_⟩
    obtain ⟨t1, t2, t3⟩ := htX hcs ha
    exact ⟨fun h => (hF _ h).elim t1 t2, fun h => by rw [h] at t1 t2; exact hb.elim t1 t2, t3 c hcc⟩
  have hXw : X.width = X.qubits.length := rfl
  have hZw : Z.width = Z.qubits.length := rfl
  dsimp only
  unfold compOps
  cases sx <;> cases sz <;> simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
    ite_true, ite_false, Bool.false_eq_true]
  · -- unsigned, unsigned
    refine sf_callChild_core cfg ctrl (Z.qubits.take (Z.width - 1) ++ X.qubits.take (X.width - 1)) _ _ _ hho
      ?_ ?_ ?_ s ht
    · refine sf_EvOK_append _ _ _ _ _ (sf_EvOK_blk _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
        (sf_EvOK_blk _ _ _ _ _ _ _ ?_ ?_ ?_ ?_)
      · intro h
        rcases List.mem_append.1 h with h | h
        · exact hdj hxX (List.mem_of_mem_take h)
        · exact sf_lastQ_not_take X hx0 h
      · intro q hq; exact List.mem_append_left _ hq
      · exact Z.nodup.sublist (List.take_sublist _ _)
      · refine hcF _ _ ?_ (Or.inl hxX)
        intro q hq
        rcases List.mem_append.1 hq with h | h
        · exact Or.inr (List.mem_of_mem_take h)
        · exact Or.inl (List.mem_of_mem_take h)
      · intro h
        rcases List.mem_append.1 h with h | h
        · exact sf_lastQ_not_take Z hz0 h
        · exact hdj (List.mem_of_mem_take h) hzZ
      · intro q hq; exact List.mem_append_right _ hq
      · exact X.nodup.sublist (List.take_sublist _ _)
      · refine hcF _ _ ?_ (Or.inr hzZ)
        intro q hq
        rcases List.mem_append.1 hq with h | h
        · exact Or.inr (List.mem_of_mem_take h)
        · exact Or.inl (List.mem_of_mem_take h)
    · refine sf_FlagCons_const _ false ?_
      intro e he b regs hb R hR
      simp only [List.mem_cons, 
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> (cases hb; simp at hR; rw [hR])
    · refine sf_Sim_append ctrl [_] [_] _ _ (sf_blk_sim _ _ _ _ _ _ fun s' => ?_)
        (sf_blk_sim _ _ _ _ _ _ fun s' => ?_)
      · rw [sf_tap_take _ _ (by omega), sf_tap_valZ]
      · rw [sf_tap_take _ _ (by omega), sf_tap_valZ]
  · -- unsigned x, signed z
    refine sf_callChild_core cfg ctrl Z.qubits _ _ _ hho
      (sf_EvOK_blk _ _ _ _ _ _ _ (fun h => hdj hxX h) (fun q hq => hq) Z.nodup
        (hcF _ _ (fun q hq => Or.inr hq) (Or.inl hxX)))
      ?_ (sf_blk_sim _ _ _ _ _ _ fun s' => ?_) s ht
    · refine sf_FlagCons_const _ true ?_
      intro e he b regs hb R hR
      rw [List.mem_singleton] at he; subst he; cases hb; simp at hR; rw [hR]
    · rw [hZw, sf_tap_valZ]
  · -- signed x, unsigned z
    refine sf_callChild_core cfg ctrl X.qubits _ _ _ hho
      (sf_EvOK_blk _ _ _ _ _ _ _ (fun h => hdj h hzZ) (fun q hq => hq) X.nodup
        (hcF _ _ (fun q hq => Or.inl hq) (Or.inr hzZ)))
      ?_ (sf_blk_sim _ _ _ _ _ _ fun s' => ?_) s ht
    · refine sf_FlagCons_const _ true ?_
      intro e he b regs hb R hR
      rw [List.mem_singleton] at he; subst he; cases hb; simp at hR; rw [hR]
    · rw [hXw, sf_tap_valZ]
  · -- signed, signed
    exact sf_callChild_core cfg ctrl [] [] [] _ hho (fun e he => by simp at he)
      (sf_FlagCons_const _ false fun e he => by simp at he) (fun s' => by rw [alg_run_nil]; rfl) s ht

/-! ## B7: targets and frames on the AF side -/

theorem sf_foldl_inv {α β : Type} (f : β → α → β) (I : β → Prop) (l : List α) (b : β) (hb : I b)
    (hf : ∀ b, I b → ∀ x ∈ l, I (f b x)) : I (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons x l ih =>
    exact ih _ (hf b hb x (by simp)) (fun b' hb' y hy => hf b' hb' y (by simp [hy]))

theorem sf_accum_keys (m : List (ℕ × ℤ)) (q : ℕ) (v : ℤ) (P : ℕ → Prop) (hm : ∀ e ∈ m, P e.1)
    (hq : P q) : ∀ e ∈ accum m q v, P e.1 := by
  intro e he
  unfold accum at he
  split_ifs at he
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    split_ifs
    · exact hm e' he'
    · exact hm e' he'
  · rcases List.mem_append.1 he with h | h
    · exact hm e h
    · rw [List.mem_singleton] at h; subst h; exact hq


theorem sf_maj_targets (A B : List ℕ) (cin : ℕ) (P : ℕ → Prop) (hA : ∀ q ∈ A, P q)
    (hB : ∀ i < A.length, P (qAt B i)) (hc : P cin) :
    (∀ o ∈ majHalf A B cin, ∀ q ∈ sf_targets o, P q) ∧
    (∀ o ∈ umaHalf A B cin, ∀ q ∈ sf_targets o, P q) := by
  have hcw : ∀ i < A.length, P (carryWire A cin i) := by
    intro i hi; unfold carryWire; split_ifs
    · exact hc
    · exact hA _ (sf_qAt_mem A _ (by omega))
  constructor
  · intro o ho q hq
    simp only [majHalf, List.mem_flatMap, List.mem_range] at ho
    obtain ⟨i, hi, ho⟩ := ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> simp only [sf_targets, List.mem_singleton] at hq <;> subst hq
    · exact hB i hi
    · exact hcw i hi
    · exact hA _ (sf_qAt_mem A _ hi)
  · intro o ho q hq
    simp only [umaHalf, List.mem_flatMap, List.mem_reverse, List.mem_range] at ho
    obtain ⟨i, hi, ho⟩ := ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> simp only [sf_targets, List.mem_singleton] at hq <;> subst hq
    · exact hA _ (sf_qAt_mem A _ hi)
    · exact hcw i hi
    · exact hB i hi

/-- B7: every wire written by the departure's arithmetic (and every tap bit) lies in `L`'s qubits. -/
theorem sf_side_targets (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width) :
    let sp := sidePlan L f rp
    (∀ o ∈ departWith id sp (fun _ _ => []), ∀ q ∈ sf_targets o, q ∈ L.flatMap Reg.qubits) ∧
    (∀ e ∈ sp.static, e.1 ∈ L.flatMap Reg.qubits) ∧
    (∀ ad ∈ sp.adders, qAt ad.A (ad.A.length - 1) ∈ L.flatMap Reg.qubits) ∧
    (∀ q ∈ sp.R.qubits, q ∈ L.flatMap Reg.qubits) ∧ sp.cin ∈ L.flatMap Reg.qubits := by
  intro sp
  have hDm := pl_dest_mem L r f rp hrp hlen
  have hR : ∀ q ∈ sp.R.qubits, q ∈ L.flatMap Reg.qubits := fun q hq =>
    sd_mem_flat L _ hDm q (List.mem_of_mem_take hq)
  have hcin : sp.cin ∈ L.flatMap Reg.qubits := by
    apply sd_mem_flat L _ hDm
    have hpos := hw _ hDm
    show lastQ (L.getD rp.d Reg.empty) ∈ _
    exact sf_lastQ_mem _ (by omega)
  obtain ⟨_, _, _, _, hterms, _⟩ := pl_planRow r f rp hrp
  have hTL : ∀ t ∈ rp.terms, L.getD t.j Reg.empty ∈ L := by
    intro t ht
    obtain ⟨htj, _, _⟩ := hterms t ht
    have htL : t.j < L.length := by have := ((pl_support_mem r t.j).1 htj).1; omega
    exact sd_getD_mem L t.j htL
  -- adders
  have hAd : ∀ ad ∈ sp.adders, ad.A.length = ad.B.length ∧ 0 < ad.A.length ∧
      (∀ q ∈ ad.A, q ∈ L.flatMap Reg.qubits) ∧ (∀ q ∈ ad.B, q ∈ L.flatMap Reg.qubits) := by
    intro ad had
    have had' : ad ∈ rp.terms.filterMap (plAdder L sp.R (plMd L rp)) := by
      rw [← pl_sidePlan_adders L f rp]; exact had
    obtain ⟨t, ht, hta⟩ := List.mem_filterMap.1 had'
    unfold plAdder at hta
    split_ifs at hta with h1
    cases hta
    obtain ⟨hA, hB, _, _, _, hBR, _⟩ := pl_adder_ok L f r rp hrp hlen hnd t ht h1
    refine ⟨by rw [hA, hB], by rw [hA]; exact h1, ?_, fun q hq => hR q (hBR q hq)⟩
    exact (sd_mem L f r rp hrp hlen hw t ht).1
  refine ⟨?_, ?_, ?_, hR, hcin⟩
  · intro o ho
    rw [alg_departWith_eq] at ho
    rcases List.mem_append.1 ho with ho | ho
    · simp at ho
    · obtain ⟨ad, had, ho⟩ := List.mem_flatMap.1 ho
      obtain ⟨hl, _, hA, hB⟩ := hAd ad had
      have hm := sf_maj_targets ad.A ad.B sp.cin (· ∈ L.flatMap Reg.qubits) hA
        (fun i hi => hB _ (sf_qAt_mem _ _ (by omega))) hcin
      simp only [algDep, List.map_id, List.append_nil] at ho
      split_ifs at ho
      · rcases List.mem_append.1 ho with ho | ho
        · exact hm.1 o ho
        · exact hm.2 o ho
      · rcases List.mem_append.1 ho with ho | ho
        · exact hm.2 o (List.mem_reverse.1 ho)
        · exact hm.1 o (List.mem_reverse.1 ho)
  · -- static keys
    show ∀ e ∈ accum _ _ _, _
    apply sf_accum_keys _ _ _ _ _ hcin
    apply sf_foldl_inv _ (fun acc : List (ℕ × ℤ) × List Adder × ℤ => ∀ e ∈ acc.1, e.1 ∈ L.flatMap Reg.qubits)
    · intro e he; simp at he; rw [he]; exact hcin
    · intro acc hacc t ht
      have hS := hTL t ht
      have hSw := hw _ hS
      have hq : ∀ i < (L.getD t.j Reg.empty).width, qAt (L.getD t.j Reg.empty).qubits i ∈ L.flatMap Reg.qubits :=
        fun i hi => sd_mem_flat L _ hS _ (sf_qAt_mem _ _ hi)
      have hin : ∀ e ∈ ((List.range (L.getD t.j Reg.empty).width).filter
          (min (((L.getD rp.d Reg.empty).width - 1) - t.h) (L.getD t.j Reg.empty).width ≤ ·)).foldl
          (fun st i => accum st (qAt (L.getD t.j Reg.empty).qubits i)
            (t.s * 2 ^ t.h * (wts (L.getD t.j Reg.empty).width (f.getD t.j false)).getD i 0)) acc.1,
          e.1 ∈ L.flatMap Reg.qubits := by
        apply sf_foldl_inv _ (fun m : List (ℕ × ℤ) => ∀ e ∈ m, e.1 ∈ L.flatMap Reg.qubits) _ _ hacc
        intro m hm i hi
        have hi' := List.mem_range.1 (List.mem_filter.1 hi).1
        exact sf_accum_keys _ _ _ _ hm (hq i hi')
      unfold sideStep
      dsimp only
      split_ifs
      · exact sf_accum_keys _ _ _ _ hin (hq _ (by omega))
      · exact hin
      · exact hin
  · intro ad had
    obtain ⟨_, hpos, hA, _⟩ := hAd ad had
    exact hA _ (sf_qAt_mem _ _ (by omega))

/-! ## B8: point level -/

theorem sf_ho_of_ops0 (o : Op) : ((∃ c t, o = Op.cnot c t) ∨ (∃ a b t, o = Op.tof a b t)) →
    match o with | .tap _ _ _ => False | .ctap _ _ _ _ => False | _ => True := by
  intro h
  rcases h with ⟨c, t, rfl⟩ | ⟨a, b, t, rfl⟩ <;> trivial

theorem sf_realise_ops (cfg : Cfg) (ctrl : Option ℕ) (l : List Op) (hl : AlgOps0 l) (s : ℕ → Bool) :
    KickForm.run (realise cfg ctrl (l.map Ev.op)) s = AF.run (opsGate l) s := by
  induction l generalizing s with
  | nil => rw [alg_run_nil]; rfl
  | cons o l ih =>
    rw [List.map_cons, ← List.singleton_append, sf_realise_append cfg ctrl _ _ rfl, sf_run_append,
      alg_run_cons]
    have ho := sf_ho_of_ops0 o (hl o (by simp))
    have h1 : KickForm.run (realise cfg ctrl [Ev.op o]) s = AF.run (opsGate [o]) s :=
      sf_realiseOp_run cfg ctrl o ho s
    have h1' : AF.run (opsGate [o]) s = AF.run o.gate s := by
      rw [alg_run_cons, alg_run_nil]; simp
    rw [h1, h1', ih (fun o' ho' => hl o' (by simp [ho']))]

theorem sf_retOps_ops0 (sp : SidePlan) : AlgOps0 (retOps sp) := by
  intro o ho
  rw [alg_retOps_eq] at ho
  obtain ⟨ad, _, ho⟩ := List.mem_flatMap.1 ho
  unfold algRet at ho
  split_ifs at ho
  · exact alg_addNoCarry_ops0 _ _ _ o (List.mem_reverse.1 ho)
  · exact alg_addNoCarry_ops0 _ _ _ o ho

theorem sf_depart_mem (sp : SidePlan) (P : List (List ℕ × Bool × ℤ)) (a : Angle) (e : Ev)
    (he : e ∈ departWith Ev.op sp (blocksAgainst P a)) :
    (∃ ad ∈ sp.adders, ∃ o, e = Ev.op o ∧ (o ∈ majHalf ad.A ad.B sp.cin ∨ o ∈ umaHalf ad.A ad.B sp.cin)) ∨
    (∃ b γ, e = Ev.blk b (P.map fun R => (R.1, R.2.1, a * (γ : ℚ) * (R.2.2 : ℚ))) ∧
      ((∃ x ∈ sp.static, x.1 = b) ∨ ∃ ad ∈ sp.adders, b = qAt ad.A (ad.A.length - 1))) := by
  unfold departWith at he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
    simp only [blocksAgainst, List.mem_singleton] at he
    exact Or.inr ⟨_, _, he, Or.inl ⟨x, hx, rfl⟩⟩
  · obtain ⟨ad, had, he⟩ := List.mem_flatMap.1 he
    split_ifs at he
    · rcases List.mem_append.1 he with he | he
      · rcases List.mem_append.1 he with he | he
        · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 he
          exact Or.inl ⟨ad, had, o, rfl, Or.inl ho⟩
        · simp only [blocksAgainst, List.mem_singleton] at he
          exact Or.inr ⟨_, _, he, Or.inr ⟨ad, had, rfl⟩⟩
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 he
        exact Or.inl ⟨ad, had, o, rfl, Or.inr ho⟩
    · rcases List.mem_append.1 he with he | he
      · rcases List.mem_append.1 he with he | he
        · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 he
          exact Or.inl ⟨ad, had, o, rfl, Or.inr (List.mem_reverse.1 ho)⟩
        · simp only [blocksAgainst, List.mem_singleton] at he
          exact Or.inr ⟨_, _, he, Or.inr ⟨ad, had, rfl⟩⟩
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 he
        exact Or.inl ⟨ad, had, o, rfl, Or.inl (List.mem_reverse.1 ho)⟩

theorem sf_depart_FlagCons (sp : SidePlan) (P : List (List ℕ × Bool × ℤ)) (a : Angle)
    (hPc : ∀ R ∈ P, ∀ R' ∈ P, R.1 = R'.1 → R.2.1 = R'.2.1) :
    sf_FlagCons (departWith Ev.op sp (blocksAgainst P a)) {} := by
  have key : ∀ e ∈ departWith Ev.op sp (blocksAgainst P a), ∀ b regs, e = Ev.blk b regs →
      ∀ R ∈ regs, ∃ R0 ∈ P, R.1 = R0.1 ∧ R.2.1 = R0.2.1 := by
    intro e he b regs hb R hR
    rcases sf_depart_mem sp P a e he with ⟨_, _, o, rfl, _⟩ | ⟨b', γ, rfl, _⟩
    · cases hb
    · cases hb
      obtain ⟨R0, hR0, rfl⟩ := List.mem_map.1 hR
      exact ⟨R0, hR0, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he b regs hb R hR R' hR' h
    obtain ⟨R0, h0, e1, e2⟩ := key e he b regs hb R hR
    obtain ⟨R1, h1, e3, e4⟩ := key e he b regs hb R' hR'
    rw [e2, e4]; exact hPc R0 h0 R1 h1 (by rw [← e1, ← e3, h])
  · intro e he e' he' b regs b' regs' hb hb' R hR R' hR' h
    obtain ⟨R0, h0, e1, e2⟩ := key e he b regs hb R hR
    obtain ⟨R1, h1, e3, e4⟩ := key e' he' b' regs' hb' R' hR'
    rw [e2, e4]; exact hPc R0 h0 R1 h1 (by rw [← e1, ← e3, h])
  · intro e _ b regs _ R _ d hd; simp at hd
  · intro d hd; simp at hd

theorem sf_depart_EvOK (cfg : Cfg) (ctrl : Option ℕ) (L : List Reg) (f : List Bool) (r : List ℤ)
    (rp : RowPlan) (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (F : List ℕ) (P : List (List ℕ × Bool × ℤ)) (a : Angle)
    (hLF : ∀ q ∈ L.flatMap Reg.qubits, q ∉ F) (hP : ∀ R ∈ P, (∀ q ∈ R.1, q ∈ F) ∧ R.1.Nodup)
    (hc : ∀ c, ctrl = some c → c ∉ F ∧ c ∉ L.flatMap Reg.qubits ∧
      (cfg.ctlAnd = true → cfg.t ∉ F ∧ cfg.t ∉ L.flatMap Reg.qubits ∧ c ≠ cfg.t)) :
    sf_EvOK cfg ctrl F (departWith Ev.op (sidePlan L f rp) (blocksAgainst P a)) := by
  obtain ⟨hT, hS, hAd, -, -⟩ := sf_side_targets L f r rp hrp hlen hnd hw
  intro e he
  rcases sf_depart_mem _ P a e he with ⟨ad, had, o, rfl, ho⟩ | ⟨b, γ, rfl, hb⟩
  · have hdep : o ∈ departWith id (sidePlan L f rp) (fun _ _ => []) := by
      rw [alg_departWith_eq]
      refine List.mem_append_right _ (List.mem_flatMap.2 ⟨ad, had, ?_⟩)
      simp only [algDep, List.map_id, List.append_nil]
      split_ifs
      · rcases ho with ho | ho
        · exact List.mem_append_left _ ho
        · exact List.mem_append_right _ ho
      · rcases ho with ho | ho
        · exact List.mem_append_right _ (List.mem_reverse.2 ho)
        · exact List.mem_append_left _ (List.mem_reverse.2 ho)
    have htg := hT o hdep
    have hops : (∃ c t, o = Op.cnot c t) ∨ (∃ a b t, o = Op.tof a b t) := by
      rcases ho with ho | ho
      · exact alg_majHalf_ops0 _ _ _ o ho
      · exact alg_umaHalf_ops0 _ _ _ o ho
    rcases hops with ⟨c, t, rfl⟩ | ⟨a', b', t, rfl⟩
    · have ht := htg t (by simp [sf_targets])
      refine ⟨hLF t ht, fun hs ha t' ht' => ?_, fun c0 hc0 t' ht' h => (hc c0 hc0).2.1 (h ▸ htg t' ht')⟩
      simp only [sf_targets, List.mem_singleton] at ht'; subst ht'
      obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 hs
      exact fun h => ((hc c0 hc0).2.2 ha).2.1 (h ▸ ht)
    · have ht := htg t (by simp [sf_targets])
      refine ⟨hLF t ht, fun hs ha t' ht' => ?_, fun c0 hc0 t' ht' h => (hc c0 hc0).2.1 (h ▸ htg t' ht')⟩
      simp only [sf_targets, List.mem_singleton] at ht'; subst ht'
      obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 hs
      exact fun h => ((hc c0 hc0).2.2 ha).2.1 (h ▸ ht)
  · have hbL : b ∈ L.flatMap Reg.qubits := by
      rcases hb with ⟨x, hx, rfl⟩ | ⟨ad, had, rfl⟩
      · exact hS x hx
      · exact hAd ad had
    refine ⟨hLF b hbL, ?_, ?_⟩
    · intro R hR
      obtain ⟨R0, hR0, rfl⟩ := List.mem_map.1 hR
      exact hP R0 hR0
    · intro c hcc
      obtain ⟨h1, h2, h3⟩ := hc c hcc
      refine ⟨h1, fun h => h2 (h ▸ hbL), fun ha => ?_⟩
      obtain ⟨t1, t2, t3⟩ := h3 ha
      exact ⟨t1, fun h => t2 (h ▸ hbL), t3⟩

theorem sf_depart_Sim (ctrl : Option ℕ) (sp : SidePlan) (spec : Spec) (a : Angle) :
    sf_Sim ctrl (departWith Ev.op sp (blocksAgainst (regsOf spec) a))
      (departWith id sp (tapsAgainst ctrl a (lin spec))) := by
  intro s
  refine sf_departWith_run ctrl sp _ _ (fun q v s' => ?_) s
  rw [sf_blocks_run]
  exact Prod.ext (alg_tapsAgainst_fix ctrl a _ q v s').symm rfl

theorem sf_glue (cfg : Cfg) (ctrl : Option ℕ) (F : List ℕ) (D C : List Ev) (Rops D' C' : List Op)
    (hev : sf_EvOK cfg ctrl F D) (hcons : sf_FlagCons D {}) (hsim : sf_Sim ctrl D D')
    (hCc : sf_Clean cfg ctrl C)
    (hC : ∀ s', (ctrl.isSome → cfg.ctlAnd = true → s' cfg.t = false) →
      KickForm.run (realise cfg ctrl C) s' = AF.run (opsGate C') s')
    (hR : AlgOps0 Rops) (s : ℕ → Bool) (ht : ctrl.isSome → cfg.ctlAnd = true → s cfg.t = false) :
    KickForm.run (realise cfg ctrl (D ++ [Ev.fl] ++ C ++ Rops.map Ev.op)) s =
      AF.run (opsGate (D' ++ C' ++ Rops)) s := by
  have hseg := (sf_segment cfg ctrl F D {} hev hcons (fun d hd => by simp at hd)
    (fun c _ d hd => by simp at hd) ⟨List.nodup_nil, List.nodup_nil⟩ s ht).2.2
  rw [sf_realise_append cfg ctrl (D ++ [Ev.fl] ++ C) _
      (sf_Clean_append _ _ _ _ (sf_Clean_fl _ _ _) hCc _ rfl),
    sf_realise_append cfg ctrl (D ++ [Ev.fl]) C (sf_Clean_fl _ _ _ _ rfl),
    sf_run_append, sf_run_append, alg_run_append, alg_run_append,
    sf_realise_eq cfg ctrl (D ++ [Ev.fl]), (sf_segment_flush cfg ctrl F D hev hcons s ht).1, hsim s]
  rw [hsim s] at hseg
  rw [hC _ hseg, sf_realise_ops cfg ctrl Rops hR]

theorem sf_getD_sub (L : List Reg) (j q : ℕ) (hq : q ∈ (L.getD j Reg.empty).qubits) :
    q ∈ L.flatMap Reg.qubits := by
  by_cases hj : j < L.length
  · exact sd_mem_flat L _ (sd_getD_mem L j hj) q hq
  · rw [List.getD_eq_default _ _ (by omega)] at hq
    simp [Reg.empty] at hq

theorem sf_regsOf_row_cons (r : List ℤ) (L : List Reg) (f : List Bool)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width) (hlen : L.length = r.length) :
    (∀ R ∈ regsOf (.row r L f), (∀ q ∈ R.1, q ∈ L.flatMap Reg.qubits) ∧ R.1.Nodup) ∧
    (∀ R ∈ regsOf (.row r L f), ∀ R' ∈ regsOf (.row r L f), R.1 = R'.1 → R.2.1 = R'.2.1) := by
  have hmem : ∀ R ∈ regsOf (.row r L f), ∃ j < L.length,
      R = ((L.getD j Reg.empty).qubits, f.getD j false, r.getD j 0) := by
    intro R hR
    simp only [regsOf, List.mem_filterMap, List.mem_range] at hR
    obtain ⟨j, hj, h⟩ := hR
    split_ifs at h
    cases h
    exact ⟨j, by omega, rfl⟩
  have hpw := (List.nodup_flatMap.1 hnd).2
  refine ⟨?_, ?_⟩
  · intro R hR
    obtain ⟨j, hj, rfl⟩ := hmem R hR
    exact ⟨fun q hq => sf_getD_sub L j q hq, (L.getD j Reg.empty).nodup⟩
  · intro R hR R' hR' h
    obtain ⟨j, hj, rfl⟩ := hmem R hR
    obtain ⟨j', hj', rfl⟩ := hmem R' hR'
    simp only at h ⊢
    by_cases hjj : j = j'
    · rw [hjj]
    · exfalso
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at h
      have hpos := hw _ (List.getElem_mem hj)
      have hne : L[j].qubits ≠ [] := by
        intro h0; simp only [Reg.width, h0, List.length_nil] at hpos; omega
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
      rcases Nat.lt_or_gt_of_ne hjj with hlt | hlt
      · exact (List.pairwise_iff_getElem.1 hpw j j' hj hj' hlt) hq (h ▸ hq)
      · exact (List.pairwise_iff_getElem.1 hpw j' j hj' hj hlt) (h ▸ hq) hq

theorem sf_pointZ (cfg : Cfg) (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X : Reg) (r : List ℤ) (Lz : List Reg)
    (f : List Bool) (rp : RowPlan) (hp : planRow r f = some rp) (hlen : Lz.length = r.length)
    (hnd : (Lz.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ Lz, 0 < R.width)
    (hdj : ∀ q ∈ X.qubits, q ∉ Lz.flatMap Reg.qubits)
    (hc : ∀ c, ctrl = some c → c ∉ X.qubits ∧ c ∉ Lz.flatMap Reg.qubits)
    (htx : ctrl.isSome → cfg.ctlAnd = true →
      cfg.t ∉ X.qubits ∧ cfg.t ∉ Lz.flatMap Reg.qubits ∧ ∀ c, ctrl = some c → c ≠ cfg.t)
    (s : ℕ → Bool) (ht : ctrl.isSome → cfg.ctlAnd = true → s cfg.t = false) :
    KickForm.run (realise cfg ctrl (evalPPzK l ctrl a (.reg X false) (.row r Lz f))) s =
      AF.run (opsGate (evalPPz l ctrl a (.reg X false) (.row r Lz f))) s := by
  simp only [evalPPzK, evalPPz, hp]
  have hRz := (sf_side_targets Lz f r rp hp hlen hnd hw).2.2.2.1
  refine sf_glue cfg ctrl X.qubits _ _ _ _ _
    (sf_depart_EvOK cfg ctrl Lz f r rp hp hlen hnd hw X.qubits _ _
      (fun q hq hx => hdj q hx hq) ?_ ?_)
    (sf_depart_FlagCons _ _ _ ?_) (sf_depart_Sim _ _ _ _) (sf_Clean_callChildK _ _ _ _ _ _ _ _) ?_
    (sf_retOps_ops0 _) s ht
  · intro R hR; simp only [regsOf, List.mem_singleton] at hR; subst hR
    exact ⟨fun q hq => hq, X.nodup⟩
  · intro c hcc
    have hcs : ctrl.isSome := by rw [hcc]; rfl
    refine ⟨(hc c hcc).1, (hc c hcc).2, fun ha => ?_⟩
    obtain ⟨t1, t2, t3⟩ := htx hcs ha
    exact ⟨t1, t2, t3 c hcc⟩
  · intro R hR R' hR' _
    simp only [regsOf, List.mem_singleton] at hR hR'; subst hR; subst hR'; rfl
  · intro s' hs'
    refine sf_callChild_run cfg l ctrl _ X _ false false ?_ ?_ s' hs' ?_
    · intro q hq hq'; exact hdj q hq (hRz q hq')
    · intro c hcc; exact ⟨(hc c hcc).1, fun h => (hc c hcc).2 (hRz _ h)⟩
    · intro hs ha
      obtain ⟨t1, t2, t3⟩ := htx hs ha
      exact ⟨t1, fun h => t2 (hRz _ h), t3⟩

theorem sf_point_row (cfg : Cfg) (l : ℕ) (ctrl : Option ℕ) (a : Angle) (r : List ℤ) (f : List Bool)
    (Lx Lz : List Reg) (rp : RowPlan) (hp : planRow r f = some rp)
    (hLx : Lx.length = r.length) (hLz : Lz.length = r.length)
    (hndx : (Lx.flatMap Reg.qubits).Nodup) (hndz : (Lz.flatMap Reg.qubits).Nodup)
    (hwx : ∀ R ∈ Lx, 0 < R.width) (hwz : ∀ R ∈ Lz, 0 < R.width)
    (hdisj : List.Disjoint (Lx.flatMap Reg.qubits) (Lz.flatMap Reg.qubits))
    (hc : ∀ c, ctrl = some c → c ∉ Lx.flatMap Reg.qubits ∧ c ∉ Lz.flatMap Reg.qubits)
    (htx : ctrl.isSome → cfg.ctlAnd = true → cfg.t ∉ Lx.flatMap Reg.qubits ∧
      cfg.t ∉ Lz.flatMap Reg.qubits ∧ ∀ c, ctrl = some c → c ≠ cfg.t)
    (s : ℕ → Bool) (ht : ctrl.isSome → cfg.ctlAnd = true → s cfg.t = false) :
    KickForm.run (realise cfg ctrl (departWith Ev.op (sidePlan Lx f rp) (blocksAgainst (regsOf (.row r Lz f)) a) ++
        [Ev.fl] ++ evalPPzK l ctrl a (.reg (sidePlan Lx f rp).R false) (.row r Lz f) ++
        (retOps (sidePlan Lx f rp)).map Ev.op)) s =
      AF.run (opsGate (departWith id (sidePlan Lx f rp) (tapsAgainst ctrl a (lin (.row r Lz f))) ++
        evalPPz l ctrl a (.reg (sidePlan Lx f rp).R false) (.row r Lz f) ++ retOps (sidePlan Lx f rp))) s := by
  have hRx := (sf_side_targets Lx f r rp hp hLx hndx hwx).2.2.2.1
  have hreg := sf_regsOf_row_cons r Lz f hndz hwz hLz
  refine sf_glue cfg ctrl (Lz.flatMap Reg.qubits) _ _ _ _ _
    (sf_depart_EvOK cfg ctrl Lx f r rp hp hLx hndx hwx _ _ _
      (fun q hq hz => hdisj hq hz) hreg.1 ?_)
    (sf_depart_FlagCons _ _ _ hreg.2) (sf_depart_Sim _ _ _ _) (sf_Clean_evalPPzK _ _ _ _ _ _) ?_
    (sf_retOps_ops0 _) s ht
  · intro c hcc
    have hcs : ctrl.isSome := by rw [hcc]; rfl
    refine ⟨(hc c hcc).2, (hc c hcc).1, fun ha => ?_⟩
    obtain ⟨t1, t2, t3⟩ := htx hcs ha
    exact ⟨t2, t1, t3 c hcc⟩
  · intro s' hs'
    refine sf_pointZ cfg l ctrl a _ r Lz f rp hp hLz hndz hwz (fun q hq hz => hdisj (hRx q hq) hz)
      (fun c hcc => ⟨fun h => (hc c hcc).1 (hRx _ h), (hc c hcc).2⟩) ?_ s' hs'
    intro hs ha
    obtain ⟨t1, t2, t3⟩ := htx hs ha
    exact ⟨fun h => t1 (hRx _ h), t2, t3⟩

theorem sf_point_sim (cfg : Cfg) (k W : ℕ) (hk : 2 ≤ k) (hW : 1 ≤ W) (x z : Reg)
    (hx : k * W ≤ x.width) (hz : k * W ≤ z.width) (hxz : x.qubits.Disjoint z.qubits)
    (pt : Operations.Point) (hpt : (planRow (row k pt) (limbFlags k true)).isSome)
    (ctrl : Option ℕ) (hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits)
    (l : ℕ) (α : Angle) (s : ℕ → Bool)
    (ht : ctrl.isSome → cfg.ctlAnd = true → s cfg.t = false)
    (htx : ctrl.isSome → cfg.ctlAnd = true →
      cfg.t ∉ x.qubits ∧ cfg.t ∉ z.qubits ∧ ∀ c, ctrl = some c → c ≠ cfg.t) :
    KickForm.run (realise cfg ctrl (evalPPK l ctrl α
        (.row (row k pt) (limbs x k W) (limbFlags k true))
        (.row (row k pt) (limbs z k W) (limbFlags k true)))) s =
      AF.run (opsGate (evalPP l ctrl α
        (.row (row k pt) (limbs x k W) (limbFlags k true))
        (.row (row k pt) (limbs z k W) (limbFlags k true)))) s := by
  obtain ⟨rp, hp⟩ := Option.isSome_iff_exists.1 hpt
  obtain ⟨hx1, hx2, hx3, hx4, -⟩ := limbs_struct x k W (by omega) (by omega) hx
  obtain ⟨hz1, hz2, hz3, hz4, -⟩ := limbs_struct z k W (by omega) (by omega) hz
  have hrl : (row k pt).length = k := by simp [row]
  have hdisj : List.Disjoint ((limbs x k W).flatMap Reg.qubits) ((limbs z k W).flatMap Reg.qubits) := by
    rw [hx2, hz2]; exact hxz
  have hc' : ∀ c, ctrl = some c → c ∉ (limbs x k W).flatMap Reg.qubits ∧
      c ∉ (limbs z k W).flatMap Reg.qubits := by rw [hx2, hz2]; exact hc
  have htx' : ctrl.isSome → cfg.ctlAnd = true → cfg.t ∉ (limbs x k W).flatMap Reg.qubits ∧
      cfg.t ∉ (limbs z k W).flatMap Reg.qubits ∧ ∀ c, ctrl = some c → c ≠ cfg.t := by
    rw [hx2, hz2]; exact htx
  have hrow := fun a => sf_point_row cfg l ctrl a (row k pt) (limbFlags k true) (limbs x k W) (limbs z k W)
    rp hp (by rw [hx1, hrl]) (by rw [hz1, hrl]) hx3 hz3 hx4 hz4 hdisj hc' htx' s ht
  unfold evalPPK evalPP
  rcases hs : support (row k pt) with _ | ⟨j, _ | ⟨j2, rest⟩⟩
  · simp only [AF.norm, hs, hp]
    exact hrow _
  · by_cases hj : ((row k pt).getD j 0).natAbs = 1
    · simp only [AF.norm, hs, hj, ite_true, evalPPzK, evalPPz]
      refine sf_callChild_run cfg l ctrl _ _ _ _ _ ?_ ?_ s ht ?_
      · intro q hq hq'
        exact hdisj (sf_getD_sub _ _ _ hq) (sf_getD_sub _ _ _ hq')
      · intro c hcc
        exact ⟨fun h => (hc' c hcc).1 (sf_getD_sub _ _ _ h), fun h => (hc' c hcc).2 (sf_getD_sub _ _ _ h)⟩
      · intro hs' ha
        obtain ⟨t1, t2, t3⟩ := htx' hs' ha
        exact ⟨fun h => t1 (sf_getD_sub _ _ _ h), fun h => t2 (sf_getD_sub _ _ _ h), t3⟩
    · simp only [AF.norm, hs, hj, ite_false, hp]
      exact hrow _
  · simp only [AF.norm, hs, hp]
    exact hrow _

/-! ## B11: thm:node -/

theorem sf_run_flatMap (cfg : Cfg) (ctrl : Option ℕ) {N : Type} (g : N → List Ev) (p : N → List Op)
    (ls : List N) (s : ℕ → Bool)
    (hclean : ∀ l ∈ ls, (sf_realiseFrom cfg ctrl (g l) ([], {})).2 = {})
    (h : ∀ l ∈ ls, KickForm.run (realise cfg ctrl (g l)) s = AF.run (opsGate (p l)) s ∧
      (AF.run (opsGate (p l)) s).1 = s) :
    KickForm.run (realise cfg ctrl (ls.flatMap g)) s = AF.run (opsGate (ls.flatMap p)) s := by
  induction ls with
  | nil => simp only [List.flatMap_nil]; rw [alg_run_nil]; rfl
  | cons a t ih =>
    have ha := h a (by simp)
    have iht := ih (fun l hl => hclean l (by simp [hl])) (fun l hl => h l (by simp [hl]))
    rw [List.flatMap_cons, List.flatMap_cons, sf_realise_append cfg ctrl _ _ (hclean a (by simp)),
      sf_run_append, alg_run_append, ha.1, ha.2, iht]

/-- B11a: node-level simulation. -/
theorem sf_node_sim (cfg : Cfg) (T : ToomCookTable) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg)
    (_hT : T.Admissible) (hd : ExtReg.ActiveDisjoint x z) (hsh : Shaveable T x.width z.width)
    (hc : ∀ c, ctrl = some c → c ∉ x.active.qubits ∧ c ∉ z.active.qubits)
    (s : ℕ → Bool) (ht : ctrl.isSome → cfg.ctlAnd = true → s cfg.t = false)
    (htx : ctrl.isSome → cfg.ctlAnd = true →
      cfg.t ∉ x.active.qubits ∧ cfg.t ∉ z.active.qubits ∧ ∀ c, ctrl = some c → c ≠ cfg.t) :
    KickForm.run (realise cfg ctrl (nodeOpsK T.k T.pts (weight T x z) ctrl phi x.active z.active
        (phaseLimbWidth x z T.k))) s =
      AF.run (opsGate (nodeOps T.k T.pts (weight T x z) ctrl phi x.active z.active
        (phaseLimbWidth x z T.k))) s := by
  have hsh' := hsh
  simp only [Shaveable, shaveable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsh'
  obtain ⟨hW0, hplan⟩ := hsh'
  have hW : 1 ≤ phaseLimbWidth x z T.k := hW0
  have hk2 : 2 ≤ T.k := T.hk
  have hkx : T.k * phaseLimbWidth x z T.k ≤ x.active.width := by
    have h1 : phaseLimbWidth x z T.k ≤ x.width / T.k := min_le_left _ _
    have h2 : T.k * (x.width / T.k) ≤ x.width := Nat.mul_div_le _ _
    exact le_trans (Nat.mul_le_mul_left _ h1) h2
  have hkz : T.k * phaseLimbWidth x z T.k ≤ z.active.width := by
    have h1 : phaseLimbWidth x z T.k ≤ z.width / T.k := min_le_right _ _
    have h2 : T.k * (z.width / T.k) ≤ z.width := Nat.mul_div_le _ _
    exact le_trans (Nat.mul_le_mul_left _ h1) h2
  have hdq : List.Disjoint x.active.qubits z.active.qubits := hd
  unfold nodeOpsK nodeOps
  refine sf_run_flatMap cfg ctrl _ _ _ s (fun l _ => sf_point_clean _ _ _ _ _ _) ?_
  intro l hl
  have hl' : l < T.pts.length := List.mem_range.mp hl
  have hpl := hplan (T.pts.getD l (.int 0)) (by
    rw [List.getD_eq_getElem _ _ hl']
    exact List.getElem_mem hl')
  refine ⟨sf_point_sim cfg T.k (phaseLimbWidth x z T.k) hk2 hW x.active z.active hkx hkz hdq _ hpl
    ctrl hc l _ s ht htx, ?_⟩
  rw [evalPP_point_run T.k (phaseLimbWidth x z T.k) hk2 hW x.active z.active hkx hkz hdq _ hpl ctrl hc]

theorem sf_node : AF.KickForm.NodeKickStmt := by
  intro cfg T ctrl phi x z hT hod hsh hc ht1 ht2 s hs
  have hAD : ExtReg.ActiveDisjoint x z := by
    intro q hqa hqb
    exact hod (List.mem_append_left _ hqa) (List.mem_append_left _ hqb)
  have hown : ∀ (e : ExtReg) q, q ∉ e.ownedQubits → q ∉ e.active.qubits :=
    fun e q h h' => h (List.mem_append_left _ h')
  have hsim := sf_node_sim cfg T ctrl phi x z hT hAD hsh
    (fun c hc' => ⟨hown x c (hc c hc').1, hown z c (hc c hc').2.1⟩)
    s (fun _ _ => hs)
    (fun _ _ => ⟨hown x _ ht1, hown z _ ht2, fun c hc' => (hc c hc').2.2⟩)
  rw [hsim]
  cases ctrl with
  | none =>
    have := body_run T phi x z hT.1 hsh hAD s
    simpa [body, bodyOps] using this
  | some c =>
    have := cbody_run T c phi x z hT.1 hsh hAD (hown x c (hc c rfl).1) (hown z c (hc c rfl).2.1) s
    simpa [cBody, cBodyOps, Option.all] using this


theorem sf_leaf : LeafKickStmt := by
  intro cfg a X Z sx sz hXZ s
  rw [sf_leaf_run cfg a X Z sx sz hXZ s]
  have hw : Z.width = Z.qubits.length := rfl
  simp only [sf_valZ, hw, Int.cast_list_sum, List.map_map, Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro i _
  split_ifs <;> simp

end SFB

namespace SFS

/-!
# Site-kick path of skeleton A (P-AF11): thm:site

Nodes A1, A2 (A2a, A2), A3, A4 (+ A4b), A5, A6 and the deliverable `sf_siteKick`.
Changes w.r.t. SkeletonA.lean: `sf_A4b_site_unfold` lost the hypothesis `hd` (not needed: the only
non-syntactic step is the commutation of two CNOTs with a common control, which needs no distinctness);
`sf_A3_bwd_site_eq` keeps its hypotheses (unused) and `sf_A3_bwd_site_eq'` is the hypothesis-free version.
-/

open Shor Shor.AF Shor.AF.Kick

/-! ## Simulator -/

/-- Bit-level action of one kick gate (degenerate `cnot c c`, repeated-wire Toffolis are the identity, as
`cnotBasis`/`toffoliBasis`); the phase is in units of `π` (`z`, `cz` add `1`, `ph q num` adds `2 num / 2^W`). -/
def sf_step (W : ℕ) (st : (ℕ → Bool) × ℚ) : KG → (ℕ → Bool) × ℚ
  | .cnot c t => (if c = t then st.1 else Function.update st.1 t (xor (st.1 t) (st.1 c)), st.2)
  | .tof a b t =>
      (if a = b ∨ a = t ∨ b = t then st.1
        else Function.update st.1 t (xor (st.1 t) (st.1 a && st.1 b)), st.2)
  | .x q => (Function.update st.1 q (!st.1 q), st.2)
  | .z q => (st.1, if st.1 q then st.2 + 1 else st.2)
  | .cz a b => (st.1, if st.1 a && st.1 b then st.2 + 1 else st.2)
  | .ph q num => (st.1, if st.1 q then st.2 + 2 * (num : ℚ) / 2 ^ W else st.2)

/-- Run a kick gate list on a bit vector: output bits and accumulated phase (units of `π`). -/
def sf_simK (W : ℕ) (ops : List KG) (s : ℕ → Bool) : (ℕ → Bool) × ℚ :=
  ops.foldl (sf_step W) (s, 0)

/-- The bit vector of a basis state. -/
def sf_bits {Basis : Type*} [RegEncoding Basis] (b : Basis) : ℕ → Bool := fun q => RegEncoding.bit q b

/-! ## Arithmetic helpers -/

/-- Majority (carry of `α + ξ + γ`). -/
def sf_maj (α ξ γ : Bool) : Bool := (α && ξ) || (γ && xor α ξ)

/-- Carries of a ripple adder: `cy 0 = false`, `cy (i+1) = maj (α i) (ξ i) (cy i)`. -/
def sf_cy (α ξ : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | i + 1 => sf_maj (α i) (ξ i) (sf_cy α ξ i)

/-- `∑_{i<n} f i 2^i` -/
def sf_val (n : ℕ) (f : ℕ → Bool) : ℕ := ∑ i ∈ Finset.range n, 2 ^ i * (f i).toNat

/-- Bit read by an optional addend wire (`none` is the constant `0`). -/
def sf_alpha (s : ℕ → Bool) (o : Option ℕ) : Bool := (o.map s).getD false

/-! ## Generic ripple step and chain (bridges to `rowOps` / `siteKickOps`, A4a/A4b) -/

/-- One ripple step `i`: addend wire `ai`, sum wire `x`, carry-in `ci`, carry-out `co`
(this is the `step` of `rowOps`; the bridge `sf_A4a_row_unfold` is stated below). -/
def sf_rstep (ai : Option ℕ) (i x ci co : ℕ) : List KG × List KG :=
  match ai with
  | some a =>
      if i = 0 then ([.tof a x co], [.tof a x co, .cnot a x])
      else
        ([.cnot ci a, .cnot ci x, .tof a x co, .cnot ci co, .cnot ci a],
         [.cnot ci a, .cnot ci co, .tof a x co, .cnot ci a, .cnot a x])
  | none =>
      if i = 0 then ([], []) else ([.tof x ci co], [.tof x ci co, .cnot ci x])

def sf_chainF (a : ℕ → Option ℕ) (x c : ℕ → ℕ) (n : ℕ) : List KG :=
  ((List.range n).map fun i => sf_rstep (a i) i (x i) (c i) (c (i + 1))).flatMap (·.1)

def sf_chainB (a : ℕ → Option ℕ) (x c : ℕ → ℕ) (n : ℕ) : List KG :=
  ((List.range n).map fun i => sf_rstep (a i) i (x i) (c i) (c (i + 1))).reverse.flatMap (·.2)

/-- The `mid` block of `rowOps` (for `L ≥ 2`; bridge `sf_A4a_row_unfold`). -/
def sf_rowMid (a : ℕ → Option ℕ) (L : ℕ) (x c : ℕ → ℕ) : List KG :=
  let qd := L - 2
  (if qd = 0 then
    match a qd with
    | some aq => [.cz aq (x 0), .cnot aq (x 0)]
    | none => []
  else match a qd with
    | some aq => [.cnot (c qd) aq, .cnot (c qd) (x qd), .cz aq (x qd), .z (c qd), .cnot (c qd) aq, .cnot aq (x qd)]
    | none => [.cz (x qd) (c qd), .cnot (c qd) (x qd)]) ++
  (match a (L - 1) with | some t => [.z t] | none => [])

/-- Wire hypotheses of an `n`-step ripple chain on a state `s`. -/
def sf_ChainOK (a : ℕ → Option ℕ) (x c : ℕ → ℕ) (n : ℕ) (s : ℕ → Bool) : Prop :=
  (∀ i < n, ∀ j < n, x i = x j → i = j) ∧
  (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → c i = c j → i = j) ∧
  (∀ i < n, ∀ j, 1 ≤ j → j ≤ n → x i ≠ c j) ∧
  (∀ i < n, ∀ w, a i = some w → (∀ j < n, w ≠ x j) ∧ (∀ j, 1 ≤ j → j ≤ n → w ≠ c j)) ∧
  (∀ j, 1 ≤ j → j ≤ n → s (c j) = false)

/-! ## Register kick helpers (copies of the inline `a` / row of `regKickOps`, bridged by A10a) -/

/-- The addend wire function of a register kick row (`some V[i+t]`, sign wire, or `none`). -/
def sf_addend (V : List ℕ) (signed : Bool) (t i : ℕ) : Option ℕ :=
  if i + t < V.length then some (V.getD (i + t) 0)
  else if signed then some (V.getD (V.length - 1) 0) else none

/-- One row of `regKickOps`. -/
def sf_regRow (V : List ℕ) (signed : Bool) (W G : ℕ) (g c : ℕ → ℕ) (r : ℕ × ℤ) : List KG :=
  let s : ℤ := (r.1 : ℤ) - G
  let lo := s.toNat
  rowOps (sf_addend V signed (-s).toNat) (W - lo) r.2 (fun i => g (lo + i)) c

/-- The register's value on the bits `s` as `realisedTurns` takes it. -/
def sf_vOf (V : Reg) (signed : Bool) (s : ℕ → Bool) : ℤ :=
  if signed then AF.sval (ExtReg.ofReg V) s else AF.uval V s

/-- The term a row `(j, d)` contributes (without `d`): `v 2^s` or `⌊v / 2^{-s}⌋`. -/
def sf_rowTerm (v : ℤ) (G j : ℕ) : ℤ :=
  let s : ℤ := (j : ℤ) - G
  if 0 ≤ s then v * 2 ^ s.toNat else v / 2 ^ (-s).toNat

/-- Wire hypotheses of a register kick on `g c : ℕ → ℕ` (`g 0..W-1` gradient, `c 1..W-2` carries) and `Vq`. -/
def sf_RegOK (W : ℕ) (Vq : List ℕ) (g c : ℕ → ℕ) : Prop :=
  (∀ i < W, ∀ j < W, g i = g j → i = j) ∧
  (∀ i j, 1 ≤ i → i ≤ W - 2 → 1 ≤ j → j ≤ W - 2 → c i = c j → i = j) ∧
  (∀ i < W, ∀ j, 1 ≤ j → j ≤ W - 2 → g i ≠ c j) ∧
  (∀ p ∈ Vq, (∀ i < W, p ≠ g i) ∧ (∀ j, 1 ≤ j → j ≤ W - 2 → p ≠ c j))

/-- The maps on catalyst values. Site: low `L = W-3` bits get `+ qb*Klo`, high 3 bits kept. -/
def sf_sigmaSite (W K qb k : ℕ) : ℕ :=
  (k - k % 2 ^ (W - 3)) + (k % 2 ^ (W - 3) + qb * (K % 2 ^ W % 2 ^ (W - 3))) % 2 ^ (W - 3)

/-- Reg: low `W-1` bits get `+ N`, top bit kept. -/
def sf_sigmaReg (W N k : ℕ) : ℕ := (k % 2 ^ (W - 1) + N) % 2 ^ (W - 1) + 2 ^ (W - 1) * (k / 2 ^ (W - 1))

/-- NAF gap invariant: positions `≥ p`, consecutive gap `≥ 2`. -/
def sf_Pgap : List (ℕ × ℤ) → ℕ → Prop
  | [], _ => True
  | r :: l, p => p ≤ r.1 ∧ sf_Pgap l (r.1 + 2)

/-- Targets of carry Toffolis, in order. -/
def sf_tofTargets (isCarry : ℕ → Bool) (ops : List KG) : List ℕ :=
  ops.filterMap fun o => match o with | .tof _ _ t => if isCarry t then some t else none | _ => none

/-- The toggle of `andCount`'s fold. -/
def sf_toggle (st : List ℕ × ℕ) (t : ℕ) : List ℕ × ℕ :=
  if st.1.contains t then (st.1.erase t, st.2) else (t :: st.1, st.2 + 1)

/-- `∑_{i<W+G+1} f(p+2i)`, `f(j) = W - (j - G) - 2` (Nat subtraction). -/
def sf_S (W G p : ℕ) : ℕ := ∑ i ∈ Finset.range (W + G + 1), (W - ((p + 2 * i) - G) - 2)


/-! ## simK algebra -/

theorem sf_step_phase (W : ℕ) (st : (ℕ → Bool) × ℚ) (o : KG) :
    sf_step W st o = ((sf_step W (st.1, 0) o).1, st.2 + (sf_step W (st.1, 0) o).2) := by
  cases o <;> simp only [sf_step] <;> (try split_ifs) <;> simp

theorem sf_foldl_shift (W : ℕ) (ops : List KG) : ∀ st : (ℕ → Bool) × ℚ,
    ops.foldl (sf_step W) st = ((sf_simK W ops st.1).1, st.2 + (sf_simK W ops st.1).2) := by
  induction ops with
  | nil => intro st; simp [sf_simK]
  | cons o ops ih =>
    intro st
    have e1 := ih (sf_step W st o)
    have e2 := ih (sf_step W (st.1, 0) o)
    have e3 := sf_step_phase W st o
    simp only [sf_simK, List.foldl_cons] at e1 e2 ⊢
    rw [e1, e2]
    rw [e3]
    simp [add_assoc]

theorem sf_simK_nil (W : ℕ) (s : ℕ → Bool) : sf_simK W [] s = (s, 0) := rfl

theorem sf_simK_cons (W : ℕ) (o : KG) (ops : List KG) (s : ℕ → Bool) :
    sf_simK W (o :: ops) s = ((sf_simK W ops (sf_step W (s, 0) o).1).1,
      (sf_step W (s, 0) o).2 + (sf_simK W ops (sf_step W (s, 0) o).1).2) := by
  have := sf_foldl_shift W ops (sf_step W (s, 0) o)
  simpa [sf_simK] using this

theorem sf_simK_append (W : ℕ) (l1 l2 : List KG) (s : ℕ → Bool) :
    sf_simK W (l1 ++ l2) s = ((sf_simK W l2 (sf_simK W l1 s).1).1,
      (sf_simK W l1 s).2 + (sf_simK W l2 (sf_simK W l1 s).1).2) := by
  induction l1 generalizing s with
  | nil => simp [sf_simK_nil]
  | cons o l1 ih =>
    rw [List.cons_append, sf_simK_cons, ih, sf_simK_cons]
    simp [add_assoc]

/-! ## A3 -/

theorem sf_A3_fwd (W : ℕ) (a x ci co : ℕ) (s : ℕ → Bool)
    (h : a ≠ x ∧ a ≠ ci ∧ a ≠ co ∧ x ≠ ci ∧ x ≠ co ∧ ci ≠ co) (hco : s co = false) :
    sf_simK W [.cnot ci a, .cnot ci x, .tof a x co, .cnot ci co, .cnot ci a] s =
      (Function.update (Function.update s x (xor (s x) (s ci))) co (sf_maj (s a) (s x) (s ci)), 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e1 := h1.symm; have e2 := h2.symm; have e3 := h3.symm; have e4 := h4.symm; have e5 := h5.symm; have e6 := h6.symm
  simp only [sf_simK, sf_step, List.foldl_cons, List.foldl_nil]
  refine Prod.ext ?_ (by simp)
  funext w
  by_cases hx : w = x <;> by_cases hc : w = co <;> by_cases ha : w = a <;> by_cases hci : w = ci <;>
    simp_all [Function.update_apply, sf_maj]
  all_goals (generalize s a = A at *; generalize s x = X at *; generalize s ci = C at *; revert A X C; decide)

theorem sf_A3_bwd_row (W : ℕ) (a x ci co : ℕ) (s : ℕ → Bool)
    (h : a ≠ x ∧ a ≠ ci ∧ a ≠ co ∧ x ≠ ci ∧ x ≠ co ∧ ci ≠ co)
    (hco : s co = sf_maj (s a) (xor (s x) (s ci)) (s ci)) :
    sf_simK W [.cnot ci a, .cnot ci co, .tof a x co, .cnot ci a, .cnot a x] s =
      (Function.update (Function.update s co false) x (xor (s x) (s a)), 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e1 := h1.symm; have e2 := h2.symm; have e3 := h3.symm; have e4 := h4.symm; have e5 := h5.symm; have e6 := h6.symm
  simp only [sf_simK, sf_step, List.foldl_cons, List.foldl_nil]
  refine Prod.ext ?_ (by simp)
  funext w
  by_cases hx : w = x <;> by_cases hc : w = co <;> by_cases ha : w = a <;> by_cases hci : w = ci <;>
    simp_all [sf_maj]
  all_goals (clear hco; generalize s a = A at *; generalize s x = X at *; generalize s ci = C at *; revert A X C; decide)

theorem sf_A3_fwd_none (W : ℕ) (x ci co : ℕ) (s : ℕ → Bool)
    (h : x ≠ ci ∧ x ≠ co ∧ ci ≠ co) (hco : s co = false) :
    sf_simK W [.tof x ci co] s = (Function.update s co (s x && s ci), 0) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := h1.symm; have e2 := h2.symm; have e3 := h3.symm
  simp [sf_simK, sf_step, h1, h2, h3, hco]

theorem sf_A3_bwd_none (W : ℕ) (x ci co : ℕ) (s : ℕ → Bool)
    (h : x ≠ ci ∧ x ≠ co ∧ ci ≠ co) (hco : s co = (s x && s ci)) :
    sf_simK W [.tof x ci co, .cnot ci x] s =
      (Function.update (Function.update s co false) x (xor (s x) (s ci)), 0) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := h1.symm; have e2 := h2.symm; have e3 := h3.symm
  simp only [sf_simK, sf_step, List.foldl_cons, List.foldl_nil]
  refine Prod.ext ?_ (by simp)
  funext w
  by_cases hx : w = x <;> by_cases hc : w = co <;> by_cases hci : w = ci <;>
    simp_all

theorem sf_A3_first_fwd (W : ℕ) (a x co : ℕ) (s : ℕ → Bool)
    (h : a ≠ x ∧ a ≠ co ∧ x ≠ co) (hco : s co = false) :
    sf_simK W [.tof a x co] s = (Function.update s co (s a && s x), 0) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := h1.symm; have e2 := h2.symm; have e3 := h3.symm
  simp [sf_simK, sf_step, h1, h2, h3, hco]

theorem sf_A3_first_bwd (W : ℕ) (a x co : ℕ) (s : ℕ → Bool)
    (h : a ≠ x ∧ a ≠ co ∧ x ≠ co) (hco : s co = (s a && s x)) :
    sf_simK W [.tof a x co, .cnot a x] s =
      (Function.update (Function.update s co false) x (xor (s x) (s a)), 0) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := h1.symm; have e2 := h2.symm; have e3 := h3.symm
  simp only [sf_simK, sf_step, List.foldl_cons, List.foldl_nil]
  refine Prod.ext ?_ (by simp)
  funext w
  by_cases hx : w = x <;> by_cases hc : w = co <;> by_cases ha : w = a <;>
    simp_all

/-! ## val lemmas -/

theorem sf_val_succ (n : ℕ) (f : ℕ → Bool) : sf_val (n + 1) f = sf_val n f + 2 ^ n * (f n).toNat := by
  simp [sf_val, Finset.sum_range_succ]

theorem sf_val_lt (n : ℕ) (f : ℕ → Bool) : sf_val n f < 2 ^ n := by
  induction n with
  | zero => simp [sf_val]
  | succ n ih =>
    rw [sf_val_succ]
    have : (f n).toNat ≤ 1 := by cases f n <;> simp
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    nlinarith

theorem sf_val_testBit (n : ℕ) (f : ℕ → Bool) : ∀ i < n, (sf_val n f).testBit i = f i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [sf_val_succ, add_comm, Nat.testBit_two_pow_mul_add _ (sf_val_lt n f)]
    by_cases h : i < n
    · simp [h, ih i h]
    · have : i = n := by omega
      subst this
      simp
      cases f i <;> simp

theorem sf_val_testBit_self (n k : ℕ) : sf_val n (fun i => k.testBit i) = k % 2 ^ n := by
  induction n with
  | zero => simp [sf_val, Nat.mod_one]
  | succ n ih =>
    rw [sf_val_succ, ih, Nat.mod_pow_succ]
    have h2 := Nat.mod_two_eq_zero_or_one (k / 2 ^ n)
    rcases h2 with h2 | h2 <;> simp [Nat.testBit_eq_decide_div_mod_eq, h2]

theorem sf_simK_congr_append (W : ℕ) {A A' X X' : List KG}
    (hA : ∀ s, sf_simK W A s = sf_simK W A' s) (hX : ∀ s, sf_simK W X s = sf_simK W X' s) (s : ℕ → Bool) :
    sf_simK W (A ++ X) s = sf_simK W (A' ++ X') s := by
  rw [sf_simK_append, sf_simK_append, hA, hX]

theorem sf_cnot_comm (W c t1 t2 : ℕ) (s : ℕ → Bool) :
    sf_simK W [.cnot c t1, .cnot c t2] s = sf_simK W [.cnot c t2, .cnot c t1] s := by
  simp only [sf_simK, sf_step, List.foldl_cons, List.foldl_nil]
  refine Prod.ext ?_ rfl
  funext w
  by_cases h1 : c = t1 <;> by_cases h2 : c = t2 <;> by_cases h3 : t1 = t2 <;>
    by_cases hw1 : w = t1 <;> by_cases hw2 : w = t2 <;> subst_vars <;>
    simp_all [Function.update_apply]

theorem sf_A3_bwd_site_eq (W : ℕ) (a x ci co : ℕ) (s : ℕ → Bool)
    (_h : a ≠ x ∧ a ≠ ci ∧ a ≠ co ∧ x ≠ ci ∧ x ≠ co ∧ ci ≠ co) :
    sf_simK W [.cnot ci co, .cnot ci a, .tof a x co, .cnot ci a, .cnot a x] s =
      sf_simK W [.cnot ci a, .cnot ci co, .tof a x co, .cnot ci a, .cnot a x] s := by
  have := sf_simK_congr_append W (A := [.cnot ci co, .cnot ci a]) (A' := [.cnot ci a, .cnot ci co])
    (X := [.tof a x co, .cnot ci a, .cnot a x]) (X' := [.tof a x co, .cnot ci a, .cnot a x])
    (fun s => sf_cnot_comm W ci co a s) (fun s => rfl) s
  simpa using this

/-! ## step lemmas -/

theorem sf_rstep_fwd (W : ℕ) (ai : Option ℕ) (i x ci co : ℕ) (t : ℕ → Bool) (γ : Bool)
    (hγ : i = 0 → γ = false) (hci : i ≠ 0 → t ci = γ)
    (hxco : x ≠ co) (hxc : i ≠ 0 → x ≠ ci ∧ ci ≠ co)
    (hw : ∀ w, ai = some w → w ≠ x ∧ w ≠ co ∧ (i ≠ 0 → w ≠ ci)) (hco : t co = false) :
    sf_simK W (sf_rstep ai i x ci co).1 t =
      (Function.update (Function.update t x (if ai.isSome then xor (t x) γ else t x)) co
        (sf_maj (sf_alpha t ai) (t x) γ), 0) := by
  cases ai with
  | some w =>
    obtain ⟨hwx, hwco, hwci⟩ := hw w rfl
    by_cases hi : i = 0
    · have hg := hγ hi
      subst hg
      simp only [sf_rstep, hi, ite_true]
      rw [sf_A3_first_fwd W w x co t ⟨hwx, hwco, hxco⟩ hco]
      simp [sf_alpha, sf_maj]
    · obtain ⟨hxci, hcico⟩ := hxc hi
      simp only [sf_rstep, hi, ite_false]
      rw [sf_A3_fwd W w x ci co t ⟨hwx, hwci hi, hwco, hxci, hxco, hcico⟩ hco, hci hi]
      simp [sf_alpha]
  | none =>
    by_cases hi : i = 0
    · have hg := hγ hi
      subst hg
      simp only [sf_rstep, hi, ite_true]
      simp only [sf_simK_nil]
      refine Prod.ext ?_ rfl
      simp [sf_alpha, sf_maj, hco]
    · obtain ⟨hxci, hcico⟩ := hxc hi
      simp only [sf_rstep, hi, ite_false]
      rw [sf_A3_fwd_none W x ci co t ⟨hxci, hxco, hcico⟩ hco, hci hi]
      simp [sf_alpha, sf_maj]
      cases t x <;> cases γ <;> rfl

theorem sf_rstep_bwd (W : ℕ) (ai : Option ℕ) (i x ci co : ℕ) (t : ℕ → Bool) (γ ξ : Bool)
    (hγ : i = 0 → γ = false) (hci : i ≠ 0 → t ci = γ)
    (hxco : x ≠ co) (hxc : i ≠ 0 → x ≠ ci ∧ ci ≠ co)
    (hw : ∀ w, ai = some w → w ≠ x ∧ w ≠ co ∧ (i ≠ 0 → w ≠ ci))
    (hx : t x = if ai.isSome then xor ξ γ else ξ) (hco : t co = sf_maj (sf_alpha t ai) ξ γ) :
    sf_simK W (sf_rstep ai i x ci co).2 t =
      (Function.update (Function.update t co false) x (xor (xor ξ γ) (sf_alpha t ai)), 0) := by
  cases ai with
  | some w =>
    obtain ⟨hwx, hwco, hwci⟩ := hw w rfl
    by_cases hi : i = 0
    · have hg := hγ hi
      subst hg
      simp only [sf_rstep, hi, ite_true]
      simp only [Option.isSome_some, ite_true, Bool.xor_false] at hx
      simp only [sf_alpha, Option.map_some, Option.getD_some, sf_maj, Bool.xor_false] at hco ⊢
      rw [sf_A3_first_bwd W w x co t ⟨hwx, hwco, hxco⟩ (by simpa [hx] using hco)]
      simp [hx]
    · obtain ⟨hxci, hcico⟩ := hxc hi
      simp only [sf_rstep, hi, ite_false]
      have hci' := hci hi
      simp only [Option.isSome_some, ite_true] at hx
      rw [sf_A3_bwd_row W w x ci co t ⟨hwx, hwci hi, hwco, hxci, hxco, hcico⟩
        (by rw [hco, hx, hci']; simp [sf_alpha])]
      simp [sf_alpha, hx]
  | none =>
    by_cases hi : i = 0
    · have hg := hγ hi
      subst hg
      simp only [sf_rstep, hi, ite_true, sf_simK_nil]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hx
      refine Prod.ext ?_ rfl
      funext v
      simp [sf_alpha, sf_maj] at hco ⊢
      by_cases h1 : v = x
      · subst h1; simp [hx]
      · by_cases h2 : v = co
        · subst h2; simp [hco, h1]
        · simp [h1, h2]
    · obtain ⟨hxci, hcico⟩ := hxc hi
      simp only [sf_rstep, hi, ite_false]
      have hci' := hci hi
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hx
      rw [sf_A3_bwd_none W x ci co t ⟨hxci, hxco, hcico⟩
        (by rw [hco, hx, hci']; simp [sf_alpha, sf_maj]; cases ξ <;> cases γ <;> rfl)]
      simp [sf_alpha, hx, hci']

/-! ## A4 -/

theorem sf_ChainOK_mono {a : ℕ → Option ℕ} {x c : ℕ → ℕ} {n m : ℕ} {s : ℕ → Bool} (hnm : n ≤ m)
    (h : sf_ChainOK a x c m s) : sf_ChainOK a x c n s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun i hi j hj => h1 i (by omega) j (by omega),
    fun i j hi1 hi2 hj1 hj2 => h2 i j hi1 (by omega) hj1 (by omega),
    fun i hi j hj1 hj2 => h3 i (by omega) j hj1 (by omega), fun i hi w hw => ?_,
    fun j hj1 hj2 => h5 j hj1 (by omega)⟩
  obtain ⟨u, v⟩ := h4 i (by omega) w hw
  exact ⟨fun j hj => u j (by omega), fun j hj1 hj2 => v j hj1 (by omega)⟩

theorem sf_chainF_succ (a : ℕ → Option ℕ) (x c : ℕ → ℕ) (n : ℕ) :
    sf_chainF a x c (n + 1) = sf_chainF a x c n ++ (sf_rstep (a n) n (x n) (c n) (c (n + 1))).1 := by
  simp [sf_chainF, List.range_succ]

theorem sf_chainB_succ (a : ℕ → Option ℕ) (x c : ℕ → ℕ) (n : ℕ) :
    sf_chainB a x c (n + 1) = (sf_rstep (a n) n (x n) (c n) (c (n + 1))).2 ++ sf_chainB a x c n := by
  simp [sf_chainB, List.range_succ]

theorem sf_A4_fwd (W : ℕ) (a : ℕ → Option ℕ) (x c : ℕ → ℕ) (n : ℕ) (s : ℕ → Bool)
    (hok : sf_ChainOK a x c n s) :
    ∃ t, sf_simK W (sf_chainF a x c n) s = (t, 0) ∧
      (∀ j, 1 ≤ j → j ≤ n →
        t (c j) = sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) j) ∧
      (∀ i < n, t (x i) =
        if (a i).isSome then xor (s (x i)) (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) i)
        else s (x i)) ∧
      (∀ w, (∀ i < n, w ≠ x i) → (∀ j, 1 ≤ j → j ≤ n → w ≠ c j) → t w = s w) := by
  induction n with
  | zero =>
    exact ⟨s, by simp [sf_chainF, sf_simK_nil], fun j h1 h2 => by omega, fun i hi => by omega,
      fun w _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨t, ht, hc1, hx1, hw1⟩ := ih (sf_ChainOK_mono (Nat.le_succ n) hok)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hok
    have hcyc : ∀ i, 1 ≤ i → i ≤ n → c i ≠ c (n + 1) := fun i hi1 hi2 h =>
      by have := h2 i (n + 1) hi1 (by omega) (by omega) (by omega) h; omega
    have hxne : ∀ i < n, x i ≠ x n := fun i hi h => by
      have := h1 i (by omega) n (by omega) h; omega
    have hxc' : ∀ j, 1 ≤ j → j ≤ n + 1 → x n ≠ c j := fun j hj1 hj2 => h3 n (by omega) j hj1 hj2
    have hco : t (c (n + 1)) = false := by
      rw [hw1 (c (n + 1)) (fun i hi => (h3 i (by omega) (n + 1) (by omega) le_rfl).symm)
        (fun j hj1 hj2 => (hcyc j hj1 hj2).symm)]
      exact h5 _ (by omega) le_rfl
    have htxn : t (x n) = s (x n) :=
      hw1 (x n) (fun i hi => (hxne i hi).symm) (fun j hj1 hj2 => hxc' j hj1 (by omega))
    have hal : sf_alpha t (a n) = sf_alpha s (a n) := by
      cases hn : a n with
      | none => simp [sf_alpha]
      | some w =>
        obtain ⟨u1, u2⟩ := h4 n (by omega) w hn
        have := hw1 w (fun i hi => u1 i (by omega)) (fun j hj1 hj2 => u2 j hj1 (by omega))
        simp [sf_alpha, this]
    have hstep := sf_rstep_fwd W (a n) n (x n) (c n) (c (n + 1)) t
      (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) n)
      (fun h0 => by subst h0; simp [sf_cy])
      (fun hn => hc1 n (by omega) le_rfl)
      (hxc' (n + 1) (by omega) le_rfl)
      (fun hn => ⟨hxc' n (by omega) (by omega), hcyc n (by omega) le_rfl⟩)
      (fun w hw => by
        obtain ⟨u1, u2⟩ := h4 n (by omega) w hw
        exact ⟨u1 n (by omega), u2 (n + 1) (by omega) le_rfl, fun hn => u2 n (by omega) (by omega)⟩)
      hco
    rw [htxn, hal] at hstep
    rw [sf_chainF_succ, sf_simK_append, ht]
    dsimp only
    rw [hstep]
    refine ⟨Function.update (Function.update t (x n) (if (a n).isSome then
        xor (s (x n)) (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) n) else s (x n))) (c (n + 1))
        (sf_maj (sf_alpha s (a n)) (s (x n)) (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) n)),
      by simp, ?_, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hj : j = n + 1
      · subst hj; simp [sf_cy]
      · rw [Function.update_of_ne (fun h => hj (h2 j (n + 1) hj1 hj2 (by omega) (by omega) h)),
          Function.update_of_ne (fun h => hxc' j hj1 hj2 h.symm)]
        exact hc1 j hj1 (by omega)
    · intro i hi
      by_cases hin : i = n
      · subst i
        rw [Function.update_of_ne (hxc' (n + 1) (by omega) le_rfl), Function.update_self]
      · rw [Function.update_of_ne (h3 i (by omega) (n + 1) (by omega) le_rfl),
          Function.update_of_ne (hxne i (by omega))]
        exact hx1 i (by omega)
    · intro w hw1' hw2'
      rw [Function.update_of_ne (hw2' (n + 1) (by omega) le_rfl),
        Function.update_of_ne (hw1' n (by omega))]
      exact hw1 w (fun i hi => hw1' i (by omega)) (fun j hj1 hj2 => hw2' j hj1 (by omega))

theorem sf_A4_bwd_aux (W : ℕ) (a : ℕ → Option ℕ) (x c : ℕ → ℕ) (n : ℕ) (s : ℕ → Bool) :
    ∀ t : ℕ → Bool, sf_ChainOK a x c n s →
    (∀ j, 1 ≤ j → j ≤ n → t (c j) = sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) j) →
    (∀ i < n, t (x i) =
        if (a i).isSome then xor (s (x i)) (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) i)
        else s (x i)) →
    (∀ i < n, ∀ w, a i = some w → t w = s w) →
    ∃ u, sf_simK W (sf_chainB a x c n) t = (u, 0) ∧
      (∀ i < n, u (x i) =
        xor (xor (s (x i)) (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) i)) (sf_alpha s (a i))) ∧
      (∀ j, 1 ≤ j → j ≤ n → u (c j) = false) ∧
      (∀ w, (∀ i < n, w ≠ x i) → (∀ j, 1 ≤ j → j ≤ n → w ≠ c j) → u w = t w) := by
  induction n with
  | zero =>
    intro t _ _ _ _
    exact ⟨t, by simp [sf_chainB, sf_simK_nil], fun i hi => by omega, fun j h1 h2 => by omega,
      fun w _ _ => rfl⟩
  | succ n ih =>
    intro t hok h1 h2 hA
    have hokn := sf_ChainOK_mono (Nat.le_succ n) hok
    obtain ⟨k1, k2, k3, k4, k5⟩ := hok
    have hcyc : ∀ i, 1 ≤ i → i ≤ n → c i ≠ c (n + 1) := fun i hi1 hi2 h =>
      by have := k2 i (n + 1) hi1 (by omega) (by omega) (by omega) h; omega
    have hxne : ∀ i < n, x i ≠ x n := fun i hi h => by
      have := k1 i (by omega) n (by omega) h; omega
    have hxc' : ∀ j, 1 ≤ j → j ≤ n + 1 → x n ≠ c j := fun j hj1 hj2 => k3 n (by omega) j hj1 hj2
    have hal : sf_alpha t (a n) = sf_alpha s (a n) := by
      cases hn : a n with
      | none => simp [sf_alpha]
      | some w => simp [sf_alpha, hA n (by omega) w hn]
    have hstep := sf_rstep_bwd W (a n) n (x n) (c n) (c (n + 1)) t
      (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) n) (s (x n))
      (fun h0 => by subst h0; simp [sf_cy])
      (fun hn => h1 n (by omega) (by omega))
      (hxc' (n + 1) (by omega) le_rfl)
      (fun hn => ⟨hxc' n (by omega) (by omega), hcyc n (by omega) le_rfl⟩)
      (fun w hw => by
        obtain ⟨u1, u2⟩ := k4 n (by omega) w hw
        exact ⟨u1 n (by omega), u2 (n + 1) (by omega) le_rfl, fun hn => u2 n (by omega) (by omega)⟩)
      (h2 n (by omega))
      (by rw [h1 (n + 1) (by omega) le_rfl, hal]; rfl)
    rw [hal] at hstep
    obtain ⟨u, hu, hu1, hu2, hu3⟩ := ih (Function.update (Function.update t (c (n + 1)) false) (x n)
        (xor (xor (s (x n)) (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) n)) (sf_alpha s (a n))))
      hokn
      (by
        intro j hj1 hj2
        rw [Function.update_of_ne (fun h => hxc' j hj1 (by omega) h.symm),
          Function.update_of_ne (fun h => by have := k2 j (n + 1) hj1 (by omega) (by omega) (by omega) h; omega)]
        exact h1 j hj1 (by omega))
      (by
        intro i hi
        rw [Function.update_of_ne (hxne i hi), Function.update_of_ne (k3 i (by omega) (n + 1) (by omega) le_rfl)]
        exact h2 i (by omega))
      (by
        intro i hi w hw
        obtain ⟨u1, u2⟩ := k4 i (by omega) w hw
        rw [Function.update_of_ne (u1 n (by omega)), Function.update_of_ne (u2 (n + 1) (by omega) le_rfl)]
        exact hA i (by omega) w hw)
    rw [sf_chainB_succ, sf_simK_append, hstep]
    dsimp only
    rw [hu]
    refine ⟨u, by simp, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hin : i = n
      · subst hin
        rw [hu3 (x i) (fun j hj => (hxne j hj).symm) (fun j hj1 hj2 => hxc' j hj1 (by omega)),
          Function.update_self]
      · exact hu1 i (by omega)
    · intro j hj1 hj2
      by_cases hj : j = n + 1
      · subst hj
        rw [hu3 (c (n + 1)) (fun i hi => (k3 i (by omega) (n + 1) (by omega) le_rfl).symm)
          (fun j hj1 hj2 => (hcyc j hj1 hj2).symm),
          Function.update_of_ne (hxc' (n + 1) (by omega) le_rfl).symm, Function.update_self]
      · exact hu2 j hj1 (by omega)
    · intro w hw1 hw2
      rw [hu3 w (fun i hi => hw1 i (by omega)) (fun j hj1 hj2 => hw2 j hj1 (by omega)),
        Function.update_of_ne (hw1 n (by omega)), Function.update_of_ne (hw2 (n + 1) (by omega) le_rfl)]

theorem sf_A4_bwd (W : ℕ) (a : ℕ → Option ℕ) (x c : ℕ → ℕ) (n : ℕ) (s t : ℕ → Bool)
    (hok : sf_ChainOK a x c n s)
    (h1 : ∀ j, 1 ≤ j → j ≤ n → t (c j) = sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) j)
    (h2 : ∀ i < n, t (x i) =
        if (a i).isSome then xor (s (x i)) (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) i)
        else s (x i))
    (h3 : ∀ w, (∀ i < n, w ≠ x i) → (∀ j, 1 ≤ j → j ≤ n → w ≠ c j) → t w = s w) :
    ∃ u, sf_simK W (sf_chainB a x c n) t = (u, 0) ∧
      (∀ i < n, u (x i) =
        xor (xor (s (x i)) (sf_cy (fun i => sf_alpha s (a i)) (fun i => s (x i)) i)) (sf_alpha s (a i))) ∧
      (∀ j, 1 ≤ j → j ≤ n → u (c j) = false) ∧
      (∀ w, (∀ i < n, w ≠ x i) → (∀ j, 1 ≤ j → j ≤ n → w ≠ c j) → u w = t w) := by
  refine sf_A4_bwd_aux W a x c n s t hok h1 h2 ?_
  intro i hi w hw
  obtain ⟨u1, u2⟩ := hok.2.2.2.1 i hi w hw
  exact h3 w u1 u2

theorem sf_A4_closed (n : ℕ) (α ξ : ℕ → Bool) :
    sf_val n (fun i => xor (xor (ξ i) (sf_cy α ξ i)) (α i)) + 2 ^ n * (sf_cy α ξ n).toNat =
      sf_val n ξ + sf_val n α := by
  induction n with
  | zero => simp [sf_val, sf_cy]
  | succ n ih =>
    rw [sf_val_succ, sf_val_succ, sf_val_succ]
    have e : sf_cy α ξ (n + 1) = sf_maj (α n) (ξ n) (sf_cy α ξ n) := rfl
    rw [e]
    generalize sf_cy α ξ n = C at ih ⊢
    generalize α n = A
    generalize ξ n = X
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [hp]
    generalize 2 ^ n = P at *
    cases A <;> cases X <;> cases C <;> simp [sf_maj] at ih ⊢ <;> omega

theorem sf_A3_bwd_site_eq' (W : ℕ) (a x ci co : ℕ) (s : ℕ → Bool) :
    sf_simK W [.cnot ci co, .cnot ci a, .tof a x co, .cnot ci a, .cnot a x] s =
      sf_simK W [.cnot ci a, .cnot ci co, .tof a x co, .cnot ci a, .cnot a x] s := by
  have := sf_simK_congr_append W (A := [.cnot ci co, .cnot ci a]) (A' := [.cnot ci a, .cnot ci co])
    (X := [.tof a x co, .cnot ci a, .cnot a x]) (X' := [.tof a x co, .cnot ci a, .cnot a x])
    (fun s => sf_cnot_comm W ci co a s) (fun s => rfl) s
  simpa using this

theorem sf_simK_ph (W q num : ℕ) (s : ℕ → Bool) :
    sf_simK W [.ph q num] s = (s, if s q then 2 * (num : ℚ) / 2 ^ W else 0) := by
  simp [sf_simK, sf_step]

theorem sf_simK_rev_flatMap_congr (W : ℕ) {f g : ℕ → List KG × List KG} (l : List ℕ)
    (h : ∀ i ∈ l, ∀ s, sf_simK W (f i).2 s = sf_simK W (g i).2 s) :
    ∀ s, sf_simK W ((l.map f).reverse.flatMap (·.2)) s = sf_simK W ((l.map g).reverse.flatMap (·.2)) s := by
  induction l with
  | nil => intro s; simp
  | cons i l ih =>
    intro s
    simp only [List.map_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    exact sf_simK_congr_append W (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
      (h i List.mem_cons_self) s

theorem sf_flatMap_fst_congr {f g : ℕ → List KG × List KG} (l : List ℕ)
    (h : ∀ i ∈ l, (f i).1 = (g i).1) : (l.map f).flatMap (·.1) = (l.map g).flatMap (·.1) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.flatMap_cons]
    rw [h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem sf_A4b_site_unfold (W q K : ℕ) (g c : ℕ → ℕ) (hW : 4 ≤ W) (s : ℕ → Bool) :
    sf_simK W (siteKickOps q K W g c) s =
      sf_simK W
        (sf_chainF (fun i => if (K % 2 ^ W % 2 ^ (W - 3)).testBit i then some q else none) g c (W - 3) ++
          [.ph (c (W - 3)) (2 ^ W / 8)] ++
          sf_chainB (fun i => if (K % 2 ^ W % 2 ^ (W - 3)).testBit i then some q else none) g c (W - 3) ++
          (if K % 2 ^ W / 2 ^ (W - 3) ≠ 0 then [.ph q (K % 2 ^ W / 2 ^ (W - 3) * (2 ^ W / 8))] else [])) s := by
  have hL : 1 ≤ W - 3 := by omega
  unfold siteKickOps
  simp only [hL, ite_true]
  refine sf_simK_congr_append W (fun s => sf_simK_congr_append W
    (fun s => sf_simK_congr_append W (fun s => ?_) (fun s => rfl) s) (fun s => ?_) s) (fun s => rfl) s
  · simp only [sf_chainF]
    refine congrArg (fun l => sf_simK W l s) (sf_flatMap_fst_congr (List.range (W - 3)) (fun i hi => ?_))
    by_cases hi0 : i = 0
    · subst hi0
      cases hb : (K % 2 ^ W % 2 ^ (W - 3)).testBit 0 <;> simp [sf_rstep]
    · cases hb : (K % 2 ^ W % 2 ^ (W - 3)).testBit i <;> simp [sf_rstep, hi0]
  · exact sf_simK_rev_flatMap_congr W (List.range (W - 3)) (fun i hi s => by
      beta_reduce
      by_cases hi0 : i = 0
      · subst hi0
        cases hb : (K % 2 ^ W % 2 ^ (W - 3)).testBit 0 <;> simp [sf_rstep]
      · cases hb : (K % 2 ^ W % 2 ^ (W - 3)).testBit i <;> simp [sf_rstep, hi0];
          exact sf_A3_bwd_site_eq' W q (g i) (c i) (c (i + 1)) s) s

theorem sf_A5_site_action (W K q : ℕ) (g c : ℕ → ℕ) (s : ℕ → Bool) (hW : 4 ≤ W)
    (hg : ∀ i < W - 3, ∀ j < W - 3, g i = g j → i = j)
    (hc : ∀ i j, 1 ≤ i → i ≤ W - 3 → 1 ≤ j → j ≤ W - 3 → c i = c j → i = j)
    (hgc : ∀ i < W - 3, ∀ j, 1 ≤ j → j ≤ W - 3 → g i ≠ c j)
    (hqg : ∀ i < W - 3, q ≠ g i) (hqc : ∀ j, 1 ≤ j → j ≤ W - 3 → q ≠ c j)
    (hs : ∀ j, 1 ≤ j → j ≤ W - 3 → s (c j) = false) :
    ∃ (t : ℕ → Bool) (φ : ℚ), sf_simK W (siteKickOps q K W g c) s = (t, φ) ∧
      (∀ i < W - 3,
        t (g i) = ((sf_val (W - 3) (fun i => s (g i)) + (s q).toNat * (K % 2 ^ W % 2 ^ (W - 3)))
          % 2 ^ (W - 3)).testBit i) ∧
      (∀ w, (∀ i < W - 3, w ≠ g i) → t w = s w) ∧
      φ = ((2 * 2 ^ (W - 3) *
            ((sf_val (W - 3) (fun i => s (g i)) + (s q).toNat * (K % 2 ^ W % 2 ^ (W - 3))) / 2 ^ (W - 3) +
              (s q).toNat * (K % 2 ^ W / 2 ^ (W - 3))) : ℕ) : ℚ) / 2 ^ W := by
  rw [sf_A4b_site_unfold W q K g c hW s]
  have h8 : 2 ^ W / 8 = 2 ^ (W - 3) := by
    have : W = (W - 3) + 3 := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  rw [h8]
  generalize hL : W - 3 = L at *
  have hWL : W = L + 3 := by omega
  have hL1 : 1 ≤ L := by omega
  have hP : 0 < 2 ^ L := by positivity
  have hKlo_lt : K % 2 ^ W % 2 ^ L < 2 ^ L := Nat.mod_lt _ hP
  generalize hKlo : K % 2 ^ W % 2 ^ L = Klo at *
  generalize hKtop : K % 2 ^ W / 2 ^ L = Ktop at *
  have hok : sf_ChainOK (fun i => if Klo.testBit i then some q else none) g c L s := by
    refine ⟨hg, hc, hgc, ?_, hs⟩
    intro i hi w hw
    by_cases h : Klo.testBit i = true
    · simp only [h, ite_true, Option.some.injEq] at hw
      subst hw
      exact ⟨fun j hj => hqg j hj, fun j hj1 hj2 => hqc j hj1 hj2⟩
    · simp [h] at hw
  obtain ⟨t, ht, hct, hxt, hwt⟩ := sf_A4_fwd W _ g c L s hok
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := sf_A4_bwd W _ g c L s t hok hct hxt hwt
  -- values
  have hα : ∀ i, sf_alpha s (if Klo.testBit i then some q else none) = (s q && Klo.testBit i) := by
    intro i
    by_cases h : Klo.testBit i = true <;> simp [sf_alpha, h]
  have hvalα : sf_val L (fun i => sf_alpha s (if Klo.testBit i then some q else none)) =
      (s q).toNat * Klo := by
    simp only [hα]
    cases hq : s q
    · simp [sf_val]
    · simp only [Bool.true_and, Bool.toNat_true, one_mul]
      rw [sf_val_testBit_self, Nat.mod_eq_of_lt hKlo_lt]
  have hcl := sf_A4_closed L (fun i => sf_alpha s (if Klo.testBit i then some q else none))
    (fun i => s (g i))
  rw [hvalα] at hcl
  set cl := sf_cy (fun i => sf_alpha s (if Klo.testBit i then some q else none)) (fun i => s (g i)) L
    with hcl_def
  set sgv := sf_val L (fun i => xor (xor (s (g i))
    (sf_cy (fun i => sf_alpha s (if Klo.testBit i then some q else none)) (fun i => s (g i)) i))
    (sf_alpha s (if Klo.testBit i then some q else none))) with hsg
  have hsglt : sgv < 2 ^ L := sf_val_lt _ _
  have hdiv : (sf_val L (fun i => s (g i)) + (s q).toNat * Klo) / 2 ^ L = cl.toNat := by
    rw [← hcl, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hsglt, zero_add]
  have hmod : (sf_val L (fun i => s (g i)) + (s q).toNat * Klo) % 2 ^ L = sgv := by
    rw [← hcl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsglt]
  have hq : u q = s q := by
    rw [hu3 q (fun i hi => hqg i hi) (fun j hj1 hj2 => hqc j hj1 hj2)]
    exact hwt q (fun i hi => hqg i hi) (fun j hj1 hj2 => hqc j hj1 hj2)
  have hcL : t (c L) = cl := hct L hL1 le_rfl
  have hM := sf_simK_ph W (c L) (2 ^ L) t
  have hP' : sf_simK W (if Ktop ≠ 0 then [.ph q (Ktop * 2 ^ L)] else []) u =
      (u, if u q then 2 * ((Ktop * 2 ^ L : ℕ) : ℚ) / 2 ^ W else 0) := by
    by_cases hk : Ktop = 0
    · simp [hk, sf_simK]
    · simp [hk, sf_simK, sf_step]
  have emain : sf_simK W (sf_chainF (fun i => if Klo.testBit i then some q else none) g c L ++
      [.ph (c L) (2 ^ L)] ++ sf_chainB (fun i => if Klo.testBit i then some q else none) g c L ++
      (if Ktop ≠ 0 then [.ph q (Ktop * 2 ^ L)] else [])) s =
      (u, (0 + (if t (c L) then 2 * ((2 ^ L : ℕ) : ℚ) / 2 ^ W else 0) + 0) +
        (if u q then 2 * ((Ktop * 2 ^ L : ℕ) : ℚ) / 2 ^ W else 0)) := by
    simp only [sf_simK_append, ht, hM, hu, hP']
  rw [emain]
  refine ⟨u, _, rfl, ?_, ?_, ?_⟩
  · intro i hi
    rw [hu1 i hi, hmod]
    exact (sf_val_testBit L (fun i => xor (xor (s (g i))
      (sf_cy (fun i => sf_alpha s (if Klo.testBit i then some q else none)) (fun i => s (g i)) i))
      (sf_alpha s (if Klo.testBit i then some q else none))) i hi).symm
  · intro w hw
    by_cases hcw : ∃ j, 1 ≤ j ∧ j ≤ L ∧ w = c j
    · obtain ⟨j, hj1, hj2, rfl⟩ := hcw
      rw [hu2 j hj1 hj2, hs j hj1 hj2]
    · push Not at hcw
      rw [hu3 w hw (fun j hj1 hj2 => hcw j hj1 hj2)]
      exact hwt w hw (fun j hj1 hj2 => hcw j hj1 hj2)
  · rw [hcL, hq, hdiv]
    cases hc : cl <;> cases hsq : s q <;> simp <;> ring

theorem sf_A6_site_arith (W K qb : ℕ) (hW : 4 ≤ W) (_hqb : qb ≤ 1) :
    (∀ k < 2 ^ W, sf_sigmaSite W K qb k < 2 ^ W) ∧
    (∀ k < 2 ^ W, ∀ k' < 2 ^ W, sf_sigmaSite W K qb k = sf_sigmaSite W K qb k' → k = k') ∧
    (∀ k < 2 ^ W,
      ((2 ^ W : ℕ) : ℤ) ∣
        ((2 ^ (W - 3) * ((k % 2 ^ (W - 3) + qb * (K % 2 ^ W % 2 ^ (W - 3))) / 2 ^ (W - 3) +
            qb * (K % 2 ^ W / 2 ^ (W - 3))) : ℕ) : ℤ) - (k : ℤ) + (sf_sigmaSite W K qb k : ℤ) -
          ((qb * K : ℕ) : ℤ)) := by
  unfold sf_sigmaSite
  have hWL : W = (W - 3) + 3 := by omega
  have h8 : 2 ^ W = 8 * 2 ^ (W - 3) := by
    conv_lhs => rw [hWL, pow_add]
    ring
  have hY := Nat.div_add_mod K (2 ^ W)
  have hKK := Nat.div_add_mod (K % 2 ^ W) (2 ^ (W - 3))
  generalize K / 2 ^ W = Y at hY
  generalize K % 2 ^ W % 2 ^ (W - 3) = Klo at *
  generalize K % 2 ^ W / 2 ^ (W - 3) = Ktop at *
  generalize K % 2 ^ W = R at *
  have hP : 0 < 2 ^ (W - 3) := by positivity
  rw [h8] at hY ⊢
  generalize 2 ^ (W - 3) = P at *
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have h1 : k / P < 8 := (Nat.div_lt_iff_lt_mul hP).2 (by linarith)
    have h2 := Nat.div_add_mod k P
    have h3 : (k % P + qb * Klo) % P < P := Nat.mod_lt _ hP
    have h4 : P * (k / P) ≤ P * 7 := Nat.mul_le_mul_left _ (by omega)
    have h5 : k - k % P = P * (k / P) := by omega
    rw [h5]
    omega
  · intro k hk k' hk' h
    have h1 := Nat.div_add_mod k P
    have h1' := Nat.div_add_mod k' P
    have h3 : (k % P + qb * Klo) % P < P := Nat.mod_lt _ hP
    have h3' : (k' % P + qb * Klo) % P < P := Nat.mod_lt _ hP
    have h5 : k - k % P = P * (k / P) := by omega
    have h5' : k' - k' % P = P * (k' / P) := by omega
    rw [h5, h5'] at h
    have hd : k / P = k' / P := by
      have e1 : (P * (k / P) + (k % P + qb * Klo) % P) / P = k / P := by
        rw [add_comm, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt h3, zero_add]
      have e2 : (P * (k' / P) + (k' % P + qb * Klo) % P) / P = k' / P := by
        rw [add_comm, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt h3', zero_add]
      rw [← e1, ← e2, h]
    have hm : (k % P + qb * Klo) % P = (k' % P + qb * Klo) % P := by
      rw [hd] at h
      omega
    have hmm : k % P = k' % P := by
      have := Nat.ModEq.add_right_cancel' (qb * Klo) (show Nat.ModEq P (k % P + qb * Klo) (k' % P + qb * Klo) from hm)
      simpa [Nat.ModEq] using this
    calc k = P * (k / P) + k % P := h1.symm
      _ = P * (k' / P) + k' % P := by rw [hd, hmm]
      _ = k' := h1'
  · intro k hk
    have h1 := Nat.div_add_mod k P
    have h2 := Nat.div_add_mod (k % P + qb * Klo) P
    have h5 : k - k % P = P * (k / P) := by omega
    rw [h5]
    refine ⟨-((qb * Y : ℕ) : ℤ), ?_⟩
    have h1z : (P : ℤ) * ((k / P : ℕ) : ℤ) + ((k % P : ℕ) : ℤ) = k := by exact_mod_cast h1
    have h2z : (P : ℤ) * (((k % P + qb * Klo) / P : ℕ) : ℤ) + (((k % P + qb * Klo) % P : ℕ) : ℤ) =
        ((k % P : ℕ) : ℤ) + qb * Klo := by exact_mod_cast h2
    have hKKz : (P : ℤ) * (Ktop : ℤ) + Klo = R := by exact_mod_cast hKK
    have hYz : 8 * (P : ℤ) * (Y : ℤ) + R = K := by exact_mod_cast hY
    push_cast at h1z h2z hKKz hYz ⊢
    linear_combination h2z + h1z + (qb : ℤ) * hKKz + (qb : ℤ) * hYz

/-! ## A1. KG ket law -/

theorem sf_exp_aux (θ : ℚ) (r : ℂ) :
    Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I * r) =
      Complex.exp (Real.pi * Complex.I * ((θ : ℚ) : ℂ) * r) := by
  congr 1
  simp only [Angle.toReal]
  push_cast
  ring

theorem sf_phase_ket (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (q : ℕ) (θ : ℚ)
    (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (LowGate.Phase q θ) (qs.ket b) =
      Complex.exp (Real.pi * Complex.I * (((if RegEncoding.bit q b then θ else 0 : ℚ)) : ℂ)) • qs.ket b := by
  rw [LowerGateClass.evalL_Phase_ket]
  cases hb : RegEncoding.bit q b
  · simp
  · have := sf_exp_aux θ 1
    rw [mul_one, mul_one] at this
    simp [this]

theorem sf_step_low (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (W : ℕ) (o : KG)
    (b : qs.Basis) :
    ∃ b' : qs.Basis, (∀ q, RegEncoding.bit q b' = (sf_step W (sf_bits b, 0) o).1 q) ∧
      LowerGateClass.evalL (qs := qs) (KG.low W o) (qs.ket b) =
        Complex.exp (Real.pi * Complex.I * (((sf_step W (sf_bits b, 0) o).2 : ℚ) : ℂ)) • qs.ket b' := by
  cases o with
  | cnot c t =>
    refine ⟨cnotBasis c t b, ?_, ?_⟩
    · intro p
      by_cases hct : c = t
      · simp [sf_step, hct, cnotBasis, sf_bits]
      · by_cases hp : p = t
        · subst hp
          rw [LowerGateClass.bit_cnotBasis_target_of_ne c p b hct]
          by_cases hc : RegEncoding.bit c b = true <;> simp [sf_step, hct, hc, sf_bits]
        · rw [LowerGateClass.bit_cnotBasis_of_ne_target c t p b hp]
          simp [sf_step, hct, sf_bits, Function.update_of_ne hp]
    · simp only [KG.low]
      rw [LowerGateClass.evalL_CNOT_ket]
      simp [sf_step]
  | tof a c t =>
    refine ⟨toffoliBasis a c t b, ?_, ?_⟩
    · intro p
      by_cases hbad : a = c ∨ a = t ∨ c = t
      · have : toffoliBasis a c t b = b := by simp [toffoliBasis, hbad]
        rw [this]
        simp [sf_step, hbad, sf_bits]
      · push Not at hbad
        by_cases hp : p = t
        · subst hp
          rw [LowerGateClass.bit_toffoliBasis_target_of_distinct a c p b hbad.1 hbad.2.1 hbad.2.2]
          cases ha : RegEncoding.bit a b <;> cases hc : RegEncoding.bit c b <;>
            simp [sf_step, hbad, sf_bits, ha, hc]
        · rw [LowerGateClass.bit_toffoliBasis_of_ne_target a c t p b hp]
          cases ha : RegEncoding.bit a b <;> cases hc : RegEncoding.bit c b <;>
            simp [sf_step, hbad, sf_bits, ha, hc, Function.update_of_ne hp]
    · simp only [KG.low]
      rw [LowerGateClass.evalL_Toffoli_ket]
      simp [sf_step]
  | x q =>
    refine ⟨RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b then 0 else 1) b, ?_, ?_⟩
    · intro p
      by_cases hp : p = q
      · subst hp
        cases hb : RegEncoding.bit p b <;> simp [sf_step, sf_bits, hb]
      · rw [RegEncoding.bit_writeNat_out _ _ _ _ (by simpa [qubitReg, Reg.singleton] using hp)]
        simp [sf_step, sf_bits, Function.update_of_ne hp]
    · simp only [KG.low]
      rw [LowerGateClass.evalL_X_ket]
      simp [sf_step]
  | z q =>
    refine ⟨b, fun p => rfl, ?_⟩
    simp only [KG.low]
    rw [sf_phase_ket]
    cases hb : RegEncoding.bit q b <;> simp [sf_step, sf_bits, hb]
  | cz x y =>
    refine ⟨b, fun p => rfl, ?_⟩
    simp only [KG.low]
    rw [LowerGateClass.evalL_CPhase_ket, sf_exp_aux]
    cases ha : RegEncoding.bit x b <;> cases hb : RegEncoding.bit y b <;>
      simp [LowerGateClass.basisBitInt, sf_step, sf_bits, ha, hb]
  | ph q num =>
    refine ⟨b, fun p => rfl, ?_⟩
    simp only [KG.low]
    rw [sf_phase_ket]
    cases hb : RegEncoding.bit q b <;> simp [sf_step, sf_bits, hb]

theorem sf_A1_ket_law (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (W : ℕ) (ops : List KG) (b : qs.Basis) :
    ∃ b' : qs.Basis,
      (∀ q, RegEncoding.bit q b' = (sf_simK W ops (sf_bits b)).1 q) ∧
      LowerGateClass.evalL (qs := qs) (lower W ops) (qs.ket b) =
        Complex.exp (Real.pi * Complex.I * (((sf_simK W ops (sf_bits b)).2 : ℚ) : ℂ)) • qs.ket b' := by
  induction ops generalizing b with
  | nil =>
    refine ⟨b, fun q => rfl, ?_⟩
    simp [lower, LowGate.sequence, LowerGateClass.evalL_id, sf_simK]
  | cons o ops ih =>
    obtain ⟨b1, hb1, he1⟩ := sf_step_low qs W o b
    obtain ⟨b2, hb2, he2⟩ := ih b1
    have e : sf_bits b1 = (sf_step W (sf_bits b, 0) o).1 := funext hb1
    refine ⟨b2, ?_, ?_⟩
    · intro q
      rw [sf_simK_cons, ← e]
      exact hb2 q
    · simp only [lower, List.map_cons, LowGate.sequence]
      rw [LowerGateClass.evalL_seq, he1, LowerGateClass.evalL_smul]
      have he2' : LowerGateClass.evalL (qs := qs) (LowGate.sequence (List.map (KG.low W) ops)) (qs.ket b1) =
          Complex.exp (Real.pi * Complex.I * (((sf_simK W ops (sf_bits b1)).2 : ℚ) : ℂ)) • qs.ket b2 := he2
      rw [he2', smul_smul, ← Complex.exp_add, sf_simK_cons, ← e]
      congr 2
      push_cast
      ring

/-! ## A2 -/

theorem sf_qAt_spec (l : List ℕ) (hl : l.Nodup) (i : ℕ) (hi : i < l.length) :
    qAt l i ∈ l ∧ l.idxOf (qAt l i) = i := by
  have h : qAt l i = l[i] := by simp [qAt, hi]
  rw [h]
  exact ⟨List.getElem_mem hi, List.Nodup.idxOf_getElem hl i hi⟩

theorem sf_A2a_bit_writeNat {Basis : Type*} [RegEncoding Basis] (g : Reg) (k : ℕ) (b : Basis)
    (hk : k < 2 ^ g.width) (q : ℕ) :
    RegEncoding.bit q (RegEncoding.writeNat g k b) =
      (if q ∈ g.qubits then k.testBit (g.qubits.idxOf q) else RegEncoding.bit q b) := by
  by_cases hq : q ∈ g.qubits
  · rw [ite_eq_left hq]
    have hlt : g.qubits.idxOf q < g.qubits.length := List.idxOf_lt_length_iff.2 hq
    have hk' : k < ASize g := by unfold ASize regSize; exact hk
    have h := RegEncoding.bit_eq_testBit_toNat g (RegEncoding.writeNat g k b) ⟨g.qubits.idxOf q, hlt⟩
    simp only [Reg.get, List.get_eq_getElem, List.getElem_idxOf,
      RegEncoding.toNat_writeNat_of_lt g k b hk'] at h
    exact h
  · rw [ite_eq_right hq]
    exact RegEncoding.bit_writeNat_out g k b q hq

theorem sf_evalL_sum (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (L : LowGate)
    (s : Finset ℕ) (f : ℕ → qs.State) :
    LowerGateClass.evalL (qs := qs) L (∑ k ∈ s, f k) = ∑ k ∈ s, LowerGateClass.evalL (qs := qs) L (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, LowerGateClass.evalL_add, ih, Finset.sum_insert ha]

theorem sf_A2_transport (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (W : ℕ) (g : Reg) (_hg : g.width = W) (b : qs.Basis) (ops : List KG)
    (sigma : ℕ → ℕ) (phi : ℕ → ℚ) (T : ℚ)
    (ha : ∀ k < 2 ^ W,
      (sf_simK W ops (sf_bits (RegEncoding.writeNat g k b))).1 = sf_bits (RegEncoding.writeNat g (sigma k) b) ∧
      (sf_simK W ops (sf_bits (RegEncoding.writeNat g k b))).2 = phi k)
    (hb : ∀ k < 2 ^ W, sigma k < 2 ^ W)
    (hinj : ∀ k < 2 ^ W, ∀ k' < 2 ^ W, sigma k = sigma k' → k = k')
    (hc : ∀ k : ℕ, k < 2 ^ W →
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) *
          Complex.exp (Real.pi * Complex.I * ((phi k : ℚ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((T : ℚ) : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (sigma k : ℂ) / 2 ^ W)) :
    LowerGateClass.evalL (qs := qs) (lower W ops) (gradient qs W g b) =
      Complex.exp (2 * Real.pi * Complex.I * ((T : ℚ) : ℂ)) • gradient qs W g b := by
  set E := Complex.exp (2 * Real.pi * Complex.I * ((T : ℚ) : ℂ)) with hE
  set cf : ℕ → ℂ := fun k => ((Real.sqrt (2 ^ W))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) : ℂ)
    with hcf
  have hterm : ∀ k ∈ Finset.range (2 ^ W),
      LowerGateClass.evalL (qs := qs) (lower W ops) (cf k • qs.ket (RegEncoding.writeNat g k b)) =
        E • (cf (sigma k) • qs.ket (RegEncoding.writeNat g (sigma k) b)) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    obtain ⟨b', hb', he⟩ := sf_A1_ket_law qs W ops (RegEncoding.writeNat g k b)
    have hbb : b' = RegEncoding.writeNat g (sigma k) b := by
      apply RegEncoding.basis_ext
      intro q
      rw [hb' q, (ha k hk').1]
      rfl
    rw [hbb, (ha k hk').2] at he
    rw [LowerGateClass.evalL_smul, he, smul_smul, smul_smul]
    congr 1
    have := hc k hk'
    simp only [hcf]
    calc (((Real.sqrt (2 ^ W))⁻¹ : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) *
          Complex.exp (Real.pi * Complex.I * ((phi k : ℚ) : ℂ))
        = (((Real.sqrt (2 ^ W))⁻¹ : ℝ) : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) *
          Complex.exp (Real.pi * Complex.I * ((phi k : ℚ) : ℂ))) := by ring
      _ = _ := by rw [this]; ring
  have himg : (Finset.range (2 ^ W)).image sigma = Finset.range (2 ^ W) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (hb k (Finset.mem_range.1 hk))
    · rw [Finset.card_image_of_injOn]
      intro k hk k' hk' h
      exact hinj k (Finset.mem_range.1 hk) k' (Finset.mem_range.1 hk') h
  have hsum : ∑ k ∈ Finset.range (2 ^ W), cf (sigma k) • qs.ket (RegEncoding.writeNat g (sigma k) b) =
      gradient qs W g b := by
    have := Finset.sum_image (s := Finset.range (2 ^ W))
      (g := sigma) (f := fun k' => cf k' • qs.ket (RegEncoding.writeNat g k' b))
      (fun x hx y hy h => hinj x (Finset.mem_range.1 hx) y (Finset.mem_range.1 hy) h)
    rw [himg] at this
    exact this.symm
  calc LowerGateClass.evalL (qs := qs) (lower W ops) (gradient qs W g b)
      = ∑ k ∈ Finset.range (2 ^ W),
          LowerGateClass.evalL (qs := qs) (lower W ops) (cf k • qs.ket (RegEncoding.writeNat g k b)) :=
        sf_evalL_sum qs _ _ _
    _ = ∑ k ∈ Finset.range (2 ^ W), E • (cf (sigma k) • qs.ket (RegEncoding.writeNat g (sigma k) b)) :=
        Finset.sum_congr rfl hterm
    _ = E • ∑ k ∈ Finset.range (2 ^ W), cf (sigma k) • qs.ket (RegEncoding.writeNat g (sigma k) b) := by
        rw [Finset.smul_sum]
    _ = E • gradient qs W g b := by rw [hsum]

/-! ## The deliverable -/

theorem sf_val_congr (n : ℕ) {f f' : ℕ → Bool} (h : ∀ i < n, f i = f' i) : sf_val n f = sf_val n f' := by
  unfold sf_val
  exact Finset.sum_congr rfl (fun i hi => by rw [h i (Finset.mem_range.1 hi)])

theorem sf_qAt_idxOf (l : List ℕ) (p : ℕ) (hp : p ∈ l) : qAt l (l.idxOf p) = p := by
  have hlt := List.idxOf_lt_length_iff.2 hp
  simp [qAt, hlt]

/-- **thm:site** (A6). -/
theorem sf_siteKick (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    AF.Kick.SiteKickStmt qs := by
  intro W K q g car b hW hgw hqg hqc hdis hcar hclean
  have hL1 : 1 ≤ W - 3 := by omega
  have hgl : g.qubits.length = W := hgw
  have hcl : W - 3 ≤ car.qubits.length := hcar
  have hk2 : ∀ k < 2 ^ W, k < 2 ^ g.width := fun k hk => by rw [hgw]; exact hk
  have hgspec : ∀ i < W - 3, qAt g.qubits i ∈ g.qubits ∧ g.qubits.idxOf (qAt g.qubits i) = i :=
    fun i hi => sf_qAt_spec g.qubits g.nodup i (by omega)
  have hcspec : ∀ j, 1 ≤ j → j ≤ W - 3 → qAt car.qubits (j - 1) ∈ car.qubits ∧
      car.qubits.idxOf (qAt car.qubits (j - 1)) = j - 1 :=
    fun j hj1 hj2 => sf_qAt_spec car.qubits car.nodup (j - 1) (by omega)
  obtain ⟨qb, hqbdef⟩ : ∃ qb : ℕ, qb = if RegEncoding.bit q b then 1 else 0 := ⟨_, rfl⟩
  rw [← hqbdef]
  have hqb1 : qb ≤ 1 := by rw [hqbdef]; split <;> omega
  obtain ⟨hA6a, hA6b, hA6c⟩ := sf_A6_site_arith W K qb hW hqb1
  have key : ∀ k < 2 ^ W,
      (sf_simK W (siteKickOps q K W (qAt g.qubits) (fun i => qAt car.qubits (i - 1)))
          (sf_bits (RegEncoding.writeNat g k b))).1 =
        sf_bits (RegEncoding.writeNat g (sf_sigmaSite W K qb k) b) ∧
      (sf_simK W (siteKickOps q K W (qAt g.qubits) (fun i => qAt car.qubits (i - 1)))
          (sf_bits (RegEncoding.writeNat g k b))).2 =
        ((2 * 2 ^ (W - 3) * ((k % 2 ^ (W - 3) + qb * (K % 2 ^ W % 2 ^ (W - 3))) / 2 ^ (W - 3) +
            qb * (K % 2 ^ W / 2 ^ (W - 3))) : ℕ) : ℚ) / 2 ^ W := by
    intro k hk
    have hsg : ∀ i < W - 3, sf_bits (RegEncoding.writeNat g k b) (qAt g.qubits i) = k.testBit i := by
      intro i hi
      show RegEncoding.bit _ _ = _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_left (hgspec i hi).1, (hgspec i hi).2]
    have hsq0 : sf_bits (RegEncoding.writeNat g k b) q = RegEncoding.bit q b := by
      show RegEncoding.bit _ _ = _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_right hqg]
    have hsq : (sf_bits (RegEncoding.writeNat g k b) q).toNat = qb := by
      rw [hsq0, hqbdef]; cases RegEncoding.bit q b <;> rfl
    have hsc : ∀ j, 1 ≤ j → j ≤ W - 3 →
        sf_bits (RegEncoding.writeNat g k b) (qAt car.qubits (j - 1)) = false := by
      intro j hj1 hj2
      show RegEncoding.bit _ _ = _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_right (fun hm => hdis hm (hcspec j hj1 hj2).1)]
      exact hclean _ (hcspec j hj1 hj2).1
    have hval : sf_val (W - 3) (fun i => sf_bits (RegEncoding.writeNat g k b) (qAt g.qubits i)) =
        k % 2 ^ (W - 3) := by
      rw [sf_val_congr (W - 3) (f' := fun i => k.testBit i) (fun i hi => hsg i hi), sf_val_testBit_self]
    obtain ⟨t, φ, hsim, ht1, ht2, hφ⟩ := sf_A5_site_action W K q (qAt g.qubits)
      (fun i => qAt car.qubits (i - 1)) (sf_bits (RegEncoding.writeNat g k b)) hW
      (fun i hi j hj h => by
        have a1 := (hgspec i hi).2
        have a2 := (hgspec j hj).2
        rw [h] at a1
        omega)
      (fun i j hi1 hi2 hj1 hj2 h => by
        have a1 := (hcspec i hi1 hi2).2
        have a2 := (hcspec j hj1 hj2).2
        have h' : qAt car.qubits (i - 1) = qAt car.qubits (j - 1) := h
        rw [h'] at a1
        omega)
      (fun i hi j hj1 hj2 h => by
        have h' : qAt g.qubits i = qAt car.qubits (j - 1) := h
        exact hdis (hgspec i hi).1 (by rw [h']; exact (hcspec j hj1 hj2).1))
      (fun i hi h => hqg (by rw [h]; exact (hgspec i hi).1))
      (fun j hj1 hj2 h => hqc (by
        have h' : q = qAt car.qubits (j - 1) := h
        rw [h']; exact (hcspec j hj1 hj2).1))
      (fun j hj1 hj2 => hsc j hj1 hj2)
    rw [hval, hsq] at hφ
    rw [hsim]
    refine ⟨?_, hφ⟩
    show t = _
    funext p
    show t p = RegEncoding.bit p (RegEncoding.writeNat g (sf_sigmaSite W K qb k) b)
    rw [sf_A2a_bit_writeNat g _ b (hk2 _ (hA6a k hk)) p]
    have hP : 0 < 2 ^ (W - 3) := by positivity
    have hr : (k % 2 ^ (W - 3) + qb * (K % 2 ^ W % 2 ^ (W - 3))) % 2 ^ (W - 3) < 2 ^ (W - 3) :=
      Nat.mod_lt _ hP
    have hσ : sf_sigmaSite W K qb k = 2 ^ (W - 3) * (k / 2 ^ (W - 3)) +
        (k % 2 ^ (W - 3) + qb * (K % 2 ^ W % 2 ^ (W - 3))) % 2 ^ (W - 3) := by
      have := Nat.div_add_mod k (2 ^ (W - 3))
      unfold sf_sigmaSite
      omega
    by_cases hp : p ∈ g.qubits
    · rw [ite_eq_left hp]
      have hidx : g.qubits.idxOf p < W := hgl ▸ List.idxOf_lt_length_iff.2 hp
      have hpg := sf_qAt_idxOf g.qubits p hp
      by_cases hlt : g.qubits.idxOf p < W - 3
      · have := ht1 _ hlt
        rw [hpg, hval, hsq] at this
        rw [this, hσ, Nat.testBit_two_pow_mul_add _ hr, ite_eq_left hlt]
      · rw [ht2 p (fun i hi h => by
            have := (hgspec i hi).2
            rw [← h] at this
            omega)]
        show RegEncoding.bit p _ = _
        rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_left hp, hσ,
          Nat.testBit_two_pow_mul_add _ hr, ite_eq_right hlt, Nat.testBit_div_two_pow]
        congr 1
        omega
    · rw [ite_eq_right hp]
      rw [ht2 p (fun i hi h => hp (by rw [h]; exact (hgspec i hi).1))]
      show RegEncoding.bit p _ = _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_right hp]
  have hT : ((((qb * K : ℕ) : ℚ) / 2 ^ W : ℚ) : ℂ) = ((K * qb : ℕ) : ℂ) / 2 ^ W := by
    push_cast; ring
  have main := sf_A2_transport qs W g hgw b
    (siteKickOps q K W (qAt g.qubits) (fun i => qAt car.qubits (i - 1)))
    (sf_sigmaSite W K qb)
    (fun k => ((2 * 2 ^ (W - 3) * ((k % 2 ^ (W - 3) + qb * (K % 2 ^ W % 2 ^ (W - 3))) / 2 ^ (W - 3) +
            qb * (K % 2 ^ W / 2 ^ (W - 3))) : ℕ) : ℚ) / 2 ^ W)
    (((qb * K : ℕ) : ℚ) / 2 ^ W) key hA6a hA6b ?_
  · rw [hT] at main
    rw [mul_div_assoc]
    exact main
  · intro k hk
    obtain ⟨m, hm⟩ := hA6c k hk
    generalize ((k % 2 ^ (W - 3) + qb * (K % 2 ^ W % 2 ^ (W - 3))) / 2 ^ (W - 3) +
      qb * (K % 2 ^ W / 2 ^ (W - 3))) = X at hm ⊢
    generalize sf_sigmaSite W K qb k = σ at hm ⊢
    have hmC := congrArg (Int.cast : ℤ → ℂ) hm
    push_cast at hmC
    have hD : (2 : ℂ) ^ W ≠ 0 := pow_ne_zero _ (by norm_num)
    have hDi : (2 : ℂ) ^ W * ((2 : ℂ) ^ W)⁻¹ = 1 := mul_inv_cancel₀ hD
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hrel : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 2 ^ W +
        Real.pi * Complex.I * ((((2 * 2 ^ (W - 3) * X : ℕ) : ℚ) / 2 ^ W : ℚ) : ℂ) =
        (2 * Real.pi * Complex.I * ((((qb * K : ℕ) : ℚ) / 2 ^ W : ℚ) : ℂ) +
          -2 * Real.pi * Complex.I * (σ : ℂ) / 2 ^ W) +
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      linear_combination (2 * (Real.pi : ℂ) * Complex.I * ((2 : ℂ) ^ W)⁻¹) * hmC +
        (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * hDi
    rw [hrel, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end SFS

end AF11

/-! ## Reference-name aliases (P-AF11 `_judge/Reference.lean`) -/

namespace AF

/-- `thm:site`. -/
theorem siteKick_gradient (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    Kick.SiteKickStmt qs :=
  AF11.SFS.sf_siteKick qs

/-- `thm:ands`. -/
theorem kick_ands_le : Kick.SiteKickAndsStmt ∧ Kick.RegKickAndsStmt := AF11.SFA.sf_ands

/-- `thm:node`. -/
theorem nodeKick_exact : KickForm.NodeKickStmt := AF11.SFB.sf_node

/-- `thm:leaf`. -/
theorem leafKick_exact : KickForm.LeafKickStmt := AF11.SFB.sf_leaf

/-- `thm:round`. -/
theorem kick_rounding : KickForm.RoundingStmt := AF11.SF.sf_rounding

/-- `thm:flag`. -/
theorem flag_hosts_transient : KickForm.FlagHostStmt := AF11.SF.sf_flag

/-- `lem:nv`. -/
theorem kick_nonvacuous :
    KickForm.formOf .catalyticB2 .defaultLeaf = some .b2u ∧
    KickForm.formOf .rossSelinger .uniform = some .b2u ∧
    KickForm.formOf .adaptiveB3 .defaultLeaf = some .b3 ∧
    (KickForm.realise { mstar := 2 } none
        (KickForm.nodeOpsK (standardLoweringSetup 2 (by decide)).table.k (standardLoweringSetup 2 (by decide)).table.pts
          (weight (standardLoweringSetup 2 (by decide)).table (ExtReg.ofReg (Reg.interval 0 4))
            (ExtReg.ofReg (Reg.interval 4 4)))
          none (3 / 7) (ExtReg.ofReg (Reg.interval 0 4)).active (ExtReg.ofReg (Reg.interval 4 4)).active
          (phaseLimbWidth (ExtReg.ofReg (Reg.interval 0 4)) (ExtReg.ofReg (Reg.interval 4 4))
            (standardLoweringSetup 2 (by decide)).table.k))).any
      (fun o => match o with | .kreg _ _ _ => true | _ => false) = true :=
  ⟨by decide, by decide, by decide, AF11.SF.sf_nv4⟩

end AF
end Shor
