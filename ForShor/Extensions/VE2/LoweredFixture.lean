/-
Provenance (VE-2 Q3/T, lane VE-Q1; by hand). IF's public fixture modulus `N`, copied from IF (read-only)
`rsa_full_construction.2026-10-08T204849Z/coord/instance_run.2026-10-08T211800/PUBLIC_RSA_INSTANCE.json` (sha256
`af3c41525ec441f2684008d1d7594a6af30a4f170cf95d3c91e95e522e1f7924`, field `N`, 2048 bits, leading `0xa924…`).
-/
import ForShor.Extensions.VE2.LoweredU4

/-!
# The (e) fixture and IF's signed-U4 row plan at it

* `ifN`: IF's fixture modulus.
* `u4Wc_fixture`: the comparison width at `n = 2048`, `m = 2106`, `g = 14` is `n + g + 2 = 2064` (the final row
  width is 2063), so the helpers are `5·2064 − 2048 − 2 = 8270` (IF's `4n + 5g + 8`).
* `u4Rows_fixture`: every row width is between 1 and 2064.
* `u4T_fixture`: IF's T formula `8 Σ(wᵢ − 1) + 4(2wc − 1)` at the fixture is `5,748,596` (`TCount.u4NativeT`).
-/

namespace Shor.VE2.Native

/-- IF's public fixture modulus (2048 bits). -/
def ifN : ℕ :=
  0xa92417dd1c4d5205d10c822c4d9eab0b08cff80bf64a8c26d8c3f212ec0d0fa917e15a96295470a570c08e36e7fd2babc79b3ce80fb9d24171b729a604f202a9cf1f17824114caa4f05dfc1e4c69abd5a55be97aab019dd964124972b597d954b9f597fd57be57b9520f6cdbb8604675710096dea11886911314cc8f71c394dab678167342545da1f6d3ceba80f3962b5fd28d7e3a6b6c2b1d433d3a645f9309a34dd12c4d1d0ec4257eda39b577c035b627d9304b8160acb1158b54ab61721a44e041e156751894f00af2f8fe2c24a1c5193dc9799238b430eb3448f6abffcc8509c92a4cf8e3fac140d4011bbc70dd2fc5331394e367cbf7d75acd78d923d9

set_option maxRecDepth 100000 in
theorem ifN_bits : 2 ^ 2047 ≤ ifN ∧ ifN < 2 ^ 2048 := by decide +kernel

private def nafFuel : ℕ → ℕ → ℕ → List (ℕ × ℤ)
  | 0, _, _ => []
  | f + 1, j, k =>
    if k = 0 then []
    else if k % 2 = 1 then
      if k % 4 = 1 then (j, 1) :: nafFuel f (j + 1) (k / 2)
      else (j, -1) :: nafFuel f (j + 1) ((k + 1) / 2)
    else nafFuel f (j + 1) (k / 2)

private theorem nafFrom_eq_nafFuel (f : ℕ) :
    ∀ (j k : ℕ), 2 * k ≤ 2 ^ f → Shor.Cma.nafFrom j k = nafFuel f j k := by
  induction f with
  | zero =>
    intro j k hk
    rw [Nat.pow_zero] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [Shor.Cma.nafFrom]
    simp [nafFuel]
  | succ f ih =>
    intro j k hk
    have hkf : k ≤ 2 ^ f := by rw [Nat.pow_succ] at hk; omega
    rw [Shor.Cma.nafFrom, nafFuel]
    by_cases h0 : k = 0
    · simp only [h0, ↓reduceIte]
    · by_cases h2 : k % 2 = 1
      · by_cases h4 : k % 4 = 1
        · simp only [h0, h2, h4, ↓reduceIte]
          congr 1
          exact ih (j + 1) (k / 2) (by omega)
        · simp only [h0, h2, h4, ↓reduceIte]
          congr 1
          have hne : k ≠ 2 ^ f := by
            intro heq
            cases f with
            | zero => rw [Nat.pow_zero] at heq; omega
            | succ f' => rw [Nat.pow_succ] at heq; omega
          exact ih (j + 1) ((k + 1) / 2) (by omega)
      · simp only [h0, h2, ↓reduceIte]
        exact ih (j + 1) (k / 2) (by omega)

private theorem mul_two_pow_le (n : ℕ) : 2 * 2 ^ n ≤ 2 ^ (n + 2) := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm 2 (2 ^ n)]
  exact Nat.le_mul_of_pos_right _ (by decide)

private theorem ifN_le_2050 : 2 * ifN ≤ 2 ^ 2050 := by
  have h1 : 2 * ifN ≤ 2 * 2 ^ 2048 := Nat.mul_le_mul_left 2 (Nat.le_of_lt ifN_bits.2)
  have h2 : 2 * 2 ^ 2048 ≤ 2 ^ (2048 + 2) := mul_two_pow_le 2048
  have h3 : (2048 + 2 : ℕ) = 2050 := rfl
  rw [h3] at h2
  exact Nat.le_trans h1 h2

private def blenBin : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k + 1, lo, x =>
    let mid := lo + 2 ^ k
    if x < 2 ^ mid then blenBin k lo x else blenBin k mid x

private def blenFast (x : ℕ) : ℕ :=
  if x = 0 then 0 else blenBin 12 0 x + 1

private theorem blen_zero (f : ℕ) : blen f 0 = 0 := by
  cases f <;> simp [blen]

private theorem blen_eq_of_bounds :
    ∀ (k f x : ℕ), k + 1 ≤ f → 2 ^ k ≤ x → x < 2 ^ (k + 1) → blen f x = k + 1 := by
  intro k
  induction k with
  | zero =>
    intro f x hf hlo hhi
    cases f with
    | zero => omega
    | succ f' =>
      rw [Nat.pow_zero] at hlo
      rw [show (0 + 1 : ℕ) = 1 from rfl, Nat.pow_one] at hhi
      have hx1 : x = 1 := by omega
      subst hx1
      rw [blen]
      simp [blen_zero]
  | succ k ih =>
    intro f x hf hlo hhi
    cases f with
    | zero => omega
    | succ f' =>
      rw [Nat.pow_succ] at hlo hhi
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hx0 : x ≠ 0 := by omega
      rw [blen]
      simp only [hx0, ↓reduceIte]
      have hrec := ih f' (x / 2) (by omega) (by omega) (by omega)
      omega

private theorem blenBin_bounds (k : ℕ) :
    ∀ (lo x : ℕ), 2 ^ lo ≤ x → x < 2 ^ (lo + 2 ^ k) →
      2 ^ blenBin k lo x ≤ x ∧ x < 2 ^ (blenBin k lo x + 1) := by
  induction k with
  | zero =>
    intro lo x hlo hhi
    rw [Nat.pow_zero] at hhi
    exact ⟨hlo, hhi⟩
  | succ k ih =>
    intro lo x hlo hhi
    rw [blenBin]
    by_cases hlt : x < 2 ^ (lo + 2 ^ k)
    · rw [ite_eq_left hlt]
      exact ih lo x hlo hlt
    · rw [ite_eq_right hlt]
      have hmid : lo + 2 ^ k + 2 ^ k = lo + 2 ^ (k + 1) := by
        rw [Nat.pow_succ]
        omega
      rw [← hmid] at hhi
      exact ih (lo + 2 ^ k) x (Nat.le_of_not_lt hlt) hhi

private theorem lt_of_pow_le_of_lt_pow {a b x : ℕ} (h1 : 2 ^ a ≤ x) (h2 : x < 2 ^ b) : a < b := by
  by_contra hge
  have hle : b ≤ a := Nat.le_of_not_lt hge
  have hpow : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hle
  exact Nat.not_lt_of_ge (Nat.le_trans hpow h1) h2

private theorem blen_eq_blenFast (f x : ℕ) (hf : 4096 ≤ f) (hx : x < 2 ^ 4096) :
    blen f x = blenFast x := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [blen_zero, blenFast]
  · have hlo : 2 ^ 0 ≤ x := by rw [Nat.pow_zero]; omega
    have hhi : x < 2 ^ (0 + 2 ^ 12) := by
      rw [show (0 + 2 ^ 12 : ℕ) = 4096 from rfl]
      exact hx
    have ⟨hb1, hb2⟩ := blenBin_bounds 12 0 x hlo hhi
    have hblt : blenBin 12 0 x < 4096 := lt_of_pow_le_of_lt_pow hb1 hx
    have hfast : blenFast x = blenBin 12 0 x + 1 := by simp [blenFast, hx0]
    rw [hfast]
    exact blen_eq_of_bounds (blenBin 12 0 x) f x (by omega) hb1 hb2

private def rowBoundFast (m g pow2m1 i : ℕ) : ℕ :=
  if m ≤ i + g then pow2m1 * 2 ^ (i + g - m) else pow2m1 / 2 ^ (m - (i + g))

private theorem rowBoundFast_eq (m g i : ℕ) :
    rowBoundFast m g (2 ^ m - 1) i = rowBound m g i := rfl

private def u4RowPlanFast (m g pow2m1 lim : ℕ) : List (ℕ × ℤ) → ℕ → ℕ → ℕ → Option (List U4Row)
  | [], _, _, _ => some []
  | (i, d) :: ds, nlo, hi, w =>
    let v := rowBoundFast m g pow2m1 i
    if v = 0 then u4RowPlanFast m g pow2m1 lim ds nlo hi w
    else
      let nlo' := if d < 0 then nlo + v else nlo
      let hi' := if 0 < d then hi + v else hi
      if hi' < lim ∧ nlo' < lim then
        let w' := max w (max (1 + blenFast hi') (if nlo' = 0 then 1 else 1 + blenFast (nlo' - 1)))
        match u4RowPlanFast m g pow2m1 lim ds nlo' hi' w' with
        | some rest => some (⟨i, decide (0 < d), w'⟩ :: rest)
        | none => none
      else none

private theorem u4RowPlanFrom_eq_of_fast (m g fuel : ℕ) (hfuel : 4096 ≤ fuel) :
    ∀ (ds : List (ℕ × ℤ)) (nlo hi w : ℕ) (rows : List U4Row),
      u4RowPlanFast m g (2 ^ m - 1) (2 ^ 4096) ds nlo hi w = some rows →
      u4RowPlanFrom m g fuel ds nlo hi w = rows := by
  intro ds
  induction ds with
  | nil =>
    intro nlo hi w rows h
    simp only [u4RowPlanFast, Option.some.injEq] at h
    rw [u4RowPlanFrom, ← h]
  | cons p ds ih =>
    rcases p with ⟨i, d⟩
    intro nlo hi w rows h
    rw [u4RowPlanFast] at h
    rw [u4RowPlanFrom]
    dsimp only at h ⊢
    rw [rowBoundFast_eq] at h
    by_cases hv : rowBound m g i = 0
    · simp only [hv, ↓reduceIte] at h ⊢
      exact ih nlo hi w rows h
    · simp only [hv, ↓reduceIte] at h ⊢
      set nlo' := if d < 0 then nlo + rowBound m g i else nlo
      set hi' := if 0 < d then hi + rowBound m g i else hi
      by_cases hlim : hi' < 2 ^ 4096 ∧ nlo' < 2 ^ 4096
      · rw [ite_eq_left hlim] at h
        have hhi_blen : blen fuel hi' = blenFast hi' :=
          blen_eq_blenFast fuel hi' hfuel hlim.1
        have hnlo_blen : blen fuel (nlo' - 1) = blenFast (nlo' - 1) :=
          blen_eq_blenFast fuel (nlo' - 1) hfuel (Nat.lt_of_le_of_lt (Nat.sub_le nlo' 1) hlim.2)
        revert h
        cases hrec : u4RowPlanFast m g (2 ^ m - 1) (2 ^ 4096) ds nlo' hi'
            (max w (max (1 + blenFast hi') (if nlo' = 0 then 1 else 1 + blenFast (nlo' - 1)))) with
        | none =>
          intro h
          cases h
        | some rest =>
          intro h
          simp only [Option.some.injEq] at h
          rw [← h, hhi_blen, hnlo_blen, ih nlo' hi' _ rest hrec]
      · rw [ite_eq_right hlim] at h
        cases h

private def rowsAllValid : List U4Row → Bool
  | [] => true
  | r :: rs => decide (1 ≤ r.w ∧ r.w ≤ 2064) && rowsAllValid rs

private theorem mem_of_rowsAllValid :
    ∀ (rows : List U4Row), rowsAllValid rows = true → ∀ r ∈ rows, 1 ≤ r.w ∧ r.w ≤ 2064
  | [], _, _, hr => nomatch hr
  | r :: rs, h, r', hr' => by
    simp only [rowsAllValid, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr' with rfl | hmem
    · exact of_decide_eq_true h.1
    · exact mem_of_rowsAllValid rs h.2 r' hmem

private def fixtureCheck : Option (List U4Row) → Bool
  | none => false
  | some rows =>
    let wc := max (2048 + 14 + 2) ((rows.getLast?.map U4Row.w).getD 1)
    let t := 8 * (rows.map fun r => r.w - 1).sum + 4 * (2 * wc - 1)
    rowsAllValid rows && decide (wc = 2064) && decide (t = TCount.u4NativeT)

private theorem fixture_of_check
    (m N : ℕ) (hfuel : 4096 ≤ 2048 + m + 14 + 4) (hN : 2 * N ≤ 2 ^ 2050)
    (hchk : fixtureCheck (u4RowPlanFast m 14 (2 ^ m - 1) (2 ^ 4096) (nafFuel 2050 0 N) 0 0 0) = true) :
    u4Wc 2048 m N 14 = 2064 ∧
    u4TFormula 2048 m N 14 = TCount.u4NativeT ∧
    (∀ r ∈ u4RowPlan 2048 m N 14, 1 ≤ r.w ∧ r.w ≤ 2064) := by
  revert hchk
  cases hopt : u4RowPlanFast m 14 (2 ^ m - 1) (2 ^ 4096) (nafFuel 2050 0 N) 0 0 0 with
  | none =>
    intro hchk
    simp only [fixtureCheck] at hchk
    cases hchk
  | some rows =>
    intro hchk
    simp only [fixtureCheck, Bool.and_eq_true] at hchk
    obtain ⟨⟨hrows, hwc⟩, ht⟩ := hchk
    have hwc' : max (2048 + 14 + 2) ((rows.getLast?.map U4Row.w).getD 1) = 2064 :=
      of_decide_eq_true hwc
    have ht' : 8 * (rows.map fun r => r.w - 1).sum +
        4 * (2 * max (2048 + 14 + 2) ((rows.getLast?.map U4Row.w).getD 1) - 1) = TCount.u4NativeT :=
      of_decide_eq_true ht
    have hnaf : Shor.Cma.naf N = nafFuel 2050 0 N := nafFrom_eq_nafFuel 2050 0 N hN
    have hplan : u4RowPlan 2048 m N 14 = rows := by
      unfold u4RowPlan
      rw [hnaf]
      exact u4RowPlanFrom_eq_of_fast m 14 (2048 + m + 14 + 4) hfuel
        (nafFuel 2050 0 N) 0 0 0 rows hopt
    have hwc_eq : u4Wc 2048 m N 14 = 2064 := by
      unfold u4Wc
      rw [hplan]
      exact hwc'
    refine ⟨hwc_eq, ?_, ?_⟩
    · unfold u4TFormula
      rw [hplan, hwc_eq]
      rw [hwc'] at ht'
      exact ht'
    · rw [hplan]
      exact mem_of_rowsAllValid rows hrows

set_option maxRecDepth 100000 in
private theorem fixtureCheck_ok :
    fixtureCheck (u4RowPlanFast 2106 14 (2 ^ 2106 - 1) (2 ^ 4096) (nafFuel 2050 0 ifN) 0 0 0) = true := by
  decide +kernel

private theorem fixture_all :
    u4Wc 2048 2106 ifN 14 = 2064 ∧
    u4TFormula 2048 2106 ifN 14 = TCount.u4NativeT ∧
    (∀ r ∈ u4RowPlan 2048 2106 ifN 14, 1 ≤ r.w ∧ r.w ≤ 2064) :=
  fixture_of_check 2106 ifN (by decide) ifN_le_2050 fixtureCheck_ok

theorem u4Wc_fixture : u4Wc 2048 2106 ifN 14 = 2064 := fixture_all.1

theorem u4T_fixture : u4TFormula 2048 2106 ifN 14 = TCount.u4NativeT := fixture_all.2.1

theorem u4Rows_fixture : ∀ r ∈ u4RowPlan 2048 2106 ifN 14, 1 ≤ r.w ∧ r.w ≤ 2064 := fixture_all.2.2

end Shor.VE2.Native
