import ForShor.Lowering.Tree
import ForShor.Lowering.Tree.Windowed.RecoveryN

namespace ForShor.Lowering.Tree.Windowed

/-- Largest extra precision in the schedule. `kMin n ≤ 7` on `[128, 16384]` (`schedule.out`), and
`readoutCutoff = 26 + 7 = 33` is the end of the frozen word table. -/
def KMAX : ℕ := 7

/-- Error bound of each readout word beyond cutoff 26. The frozen table's words `27 .. 33` are all
`< 1.77e-13`; any word beyond 33 must be synthesized within this bound. -/
def wordErrMax : ℚ := 2 / 10 ^ 13

/-- The per-window knobs at extra precision `k`. -/
structure PrecisionKnobs where
  /-- comparator grid `ε = 2^-epsExp` -/
  epsExp : ℕ
  /-- work register `= n + workPad` -/
  workPad : ℕ
  /-- QFT kept precision -/
  qftPrecision : ℕ
  /-- semiclassical readout cutoff (words `2 .. readoutCutoff`) -/
  readoutCutoff : ℕ
  /-- site leaf row precision `b` (accumulator raised by the same `k`) -/
  siteRowPrecision : ℕ
deriving DecidableEq, Repr

/-- The schedule: every knob is a function of `k`; `knobs 0` is the live layout. -/
def knobs (k : ℕ) : PrecisionKnobs := ⟨21 + k, 58 + 3 * k, 31 + k, 26 + k, 32 + k⟩

/-- Per-window charge bound at extra precision `k`. -/
def perCapK (k n : ℕ) : ℚ := (perCapQ LIVE_PAD n + 2 * piUp * (k : ℚ) / 2 ^ 31) / 2 ^ k

/-- Readout-omission bound at cutoff `26 + k`. -/
def eomCapK (k n : ℕ) : ℚ := eomCapQ n / 2 ^ k

/-- Readout-word synthesis bound with `k` more words. -/
def readCapK (k n : ℕ) : ℚ := readCapQ n + 2 * (n : ℚ) * (k : ℚ) * wordErrMax

/-- The certificate at extra precision `k` (exact rational). -/
def comparisonCapK (k n m : ℕ) : ℚ :=
  (m : ℚ) * perCapK k n + eomCapK k n + readCapK k n + pairCapQ

/-- **The certificate at width `n` under schedule `k`.** At `k = 0` it is `comparisonCap_n`. -/
noncomputable def comparisonCap_nk (n k m : ℕ) : ℝ := ((comparisonCapK k n m : ℚ) : ℝ)

/-- The `m`-free part of the cap under schedule `k`. -/
def baseCapK (k n : ℕ) : ℚ := eomCapK k n + readCapK k n + pairCapQ

/-- Largest window count the budget admits under schedule `k` (closed form); `0` when none. -/
def budgetMaxK (k n : ℕ) : ℕ :=
  if budgetLimQ n < baseCapK k n then 0
  else ((budgetLimQ n - baseCapK k n) / perCapK k n).floor.toNat

/-- **Largest certified window count at width `n` under schedule `k`** (computable). -/
def maxWindowsK (k n : ℕ) : ℕ := min (fitMax n) (budgetMaxK k n)

/-- **Eligibility at width `n` under schedule `k`**: the same four conjuncts as `CertifiedCount_n`. -/
def CertifiedCount_nk (n k m : ℕ) : Prop :=
  minWindows n ≤ m ∧ m ≤ fitMax n ∧ comparisonCap_nk n k m ≤ 0.005 ∧
    0.0086 ≤ cfFloor_n n - comparisonCap_nk n k m

/-- **The default schedule**: the least `k ≤ KMAX` with a non-empty window range at width `n`
(sentinel `KMAX + 1 = 8` if none). -/
def kMin (n : ℕ) : ℕ :=
  ((List.range (KMAX + 1)).find? fun k => decide (minWindows n ≤ maxWindowsK k n)).getD (KMAX + 1)

/-! ## Node 1: Positivity and monotonicity in `k` (C1'a) -/

theorem perCapQ_ge_step {n : ℕ} (hn : 128 ≤ n) :
    2 * piUp / 2 ^ 31 ≤ perCapQ LIVE_PAD n := by
  have hx : (128 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : 1 ≤ phaseScale n := le_max_left _ _
  have h2 : 0 < phaseLive := by unfold phaseLive; norm_num
  have h3 := mul_nonneg (sub_nonneg.2 h1) h2.le
  unfold perCapQ piUp LIVE_PAD
  linarith

theorem perCapK_pos {n k : ℕ} (hn : 128 ≤ n) : 0 < perCapK k n := by
  have hP : 0 < perCapQ LIVE_PAD n := perCapQ_pos hn (by unfold LIVE_PAD; exact le_rfl)
  have hpi : 0 ≤ 2 * piUp * (k : ℚ) / 2 ^ 31 := by unfold piUp; positivity
  unfold perCapK
  exact div_pos (by linarith) (by positivity)

theorem perCapK_anti {n k : ℕ} (hn : 128 ≤ n) : perCapK (k + 1) n ≤ perCapK k n := by
  have hge := perCapQ_ge_step hn
  have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  have hpi : 0 ≤ 2 * piUp * (k : ℚ) / 2 ^ 31 := by unfold piUp; positivity
  have hp : (0 : ℚ) < 2 ^ k := by positivity
  unfold perCapK
  rw [div_le_div_iff₀ (by positivity) hp, pow_succ' (2 : ℚ) k]
  push_cast
  nlinarith

theorem eomCapQ_ge_wordStep {n : ℕ} (hn : 128 ≤ n) :
    (2 : ℚ) ^ 7 * (2 * (n : ℚ) * wordErrMax) ≤ eomCapQ n := by
  have hx : (128 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  unfold eomCapQ piUp wordErrMax
  linarith

theorem eomCapQ_nonneg {n : ℕ} (hn : 128 ≤ n) : 0 ≤ eomCapQ n := by
  have h1 : (0 : ℚ) ≤ (2 : ℚ) ^ 7 * (2 * (n : ℚ) * wordErrMax) := by unfold wordErrMax; positivity
  exact le_trans h1 (eomCapQ_ge_wordStep hn)

theorem eomCapK_anti {n k : ℕ} (hn : 128 ≤ n) : eomCapK (k + 1) n ≤ eomCapK k n := by
  have he := eomCapQ_nonneg hn
  have hp : (0 : ℚ) < 2 ^ k := by positivity
  unfold eomCapK
  rw [div_le_div_iff₀ (by positivity) hp, pow_succ' (2 : ℚ) k]
  nlinarith

theorem baseCapK_anti {n k : ℕ} (hn : 128 ≤ n) (hk : k < KMAX) :
    baseCapK (k + 1) n ≤ baseCapK k n := by
  have hk7 : k + 1 ≤ 7 := by unfold KMAX at hk; omega
  have hpow : (2 : ℚ) ^ (k + 1) ≤ (2 : ℚ) ^ 7 :=
    pow_le_pow_right₀ (by norm_num) hk7
  have he := eomCapQ_ge_wordStep hn
  have hstep : 2 * (n : ℚ) * wordErrMax ≤ eomCapQ n / (2 : ℚ) ^ (k + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have h0 : 0 ≤ 2 * (n : ℚ) * wordErrMax := by unfold wordErrMax; positivity
    have hmul : (2 * (n : ℚ) * wordErrMax) * (2 : ℚ) ^ (k + 1) ≤
        (2 * (n : ℚ) * wordErrMax) * (2 : ℚ) ^ 7 :=
      mul_le_mul_of_nonneg_left hpow h0
    linarith
  have heom : eomCapK k n - eomCapK (k + 1) n = eomCapQ n / (2 : ℚ) ^ (k + 1) := by
    unfold eomCapK; rw [pow_succ' (2 : ℚ) k]; ring
  have hread : readCapK (k + 1) n - readCapK k n = 2 * (n : ℚ) * wordErrMax := by
    unfold readCapK; push_cast; ring
  unfold baseCapK
  linarith

theorem budgetMaxK_mono {n k : ℕ} (hn : 128 ≤ n) (hk : k < KMAX) :
    budgetMaxK k n ≤ budgetMaxK (k + 1) n := by
  have hB := baseCapK_anti hn hk
  have hP := perCapK_anti (k := k) hn
  have hP1 := perCapK_pos (k := k + 1) hn
  have hP0 := perCapK_pos (k := k) hn
  unfold budgetMaxK
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact Nat.zero_le _
  · exfalso; linarith
  · have hnum0 : 0 ≤ budgetLimQ n - baseCapK k n := by linarith
    have hnum : budgetLimQ n - baseCapK k n ≤ budgetLimQ n - baseCapK (k + 1) n := by linarith
    have hdiv : (budgetLimQ n - baseCapK k n) / perCapK k n ≤
        (budgetLimQ n - baseCapK (k + 1) n) / perCapK (k + 1) n :=
      div_le_div₀ (by linarith) hnum hP1 hP
    have hfl : ((budgetLimQ n - baseCapK k n) / perCapK k n).floor ≤
        ((budgetLimQ n - baseCapK (k + 1) n) / perCapK (k + 1) n).floor :=
      Rat.le_floor_iff.2 (le_trans (Rat.floor_le _) hdiv)
    exact Int.toNat_le_toNat hfl

theorem maxWindowsK_mono {n k : ℕ} (hn : 128 ≤ n) (hk : k < KMAX) :
    maxWindowsK k n ≤ maxWindowsK (k + 1) n :=
  min_le_min_left (fitMax n) (budgetMaxK_mono hn hk)

/-- C1'a (`capK_monotone`): positivity and monotonicity in `k`. -/
theorem capK_monotone {n k : ℕ} (h1 : MIN_N ≤ n) (_h2 : n ≤ MAX_N) (hk : k < KMAX) :
    0 < perCapK k n ∧ perCapK (k + 1) n ≤ perCapK k n ∧ eomCapK (k + 1) n ≤ eomCapK k n ∧
      maxWindowsK k n ≤ maxWindowsK (k + 1) n :=
  ⟨perCapK_pos h1, perCapK_anti h1, eomCapK_anti h1, maxWindowsK_mono h1 hk⟩

/-! ## Node 2: Certified window count characterization (C2') -/

theorem comparisonCapK_eq (k n m : ℕ) :
    comparisonCapK k n m = (m : ℚ) * perCapK k n + baseCapK k n := by
  unfold comparisonCapK baseCapK; ring

theorem budget_nk_iff (n k m : ℕ) :
    (comparisonCap_nk n k m ≤ 0.005 ∧ 0.0086 ≤ cfFloor_n n - comparisonCap_nk n k m) ↔
      comparisonCapK k n m ≤ budgetLimQ n := by
  unfold comparisonCap_nk cfFloor_n
  rw [cast_le_dot005, cast_ge_dot0086]
  unfold budgetLimQ
  rw [le_min_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

theorem budget_le_iff_k {n k m : ℕ} (hn : 128 ≤ n) (hm : minWindows n ≤ m) :
    comparisonCapK k n m ≤ budgetLimQ n ↔ m ≤ budgetMaxK k n := by
  have hP : 0 < perCapK k n := perCapK_pos hn
  have hm1 : 1 ≤ m := le_trans (minWindows_pos hn) hm
  rw [comparisonCapK_eq]
  unfold budgetMaxK
  by_cases hlt : budgetLimQ n < baseCapK k n
  · rw [ite_eq_left hlt]
    have h0 : (0 : ℚ) ≤ (m : ℚ) * perCapK k n := mul_nonneg (Nat.cast_nonneg m) hP.le
    refine iff_of_false ?_ ?_
    · intro h; linarith
    · omega
  · rw [ite_eq_right hlt]
    have hle : baseCapK k n ≤ budgetLimQ n := not_lt.1 hlt
    have hx : 0 ≤ (budgetLimQ n - baseCapK k n) / perCapK k n :=
      div_nonneg (sub_nonneg.2 hle) hP.le
    have hfl : 0 ≤ ((budgetLimQ n - baseCapK k n) / perCapK k n).floor :=
      Rat.le_floor_iff.2 (by simpa using hx)
    have e1 : (m : ℚ) * perCapK k n + baseCapK k n ≤ budgetLimQ n ↔
        (m : ℚ) ≤ (budgetLimQ n - baseCapK k n) / perCapK k n := by
      rw [le_div_iff₀ hP]
      constructor <;> intro h <;> linarith
    rw [e1, Int.le_toNat hfl, Rat.le_floor_iff]
    simp

/-- C2' (`certifiedCount_nk_iff`): eligibility iff `m ∈ [minWindows n, maxWindowsK k n]`. -/
theorem certifiedCount_nk_iff {n k m : ℕ} (h1 : MIN_N ≤ n) (_h2 : n ≤ MAX_N) (_hk : k ≤ KMAX) :
    CertifiedCount_nk n k m ↔ minWindows n ≤ m ∧ m ≤ maxWindowsK k n := by
  have hn : 128 ≤ n := h1
  unfold CertifiedCount_nk maxWindowsK
  constructor
  · rintro ⟨hm, hf, hb1, hb2⟩
    exact ⟨hm, Nat.le_min.2 ⟨hf, (budget_le_iff_k hn hm).1 ((budget_nk_iff n k m).1 ⟨hb1, hb2⟩)⟩⟩
  · rintro ⟨hm, hmax⟩
    have := Nat.le_min.1 hmax
    have hb := (budget_nk_iff n k m).2 ((budget_le_iff_k hn hm).2 this.2)
    exact ⟨hm, this.1, hb.1, hb.2⟩

/-! ## Node 3: `k = 0` reduces to package 1 (C4'a) -/

theorem perCapK_zero : perCapK 0 = perCapQ LIVE_PAD := by
  funext n; unfold perCapK; simp

theorem eomCapK_zero : eomCapK 0 = eomCapQ := by
  funext n; unfold eomCapK; simp

theorem readCapK_zero : readCapK 0 = readCapQ := by
  funext n; unfold readCapK; simp

theorem comparisonCapK_zero : comparisonCapK 0 = comparisonCapQ LIVE_PAD := by
  funext n m; unfold comparisonCapK comparisonCapQ
  rw [perCapK_zero, eomCapK_zero, readCapK_zero]

theorem baseCapK_zero : baseCapK 0 = baseCapQ := by
  funext n; unfold baseCapK baseCapQ
  rw [eomCapK_zero, readCapK_zero]

theorem budgetMaxK_zero : budgetMaxK 0 = budgetMaxP LIVE_PAD := by
  funext n; unfold budgetMaxK budgetMaxP
  rw [baseCapK_zero, perCapK_zero]

theorem maxWindowsK_zero : maxWindowsK 0 = maxWindows := by
  funext n; unfold maxWindowsK maxWindows
  rw [budgetMaxK_zero]

theorem certifiedCount_nk_zero (n m : ℕ) :
    CertifiedCount_nk n 0 m ↔ CertifiedCount_n n m := by
  unfold CertifiedCount_nk CertifiedCount_n comparisonCap_nk comparisonCap_n
  rw [comparisonCapK_zero]

theorem find8_zero (p : ℕ → Bool) (h0 : p 0 = true) :
    ((List.range 8).find? p).getD 8 = 0 := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr]
  simp [h0]

theorem kMin_eq_zero_of_le_recovery (n : ℕ) (h1 : MIN_N ≤ n) (h2 : n ≤ RECOVERY_MAX_N) :
    kMin n = 0 := by
  have hle : minWindows n ≤ maxWindowsK 0 n := by
    rw [maxWindowsK_zero]
    exact recovery_range_nonempty n h1 h2
  unfold kMin KMAX
  exact find8_zero _ (decide_eq_true hle)

theorem kMin_2048 : kMin 2048 = 0 :=
  kMin_eq_zero_of_le_recovery 2048 (by decide) (by decide)

theorem maxWindowsK_kMin_2048 : maxWindowsK (kMin 2048) 2048 = 158 := by
  rw [kMin_2048, maxWindowsK_zero, maxWindows_2048]

/-- C4'a (`sched_k0_eq_pkg1`): `k = 0` reduces to package 1 (`RecoveryN`) and `kMin = 0` on `[MIN_N, RECOVERY_MAX_N]`. -/
theorem sched_k0_eq_pkg1 :
    perCapK 0 = perCapQ LIVE_PAD ∧
    eomCapK 0 = eomCapQ ∧
    readCapK 0 = readCapQ ∧
    comparisonCapK 0 = comparisonCapQ LIVE_PAD ∧
    maxWindowsK 0 = maxWindows ∧
    (∀ n m, CertifiedCount_nk n 0 m ↔ CertifiedCount_n n m) ∧
    knobs 0 = ⟨21, 58, 31, 26, 32⟩ ∧
    (∀ n, MIN_N ≤ n → n ≤ RECOVERY_MAX_N → kMin n = 0) ∧
    kMin 2048 = 0 ∧
    maxWindowsK (kMin 2048) 2048 = 158 :=
  ⟨perCapK_zero, eomCapK_zero, readCapK_zero, comparisonCapK_zero, maxWindowsK_zero,
    certifiedCount_nk_zero, rfl, kMin_eq_zero_of_le_recovery, kMin_2048, maxWindowsK_kMin_2048⟩

/-! ## Node 4: Minimality and range coverage of `kMin` (C5) -/

theorem find8_lt (p : ℕ → Bool) (k : ℕ) (hk : k < ((List.range 8).find? p).getD 8) :
    p k = false := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr] at hk
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;> cases h3 : p 3 <;>
    cases h4 : p 4 <;> cases h5 : p 5 <;> cases h6 : p 6 <;> cases h7 : p 7 <;>
    simp only [List.find?, h0, h1, h2, h3, h4, h5, h6, h7, Option.getD] at hk <;>
    (rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | omega)

theorem find8_of_seven (p : ℕ → Bool) (h7 : p 7 = true) :
    ((List.range 8).find? p).getD 8 ≤ 7 ∧ p (((List.range 8).find? p).getD 8) = true := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr]
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;> cases h3 : p 3 <;>
    cases h4 : p 4 <;> cases h5 : p 5 <;> cases h6 : p 6 <;>
    simp [List.find?, h0, h1, h2, h3, h4, h5, h6, h7, Option.getD]

theorem find8_pos_of_zero_false (p : ℕ → Bool) (h0 : p 0 = false) :
    1 ≤ ((List.range 8).find? p).getD 8 := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr]
  cases h1 : p 1 <;> cases h2 : p 2 <;> cases h3 : p 3 <;> cases h4 : p 4 <;>
    cases h5 : p 5 <;> cases h6 : p 6 <;> cases h7 : p 7 <;>
    simp [List.find?, h0, h1, h2, h3, h4, h5, h6, h7, Option.getD]

theorem perCapK_7_mono {n : ℕ} (h2 : n ≤ 16384) : perCapK 7 n ≤ perCapK 7 16384 := by
  have hx : (n : ℚ) ≤ 16384 := by exact_mod_cast h2
  have hs : phaseScale n ≤ phaseScale 16384 := by
    unfold phaseScale
    exact max_le_max le_rfl (div_le_div_of_nonneg_right hx (by norm_num))
  have hpl : 0 ≤ phaseLive := by unfold phaseLive; norm_num
  have hpi : 0 ≤ piUp := by unfold piUp; norm_num
  unfold perCapK perCapQ LIVE_PAD
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith

theorem eomCapK_7_mono {n : ℕ} (h2 : n ≤ 16384) : eomCapK 7 n ≤ eomCapK 7 16384 := by
  have hx : (n : ℚ) ≤ 16384 := by exact_mod_cast h2
  unfold eomCapK eomCapQ piUp
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

theorem readCapK_7_mono {n : ℕ} (h2 : n ≤ 16384) : readCapK 7 n ≤ readCapK 7 16384 := by
  have hx : (n : ℚ) ≤ 16384 := by exact_mod_cast h2
  have hsl : 0 ≤ readoutSlope := by unfold readoutSlope; norm_num
  have hw : 0 ≤ wordErrMax := by unfold wordErrMax; norm_num
  unfold readCapK readCapQ
  nlinarith

theorem logUp_le_seven_tenths {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    logUp r ≤ 7 / 10 := by
  unfold logUp
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem cfFloorQ_ge_bound {n : ℕ} (h1 : 128 ≤ n) (h2 : n ≤ 16384) :
    1328 / 10 ^ 5 * 11 * ln2Lo / (13 * ln2Lo + 7 / 10) ≤ cfFloorQ n := by
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · have hcf : cfFloorQ 16384 = 1328 / 10 ^ 5 * 11 / 14 := by decide +kernel
    rw [hcf]
    unfold ln2Lo
    norm_num
  · have hn0 : n ≠ 0 := by omega
    have hk1 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn0
    have hk2 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have hk13 : Nat.log2 n ≤ 13 := by
      by_contra hgt
      have h14 : 14 ≤ Nat.log2 n := by omega
      have hp : 2 ^ 14 ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by decide) h14
      omega
    have hkpos : 1 ≤ Nat.log2 n := by
      by_contra hle
      have h0 : Nat.log2 n = 0 := by omega
      rw [h0] at hk2; omega
    set k := Nat.log2 n
    set r : ℚ := ((n : ℚ) - 2 ^ k) / 2 ^ k with hr
    have hpow : (0 : ℚ) < 2 ^ k := by positivity
    have hk1q : (2 : ℚ) ^ k ≤ (n : ℚ) := by exact_mod_cast hk1
    have hk2q : (n : ℚ) < 2 ^ (k + 1) := by exact_mod_cast hk2
    have hr0 : 0 ≤ r := div_nonneg (by linarith) hpow.le
    have hr1 : r ≤ 1 := by
      rw [hr, div_le_iff₀ hpow]
      rw [pow_succ'] at hk2q
      linarith
    have hlu : logUp r ≤ 7 / 10 := logUp_le_seven_tenths hr0 hr1
    have hlu0 : 0 ≤ logUp r := by unfold logUp; positivity
    have hln : (0 : ℚ) < ln2Lo := by unfold ln2Lo; norm_num
    have hkq : (k : ℚ) ≤ 13 := by exact_mod_cast hk13
    have hkposq : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hkpos
    have hden_pos : 0 < (k : ℚ) * ln2Lo + logUp r := by nlinarith
    have hden_le : (k : ℚ) * ln2Lo + logUp r ≤ 13 * ln2Lo + 7 / 10 := by nlinarith
    unfold cfFloorQ
    exact div_le_div_of_nonneg_left (by unfold ln2Lo; positivity) hden_pos hden_le

theorem minWindows_le_maxWindowsK_seven {n : ℕ} (h1 : MIN_N ≤ n) (h2 : n ≤ MAX_N) :
    minWindows n ≤ maxWindowsK 7 n := by
  have hn1 : 128 ≤ n := h1
  have hn2 : n ≤ 16384 := h2
  have hfit : minWindows n ≤ fitMax n := by unfold minWindows fitMax; omega
  have hm_le : minWindows n ≤ 1214 := by unfold minWindows; omega
  have hm_q : (minWindows n : ℚ) ≤ (1214 : ℕ) := Nat.cast_le.2 hm_le
  have hP := perCapK_7_mono hn2
  have hP0 := (perCapK_pos (k := 7) hn1).le
  have hE := eomCapK_7_mono hn2
  have hR := readCapK_7_mono hn2
  have hcap_le : comparisonCapK 7 n (minWindows n) ≤ comparisonCapK 7 16384 1214 := by
    unfold comparisonCapK
    have hmul : (minWindows n : ℚ) * perCapK 7 n ≤ (1214 : ℕ) * perCapK 7 16384 :=
      mul_le_mul hm_q hP hP0 (by positivity)
    linarith
  have hnum_bound :
      comparisonCapK 7 16384 1214 ≤
        min (1 / 200) (1328 / 10 ^ 5 * 11 * ln2Lo / (13 * ln2Lo + 7 / 10) - 86 / 10 ^ 4) := by
    unfold comparisonCapK perCapK perCapQ eomCapK eomCapQ readCapK readCapQ
      phaseScale phaseLive piUp wordErrMax pairCapQ ln2Lo readoutSlope LIVE_PAD
    norm_num
  have hcf := cfFloorQ_ge_bound hn1 hn2
  have hlim :
      min (1 / 200) (1328 / 10 ^ 5 * 11 * ln2Lo / (13 * ln2Lo + 7 / 10) - 86 / 10 ^ 4) ≤
        budgetLimQ n := by
    unfold budgetLimQ
    exact min_le_min le_rfl (by linarith)
  have hbud : minWindows n ≤ budgetMaxK 7 n :=
    (budget_le_iff_k hn1 le_rfl).1 (le_trans hcap_le (le_trans hnum_bound hlim))
  exact Nat.le_min.2 ⟨hfit, hbud⟩

/-- C5 (`kMin_minimal`): `kMin n` is certified (`≤ KMAX`) on `[MIN_N, MAX_N]` and minimal. -/
theorem kMin_minimal :
    (∀ n, MIN_N ≤ n → n ≤ MAX_N → kMin n ≤ KMAX ∧ minWindows n ≤ maxWindowsK (kMin n) n) ∧
    (∀ n, RECOVERY_MAX_N + 1 ≤ n → n ≤ MAX_N → maxWindowsK (kMin n - 1) n < minWindows n) ∧
    (∀ n k, k < kMin n → maxWindowsK k n < minWindows n) := by
  have h3 : ∀ n k, k < kMin n → maxWindowsK k n < minWindows n := by
    intro n k hk
    unfold kMin KMAX at hk
    have hf := find8_lt (fun k => decide (minWindows n ≤ maxWindowsK k n)) k hk
    simpa using hf
  refine ⟨?_, ?_, h3⟩
  · intro n h1 h2
    have h7 := minWindows_le_maxWindowsK_seven h1 h2
    unfold kMin KMAX
    obtain ⟨ha, hb⟩ := find8_of_seven (fun k => decide (minWindows n ≤ maxWindowsK k n))
      (decide_eq_true h7)
    exact ⟨ha, of_decide_eq_true hb⟩
  · intro n h1 h2
    have h0lt : maxWindowsK 0 n < minWindows n := by
      rw [maxWindowsK_zero]
      exact recovery_range_empty_above n (by omega) h2
    have h0f : decide (minWindows n ≤ maxWindowsK 0 n) = false :=
      decide_eq_false (not_le.2 h0lt)
    have hpos : 1 ≤ kMin n := by
      unfold kMin KMAX
      exact find8_pos_of_zero_false _ h0f
    exact h3 n (kMin n - 1) (by omega)

/-! ## Node 5: Strictness under `δ / 2` (C6) -/

set_option exponentiation.threshold 600

def slopeNum : ℤ :=
  4716280677673032302244608471126676265577124796852820485814916309894210550353962666379408269727334718091191106188865328524338628145

theorem readoutSlope_eq_div_pow : readoutSlope = (slopeNum : ℚ) / 2 ^ 469 := by
  unfold readoutSlope slopeNum; norm_num

def scaleInt (n : ℕ) : ℤ := max 2048 (n : ℤ) - 2048

theorem phaseScale_sub_one_eq (n : ℕ) :
    phaseScale n - 1 = (scaleInt n : ℚ) / 2048 := by
  unfold phaseScale scaleInt
  rcases le_or_gt n 2048 with h | h
  · have hq : (n : ℚ) / 2048 ≤ 1 := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast h
    have hz : (n : ℤ) ≤ 2048 := by exact_mod_cast h
    rw [max_eq_left hq, max_eq_left hz]
    norm_num
  · have hq : (1 : ℚ) ≤ (n : ℚ) / 2048 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (2048 : ℚ) ≤ (n : ℚ) := by exact_mod_cast h.le
      linarith
    have hz : (2048 : ℤ) ≤ (n : ℤ) := by exact_mod_cast h.le
    rw [max_eq_right hq, max_eq_right hz]
    push_cast; ring

def capRestInt (k n m : ℕ) : ℤ :=
  13657342547775717376 +
    (m : ℤ) * (n : ℤ) * (2 ^ (7 - k) : ℤ) * 49323120000000000 +
    (m : ℤ) * scaleInt n * (2 ^ (7 - k) : ℤ) * 34183577600000000 +
    (m : ℤ) * (k : ℤ) * (2 ^ (7 - k) : ℤ) * 24661560000000000 +
    (m : ℤ) * (2 ^ (7 - k) : ℤ) * 127442432661913600000 +
    (n : ℤ) * (k : ℤ) * 431558313902080 +
    (n : ℤ) * (2 ^ (7 - k) : ℤ) * 1578339840000000000 -
    (2 ^ (7 - k) : ℤ) * 20449236877312000000

theorem capRest_mul_eq (k n m : ℕ) (hk : k ≤ 7) :
    (157 * 5 ^ 14 * 2 ^ 50 : ℚ) *
      (comparisonCapK k n m - 2 * ((n : ℚ) - 2048) * readoutSlope) =
      (capRestInt k n m : ℚ) := by
  have hk_ne : (2 : ℚ) ^ k ≠ 0 := by positivity
  have hdiv : ∀ x : ℚ, (157 * 5 ^ 14 * 2 ^ 50 : ℚ) * (x / (2 : ℚ) ^ k) =
      (157 * 5 ^ 14 * 2 ^ 43 : ℚ) * ((2 ^ (7 - k) : ℕ) : ℚ) * x := by
    intro x
    have h7 : 7 - k + k = 7 := Nat.sub_add_cancel hk
    have hp : (2 : ℚ) ^ 50 = (2 : ℚ) ^ 43 * (((2 ^ (7 - k) : ℕ) : ℚ) * (2 : ℚ) ^ k) := by
      calc (2 : ℚ) ^ 50 = (2 : ℚ) ^ 43 * (2 : ℚ) ^ 7 := by norm_num
        _ = (2 : ℚ) ^ 43 * (2 : ℚ) ^ (7 - k + k) := by rw [h7]
        _ = (2 : ℚ) ^ 43 * ((2 : ℚ) ^ (7 - k) * (2 : ℚ) ^ k) := by rw [pow_add]
        _ = (2 : ℚ) ^ 43 * (((2 ^ (7 - k) : ℕ) : ℚ) * (2 : ℚ) ^ k) := by push_cast; ring
    rw [hp]
    field_simp [hk_ne]
  have hsplit : (157 * 5 ^ 14 * 2 ^ 50 : ℚ) *
      (comparisonCapK k n m - 2 * ((n : ℚ) - 2048) * readoutSlope) =
      (m : ℚ) * ((157 * 5 ^ 14 * 2 ^ 50 : ℚ) * perCapK k n) +
        (157 * 5 ^ 14 * 2 ^ 50 : ℚ) * eomCapK k n +
        (157 * 5 ^ 14 * 2 ^ 50 : ℚ) *
          (1265 / 10 ^ 11 + 2 * (n : ℚ) * (k : ℚ) * wordErrMax + pairCapQ) := by
    unfold comparisonCapK readCapK readCapQ
    ring
  rw [hsplit]
  unfold perCapK eomCapK
  rw [hdiv, hdiv]
  unfold perCapQ eomCapQ phaseLive piUp wordErrMax pairCapQ LIVE_PAD capRestInt
  rw [phaseScale_sub_one_eq]
  push_cast
  ring

def cfDenInt (n : ℕ) : ℤ :=
  (Nat.log2 n : ℤ) * 6931471803 * ((2 ^ Nat.log2 n : ℕ) : ℤ) *
    (2 * ((2 ^ Nat.log2 n : ℕ) : ℤ) + 4 * (n : ℤ)) +
  10 ^ 10 * ((n : ℤ) - ((2 ^ Nat.log2 n : ℕ) : ℤ)) *
    ((n : ℤ) + 5 * ((2 ^ Nat.log2 n : ℕ) : ℤ))

def cfNumInt (n : ℕ) : ℤ :=
  1328 * 11 * 6931471803 * ((2 ^ Nat.log2 n : ℕ) : ℤ) *
    (2 * ((2 ^ Nat.log2 n : ℕ) : ℤ) + 4 * (n : ℤ))

theorem cfDenInt_bounds {n : ℕ} (h1 : 128 ≤ n) (h2 : n ≤ 16384) :
    0 < cfDenInt n ∧ (cfDenInt n).natAbs < 2 ^ 85 := by
  have hn0 : n ≠ 0 := by omega
  have hk1 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn0
  have hk2 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hk14 : Nat.log2 n ≤ 14 := by
    by_contra hgt
    have h15 : 15 ≤ Nat.log2 n := by omega
    have hp : 2 ^ 15 ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by decide) h15
    omega
  have hkpos : 1 ≤ Nat.log2 n := by
    by_contra hle
    have h0 : Nat.log2 n = 0 := by omega
    rw [h0] at hk2; omega
  have h1a : 2 ^ Nat.log2 n ≤ 16384 := le_trans hk1 h2
  have hsub0 : (0 : ℤ) ≤ (n : ℤ) - ((2 ^ Nat.log2 n : ℕ) : ℤ) := by
    have : ((2 ^ Nat.log2 n : ℕ) : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hk1
    linarith
  have hpos : 0 < cfDenInt n := by
    unfold cfDenInt
    have hk_pos : (0 : ℤ) < (Nat.log2 n : ℤ) := by omega
    have hp_pos : (0 : ℤ) < ((2 ^ Nat.log2 n : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr (Nat.two_pow_pos (Nat.log2 n))
    have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
    have hterm1 : (0 : ℤ) < (Nat.log2 n : ℤ) * 6931471803 * ((2 ^ Nat.log2 n : ℕ) : ℤ) *
        (2 * ((2 ^ Nat.log2 n : ℕ) : ℤ) + 4 * (n : ℤ)) := by positivity
    have hterm2 : (0 : ℤ) ≤ 10 ^ 10 * ((n : ℤ) - ((2 ^ Nat.log2 n : ℕ) : ℤ)) *
        ((n : ℤ) + 5 * ((2 ^ Nat.log2 n : ℕ) : ℤ)) := by positivity
    linarith
  have hlt : cfDenInt n < 2 ^ 85 := by
    unfold cfDenInt
    have hk_z : (Nat.log2 n : ℤ) ≤ 14 := Int.ofNat_le.mpr hk14
    have hp_z : ((2 ^ Nat.log2 n : ℕ) : ℤ) ≤ 16384 := Int.ofNat_le.mpr h1a
    have hn_z : (n : ℤ) ≤ 16384 := Int.ofNat_le.mpr h2
    have hp0 : (0 : ℤ) ≤ ((2 ^ Nat.log2 n : ℕ) : ℤ) := by positivity
    have hk0 : (0 : ℤ) ≤ (Nat.log2 n : ℤ) := by positivity
    have hn0z : (0 : ℤ) ≤ (n : ℤ) := by positivity
    have hkp : (Nat.log2 n : ℤ) * 6931471803 * ((2 ^ Nat.log2 n : ℕ) : ℤ) ≤
        14 * 6931471803 * 16384 := by nlinarith
    have h24 : (0 : ℤ) ≤ 2 * ((2 ^ Nat.log2 n : ℕ) : ℤ) + 4 * (n : ℤ) := by positivity
    nlinarith
  refine ⟨hpos, ?_⟩
  rw [← Int.ofNat_lt, Int.natAbs_of_nonneg hpos.le]
  exact hlt

theorem cfFloorQ_mul_eq {n : ℕ} (h1 : 128 ≤ n) (h2 : n ≤ 16384) :
    (10 ^ 5 : ℚ) * (cfDenInt n : ℚ) * cfFloorQ n = (cfNumInt n : ℚ) := by
  set k := Nat.log2 n
  have hpow : (2 : ℚ) ^ k ≠ 0 := by positivity
  have h2n : 2 * (2 : ℚ) ^ k + 4 * (n : ℚ) ≠ 0 := by positivity
  have h64 : (6 : ℚ) + 4 * (((n : ℚ) - 2 ^ k) / 2 ^ k) =
      (2 * (2 : ℚ) ^ k + 4 * (n : ℚ)) / (2 : ℚ) ^ k := by
    field_simp [hpow]; ring
  have hlogUp : (2 : ℚ) ^ k * (2 * (2 : ℚ) ^ k + 4 * (n : ℚ)) *
      logUp (((n : ℚ) - 2 ^ k) / 2 ^ k) =
      ((n : ℚ) - 2 ^ k) * ((n : ℚ) + 5 * (2 : ℚ) ^ k) := by
    unfold logUp
    rw [h64]
    field_simp [hpow, h2n]
    ring
  have hEq : (10 ^ 10 : ℚ) * (2 : ℚ) ^ k * (2 * (2 : ℚ) ^ k + 4 * (n : ℚ)) *
      ((k : ℚ) * ln2Lo + logUp (((n : ℚ) - 2 ^ k) / 2 ^ k)) = (cfDenInt n : ℚ) := by
    calc (10 ^ 10 : ℚ) * (2 : ℚ) ^ k * (2 * (2 : ℚ) ^ k + 4 * (n : ℚ)) *
          ((k : ℚ) * ln2Lo + logUp (((n : ℚ) - 2 ^ k) / 2 ^ k))
        = (10 ^ 10 : ℚ) * (2 : ℚ) ^ k * (2 * (2 : ℚ) ^ k + 4 * (n : ℚ)) * ((k : ℚ) * ln2Lo) +
            (10 ^ 10 : ℚ) * ((2 : ℚ) ^ k * (2 * (2 : ℚ) ^ k + 4 * (n : ℚ)) *
              logUp (((n : ℚ) - 2 ^ k) / 2 ^ k)) := by ring
      _ = (10 ^ 10 : ℚ) * (2 : ℚ) ^ k * (2 * (2 : ℚ) ^ k + 4 * (n : ℚ)) * ((k : ℚ) * ln2Lo) +
            (10 ^ 10 : ℚ) * (((n : ℚ) - 2 ^ k) * ((n : ℚ) + 5 * (2 : ℚ) ^ k)) := by rw [hlogUp]
      _ = (cfDenInt n : ℚ) := by unfold ln2Lo cfDenInt; push_cast; ring
  have hden : (k : ℚ) * ln2Lo + logUp (((n : ℚ) - 2 ^ k) / 2 ^ k) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hEq
    have hpos : (0 : ℚ) < (cfDenInt n : ℚ) := by exact_mod_cast (cfDenInt_bounds h1 h2).1
    linarith
  unfold cfFloorQ
  change (10 ^ 5 : ℚ) * (cfDenInt n : ℚ) *
    (1328 / 10 ^ 5 * 11 * ln2Lo / ((k : ℚ) * ln2Lo + logUp (((n : ℚ) - 2 ^ k) / 2 ^ k))) = _
  rw [← hEq]
  field_simp [hden]
  unfold ln2Lo cfNumInt
  push_cast
  ring

theorem comparisonCapK_ne_of_int_mul {k n m : ℕ} (h1 : 128 ≤ n) (h2 : n ≤ 16384)
    (hne : n ≠ 2048) (hk : k ≤ 7) (q : ℚ) (qInt : ℤ)
    (hq : (10 ^ 5 : ℚ) * (cfDenInt n : ℚ) * q = (qInt : ℚ)) :
    comparisonCapK k n m ≠ q := by
  intro heq
  have hR := capRest_mul_eq k n m hk
  have hslope : (157 * 5 ^ 14 * 2 ^ 50 : ℚ) * (10 ^ 5 : ℚ) * (cfDenInt n : ℚ) *
      (2 * ((n : ℚ) - 2048) * readoutSlope) =
      (((n : ℤ) - 2048) * cfDenInt n * (slopeNum * 157 * 5 ^ 19) : ℤ) / (2 ^ 413 : ℚ) := by
    rw [readoutSlope_eq_div_pow]
    push_cast
    ring
  have hcomb : (((n : ℤ) - 2048) * cfDenInt n * (slopeNum * 157 * 5 ^ 19) : ℤ) / (2 ^ 413 : ℚ) =
      ((157 * 5 ^ 14 * 2 ^ 50 * qInt - 10 ^ 5 * cfDenInt n * capRestInt k n m : ℤ) : ℚ) := by
    rw [← hslope]
    have hsub : 2 * ((n : ℚ) - 2048) * readoutSlope =
        q - (comparisonCapK k n m - 2 * ((n : ℚ) - 2048) * readoutSlope) := by
      rw [heq]; ring
    rw [hsub, mul_sub]
    have h1q : (157 * 5 ^ 14 * 2 ^ 50 : ℚ) * (10 ^ 5 : ℚ) * (cfDenInt n : ℚ) * q =
        (157 * 5 ^ 14 * 2 ^ 50 : ℚ) * (qInt : ℚ) := by
      calc (157 * 5 ^ 14 * 2 ^ 50 : ℚ) * (10 ^ 5 : ℚ) * (cfDenInt n : ℚ) * q
          = (157 * 5 ^ 14 * 2 ^ 50 : ℚ) * ((10 ^ 5 : ℚ) * (cfDenInt n : ℚ) * q) := by ring
        _ = (157 * 5 ^ 14 * 2 ^ 50 : ℚ) * (qInt : ℚ) := by rw [hq]
    have h2q : (157 * 5 ^ 14 * 2 ^ 50 : ℚ) * (10 ^ 5 : ℚ) * (cfDenInt n : ℚ) *
        (comparisonCapK k n m - 2 * ((n : ℚ) - 2048) * readoutSlope) =
        (10 ^ 5 : ℚ) * (cfDenInt n : ℚ) * (capRestInt k n m : ℚ) := by
      calc (157 * 5 ^ 14 * 2 ^ 50 : ℚ) * (10 ^ 5 : ℚ) * (cfDenInt n : ℚ) *
            (comparisonCapK k n m - 2 * ((n : ℚ) - 2048) * readoutSlope)
          = (10 ^ 5 : ℚ) * (cfDenInt n : ℚ) *
              ((157 * 5 ^ 14 * 2 ^ 50 : ℚ) *
                (comparisonCapK k n m - 2 * ((n : ℚ) - 2048) * readoutSlope)) := by ring
        _ = (10 ^ 5 : ℚ) * (cfDenInt n : ℚ) * (capRestInt k n m : ℚ) := by rw [hR]
    rw [h1q, h2q]
    push_cast
    ring
  have hmul_z : ((n : ℤ) - 2048) * cfDenInt n * (slopeNum * 157 * 5 ^ 19) =
      (157 * 5 ^ 14 * 2 ^ 50 * qInt - 10 ^ 5 * cfDenInt n * capRestInt k n m) * 2 ^ 413 := by
    rw [div_eq_iff (by positivity)] at hcomb
    exact_mod_cast hcomb
  have hdvd_z : (2 ^ 413 : ℤ) ∣ ((n : ℤ) - 2048) * cfDenInt n * (slopeNum * 157 * 5 ^ 19) :=
    ⟨157 * 5 ^ 14 * 2 ^ 50 * qInt - 10 ^ 5 * cfDenInt n * capRestInt k n m, by linarith⟩
  have hdvd_nat : 2 ^ 413 ∣ (((n : ℤ) - 2048) * cfDenInt n).natAbs *
      (slopeNum * 157 * 5 ^ 19).natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natAbs_dvd_natAbs.mpr hdvd_z
  have hcop : Nat.Coprime (2 ^ 413) (slopeNum * 157 * 5 ^ 19).natAbs := by
    refine Nat.Coprime.pow_left 413 ?_
    unfold slopeNum
    decide
  have hdvd_left : 2 ^ 413 ∣ (((n : ℤ) - 2048) * cfDenInt n).natAbs :=
    hcop.dvd_of_dvd_mul_right hdvd_nat
  obtain ⟨hden_pos, hden_lt⟩ := cfDenInt_bounds h1 h2
  have hdiff_pos : 0 < ((n : ℤ) - 2048).natAbs :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  have hdiff_lt : ((n : ℤ) - 2048).natAbs < 2 ^ 14 := by omega
  have hprod_pos : 0 < (((n : ℤ) - 2048) * cfDenInt n).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.mul_pos hdiff_pos (Int.natAbs_pos.mpr (ne_of_gt hden_pos))
  have hprod_lt : (((n : ℤ) - 2048) * cfDenInt n).natAbs < 2 ^ 413 := by
    rw [Int.natAbs_mul]
    calc ((n : ℤ) - 2048).natAbs * (cfDenInt n).natAbs
        < 2 ^ 14 * 2 ^ 85 := Nat.mul_lt_mul'' hdiff_lt hden_lt
      _ < 2 ^ 413 := by decide
  have hge : 2 ^ 413 ≤ (((n : ℤ) - 2048) * cfDenInt n).natAbs :=
    Nat.le_of_dvd hprod_pos hdvd_left
  omega

/-- C6 (`kMin_strict`): strict inequality under `δ/2` at `(kMin n, maxWindowsK (kMin n) n)`. -/
theorem kMin_strict {n : ℕ} (h1 : MIN_N ≤ n) (h2 : n ≤ MAX_N) :
    comparisonCap_nk n (kMin n) (maxWindowsK (kMin n) n) < 0.005 ∧
      0.0086 < cfFloor_n n - comparisonCap_nk n (kMin n) (maxWindowsK (kMin n) n) := by
  obtain ⟨hk_le, hm_ge⟩ := kMin_minimal.1 n h1 h2
  have hcert : CertifiedCount_nk n (kMin n) (maxWindowsK (kMin n) n) :=
    (certifiedCount_nk_iff h1 h2 hk_le).2 ⟨hm_ge, le_rfl⟩
  have hbud := (budget_nk_iff n (kMin n) (maxWindowsK (kMin n) n)).1 ⟨hcert.2.2.1, hcert.2.2.2⟩
  have hle1 : comparisonCapK (kMin n) n (maxWindowsK (kMin n) n) ≤ 1 / 200 :=
    le_trans hbud (min_le_left _ _)
  have hle2 : 86 / 10 ^ 4 ≤ cfFloorQ n - comparisonCapK (kMin n) n (maxWindowsK (kMin n) n) := by
    have := le_trans hbud (min_le_right _ _)
    linarith
  have hcast1 : comparisonCap_nk n (kMin n) (maxWindowsK (kMin n) n) < 0.005 ↔
      comparisonCapK (kMin n) n (maxWindowsK (kMin n) n) < 1 / 200 := by
    unfold comparisonCap_nk
    have h005 : (0.005 : ℝ) = ((1 / 200 : ℚ) : ℝ) := by norm_num
    rw [h005, Rat.cast_lt]
  have hcast2 : 0.0086 < cfFloor_n n - comparisonCap_nk n (kMin n) (maxWindowsK (kMin n) n) ↔
      86 / 10 ^ 4 < cfFloorQ n - comparisonCapK (kMin n) n (maxWindowsK (kMin n) n) := by
    unfold comparisonCap_nk cfFloor_n
    have h0086 : (0.0086 : ℝ) = ((86 / 10 ^ 4 : ℚ) : ℝ) := by norm_num
    rw [h0086, ← Rat.cast_sub, Rat.cast_lt]
  rw [hcast1, hcast2]
  by_cases hne : n = 2048
  · subst hne
    rw [kMin_2048, maxWindowsK_zero, maxWindows_2048, comparisonCapK_zero]
    unfold LIVE_PAD
    refine ⟨?_, ?_⟩
    · rw [comparisonCapQ_2048]
      norm_num
    · rw [comparisonCapQ_2048, cfFloorQ_2048]
      norm_num
  · have hk7 : kMin n ≤ 7 := hk_le
    have hne1 : comparisonCapK (kMin n) n (maxWindowsK (kMin n) n) ≠ 1 / 200 :=
      comparisonCapK_ne_of_int_mul h1 h2 hne hk7 (1 / 200) (500 * cfDenInt n)
        (by push_cast; ring)
    have hne2 : comparisonCapK (kMin n) n (maxWindowsK (kMin n) n) ≠
        cfFloorQ n - 86 / 10 ^ 4 :=
      comparisonCapK_ne_of_int_mul h1 h2 hne hk7 (cfFloorQ n - 86 / 10 ^ 4)
        (cfNumInt n - 860 * cfDenInt n)
        (by
          have hcf := cfFloorQ_mul_eq h1 h2
          calc (10 ^ 5 : ℚ) * (cfDenInt n : ℚ) * (cfFloorQ n - 86 / 10 ^ 4)
              = (10 ^ 5 : ℚ) * (cfDenInt n : ℚ) * cfFloorQ n -
                  (10 ^ 5 : ℚ) * (cfDenInt n : ℚ) * (86 / 10 ^ 4) := by ring
            _ = (cfNumInt n : ℚ) - (10 ^ 5 : ℚ) * (cfDenInt n : ℚ) * (86 / 10 ^ 4) := by rw [hcf]
            _ = ((cfNumInt n - 860 * cfDenInt n : ℤ) : ℚ) := by push_cast; ring)
    refine ⟨lt_of_le_of_ne hle1 hne1, lt_of_le_of_ne hle2 ?_⟩
    intro heq
    exact hne2 (by linarith)

/-! ## Node 6: Negative controls (`count_refusals_nk`) -/

theorem maxWindowsK_2_4096 : maxWindowsK 2 4096 = 285 := by decide +kernel
theorem minWindows_4096 : minWindows 4096 = 304 := by decide
theorem maxWindowsK_6_16384 : maxWindowsK 6 16384 = 675 := by decide +kernel
theorem minWindows_16384 : minWindows 16384 = 1214 := by decide

/-- Negative controls (`count_refusals_nk`). -/
theorem count_refusals_nk :
    (∀ m, ¬ CertifiedCount_nk 4096 2 m) ∧
    (∀ m, ¬ CertifiedCount_nk 16384 6 m) ∧
    ¬ CertifiedCount_nk 2048 0 159 := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    rw [certifiedCount_nk_iff (by decide) (by decide) (by decide),
      minWindows_4096, maxWindowsK_2_4096] at hm
    omega
  · intro m hm
    rw [certifiedCount_nk_iff (by decide) (by decide) (by decide),
      minWindows_16384, maxWindowsK_6_16384] at hm
    omega
  · rw [certifiedCount_nk_zero]
    exact count_refusals_n.1

end ForShor.Lowering.Tree.Windowed
