import ForShor.Lowering.Tree

/-!
# Statement layer of the windowed recovery certificate at width `n` (definitions only, no proofs)

The certificate generalizes the live `n = 2048` one (`Shor.VE2.Native.RunLayout.comparisonCap`,
`CertifiedCount`, `certifiedCount_iff`) at the live precisions: work padding 58, comparator grid
`2^-21`, QFT precision 31, readout cutoff 26, the frozen 33-word readout table, site row
precision 32. The cap is defined at every width `128 ≤ n ≤ 16384`. Its window range is non-empty
exactly for `128 ≤ n ≤ RECOVERY_MAX_N = 2086`, and recovery is claimed only there. Every per-window
and per-run charge of `countLedger` has a closed outward bound that is piecewise affine in `n`.
The bound is written so that at `n = 2048, pad = 58` it is literally the live `comparisonCap`.

* `perCapQ`  : `winVal_e + phasePer + qftPer`, with `qftPer ≤ 2π(2n + 1 + (pad - 58))/2^31`
  (`qftCensus_le` at widths `n + pad` and `n + 1`, precision 31). The site phase is charged
  conservatively as `phaseScale n = max 1 (n/2048)` times the live per-window charge
  `1.30400e-3/157`, because the leaf tree grows with `n`. That the site phase at width `n` is
  bounded by this scaled charge is a proof obligation of the run (C1b), not an assumption.
* `eomCapQ`  : `2π·eomSum (2n) 26 ≤ 2π(2n - 26)/2^26` (`eomSum_le`).
* `readCapQ` : `readoutWordSum` at `2n` is affine in `n`, with slope `2·readoutSlope`,
  `readoutSlope = Σ_{k=2}^{26} wordError k` (exact literal; the run proves the identity).
* `pairCapQ` : `2·prefixError 33 33`, `n`-free.
* `cfFloorQ` : a rational floor of `κ / log n` (`κ = 1/π²`), equal to `0.01328` at `n = 2048`.

The window count `m` must also fit: widths in `[9, 27]` summing to `2n`, so
`⌈2n/27⌉ ≤ m ≤ ⌊2n/9⌋`. These fit bounds are part of `CertifiedCount_n`. Without them the
iff with `minWindows` is false, because the budget conjuncts hold for every small `m`.

The run must use these definitions verbatim. It may add private helpers. Any change here is a
declared deviation that the fidelity check must see.
-/

namespace ForShor.Lowering.Tree.Windowed

/-! ## Range constants -/

/-- Smallest supported modulus width. -/
def MIN_N : ℕ := 128

/-- Largest supported modulus width. -/
def MAX_N : ℕ := 16384

/-- Largest width at which the certificate at the live precisions has a non-empty window range.
The run proves this value (claims C2b and C2c). It is not an assumption. -/
def RECOVERY_MAX_N : ℕ := 2086

/-- Work-register padding of the live windowed layout (`work = n + 58`; `2106 = 2048 + 58`). -/
def LIVE_PAD : ℕ := 58

/-! ## Exact rational constants -/

/-- The rational upper bound on `π` used by the live bounds (`Real.pi_lt_d4`). -/
def piUp : ℚ := 31416 / 10000

/-- A rational lower bound on `log 2` (`Real.log_two_gt_d9`). -/
def ln2Lo : ℚ := 6931471803 / 10 ^ 10

/-- `Σ_{k=2}^{26} wordError k`: the readout charge added per extra exponent bit. -/
def readoutSlope : ℚ :=
  4716280677673032302244608471126676265577124796852820485814916309894210550353962666379408269727334718091191106188865328524338628145 /
    1524291284333980581729295522359944485228807686848130444755447734192076044345588681699368214386470689042884243711624327585667956874652483059712

/-! ## The certificate cap -/

/-- The live per-window site-phase charge (`phase_reference_bound / 157`). -/
def phaseLive : ℚ := 130400 / 10 ^ 8 / 157

/-- Conservative leaf-tree scaling of the site phase: `max 1 (n/2048)`. -/
def phaseScale (n : ℕ) : ℚ := max 1 ((n : ℚ) / 2048)

/-- Per-window charge bound at padding `pad` and width `n`. -/
def perCapQ (pad n : ℕ) : ℚ :=
  27104 / 10 ^ 9 + 2 * piUp * (2 * ((n : ℚ) - 2048) + ((pad : ℚ) - 58)) / 2 ^ 31 +
    (phaseScale n - 1) * phaseLive

/-- Readout-omission bound at width `n` (cutoff 26). -/
def eomCapQ (n : ℕ) : ℚ := 38107 / 10 ^ 8 + 2 * piUp * (2 * ((n : ℚ) - 2048)) / 2 ^ 26

/-- Readout-word synthesis bound at width `n`. -/
def readCapQ (n : ℕ) : ℚ := 1265 / 10 ^ 11 + 2 * ((n : ℚ) - 2048) * readoutSlope

/-- Catalyst prep/inverse-prep word bound (`n`-free). -/
def pairCapQ : ℚ := 863 / 10 ^ 14

/-- The certificate at padding `pad`, width `n`, window count `m` (exact rational). -/
def comparisonCapQ (pad n m : ℕ) : ℚ :=
  (m : ℚ) * perCapQ pad n + eomCapQ n + readCapQ n + pairCapQ

/-- **The certificate at width `n`** (live padding). At `n = 2048` it is `comparisonCap`. -/
noncomputable def comparisonCap_n (n m : ℕ) : ℝ := ((comparisonCapQ LIVE_PAD n m : ℚ) : ℝ)

/-! ## The continued-fraction floor -/

/-- `log(1 + r) ≤ r(6 + r)/(6 + 4r)` for `r ≥ 0`; zero at `r = 0`. -/
def logUp (r : ℚ) : ℚ := r * (6 + r) / (6 + 4 * r)

/-- Rational floor of `κ / log n`: with `k = Nat.log2 n` and `r = (n - 2^k)/2^k`,
`log n ≤ k·log 2 + logUp r`, and `κ ≥ 0.01328·11·log 2`. -/
def cfFloorQ (n : ℕ) : ℚ :=
  let k := Nat.log2 n
  let r : ℚ := ((n : ℚ) - 2 ^ k) / 2 ^ k
  1328 / 10 ^ 5 * 11 * ln2Lo / ((k : ℚ) * ln2Lo + logUp r)

/-- The floor as a real number. -/
noncomputable def cfFloor_n (n : ℕ) : ℝ := ((cfFloorQ n : ℚ) : ℝ)

/-! ## Window counts -/

/-- Fewest windows of width at most 27 covering `2n` bits: `⌈2n/27⌉`. -/
def minWindows (n : ℕ) : ℕ := (2 * n + 26) / 27

/-- Most windows of width at least 9 covering `2n` bits: `⌊2n/9⌋`. -/
def fitMax (n : ℕ) : ℕ := 2 * n / 9

/-- The admissible error for the cap: `min (0.005, cfFloor_n n - 0.0086)`. -/
def budgetLimQ (n : ℕ) : ℚ := min (1 / 200) (cfFloorQ n - 86 / 10 ^ 4)

/-- The `m`-free part of the cap. -/
def baseCapQ (n : ℕ) : ℚ := eomCapQ n + readCapQ n + pairCapQ

/-- Largest window count the budget admits (closed form, no search); `0` when none. -/
def budgetMaxP (pad n : ℕ) : ℕ :=
  if budgetLimQ n < baseCapQ n then 0
  else ((budgetLimQ n - baseCapQ n) / perCapQ pad n).floor.toNat

/-- **Largest certified window count at width `n`** (computable). -/
def maxWindows (n : ℕ) : ℕ := min (fitMax n) (budgetMaxP LIVE_PAD n)

/-! ## The certified count and the window schedule -/

/-- **Eligibility at width `n`**: the count fits `2n` bits with widths in `[9, 27]`, the cap is at
most the TV allowance `0.005`, and the exact-order floor `0.0086` survives the cap. -/
def CertifiedCount_n (n m : ℕ) : Prop :=
  minWindows n ≤ m ∧ m ≤ fitMax n ∧ comparisonCap_n n m ≤ 0.005 ∧
    0.0086 ≤ cfFloor_n n - comparisonCap_n n m

/-- Hardware feasibility at width `n`: widths in `[9, 27]` summing to `2n`. At `n = 2048` this
is `Shor.VE2.Native.FitsWindows`. -/
def FitsWindows_n (n : ℕ) (ws : List ℕ) : Prop :=
  ws.sum = 2 * n ∧ ∀ c ∈ ws, 9 ≤ c ∧ c ≤ 27

/-- A schedule is admissible: it covers `bits` exponent bits with widths in `[9, 27]` and has at
most `cap` windows. -/
def runs_ok (ws : List ℕ) (bits cap : ℕ) : Prop :=
  ws.sum = bits ∧ (∀ c ∈ ws, 9 ≤ c ∧ c ≤ 27) ∧ ws.length ≤ cap

/-- N0a -/
theorem cast_le_dot005 (q : ℚ) : (q : ℝ) ≤ 0.005 ↔ q ≤ 1 / 200 := by
  have h : (0.005 : ℝ) = ((1 / 200 : ℚ) : ℝ) := by push_cast; norm_num
  rw [h, Rat.cast_le]

/-- N0b -/
theorem cast_ge_dot0086 (a q : ℚ) : (0.0086 : ℝ) ≤ (a : ℝ) - (q : ℝ) ↔ 86 / 10 ^ 4 ≤ a - q := by
  have h : (0.0086 : ℝ) = ((86 / 10 ^ 4 : ℚ) : ℝ) := by push_cast; norm_num
  rw [h, ← Rat.cast_sub, Rat.cast_le]

/-- N1 (C1a) -/
theorem perCapQ_pos {pad n : ℕ} (hn : 128 ≤ n) (hp : 58 ≤ pad) : 0 < perCapQ pad n := by
  have hx : (128 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hy : (58 : ℚ) ≤ (pad : ℚ) := by exact_mod_cast hp
  have h1 : 1 ≤ phaseScale n := le_max_left _ _
  have h2 : 0 < phaseLive := by unfold phaseLive; norm_num
  have h3 := mul_nonneg (sub_nonneg.2 h1) h2.le
  unfold perCapQ piUp
  linarith

theorem comparisonCapQ_eq (pad n m : ℕ) :
    comparisonCapQ pad n m = (m : ℚ) * perCapQ pad n + baseCapQ n := by
  unfold comparisonCapQ baseCapQ; ring

theorem comparisonCapQ_mono {pad n m m' : ℕ} (hn : 128 ≤ n) (hp : 58 ≤ pad) (h : m ≤ m') :
    comparisonCapQ pad n m ≤ comparisonCapQ pad n m' := by
  rw [comparisonCapQ_eq, comparisonCapQ_eq]
  have := (perCapQ_pos hn hp).le
  have hc : (m : ℚ) ≤ m' := Nat.cast_le.2 h
  exact add_le_add_left (mul_le_mul_of_nonneg_right hc this) _

theorem cap_closed_form {pad n : ℕ} (hn : 128 ≤ n) (hp : 58 ≤ pad) :
    0 < perCapQ pad n ∧ ∀ m m' : ℕ, m ≤ m' → comparisonCapQ pad n m ≤ comparisonCapQ pad n m' :=
  ⟨perCapQ_pos hn hp, fun _ _ h => comparisonCapQ_mono hn hp h⟩

/-- N2 -/
theorem minWindows_pos {n : ℕ} (hn : 128 ≤ n) : 1 ≤ minWindows n := by
  unfold minWindows; omega

/-- N3 -/
theorem budget_iff (n m : ℕ) :
    (comparisonCap_n n m ≤ 0.005 ∧ 0.0086 ≤ cfFloor_n n - comparisonCap_n n m) ↔
      comparisonCapQ LIVE_PAD n m ≤ budgetLimQ n := by
  unfold comparisonCap_n cfFloor_n
  rw [cast_le_dot005, cast_ge_dot0086]
  unfold budgetLimQ
  rw [le_min_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- N4 helper -/
theorem budget_le_iff {n m : ℕ} (hn : 128 ≤ n) (hm : minWindows n ≤ m) :
    comparisonCapQ LIVE_PAD n m ≤ budgetLimQ n ↔ m ≤ budgetMaxP LIVE_PAD n := by
  have hP : 0 < perCapQ LIVE_PAD n := perCapQ_pos hn (by unfold LIVE_PAD; exact le_refl _)
  have hm1 : 1 ≤ m := le_trans (minWindows_pos hn) hm
  rw [comparisonCapQ_eq]
  unfold budgetMaxP
  by_cases hlt : budgetLimQ n < baseCapQ n
  · rw [if_pos hlt]
    have h0 : (0 : ℚ) ≤ (m : ℚ) * perCapQ LIVE_PAD n := mul_nonneg (Nat.cast_nonneg m) hP.le
    refine iff_of_false ?_ ?_
    · intro h; linarith
    · omega
  · rw [if_neg hlt]
    have hle : baseCapQ n ≤ budgetLimQ n := not_lt.1 hlt
    have hx : 0 ≤ (budgetLimQ n - baseCapQ n) / perCapQ LIVE_PAD n :=
      div_nonneg (sub_nonneg.2 hle) hP.le
    have hfl : 0 ≤ ((budgetLimQ n - baseCapQ n) / perCapQ LIVE_PAD n).floor :=
      Rat.le_floor_iff.2 (by simpa using hx)
    have e1 : (m : ℚ) * perCapQ LIVE_PAD n + baseCapQ n ≤ budgetLimQ n ↔
        (m : ℚ) ≤ (budgetLimQ n - baseCapQ n) / perCapQ LIVE_PAD n := by
      rw [le_div_iff₀ hP]
      constructor <;> intro h <;> linarith
    rw [e1, Int.le_toNat hfl, Rat.le_floor_iff]
    simp

/-- N4 (C2) -/
theorem certifiedCount_n_iff {n m : ℕ} (h1 : MIN_N ≤ n) (_h2 : n ≤ MAX_N) :
    CertifiedCount_n n m ↔ minWindows n ≤ m ∧ m ≤ maxWindows n := by
  have hn : 128 ≤ n := h1
  unfold CertifiedCount_n maxWindows
  constructor
  · rintro ⟨hm, hf, hb1, hb2⟩
    exact ⟨hm, Nat.le_min.2 ⟨hf, (budget_le_iff hn hm).1 ((budget_iff n m).1 ⟨hb1, hb2⟩)⟩⟩
  · rintro ⟨hm, hmax⟩
    have := Nat.le_min.1 hmax
    have hb := (budget_iff n m).2 ((budget_le_iff hn hm).2 this.2)
    exact ⟨hm, this.1, hb.1, hb.2⟩


/-- N5g chunk glue (used by N5, N7) -/
theorem forall_of_range_all (P : ℕ → Bool) (lo cnt : ℕ)
    (h : (List.range cnt).all (fun i => P (lo + i)) = true) :
    ∀ n, lo ≤ n → n < lo + cnt → P n = true := by
  intro n h1 h2
  rw [List.all_eq_true] at h
  have := h (n - lo) (List.mem_range.2 (by omega))
  have e : lo + (n - lo) = n := by omega
  rwa [e] at this

def okB (n : ℕ) : Bool := decide (minWindows n ≤ maxWindows n)

theorem n5 : (List.range 1959).all (fun i => okB (128 + i)) = true := by decide +kernel

/-- N5 (C2b) -/
theorem recovery_range_nonempty (n : ℕ) (h1 : MIN_N ≤ n) (h2 : n ≤ RECOVERY_MAX_N) :
    minWindows n ≤ maxWindows n := by
  unfold MIN_N at h1; unfold RECOVERY_MAX_N at h2
  have := forall_of_range_all okB 128 1959 n5 n h1 (by omega)
  simpa [okB] using this

/-- N6 (C2c) -/
theorem recovery_max_n_sharp :
    maxWindows (RECOVERY_MAX_N + 1) < minWindows (RECOVERY_MAX_N + 1) := by
  unfold RECOVERY_MAX_N; decide +kernel

def emptyB (n : ℕ) : Bool := decide (maxWindows n < minWindows n)

theorem n7_0 : (List.range 2048).all (fun i => emptyB (2087 + i)) = true := by decide +kernel
theorem n7_1 : (List.range 2048).all (fun i => emptyB (4135 + i)) = true := by decide +kernel
theorem n7_2 : (List.range 2048).all (fun i => emptyB (6183 + i)) = true := by decide +kernel
theorem n7_3 : (List.range 2048).all (fun i => emptyB (8231 + i)) = true := by decide +kernel
theorem n7_4 : (List.range 2048).all (fun i => emptyB (10279 + i)) = true := by decide +kernel
theorem n7_5 : (List.range 2048).all (fun i => emptyB (12327 + i)) = true := by decide +kernel
theorem n7_6 : (List.range 2048).all (fun i => emptyB (14375 + i)) = true := by decide +kernel

/-- N7 (C2d) -/
theorem recovery_range_empty_above (n : ℕ) (h1 : RECOVERY_MAX_N < n) (h2 : n ≤ MAX_N) :
    maxWindows n < minWindows n := by
  unfold RECOVERY_MAX_N at h1; unfold MAX_N at h2
  have key : emptyB n = true := by
    obtain h | h | h | h | h | h | h := (by omega : (2087 ≤ n ∧ n < 4135) ∨ (4135 ≤ n ∧ n < 6183) ∨ (6183 ≤ n ∧ n < 8231) ∨ (8231 ≤ n ∧ n < 10279) ∨ (10279 ≤ n ∧ n < 12327) ∨ (12327 ≤ n ∧ n < 14375) ∨ (14375 ≤ n ∧ n < 16423))
    · exact forall_of_range_all emptyB 2087 2048 n7_0 n (by omega) (by omega)
    · exact forall_of_range_all emptyB 4135 2048 n7_1 n (by omega) (by omega)
    · exact forall_of_range_all emptyB 6183 2048 n7_2 n (by omega) (by omega)
    · exact forall_of_range_all emptyB 8231 2048 n7_3 n (by omega) (by omega)
    · exact forall_of_range_all emptyB 10279 2048 n7_4 n (by omega) (by omega)
    · exact forall_of_range_all emptyB 12327 2048 n7_5 n (by omega) (by omega)
    · exact forall_of_range_all emptyB 14375 2048 n7_6 n (by omega) (by omega)
  simpa [emptyB] using key

/-- N8 (C4a) -/
theorem comparisonCapQ_2048 (m : ℕ) :
    comparisonCapQ 58 2048 m =
      (m : ℚ) * (27104 / 10 ^ 9) + (38107 / 10 ^ 8 + 1265 / 10 ^ 11 + 863 / 10 ^ 14) := by
  have h0 : ((2048 : ℕ) : ℚ) - 2048 = 0 := by norm_num
  have hs : phaseScale 2048 = 1 := by unfold phaseScale; norm_num
  unfold comparisonCapQ perCapQ eomCapQ readCapQ pairCapQ
  rw [h0, hs]
  simp only [mul_zero, sub_self, zero_mul, zero_div, add_zero, Nat.cast_ofNat]
  ring

theorem comparisonCap_n_2048 (m : ℕ) :
    comparisonCap_n 2048 m = (m : ℝ) * 2.7104e-5 + 3.8107e-4 + 1.265e-8 + 8.63e-12 := by
  unfold comparisonCap_n
  show ((comparisonCapQ 58 2048 m : ℚ) : ℝ) = _
  rw [comparisonCapQ_2048]
  push_cast
  norm_num
  ring

theorem cfFloorQ_2048 : cfFloorQ 2048 = 1328 / 10 ^ 5 := by decide +kernel

theorem maxWindows_2048 : maxWindows 2048 = 158 := by decide +kernel

/-- N10 -/
theorem count_refusals_n :
    ¬ CertifiedCount_n 2048 159 ∧ ¬ CertifiedCount_n 128 29 ∧ ¬ CertifiedCount_n 2048 151 ∧
      ¬ CertifiedCount_n 2086 (maxWindows 2086 + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [certifiedCount_n_iff (by decide) (by decide)]
    intro h
    have := h.2
    rw [maxWindows_2048] at this
    omega
  · rw [certifiedCount_n_iff (by decide) (by decide)]
    intro h
    have := h.2
    unfold maxWindows fitMax at this
    omega
  · rw [certifiedCount_n_iff (by decide) (by decide)]
    intro h
    have := h.1
    unfold minWindows at this
    omega
  · rw [certifiedCount_n_iff (by decide) (by decide)]
    intro h
    exact Nat.not_succ_le_self _ h.2

theorem cap_needs_pad : min (fitMax 2048) (budgetMaxP 299 2048) = 154 ∧ maxWindows 2048 ≠ 154 := by
  refine ⟨by decide +kernel, ?_⟩
  rw [maxWindows_2048]; decide

/-- N9a -/
theorem log_one_add_le_logUp_real (r : ℝ) (hr : 0 ≤ r) :
    Real.log (1 + r) ≤ r * (6 + r) / (6 + 4 * r) := by
  set g : ℝ → ℝ := fun x => x * (6 + x) / (6 + 4 * x) - Real.log (1 + x) with hg
  have hder : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt g (4 * x ^ 3 / ((6 + 4 * x) ^ 2 * (1 + x))) x := by
    intro x hx
    have h6 : (6 + 4 * x) ≠ 0 := by positivity
    have h1 : (1 + x) ≠ 0 := by positivity
    have hA : HasDerivAt (fun x : ℝ => x * (6 + x)) (1 * (6 + x) + x * 1) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_id x).const_add 6)
    have hB : HasDerivAt (fun x : ℝ => 6 + 4 * x) (4 * 1) x :=
      ((hasDerivAt_id x).const_mul 4).const_add 6
    have hC : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1
    have := (hA.div hB h6).sub hC
    convert this using 1
    field_simp
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      exact (hder x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hder x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : (0:ℝ) < x := hx
      rw [(hder x hx'.le).deriv]
      positivity
  have h0 : g 0 = 0 := by simp [hg]
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hr
  rw [h0] at this
  simp only [hg] at this
  linarith


/-- N9b: decomposition of `log n` along `k = Nat.log2 n`. -/
theorem sf_log_log2_decomp (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ Nat.log2 n ∧
    0 ≤ ((n : ℝ) - 2 ^ Nat.log2 n) / 2 ^ Nat.log2 n ∧
    (n : ℝ) = 2 ^ Nat.log2 n * (1 + ((n : ℝ) - 2 ^ Nat.log2 n) / 2 ^ Nat.log2 n) ∧
    Real.log n = (Nat.log2 n : ℝ) * Real.log 2 +
      Real.log (1 + ((n : ℝ) - 2 ^ Nat.log2 n) / 2 ^ Nat.log2 n) ∧
    0 < Real.log n := by
  have hn0 : n ≠ 0 := by omega
  have hk1 : 2 ^ (Nat.log2 n) ≤ n := Nat.log2_self_le hn0
  have hk2 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hkpos : 1 ≤ Nat.log2 n := by
    by_contra h
    have : Nat.log2 n = 0 := by omega
    rw [this] at hk2; omega
  set k := Nat.log2 n with hk
  have hpow : (0:ℝ) < 2 ^ k := by positivity
  have hk1' : (2:ℝ) ^ k ≤ n := by exact_mod_cast hk1
  set R : ℝ := ((n:ℝ) - 2 ^ k) / 2 ^ k with hR
  have hR0 : 0 ≤ R := div_nonneg (by linarith) hpow.le
  have hn_eq : (n:ℝ) = 2 ^ k * (1 + R) := by rw [hR]; field_simp; ring
  have hlog : Real.log n = k * Real.log 2 + Real.log (1 + R) := by
    rw [hn_eq, Real.log_mul hpow.ne' (by positivity), Real.log_pow]
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  exact ⟨hkpos, hR0, hn_eq, hlog, hlogpos⟩

/-- N9c -/
theorem kappa_ge : (1328 / 10 ^ 5 * 11 : ℝ) * Real.log 2 ≤ Shor.κ := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hpos : 0 < Real.pi := Real.pi_pos
  unfold Shor.κ
  rw [le_div_iff₀ (by positivity)]
  have h2 : Real.pi ^ 2 < 3.1416 ^ 2 := by gcongr
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith [mul_pos hl0 hl0]

/-- N9d -/
theorem mono_aux (c U k L l : ℝ) (hc : 0 ≤ c) (hU : 0 ≤ U) (hk : 0 ≤ k) (hL : 0 < L) (hLl : L ≤ l)
    (h1 : 0 < k * L + U) (h2 : 0 < k * l + U) : c * L / (k * L + U) ≤ c * l / (k * l + U) := by
  rw [div_le_div_iff₀ h1 h2]; nlinarith [mul_nonneg (mul_nonneg hc hU) (sub_nonneg.2 hLl)]

/-- Continued-fraction floor bound -/
theorem cfFloor_le (n : ℕ) (hn : 2 ≤ n) : (cfFloorQ n : ℝ) ≤ Shor.κ / Real.log n := by
  have hn0 : n ≠ 0 := by omega
  have hk1 : 2 ^ (Nat.log2 n) ≤ n := Nat.log2_self_le hn0
  have hk2 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hkpos : 1 ≤ Nat.log2 n := by
    by_contra h
    have : Nat.log2 n = 0 := by omega
    rw [this] at hk2; omega
  set k := Nat.log2 n with hk
  have hpow : (0:ℝ) < 2 ^ k := by positivity
  have hk1' : (2:ℝ) ^ k ≤ n := by exact_mod_cast hk1
  have hk2' : (n:ℝ) < 2 ^ (k+1) := by exact_mod_cast hk2
  set R : ℝ := ((n:ℝ) - 2 ^ k) / 2 ^ k with hR
  have hR0 : 0 ≤ R := div_nonneg (by linarith) hpow.le
  have hn_eq : (n:ℝ) = 2 ^ k * (1 + R) := by rw [hR]; field_simp; ring
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log n = k * Real.log 2 + Real.log (1 + R) := by
    rw [hn_eq, Real.log_mul hpow.ne' (by positivity), Real.log_pow]
  have hU := log_one_add_le_logUp_real R hR0
  set U : ℝ := R * (6 + R) / (6 + 4 * R) with hUdef
  have hU0 : 0 ≤ U := by rw [hUdef]; positivity
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hkpos
  have hL : (ln2Lo : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    have e : ((ln2Lo : ℚ) : ℝ) = 0.6931471803 := by unfold ln2Lo; norm_num
    rw [e]; exact this
  have hL0 : (0:ℝ) < ln2Lo := by unfold ln2Lo; norm_num
  have hcast : (cfFloorQ n : ℝ) = (1328 / 10 ^ 5 * 11 * (ln2Lo : ℝ)) / (k * (ln2Lo : ℝ) + U) := by
    unfold cfFloorQ logUp
    push_cast
    rw [hUdef, hR]
  rw [hcast]
  have hD1 : 0 < (k:ℝ) * ln2Lo + U := by positivity
  have hD2 : 0 < (k:ℝ) * Real.log 2 + U := by positivity
  have hkap := kappa_ge
  have hstep : Shor.κ / ((k:ℝ) * Real.log 2 + U) ≤ Shor.κ / Real.log n :=
    div_le_div_of_nonneg_left Shor.κ_pos.le hlogpos (by rw [hlog]; linarith)
  refine le_trans ?_ hstep
  rw [div_le_div_iff₀ hD1 hD2]
  have hc : (0:ℝ) ≤ 1328 / 10 ^ 5 * 11 := by norm_num
  nlinarith [mul_nonneg hc hU0, mul_nonneg (mul_nonneg hc hU0) (sub_nonneg.2 hL.le), mul_nonneg hD1.le (sub_nonneg.2 hkap), hD1, mul_le_mul_of_nonneg_left hkap hD1.le]


end ForShor.Lowering.Tree.Windowed
