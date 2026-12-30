import ForShor.Lowering.Tree.Grammar
import ForShor.ShorVerification.Implementation.Readout.Proofs.GhostFreeSetup
import ForShor.ShorVerification.Implementation.Reference.Standard.Proofs.Headline

/-!
# Register widths and precision for every supported width

For every width `n` in `inRange` and every `n`-bit modulus `N` (`IsNBit n N`), the reference
registers are data `n`, work `n + 299`, scratch `2n + 3 + 299` and an exponent register of
`2n - 1` or `2n` qubits, at the one precision level `geometryLevel n = Reference.m2048`
(`η = 2⁻¹⁵⁰`) that the order-finding geometry uses at every width.

The measured-readout precision premise `η ≤ shorPrecisionRounds N (log₂(2N²))` holds at
`2^-precisionExp n` with `precisionExp n = 2 ⌈log₂ n⌉ + 31` (53 at `n = 2048`, 59 at
`n = 16384`; the exponent 53 alone stops sufficing above `n ≈ 2690`), hence at the fixed level
`2⁻¹⁵⁰` for every supported `n` (`geometryLevel_precision_universal`).

Every lemma is stated for a symbolic `n`: nothing is evaluated per width. The 2048-bit
statements `QubitCount.reference_widths_2048` and `shorPrecisionRounds_2048` are corollaries.

Anchors (never re-derived here): the widths `Reference.referenceDataWidth`,
`referenceWorkWidth`, `referenceScratchWidth`, `referenceXWidth` and the extra bits
`Reference.algorithm1ExtraBitsNat` (`Reference/Standard/Statement.lean`), the level
`Reference.m2048` and `Reference.referencePrecision_m2048` (`Proofs/Headline.lean`), and
`shorPrecisionRounds` (`Readout/Proofs/GhostFreeSetup.lean`).
-/

namespace ForShor.Lowering.Tree

open Shor

/-- `N` has exactly `n` bits. -/
def IsNBit (n N : ℕ) : Prop := 2 ^ (n - 1) ≤ N ∧ N < 2 ^ n

/-- The precision level of the order-finding geometry at width `n`: the same level,
`η = 2⁻¹⁵⁰`, at every width. -/
def geometryLevel (_n : ℕ) : ℕ := Reference.m2048

/-- The exponent `e` with `2⁻ᵉ ≤ shorPrecisionRounds N (log₂(2N²))` for every `n`-bit `N`:
`2 ⌈log₂ n⌉ + 31`. -/
def precisionExp (n : ℕ) : ℕ := 2 * Nat.clog 2 n + 31

theorem geometryLevel_eq (n : ℕ) : geometryLevel n = Reference.m2048 := rfl

set_option exponentiation.threshold 2100 in
theorem isNBit_2048_iff {N : ℕ} : IsNBit 2048 N ↔ Is2048Bit N := Iff.rfl

theorem precisionExp_2048 : precisionExp 2048 = 53 := by
  rw [precisionExp, show (2048 : ℕ) = 2 ^ 11 by norm_num, Nat.clog_pow _ _ (by norm_num)]

theorem clog_le_of_inRange {n : ℕ} (hn : inRange n) : Nat.clog 2 n ≤ 14 := by
  obtain ⟨_, hhi⟩ := hn
  exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (le_trans hhi (by norm_num))

theorem precisionExp_le_of_inRange {n : ℕ} (hn : inRange n) : precisionExp n ≤ 59 := by
  have := clog_le_of_inRange hn
  unfold precisionExp
  omega

set_option exponentiation.threshold 400 in
/-- The geometry level's extra work bits: 299, at every width. -/
theorem algorithm1ExtraBitsNat_geometryLevel (n : ℕ) :
    Reference.algorithm1ExtraBitsNat (geometryLevel n) = 299 := by
  have hc : Nat.clog 2 ((Reference.m2048 + 7) ^ 2) = 301 := by
    apply le_antisymm
    · rw [Nat.clog_le_iff_le_pow (by norm_num)]
      norm_num [Reference.m2048]
    · rw [Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt (by norm_num)]
      norm_num [Reference.m2048]
  rw [geometryLevel, Reference.algorithm1ExtraBitsNat, hc]

/-! ## Binary lengths of an `n`-bit modulus -/

section Log2

variable {n N : ℕ} (hn : 1 ≤ n) (hN : IsNBit n N)
include hn hN

omit hn in
theorem IsNBit.pos : 0 < N :=
  lt_of_lt_of_le (by positivity) hN.1

theorem IsNBit.log2_eq : Nat.log2 N = n - 1 := by
  rw [Nat.log2_eq_log_two]
  exact Nat.log_eq_of_pow_le_of_lt_pow hN.1 (by rw [Nat.sub_add_cancel hn]; exact hN.2)

theorem IsNBit.log2_two_mul : Nat.log2 (2 * N) = n := by
  rw [Nat.log2_eq_log_two]
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · calc 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
      _ ≤ 2 * N := by gcongr; exact hN.1
  · calc 2 * N < 2 * 2 ^ n := by gcongr; exact hN.2
      _ = 2 ^ (n + 1) := by rw [pow_succ']

theorem IsNBit.log2_two_mul_sq :
    2 * n - 1 ≤ Nat.log2 (2 * N ^ 2) ∧ Nat.log2 (2 * N ^ 2) ≤ 2 * n := by
  have h0 := IsNBit.pos hN
  rw [Nat.log2_eq_log_two]
  constructor
  · apply Nat.le_log_of_pow_le (by norm_num)
    calc 2 ^ (2 * n - 1) = 2 * (2 ^ (n - 1)) ^ 2 := by
          rw [← pow_mul, ← pow_succ']; congr 1; omega
      _ ≤ 2 * N ^ 2 := by gcongr; exact hN.1
  · have : Nat.log 2 (2 * N ^ 2) < 2 * n + 1 := by
      apply Nat.log_lt_of_lt_pow (by positivity)
      calc 2 * N ^ 2 < 2 * (2 ^ n) ^ 2 := by gcongr; exact hN.2
        _ = 2 ^ (2 * n + 1) := by rw [← pow_mul, ← pow_succ']; congr 1; ring
    omega

theorem IsNBit.log2_two_mul_sq_eq_two_n_iff :
    Nat.log2 (2 * N ^ 2) = 2 * n ↔ 2 ^ (2 * n) ≤ 2 * N ^ 2 := by
  have h0 := IsNBit.pos hN
  have hle := (IsNBit.log2_two_mul_sq hn hN).2
  constructor
  · intro heq
    rw [Nat.log2_eq_log_two] at heq
    have := Nat.pow_log_le_self 2 (show 2 * N ^ 2 ≠ 0 by positivity)
    rwa [heq] at this
  · intro hpow
    apply le_antisymm hle
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by norm_num) hpow

omit hn in
theorem IsNBit.log2_succ_le : Nat.log2 (N + 1) ≤ n := by
  rw [Nat.log2_eq_log_two]
  have hp : 0 < 2 ^ n := by positivity
  have : Nat.log 2 (N + 1) < n + 1 := Nat.log_lt_of_lt_pow (by omega)
    (by have := hN.2; rw [pow_succ]; omega)
  omega

end Log2

/-! ## Widths -/

/-- The reference widths of an `n`-bit modulus at any level `m`, for every `n ≥ 1`. -/
theorem reference_widths_of_isNBit {n : ℕ} (hn : 1 ≤ n) {inst : ShorOrderFindingInstance}
    (hN : IsNBit n inst.N) (m : ℕ) :
    Reference.referenceDataWidth inst = n ∧
    Reference.referenceWorkWidth inst m = n + Reference.algorithm1ExtraBitsNat m ∧
    Reference.referenceScratchWidth inst m = 2 * n + 3 + Reference.algorithm1ExtraBitsNat m ∧
    (Reference.referenceXWidth inst = 2 * n - 1 ∨ Reference.referenceXWidth inst = 2 * n) := by
  have hd : Reference.referenceDataWidth inst = n := IsNBit.log2_two_mul hn hN
  have hw : Reference.referenceWorkWidth inst m = n + Reference.algorithm1ExtraBitsNat m := by
    rw [Reference.referenceWorkWidth, hd]
  have hx := IsNBit.log2_two_mul_sq hn hN
  have hs := IsNBit.log2_succ_le hN
  refine ⟨hd, hw, ?_, by unfold Reference.referenceXWidth; omega⟩
  rw [Reference.referenceScratchWidth, hd, hw]
  omega

/-- **Register widths at every supported width**: for every `n` in `inRange` and every
`n`-bit modulus, at the geometry level: data `n`, work `n + extra`, scratch
`2n + 3 + extra` (`extra = 299`, `algorithm1ExtraBitsNat_geometryLevel`), and an exponent
register of `2n - 1` or `2n` qubits. -/
theorem width_geometry_universal {n : ℕ} (hn : inRange n) {inst : ShorOrderFindingInstance}
    (hN : IsNBit n inst.N) :
    Reference.referenceDataWidth inst = n ∧
    Reference.referenceWorkWidth inst (geometryLevel n) =
      n + Reference.algorithm1ExtraBitsNat (geometryLevel n) ∧
    Reference.referenceScratchWidth inst (geometryLevel n) =
      2 * n + 3 + Reference.algorithm1ExtraBitsNat (geometryLevel n) ∧
    (Reference.referenceXWidth inst = 2 * n - 1 ∨ Reference.referenceXWidth inst = 2 * n) := by
  obtain ⟨hlo, _⟩ := hn
  exact reference_widths_of_isNBit (by omega) hN (geometryLevel n)

/-- The same widths with the extra bits evaluated: work `n + 299`, scratch `2n + 302`. -/
theorem width_geometry_universal_299 {n : ℕ} (hn : inRange n) {inst : ShorOrderFindingInstance}
    (hN : IsNBit n inst.N) :
    Reference.referenceDataWidth inst = n ∧
    Reference.referenceWorkWidth inst (geometryLevel n) = n + 299 ∧
    Reference.referenceScratchWidth inst (geometryLevel n) = 2 * n + 302 ∧
    (Reference.referenceXWidth inst = 2 * n - 1 ∨ Reference.referenceXWidth inst = 2 * n) := by
  obtain ⟨hd, hw, hs, hx⟩ := width_geometry_universal hn hN
  rw [algorithm1ExtraBitsNat_geometryLevel] at hw hs
  exact ⟨hd, hw, hs, hx⟩

/-- **Exponent-register width (readout round count) at every supported width**: for every `n`
in `inRange` and every `n`-bit modulus `N`, `Reference.referenceXWidth inst ≤ 2 * n`, with
equality `Reference.referenceXWidth inst = 2 * n` if and only if `2 ^ (2 * n) ≤ 2 * inst.N ^ 2`
(`N ≥ √2 · 2^(n-1)`), and in particular for every top-range `n`-bit modulus
(`3 * 2 ^ (n - 2) ≤ inst.N`, such as `2 ^ n - 1`). -/
theorem referenceXWidth_le_two_n {n : ℕ} (hn : inRange n) {inst : ShorOrderFindingInstance}
    (hN : IsNBit n inst.N) :
    Reference.referenceXWidth inst ≤ 2 * n ∧
    (Reference.referenceXWidth inst = 2 * n ↔ 2 ^ (2 * n) ≤ 2 * inst.N ^ 2) ∧
    (3 * 2 ^ (n - 2) ≤ inst.N → Reference.referenceXWidth inst = 2 * n) := by
  obtain ⟨hlo, _⟩ := hn
  have hn1 : 1 ≤ n := by omega
  have hle := (IsNBit.log2_two_mul_sq hn1 hN).2
  have hiff := IsNBit.log2_two_mul_sq_eq_two_n_iff hn1 hN
  refine ⟨hle, hiff, fun htop => hiff.2 ?_⟩
  have hpow : 2 ^ (2 * n) = 16 * (2 ^ (n - 2)) ^ 2 := by
    rw [← pow_mul, show 16 = 2 ^ 4 by norm_num, ← pow_add]
    congr 1
    omega
  calc 2 ^ (2 * n) = 16 * (2 ^ (n - 2)) ^ 2 := hpow
    _ ≤ 18 * (2 ^ (n - 2)) ^ 2 := by gcongr; norm_num
    _ = 2 * (3 * 2 ^ (n - 2)) ^ 2 := by ring
    _ ≤ 2 * inst.N ^ 2 := by gcongr

/-! ## Precision -/

/-- **The measured-readout precision premise at every supported width**: for every `n` in
`inRange` and every `n`-bit `N`, `2^-precisionExp n ≤ shorPrecisionRounds N (log₂(2N²))`
(`m ≤ 2n ≤ 2^(c+1)` and `log(log₂ N + 1) = log n ≤ c log 2` with `c = ⌈log₂ n⌉ ≤ 14`,
`π < 3.15`, `log 2 < 0.6931471808`). -/
theorem precision_universal {n N : ℕ} (hn : inRange n) (hN : IsNBit n N) :
    (1 : ℝ) / 2 ^ precisionExp n ≤ shorPrecisionRounds N (Nat.log2 (2 * N ^ 2)) := by
  have hc14 := clog_le_of_inRange hn
  obtain ⟨hlo, _⟩ := hn
  have hn1 : 1 ≤ n := by omega
  have hnc : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  obtain ⟨hm1, hm2⟩ := IsNBit.log2_two_mul_sq hn1 hN
  have hL := IsNBit.log2_eq hn1 hN
  unfold shorPrecisionRounds precisionExp
  rw [hL]
  have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
    rw [Nat.cast_sub hn1]; push_cast; ring
  rw [hcast]
  generalize hc : Nat.clog 2 n = c at hc14 hnc ⊢
  generalize hmd : Nat.log2 (2 * N ^ 2) = m at hm1 hm2 ⊢
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmR : (m : ℝ) ≤ 2 * 2 ^ c := by
    have : m ≤ 2 * 2 ^ c := by omega
    exact_mod_cast this
  have hnR : (n : ℝ) ≤ 2 ^ c := by exact_mod_cast hnc
  have hl0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlc : Real.log n ≤ c * 0.6931471808 := by
    calc Real.log n ≤ Real.log (2 ^ c) := Real.log_le_log (by positivity) hnR
      _ = c * Real.log 2 := by rw [Real.log_pow]
      _ ≤ c * 0.6931471808 := by gcongr; exact Real.log_two_lt_d9.le
  have hpi : Real.pi ≤ 3.15 := Real.pi_lt_d2.le
  have hcR : (c : ℝ) ≤ 14 := by exact_mod_cast hc14
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hc2 : (c : ℝ) ^ 2 ≤ 196 := by nlinarith
  have hD : 0 < (Real.pi ^ 2) ^ 2 * (51200 * (m : ℝ) ^ 2 * (Real.log n) ^ 2) := by positivity
  have key : (Real.pi ^ 2) ^ 2 * (51200 * (m : ℝ) ^ 2 * (Real.log n) ^ 2) ≤ 2 ^ (2 * c + 31) := by
    calc (Real.pi ^ 2) ^ 2 * (51200 * (m : ℝ) ^ 2 * (Real.log n) ^ 2)
        ≤ ((3.15 : ℝ) ^ 2) ^ 2 * (51200 * (2 * 2 ^ c) ^ 2 * (c * 0.6931471808) ^ 2) := by
          gcongr
      _ = (((3.15 : ℝ) ^ 2) ^ 2 * 51200 * 4 * 0.6931471808 ^ 2 * (c : ℝ) ^ 2) *
            ((2 : ℝ) ^ c) ^ 2 := by ring
      _ ≤ 2 ^ 31 * ((2 : ℝ) ^ c) ^ 2 := by
          gcongr
          calc ((3.15 : ℝ) ^ 2) ^ 2 * 51200 * 4 * 0.6931471808 ^ 2 * (c : ℝ) ^ 2
              ≤ ((3.15 : ℝ) ^ 2) ^ 2 * 51200 * 4 * 0.6931471808 ^ 2 * 196 := by gcongr
            _ ≤ 2 ^ 31 := by norm_num
      _ = 2 ^ (2 * c + 31) := by rw [← pow_mul, ← pow_add]; ring_nf
  have e : κ ^ 2 / (51200 * (m : ℝ) ^ 2 * (Real.log n) ^ 2) =
      1 / ((Real.pi ^ 2) ^ 2 * (51200 * (m : ℝ) ^ 2 * (Real.log n) ^ 2)) := by
    unfold κ
    rw [div_pow, one_pow, div_div]
  rw [e]
  exact one_div_le_one_div_of_le hD key

/-- **One precision level serves every supported width**: the geometry level `η = 2⁻¹⁵⁰`
meets the measured-readout precision premise for every `n` in `inRange` and every `n`-bit `N`
(`precisionExp n ≤ 59 ≤ 150`). -/
theorem geometryLevel_precision_universal {n N : ℕ} (hn : inRange n) (hN : IsNBit n N) :
    Reference.referencePrecision (geometryLevel n) ≤
      shorPrecisionRounds N (Nat.log2 (2 * N ^ 2)) := by
  refine le_trans ?_ (precision_universal hn hN)
  have he : precisionExp n ≤ 150 := le_trans (precisionExp_le_of_inRange hn) (by norm_num)
  rw [geometryLevel, Reference.referencePrecision_m2048]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)

end ForShor.Lowering.Tree
