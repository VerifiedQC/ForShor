import MeasuredHybrid

/-!
# Universal measured-readout hybrid order finding (`n ∈ [128, 16384]`)

Exports `ForShor.Lowering.Tree.measuredHybrid_universal`,
`ForShor.Lowering.Tree.measuredHybrid_universal_at_shorPrecision`,
`ForShor.Lowering.Tree.measuredHybrid_universal_geometryLevel` and
`ForShor.Lowering.Tree.measuredHybrid_peak_universal` over `inRange n` (`128 ≤ n ≤ 16384`) and
`IsNBit n inst.N`, together with the zero-need `WidthFit` helper (`widthFit_P₀`) for concrete
non-vacuity instantiations at arbitrary `n`.
-/

namespace ForShor.Lowering.Tree

open Shor Shor.Readout ArithmeticAQFT MeasureClass
open Shor.QubitCount Hybrid Hybrid.HybridLayout

/-- **Universal measured-hybrid order finding (`∃ K ≤ 1600`)**: for every `n` in `inRange`, every
odd `n`-bit instance `inst`, every level `ℓ`, every ready reserve `R` and every admissible lowerer
`L` with a width-only fit `(nx, nz)` at `coreSiteWidths n (workWidth inst.N ℓ) 0`, the measured
hybrid circuit succeeds with probability at least
`κ / log(log₂ N + 1) - 2 m √(2 K referencePrecision ℓ)`, and at `ℓ = geometryLevel n` unconditionally
at least `κ / (2 log(log₂ N + 1))` (precision premise discharged by
`geometryLevel_precision_universal`). -/
theorem measuredHybrid_universal (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (n : ℕ) (hn : inRange n) (inst : ShorOrderFindingInstance) (hN : IsNBit n inst.N)
        (hodd : inst.N % 2 = 1) {ℓ : ℕ} {R : ReserveSizes} (hR : R.Ready) {ctrl : ℕ}
        (hctrl : ControlOutside inst.N ℓ R ctrl) (L : PhaseProductLowerer), L.policy.Admissible →
      ∀ {nx nz : ℕ} (hx : nx + 1 ≤ R.data) (hz : nz + 1 ≤ R.work)
        (hfit : WidthFit L (coreSiteWidths n (workWidth inst.N ℓ) 0) nx nz)
        (b0 : Model.qs.Basis), (measuredN hn hN hR hctrl).CleanStart b0 →
        probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
            (2 ^ Nat.log2 (2 * inst.N ^ 2))
            (((measuredN hn hN hR hctrl).measuredHybrid L
                (profileN hn hN hR (Nat.coprime_one_left inst.N) hctrl)
                (poolsN hn hN hR (Nat.coprime_one_left inst.N) hctrl nx nz)
                (fitN hn hN hR (Nat.coprime_one_left inst.N) hctrl hodd hx hz hfit).1
                (fitN hn hN hR (Nat.coprime_one_left inst.N) hctrl hodd hx hz hfit).2
                inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))).eval
              (MState.init (Model.qs.ket b0)))
          ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
            - 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) *
              Real.sqrt (2 * (K * Reference.referencePrecision ℓ)) :=
  measuredHybridN_success T hT

/-- **Universal measured-hybrid order finding at `shorPrecisionRounds`**: success
`≥ κ / (2 log(log₂ N + 1))`. -/
theorem measuredHybrid_universal_at_shorPrecision (T : ℕ → ℕ)
    (hT : ContinuedFractionSearchComplete T) {n : ℕ} (hn : inRange n)
    (inst : ShorOrderFindingInstance) (hN : IsNBit n inst.N) (hodd : inst.N % 2 = 1)
    {ℓ : ℕ} {R : ReserveSizes} (hR : R.Ready) {ctrl : ℕ}
    (hctrl : ControlOutside inst.N ℓ R ctrl) (L : PhaseProductLowerer) (hP : L.policy.Admissible)
    {nx nz : ℕ} (hx : nx + 1 ≤ R.data) (hz : nz + 1 ≤ R.work)
    (hfit : WidthFit L (coreSiteWidths n (workWidth inst.N ℓ) 0) nx nz)
    (hη : Reference.referencePrecision ℓ ≤ shorPrecisionRounds inst.N (Nat.log2 (2 * inst.N ^ 2)))
    {b0 : Model.qs.Basis} (hb0 : (measuredN hn hN hR hctrl).CleanStart b0) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2))
        (((measuredN hn hN hR hctrl).measuredHybrid L
            (profileN hn hN hR (Nat.coprime_one_left inst.N) hctrl)
            (poolsN hn hN hR (Nat.coprime_one_left inst.N) hctrl nx nz)
            (fitN hn hN hR (Nat.coprime_one_left inst.N) hctrl hodd hx hz hfit).1
            (fitN hn hN hR (Nat.coprime_one_left inst.N) hctrl hodd hx hz hfit).2
            inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))).eval
          (MState.init (Model.qs.ket b0)))
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) :=
  measuredHybridN_success_at_shorPrecision T hT hn inst hN hodd hR hctrl L hP hx hz hfit hη hb0

/-- **Universal measured-hybrid order finding at `geometryLevel n` (unconditional precision)**:
discharges the precision premise via `geometryLevel_precision_universal`. -/
theorem measuredHybrid_universal_geometryLevel (T : ℕ → ℕ)
    (hT : ContinuedFractionSearchComplete T) {n : ℕ} (hn : inRange n)
    (inst : ShorOrderFindingInstance) (hN : IsNBit n inst.N) (hodd : inst.N % 2 = 1)
    {R : ReserveSizes} (hR : R.Ready) {ctrl : ℕ}
    (hctrl : ControlOutside inst.N (geometryLevel n) R ctrl) (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) {nx nz : ℕ} (hx : nx + 1 ≤ R.data) (hz : nz + 1 ≤ R.work)
    (hfit : WidthFit L (coreSiteWidths n (workWidth inst.N (geometryLevel n)) 0) nx nz)
    {b0 : Model.qs.Basis} (hb0 : (measuredN hn hN hR hctrl).CleanStart b0) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2))
        (((measuredN hn hN hR hctrl).measuredHybrid L
            (profileN hn hN hR (Nat.coprime_one_left inst.N) hctrl)
            (poolsN hn hN hR (Nat.coprime_one_left inst.N) hctrl nx nz)
            (fitN hn hN hR (Nat.coprime_one_left inst.N) hctrl hodd hx hz hfit).1
            (fitN hn hN hR (Nat.coprime_one_left inst.N) hctrl hodd hx hz hfit).2
            inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))).eval
          (MState.init (Model.qs.ket b0)))
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) :=
  measuredHybridN_success_geometryLevel T hT hn inst hN hodd hR hctrl L hP hx hz hfit hb0

/-- **Universal measured-hybrid peak**: for every `n` in `inRange`, every odd `n`-bit modulus `N`
and every admissible lowerer `L` with a width-only fit `(nx, nz)` the reserves hold, the measured
hybrid circuit returns to its base set and peaks at
`n + workWidth N ℓ + 4 + (hybridPhasePeaksOf F.peak.need n (workWidth N ℓ) 0).foldr max 0`. -/
theorem measuredHybrid_peak_universal {n N ℓ : ℕ} (hn : inRange n) (hN : IsNBit n N)
    {R : ReserveSizes} (hR : R.Ready) {ctrl : ℕ} (hctrl : ControlOutside N ℓ R ctrl)
    (hodd : N % 2 = 1) (L : PhaseProductLowerer) (hP : L.policy.Admissible)
    (F : PhaseProductLowerer.Facts L) {nx nz : ℕ} (hx : nx + 1 ≤ R.data) (hz : nz + 1 ≤ R.work)
    (hfit : WidthFit L (coreSiteWidths n (workWidth N ℓ) 0) nx nz)
    (a : ℕ) (ha : Nat.Coprime a N) :
    MLowGate.after ((measuredN hn hN hR hctrl).measuredHybrid L
        (profileN hn hN hR (Nat.coprime_one_left N) hctrl)
        (poolsN hn hN hR (Nat.coprime_one_left N) hctrl nx nz)
        (fitN hn hN hR (Nat.coprime_one_left N) hctrl hodd hx hz hfit).1
        (fitN hn hN hR (Nat.coprime_one_left N) hctrl hodd hx hz hfit).2 a ha
        (Nat.log2 (2 * N ^ 2))) (measuredN hn hN hR hctrl).base =
      (measuredN hn hN hR hctrl).base ∧
    ((measuredN hn hN hR hctrl).measuredHybrid L
        (profileN hn hN hR (Nat.coprime_one_left N) hctrl)
        (poolsN hn hN hR (Nat.coprime_one_left N) hctrl nx nz)
        (fitN hn hN hR (Nat.coprime_one_left N) hctrl hodd hx hz hfit).1
        (fitN hn hN hR (Nat.coprime_one_left N) hctrl hodd hx hz hfit).2 a ha
        (Nat.log2 (2 * N ^ 2))).peakQubitsFor L.policy.negation (measuredN hn hN hR hctrl).base =
      n + workWidth N ℓ + 4 + (hybridPhasePeaksOf F.peak.need n (workWidth N ℓ) 0).foldr max 0 :=
  measuredHybridN_peak hn hN hR hctrl hodd L hP F hx hz hfit a ha

/-- Any lowerer with zero reserve need (`L.need = fun _ _ => (0, 0)`) satisfies `WidthFit L S 1 1`
for every site-width list `S`. -/
theorem widthFit_of_zeroNeed {L : PhaseProductLowerer} (hneed : ∀ x z, L.need x z = (0, 0))
    (S : List (ℕ × ℕ)) : WidthFit L S 1 1 := by
  intro p _
  rw [hneed]
  exact ⟨le_rfl, le_rfl⟩

/-- `P₀Lowerer` satisfies `WidthFit P₀Lowerer S 1 1` for every site-width list `S`. -/
theorem widthFit_P₀ (S : List (ℕ × ℕ)) : WidthFit P₀Lowerer S 1 1 :=
  widthFit_of_zeroNeed (fun x z => reserveNeed_P₀ x z) S

/-- Every register is `0` in the all-zero ket. -/
theorem toNat_zero_ket (r : Reg) : RegEncoding.toNat r (RegEncoding.zero (Basis := Model.qs.Basis)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < regSize r
  · rw [← RegEncoding.bit_eq_testBit_toNat r _ ⟨i, hi⟩, RegEncoding.bit_zero]
  · push Not at hi
    have l1 := RegEncoding.toNat_lt_ASize r (RegEncoding.zero (Basis := Model.qs.Basis))
    rw [ASize] at l1
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le l1 (Nat.pow_le_pow_right (by norm_num) hi))

/-- The all-zero basis state satisfies `CleanStart` for any `ScratchFreeConfig`. -/
theorem cleanStart_zero {η : ℝ} (sf : ScratchFreeConfig η) :
    sf.CleanStart (RegEncoding.zero (Basis := Model.qs.Basis)) :=
  ⟨toNat_zero_ket _, fun q _ => RegEncoding.bit_zero q, RegEncoding.bit_zero _⟩

/-- A complete continued-fraction search bound exists. -/
theorem exists_continuedFractionSearchComplete :
    ∃ T : ℕ → ℕ, ContinuedFractionSearchComplete T := by
  have h : ∀ Q o : ℕ, ∃ n, (GenContFract.of ((o : ℝ) / (Q : ℝ))).TerminatedAt n := fun Q o =>
    (GenContFract.terminates_iff_rat ((o : ℝ) / (Q : ℝ))).mpr
      ⟨(o : ℚ) / (Q : ℚ), by push_cast; rfl⟩
  classical
  refine ⟨fun Q => ∑ o ∈ Finset.range Q, (Classical.choose (h Q o) + 1), ?_⟩
  intro Q o ho
  refine ⟨Classical.choose (h Q o), ?_, Classical.choose_spec (h Q o)⟩
  have hle : Classical.choose (h Q o) + 1 ≤
      ∑ o' ∈ Finset.range Q, (Classical.choose (h Q o') + 1) :=
    Finset.single_le_sum (f := fun o' => Classical.choose (h Q o') + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ho)
  exact lt_of_lt_of_le (Nat.lt_succ_self _) hle

#print axioms measuredHybrid_universal
#print axioms measuredHybrid_universal_at_shorPrecision
#print axioms measuredHybrid_universal_geometryLevel
#print axioms measuredHybrid_peak_universal

end ForShor.Lowering.Tree
