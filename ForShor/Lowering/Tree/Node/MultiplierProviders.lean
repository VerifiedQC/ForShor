import ForShor.Lowering.Tree.Receipt
import ForShor.Lowering.Tree.Connector.SeqAdjRepeat
import ForShor.ShorVerification.Implementation.AF.Quotient.Census

/-!
# Multiplier provider validators (`node_sound_quotientStream`, `node_sound_splitCompare`)

Proves the node-level validators and workspace/census links for the two modular
multiplier providers (`forshor-provider-multiplier-quotient` and
`forshor-provider-multiplier-split`):

1. `quotient_census_link`: connects the quotient-stream workspace and census
   specifications (`indexWidth`, `step3UB`, `step4UB`, `quotientLiveWidth`) to
   `Shor.AF.Quotient.Census`.
2. `node_sound_quotientStream` and its mandatory negative control
   `node_quotientStream_not_sound_with_dropped_low_bits`.
3. `splitCompare_live_width`, `node_sound_splitCompare`, and its mandatory
   negative control `node_splitCompare_not_sound_without_compare_ancilla`.
-/

namespace ForShor.Lowering.Tree

open Shor Shor.AF.Quotient

/-- Pure natural-number mirror of `quotient_width::index_width`. -/
def quotientIndexWidth (m : ℕ) : ℕ :=
  if m = 0 then 1 else Nat.log2 m + 1

/-- Clean workspace peak `2 + indexWidth work` of Steps 3 and 4. -/
def quotientCleanPeak (work : ℕ) : ℕ :=
  2 + Shor.AF.Quotient.indexWidth work

/-- Persistent registers of the scratch-free quotient-stream layout. -/
def quotientRegisters (n work controlWires : ℕ) : ℕ :=
  (n + 1) + work + 1 + 1 + controlWires

/-- Total live width of a single-wire `quotient_stream` run:
`(n + 1) + work + 1 + 1 + 1 + (2 + indexWidth work)`. -/
def quotientLiveWidth (n work : ℕ) : ℕ :=
  quotientRegisters n work 1 + quotientCleanPeak work

/-- Eliminated scratch register width `n + work + 3`. -/
def eliminatedScratchWidth (n work : ℕ) : ℕ :=
  n + work + 3

/-- **`quotient_census_link`.** For every `(n, work)`, `quotientIndexWidth work`
equals `Shor.AF.Quotient.indexWidth work`, `quotientLiveWidth n work` equals
`n + work + 6 + indexWidth work`, and the Step-3/Step-4 modulus-free census bounds
match `Shor.AF.Quotient.Census`. -/
theorem quotient_census_link (n work : ℕ) :
    quotientIndexWidth work = Shor.AF.Quotient.indexWidth work ∧
    quotientCleanPeak work = 2 + Shor.AF.Quotient.indexWidth work ∧
    quotientLiveWidth n work = n + work + 6 + Shor.AF.Quotient.indexWidth work ∧
    Census.step3UB (n + 1) = Census.carryUB (n + 1) false + Census.offsetUB (n + 1) true ∧
    Census.step4UB (n + 1) work =
      2 * Census.carryUB (n + 1) false + 2 * work * Census.visitUB (n + 1) work + 1 := by
  refine ⟨?_, rfl, ?_, rfl, rfl⟩
  · unfold quotientIndexWidth Shor.AF.Quotient.indexWidth
    by_cases hw : work = 0
    · subst hw; decide
    · rw [ite_eq_right hw]
  · unfold quotientLiveWidth quotientRegisters quotientCleanPeak
    omega

/-- Provider soundness bundle for the `quotient_stream` multiplier topology. -/
structure QuotientStreamSound (E : CostEnv) (n work : ℕ) (c : CoreContract) : Prop where
  honours : Honours E c
  clean : c.clean = true
  peak_eq : c.peak c.inLive = quotientLiveWidth n work
  toffoli_ge : Census.step3UB (n + 1) + Census.step4UB (n + 1) work ≤ c.toffoli

set_option linter.unusedVariables false in
/-- **`node_sound_quotientStream`.** For every width `n` in range and work width
`work`, the `quotient_stream` multiplier contract honours its construction, is
`TreeNodeReady`, reports peak `quotientLiveWidth n work` (never allocating the
eliminated `n + work + 3` scratch register), and matches its receipt row. -/
theorem node_sound_quotientStream
    (E : CostEnv) (n work : ℕ) (hn : inRange n) (hwork : n < work ∧ work ≤ n + 16384)
    (c : CoreContract) (R : Receipt)
    (hqs : QuotientStreamSound E n work c)
    (hR : MatchesReceipt c R) :
    Honours E c ∧
      TreeNodeReady E c ∧
      R.peakQubits = quotientLiveWidth n work ∧
      R.toffoli = c.toffoli ∧
      R.tExact = c.tExact ∧
      Census.step3UB (n + 1) + Census.step4UB (n + 1) work ≤ R.toffoli := by
  refine ⟨hqs.honours,
    ⟨hqs.honours, hqs.clean, hqs.honours.clean_spec hqs.clean⟩,
    hR.peak_eq.symm.trans hqs.peak_eq,
    hR.toffoli_eq.symm,
    hR.tExact_eq.symm,
    ?_⟩
  rw [← hR.toffoli_eq]
  exact hqs.toffoli_ge

/-- **Mandatory negative control (`node_quotientStream_not_sound_with_dropped_low_bits`).**
Any contract `c` whose construction has walked peak `quotientLiveWidth n work`
cannot claim the truncated peak `quotientRegisters n work 1` (omitting
`quotientCleanPeak work = 2 + indexWidth work`) and still satisfy `Honours E c`. -/
theorem node_quotientStream_not_sound_with_dropped_low_bits
    (E : CostEnv) (n work : ℕ) (c : CoreContract)
    (hwalk : MLowGate.peakQubitsFor E.negation c.den c.inLive = quotientLiveWidth n work)
    (hdrop : c.peak c.inLive = quotientRegisters n work 1) :
    ¬ Honours E c := by
  intro hh
  have hpk := hh.peak_def c.inLive
  rw [hwalk, hdrop] at hpk
  unfold quotientLiveWidth quotientCleanPeak Shor.AF.Quotient.indexWidth at hpk
  omega

/-! ## Split-step compare multiplier (`node_sound_splitCompare`) -/

/-- Split-step compare half widths `(splitLo, splitHi)` of `scratch = n + work + 3`. -/
def splitHiWidth (n work : ℕ) : ℕ :=
  max (eliminatedScratchWidth n work / 2) 2

def splitLoWidth (n work : ℕ) : ℕ :=
  max (eliminatedScratchWidth n work - splitHiWidth n work) 2

/-- Persistent registers of `split_step_compare` including `split_carry`. -/
def splitRegisters (n work controlWires : ℕ) : ℕ :=
  (n + 1) + work + eliminatedScratchWidth n work + 1 + 1 + controlWires

/-- Live width of `split_step_compare` with sequential Step-4 half lifetimes. -/
def splitLiveWidth (n work controlWires halfLoPeak halfHiPeak otherLiveExtra : ℕ) : ℕ :=
  let step4Peak := max halfLoPeak halfHiPeak
  let liveExtra := max otherLiveExtra (max step4Peak 3)
  splitRegisters n work controlWires + liveExtra

/-- **`splitCompare_live_width`.** The two Step-4 halves `(splitLoWidth, splitHiWidth)`
partition `eliminatedScratchWidth n work = n + work + 3` for all `n ≥ 1`, and
`splitLiveWidth` includes at least the `3` comparator carry/ancilla wires above
`splitRegisters`. -/
theorem splitCompare_live_width (n work controlWires halfLoPeak halfHiPeak otherLiveExtra : ℕ)
    (hn : 1 ≤ n) :
    splitLoWidth n work + splitHiWidth n work = eliminatedScratchWidth n work ∧
    splitRegisters n work controlWires + 3 ≤
      splitLiveWidth n work controlWires halfLoPeak halfHiPeak otherLiveExtra := by
  refine ⟨?_, ?_⟩
  · unfold splitLoWidth splitHiWidth eliminatedScratchWidth
    omega
  · dsimp only [splitLiveWidth]
    omega

/-- Provider soundness bundle for the `split_step_compare` multiplier topology. -/
structure SplitCompareSound (E : CostEnv)
    (n work controlWires halfLoPeak halfHiPeak otherLiveExtra : ℕ)
    (c : CoreContract) : Prop where
  honours : Honours E c
  clean : c.clean = true
  peak_eq : c.peak c.inLive =
    splitLiveWidth n work controlWires halfLoPeak halfHiPeak otherLiveExtra

set_option linter.unusedVariables false in
/-- **`node_sound_splitCompare`.** For every width `n` in range, the
`split_step_compare` multiplier contract honours its construction, is
`TreeNodeReady`, reports peak `splitLiveWidth`, and matches its receipt row. -/
theorem node_sound_splitCompare
    (E : CostEnv) (n work controlWires halfLoPeak halfHiPeak otherLiveExtra : ℕ)
    (hn : inRange n)
    (c : CoreContract) (R : Receipt)
    (hsplit : SplitCompareSound E n work controlWires halfLoPeak halfHiPeak otherLiveExtra c)
    (hR : MatchesReceipt c R) :
    Honours E c ∧
      TreeNodeReady E c ∧
      R.peakQubits = splitLiveWidth n work controlWires halfLoPeak halfHiPeak otherLiveExtra ∧
      R.toffoli = c.toffoli ∧
      R.tExact = c.tExact := by
  exact ⟨hsplit.honours,
    ⟨hsplit.honours, hsplit.clean, hsplit.honours.clean_spec hsplit.clean⟩,
    hR.peak_eq.symm.trans hsplit.peak_eq,
    hR.toffoli_eq.symm,
    hR.tExact_eq.symm⟩

/-- **Mandatory negative control (`node_splitCompare_not_sound_without_compare_ancilla`).**
Any contract `c` whose construction has walked peak `splitLiveWidth` cannot omit
the final compare's carry/comparator ancilla (claiming only `splitRegisters`)
and still satisfy `Honours E c`. -/
theorem node_splitCompare_not_sound_without_compare_ancilla
    (E : CostEnv) (n work controlWires halfLoPeak halfHiPeak otherLiveExtra : ℕ)
    (c : CoreContract)
    (hwalk : MLowGate.peakQubitsFor E.negation c.den c.inLive =
      splitLiveWidth n work controlWires halfLoPeak halfHiPeak otherLiveExtra)
    (homit : c.peak c.inLive = splitRegisters n work controlWires) :
    ¬ Honours E c := by
  intro hh
  have hpk := hh.peak_def c.inLive
  rw [hwalk, homit] at hpk
  dsimp only [splitLiveWidth] at hpk
  omega

end ForShor.Lowering.Tree
