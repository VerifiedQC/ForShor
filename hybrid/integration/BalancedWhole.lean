import BalancedReference2048
import ProviderCmpApprox
import StaticLayout2048

/-!
# Distance and success of the balanced whole circuits

`BalancedReference2048.lean` built the whole measured and coherent circuits with the
balanced-aware core (`ScratchFreeConfig.balancedMeasured`, `balancedCoherent`) and proved their
peaks. This file proves their distance to ForShor's ideal circuits and their order-finding
success, re-derived from the same built ForShor lemmas as the measured and coherent circuits (`measuredCircuit_dist`,
`measuredCircuit_success`, `coherentCircuit_dist`, `coherentCircuit_success`), for the exact
balanced core and for the fully stacked core, and attaches the peaks and the static layout at the
board's width rule.

## Configuration level (any policy, any balancing rule `R`)

* `balancedCore_error`: on the scratch-free input code the balanced core is within `stepErr K η`
  of the ideal multiplier (`balanced_sfCore_eval`, `approxSpec_error_of`).
* Measured: `balancedRound_error`, `balancedMeasured_dist` (`≤ 2 m stepErr K η`, ℓ¹ on records),
  `balancedMeasured_success_of`, `balancedMeasured_success_at_shorPrecision`, and the uniform
  `balancedMeasured_success` (`∃ K ≤ 1600`), in the forms of `MeasuredHybrid.lean`'s theorems.
* Coherent: `balancedStep_error`, `balancedCoherent_dist` (`≤ |x| stepErr K η`),
  `balancedCoherent_success_of`, `balancedCoherent_success_at_shorPrecision`,
  `balancedCoherent_success`, in the forms of `CoherentHybrid.lean`'s theorems.
* The fully stacked core (`cmpStackedProvider`: balanced, ApproxQFT `work`, approximate-CT `data`,
  leading-bit comparator members, `a = −M` exact) on a scratch-free configuration:
  `cmpStackedCore` with ledger `cmpStackedAllowance = ctBound w t1 + 2 ctBound (d+1) t2 +
  ctBound w t5 + cmpAllowance`. `cmpStackedCore_error` (`stepErr K η + ledger`), the measured and
  coherent circuits `cmpStackedMeasured` / `cmpStackedCoherent` with distance `2 m (stepErr +
  ledger)` / `|x| (stepErr + ledger)` and success, and their walks (`cmpStackedMeasured_peak`,
  `cmpStackedCoherent_peak`). Added premises (those of `cmpStackedCore_error`, restated on the
  scratch-free configuration): `DataFit` (the `data` family's retained terms fit the pools) and
  `CmpFit` (`CmpApproxSitesFit` on the configuration's context).

## 2048 (every odd 2048-bit `N`, both levels `w = 2347` / `w = 2153`)

Success is at ForShor's precision condition, discharged at both levels
(`referencePrecision_le_shorPrecisionRounds`), so no precision premise remains. `m = log₂(2N²)`.

| circuit, width rule (pools) | success `≥` | peak `w = 2347` / `w = 2153` |
|---|---|---|
| balanced measured, exact (14336, 14335) | `κ / (2 log(log₂ N + 1))` | `4399 + 390 = 4789` / `4205 + 194 = 4399` |
| balanced measured, scan (43008, 43007) | same | `4399 + 558` / `4205 + 358` |
| balanced coherent, exact | same | `8884 / 8883` / `8494 / 8493` (`xW = 4096 / 4095`) |
| balanced coherent, scan | same | `9052 / 9051` / `8658 / 8657` |
| stacked measured, exact or scan, cutoffs 85 / 38 | `… - 2 m 2^-73` / `… - 2 m 2^-25` | as the balanced core |
| stacked coherent, exact, cutoffs 85 / 38 | `… - 2 xW 2^-73` / `… - 2 xW 2^-25` | as the balanced core |

* The reference layout, any reserves holding the pools: `balancedMeasured2048_exact` / `_standard`,
  `balancedCoherent2048_exact` / `_standard`, `cmpStackedMeasured2048_exact` / `_standard`,
  `cmpStackedCoherent2048_exact` (from the generic `…2048_of`).
* **The board's route** (`--balanced` = exact widths) on ForShor's exact-width reference
  layout, no premise beyond the clean start: `balancedMeasured_board_2048` (`4789` / `4399`),
  `balancedCoherent_board_2048` (`8884 / 8883`, `8494 / 8493`).
* **Summaries on the least scratch-free layout at exact widths** (`sfMeasuredMin`,
  `sfCoherentMin` = `StaticLayout.sfConfig` at `minReserves standardLowererExact`):
  `balancedMeasured_summary_2048` (reserves `(0, 14337, 14336)`, static total `33070` / `32876`,
  minimality, success, peak `4789` / `4399`), `balancedCoherent_summary_2048` (`xW + Rx = 16384`,
  static total `49453` / `49259`, minimality, ForShor's QFT reserve, success, peak `8884 / 8883`,
  `8494 / 8493`), and the stacked core on the same layouts (`cmpStackedMeasured_summary_2048`,
  `cmpStackedCoherent_summary_2048`).

Numerals added here (kernel `decide +kernel`): `approxQftPeak (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact)` (`53` at cutoff
`85`, `45` at `38`), the stacked retained-term pool needs at exact widths (`(439, 439)` /
`(218, 218)`, `poolNeed_exact_cmp`, `poolNeed_exact_approx`), the stacked term `390` / `194`
(`cmpStackedTerms_total_exact`), ForShor's exponent QFT reserve under `standardLowererExact`
(`xW + Rx = 16384`, `coherentX_exact`).

## Scope

ForShor's GhostFree / LoweredShor top-level theorems have no oleans in the package (as for `MeasuredHybrid.lean`, `CoherentHybrid.lean`):
the success statements copy their conclusions and are re-derived from built lemmas. The stacked
coherent circuit at scan widths is not instantiated (its general theorems apply). Peaks are
ForShor's live-qubit count (`peakQubitsFor`), rotation ancillas not modelled.
-/

namespace Hybrid

open Shor Shor.Readout ArithmeticAQFT MeasureClass
open Shor.QubitCount HybridLayout

namespace ScratchFreeConfig

variable {η : ℝ} (sf : ScratchFreeConfig η) (R : Balanced.Rule)

/-! ## The exact balanced core against the ideal multiplier -/

section BalancedError
variable {L : PhaseProductLowerer}

set_option maxRecDepth 8192 in
/-- **The balanced core's error** on the scratch-free input code: `stepErr K η`. -/
theorem balancedCore_error {K : ℝ} (hK : ArithConst K) (hP : L.policy.Admissible) (profile : sf.Profile)
    {pl : PolicyPools} (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (r : sf.Phases L pl)
    (hcap : sf.LeafCapacity) {ψ : Model.State} (hψ : ψ ∈ sf.inputCode) :
    ‖evalLowCLM (sf.balancedCore R L profile pl r) ψ - sf.idealSpec ψ‖ ≤ stepErr K η * ‖ψ‖ := by
  have he : evalLowCLM (sf.balancedCore R L profile pl r) ψ = sf.approxSpec ψ :=
    sf.balanced_sfCore_eval R hP profile hpl hfit r hcap hψ
  rw [he]
  exact sf.approxSpec_error_of hK hcap hψ

/-! ## The measured circuit -/

set_option maxRecDepth 8192 in
/-- **Round `j`, balanced core**: within `stepErr K η` of the ideal multiplier by
`a^(2^(m-1-j)) mod N` on the readout's valid span. -/
theorem balancedRound_error {K : ℝ} (hK : ArithConst K) (hP : L.policy.Admissible) (profile : sf.Profile)
    (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (hcap : sf.LeafCapacity)
    (a : ℕ) (ha : Nat.Coprime a sf.N) (m j : ℕ) :
    ∀ φ ∈ ValidSpan (qs := Model.qs) sf.data.active sf.N sf.EntryZeroed,
      ‖evalLowCLM (sf.balancedRound R L profile pl hpl hfit a ha m j) φ -
          Model.qs.eval (Gate.idealCtrlModMul ((a ^ (2 ^ (m - 1 - j))) % sf.N) sf.N
            sf.data.active sf.ctrl) φ‖ ≤ stepErr K η * ‖φ‖ := fun _ hφ =>
  (sf.roundCfg a ha m j).balancedCore_error R hK hP profile hpl hfit _
    (sf.leafCapacity_withMultiplier (c := a ^ (2 ^ (m - 1 - j)) % sf.N)
      (hc := coprime_pow_mod a sf.N ha _) hcap) (sf.validSpan_le_inputCode hφ)

/-- **Balanced measured distance**: the record distribution of the whole measured circuit with the
balanced core is within `2 m stepErr K η` (ℓ¹) of ForShor's ideal semiclassical readout. -/
theorem balancedMeasured_dist {K : ℝ} (hK : ArithConst K) (hP : L.policy.Admissible)
    (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl)
    (hcap : sf.LeafCapacity) (a : ℕ) (ha : Nat.Coprime a sf.N) (m : ℕ) {b0 : Model.qs.Basis}
    (hb0 : sf.CleanStart b0) :
    ∑ w : List.Vector Bool m,
        |recordProb ((sf.balancedMeasured R L profile pl hpl hfit a ha m).eval
            (MState.init (Model.qs.ket b0))) w.1 -
          recordProb ((semiclassicalIdeal a sf.N m sf.data.active sf.ctrl).eval
            (MState.init (Model.qs.ket (semiclassicalStartKet sf.data b0)))) w.1|
      ≤ 2 * ((m : ℝ) * stepErr K η) := by
  have h := sf.measuredCircuit_dist (sf.balancedRound R L profile pl hpl hfit a ha m)
    (fun _ => stepErr K η) a ha m
    (fun j _ => sf.balancedRound_error R hK hP profile pl hpl hfit hcap a ha m j) hb0
  unfold balancedMeasured
  refine h.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end BalancedError

section MeasuredSuccess
variable {L : PhaseProductLowerer} (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
  (inst : ShorOrderFindingInstance) (hNsf : sf.N = inst.N) (ha : Nat.Coprime inst.a sf.N)
  (hP : L.policy.Admissible) (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl)
  (hfit : sf.SitesFit L pl) (hcap : sf.LeafCapacity) {b0 : Model.qs.Basis}
  (hb0 : sf.CleanStart b0)
include hT hNsf hP hcap hb0

/-- **Balanced measured order finding at a constant `K`**: the conclusion of ForShor's
`Shor_correct_semiclassical_ghostfree_of_modMul_bound` for the balanced measured circuit. -/
theorem balancedMeasured_success_of {K : ℝ} (hK : ArithConst K) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2))
        ((sf.balancedMeasured R L profile pl hpl hfit inst.a ha (Nat.log2 (2 * inst.N ^ 2))).eval
          (MState.init (Model.qs.ket b0)))
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
        - 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * Real.sqrt (2 * (K * η)) := by
  have h := sf.measuredCircuit_success T hT inst hNsf
    (sf.balancedRound R L profile pl hpl hfit inst.a ha (Nat.log2 (2 * inst.N ^ 2)))
    (fun _ => stepErr K η)
    (fun j _ => sf.balancedRound_error R hK hP profile pl hpl hfit hcap inst.a ha _ j) hb0
  have hsum : ∑ j ∈ Finset.range (Nat.log2 (2 * inst.N ^ 2)), (fun _ => stepErr K η) j
      = ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * Real.sqrt (2 * (K * η)) := by
    unfold stepErr
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum] at h
  unfold balancedMeasured
  linarith

/-- **Balanced measured order finding at `shorPrecisionRounds`**: success
`≥ κ / (2 log(log₂ N + 1))` (the conclusion of ForShor's
`Shor_correct_semiclassical_ghostfree_at_shorPrecision`). -/
theorem balancedMeasured_success_at_shorPrecision
    (hη : η ≤ shorPrecisionRounds inst.N (Nat.log2 (2 * inst.N ^ 2))) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2))
        ((sf.balancedMeasured R L profile pl hpl hfit inst.a ha (Nat.log2 (2 * inst.N ^ 2))).eval
          (MState.init (Model.qs.ket b0)))
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) := by
  have h := sf.balancedMeasured_success_of R T hT inst hNsf ha hP profile pl hpl hfit hcap hb0
    arithConst_1600
  have hl := half_loss inst hη
  linarith

end MeasuredSuccess

/-! ## The coherent circuit -/

section CoherentError
variable {L : PhaseProductLowerer} {x : ExtReg}

set_option maxRecDepth 8192 in
/-- **Step `(e, q)`, balanced core**: within `stepErr K η` of the ideal controlled multiplier by
`a^(2^e) mod N` (control `q`) on the coherent code. -/
theorem balancedStep_error {K : ℝ} (hK : ArithConst K) (hP : L.policy.Admissible) (profile : sf.Profile)
    (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (hcap : sf.LeafCapacity)
    (hx : sf.CoherentLayout x) (a : ℕ) (ha : Nat.Coprime a sf.N) (e q : ℕ)
    (hq : q ∈ x.active.qubits) :
    ∀ φ ∈ sf.coherentCode x,
      ‖evalLowCLM (sf.balancedStep R L profile pl hpl hfit hx a ha e q) φ -
          evalHighCLM (Gate.idealCtrlModMul ((a ^ (2 ^ e)) % sf.N) sf.N sf.data.active q) φ‖ ≤
        stepErr K η * ‖φ‖ := by
  intro φ hφ
  rw [balancedStep, dite_eq_left hq]
  exact (sf.stepCfg hx a ha e q hq).balancedCore_error R hK hP profile (hpl.step hx hq) hfit _
    (leafCapacity_step hcap hx (a := a) (ha := ha) (e := e) hq) (sf.coherentCode_le_inputCode hφ)

/-- **Balanced coherent distance**: the whole coherent circuit with the balanced cores is within
`|x| · stepErr K η` of ForShor's ideal coherent circuit `orderFindingIdeal`. -/
theorem balancedCoherent_dist {K : ℝ} (hK : ArithConst K) (hP : L.policy.Admissible)
    (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl)
    (hcap : sf.LeafCapacity) (hx : sf.CoherentLayout x) (a : ℕ) (ha : Nat.Coprime a sf.N)
    (hq : L.GateWorkspaceOK (IQFT x)) {b0 : Model.qs.Basis}
    (hb0 : sf.CoherentStart x b0) :
    ‖LowerGateClass.evalL (qs := Model.qs) (sf.balancedCoherent R L profile pl hpl hfit hx a ha hq)
          (Model.qs.ket b0) -
        Model.qs.eval (orderFindingIdeal Model.qs a sf.N x sf.data) (Model.qs.ket b0)‖ ≤
      (regSize x.active : ℝ) * stepErr K η := by
  have h := sf.coherentCircuit_dist hx L hP hq (sf.balancedStep R L profile pl hpl hfit hx a ha)
    (fun _ => stepErr K η) a ha
    (fun i => sf.balancedStep_error R hK hP profile pl hpl hfit hcap hx a ha i.1 _
      (List.get_mem _ _)) hb0
  refine h.trans_eq ?_
  rw [regSize_eq_length]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end CoherentError

section CoherentSuccess
variable {L : PhaseProductLowerer} {x : ExtReg} (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
  (inst : ShorOrderFindingInstance) (hNsf : sf.N = inst.N) (ha : Nat.Coprime inst.a sf.N)
  (hP : L.policy.Admissible) (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl)
  (hfit : sf.SitesFit L pl) (hcap : sf.LeafCapacity) (hx : sf.CoherentLayout x)
  (hq : L.GateWorkspaceOK (IQFT x)) (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
  (hn : regSize sf.data.active = Nat.log2 (2 * inst.N)) {b0 : Model.qs.Basis}
  (hb0 : sf.CoherentStart x b0)
include hT hNsf hP hcap hm hn hb0

/-- **Balanced coherent order finding at a constant `K`**: the conclusion of ForShor's
`ShorCorrectApproxLoweredUniform` (`≥ κ / log(log₂ N + 1) - 2 |x| √(2Kη)`) for the balanced
coherent circuit. -/
theorem balancedCoherent_success_of {K : ℝ} (hK : ArithConst K) :
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := x.active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
        (evalC := LowerGateClass.evalL (qs := Model.qs))
        (C := sf.balancedCoherent R L profile pl hpl hfit hx inst.a ha hq) (ψ := Model.qs.ket b0)
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
        2 * (regSize x.active : ℝ) * Real.sqrt (2 * (K * η)) := by
  have h := sf.coherentCircuit_success T hT inst hNsf hx L hP hq
    (sf.balancedStep R L profile pl hpl hfit hx inst.a ha) (fun _ => stepErr K η) ha
    (fun i => sf.balancedStep_error R hK hP profile pl hpl hfit hcap hx inst.a ha i.1 _
      (List.get_mem _ _)) hm hn hb0
  have hsum : ∑ i ∈ Finset.range x.active.qubits.length, (fun _ => stepErr K η) i =
      (regSize x.active : ℝ) * Real.sqrt (2 * (K * η)) := by
    rw [regSize_eq_length]
    unfold stepErr
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum] at h
  change _ ≥ _ at h
  unfold balancedCoherent
  linarith

/-- **Balanced coherent order finding at `shorPrecision`**: the conclusion of ForShor's
`ShorCorrectApproxLowered` (`η ≤ shorPrecision N x` ⇒ `≥ κ / (2 log(log₂ N + 1))`). -/
theorem balancedCoherent_success_at_shorPrecision (hη : η ≤ shorPrecision inst.N x.active) :
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := x.active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
        (evalC := LowerGateClass.evalL (qs := Model.qs))
        (C := sf.balancedCoherent R L profile pl hpl hfit hx inst.a ha hq) (ψ := Model.qs.ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) := by
  have h := sf.balancedCoherent_success_of R T hT inst hNsf ha hP profile pl hpl hfit hcap hx hq
    hm hn hb0 arithConst_1600
  have hl := coherent_half_loss inst hm hη
  linarith

end CoherentSuccess

/-! ## The fully stacked core on a scratch-free configuration -/

section StackedDefs
variable {x : ExtReg}

/-- **The fully stacked core without scratch**: `cmpStackedProvider` (balanced core,
ApproxQFT `work` transforms at `t1`, `t5`, approximate-CT `data` transform at `t2`, leading-bit
comparator members at `tW`, `tD`, `tA`, `tL`, `a = −M` exact) on the ghost configuration
(`sfCore`). -/
def cmpStackedCore (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (r : sf.Phases L pl) (t1 t2 t5 tW tD tA tL : ℕ) : LowGate :=
  (cmpStackedProvider L R pl (r.toPolicy (sf.ghostAbove ∅)) t1 t2 t5 tW tD tA tL).sfCore sf profile

/-- The `data` family's retained terms fit the pools (`hafit2`). -/
def DataFit (L : PhaseProductLowerer) (pl : PolicyPools) (t2 : ℕ) : Prop :=
  ∀ p ∈ approxSplits t2 (sf.data.grow 1).active, PoolFit L pl p.1 p.2

/-- `CmpApproxSitesFit` on the configuration's context (its sites are width-only). -/
def CmpFit (L : PhaseProductLowerer) (pl : PolicyPools) (tW tD tA tL : ℕ) : Prop :=
  CmpApproxSitesFit L (sf.ghostCtx (sf.ghostAbove ∅)) pl tW tD tA tL

/-- **The stacked ledger**: `work` (`ctBound w t1`, `ctBound w t5`), `data` (`2 ctBound (d+1) t2`)
and comparator (`cmpAllowance`) families. -/
noncomputable def cmpStackedAllowance (t1 t2 t5 tW tD tA tL : ℕ) : ℝ :=
  ((ctBound (regSize sf.work.active) t1 + 2 * ctBound (regSize (sf.data.grow 1).active) t2 +
    ctBound (regSize sf.work.active) t5 + cmpAllowance (sf.ghostCtx (sf.ghostAbove ∅)) tW tD tA tL :
      ℚ) : ℝ)

/-- Its peak term: `cmpStackedTerms` on the ghost context (widths and pools only). -/
def cmpStackedTerm (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) (pl : PolicyPools) (t2 tW tD tA tL : ℕ) : ℕ :=
  (cmpStackedTermsOf L F R (sf.ghostCtx (sf.ghostAbove ∅)) pl t2 tW tD tA tL).total
    (coreLayout (sf.ghostCtx (sf.ghostAbove ∅))).highWork

/-- Round `j`'s stacked core. -/
def cmpStackedRound (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (t1 t2 t5 tW tD tA tL : ℕ) (a : ℕ)
    (ha : Nat.Coprime a sf.N) (m j : ℕ) : LowGate :=
  (sf.roundCfg a ha m j).cmpStackedCore R L profile pl
    (Phases.ofFit (sf := sf.roundCfg a ha m j) hpl hfit) t1 t2 t5 tW tD tA tL

/-- **The whole measured-readout circuit with the fully stacked core** (`measuredCircuit`). -/
def cmpStackedMeasured (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (t1 t2 t5 tW tD tA tL : ℕ) (a : ℕ)
    (ha : Nat.Coprime a sf.N) (m : ℕ) : MLowGate :=
  measuredCircuit sf.data.active
    (sf.cmpStackedRound R L profile pl hpl hfit t1 t2 t5 tW tD tA tL a ha m) sf.ctrl m

/-- The stacked core of step `(e, q)` (`.id` off the exponent register, never used). -/
def cmpStackedStep (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (t1 t2 t5 tW tD tA tL : ℕ)
    (hx : sf.CoherentLayout x) (a : ℕ) (ha : Nat.Coprime a sf.N) (e q : ℕ) : LowGate :=
  if hq : q ∈ x.active.qubits then
    (sf.stepCfg hx a ha e q hq).cmpStackedCore R L profile pl
      (Phases.ofFit (sf := sf.stepCfg hx a ha e q hq) (hpl.step hx hq) hfit) t1 t2 t5 tW tD tA tL
  else .id

/-- **The whole coherent-readout circuit with the fully stacked core** (`coherentCircuit`,
ForShor's policy-lowered inverse exponent QFT). -/
def cmpStackedCoherent (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (t1 t2 t5 tW tD tA tL : ℕ)
    (hx : sf.CoherentLayout x) (a : ℕ) (ha : Nat.Coprime a sf.N)
    (hq : L.GateWorkspaceOK (IQFT x)) : LowGate :=
  coherentCircuit x.active sf.data.active
    (sf.cmpStackedStep R L profile pl hpl hfit t1 t2 t5 tW tD tA tL hx a ha)
    (L.lowerGate (IQFT x) hq)

end StackedDefs

section StackedWidthOnly
variable {sf} {L : PhaseProductLowerer} {pl : PolicyPools} {x : ExtReg} {t1 t2 t5 tW tD tA tL : ℕ}

/-- The comparator fit, the `data` fit and the ledger are width-only: one proof serves every round
and every step. -/
theorem CmpFit.roundCfg (h : sf.CmpFit L pl tW tD tA tL) {a : ℕ} {ha : Nat.Coprime a sf.N}
    {m j : ℕ} : (sf.roundCfg a ha m j).CmpFit L pl tW tD tA tL := h

theorem CmpFit.stepCfg (h : sf.CmpFit L pl tW tD tA tL) (hx : sf.CoherentLayout x) {a : ℕ}
    {ha : Nat.Coprime a sf.N} {e q : ℕ} (hq : q ∈ x.active.qubits) :
    (sf.stepCfg hx a ha e q hq).CmpFit L pl tW tD tA tL := h

theorem cmpStackedAllowance_roundCfg {a : ℕ} {ha : Nat.Coprime a sf.N} {m j : ℕ} :
    (sf.roundCfg a ha m j).cmpStackedAllowance t1 t2 t5 tW tD tA tL =
      sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL := rfl

theorem cmpStackedAllowance_stepCfg (hx : sf.CoherentLayout x) {a : ℕ} {ha : Nat.Coprime a sf.N}
    {e q : ℕ} (hq : q ∈ x.active.qubits) :
    (sf.stepCfg hx a ha e q hq).cmpStackedAllowance t1 t2 t5 tW tD tA tL =
      sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL := rfl

end StackedWidthOnly

section StackedError
variable {L : PhaseProductLowerer}

set_option maxRecDepth 8192 in
/-- **The fully stacked core's error** on the scratch-free input code: `stepErr K η` plus the
ledger (`cmpStackedCore_error` without scratch). The stacked core moves at most the ledger
from the exact balanced core on the pool code (`coreFor_error_stacked` with the comparator
stage bounds), and the exact balanced core is `sf.approxSpec` there. -/
theorem cmpStackedCore_error {K : ℝ} (hK : ArithConst K) (hP : L.policy.Admissible)
    (profile : sf.Profile) {pl : PolicyPools} (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl)
    {t1 t2 t5 tW tD tA tL : ℕ} (hd : sf.DataFit L pl t2) (hc : sf.CmpFit L pl tW tD tA tL)
    (r : sf.Phases L pl) (hcap : sf.LeafCapacity) {ψ : Model.State} (hψ : ψ ∈ sf.inputCode) :
    ‖evalLowCLM (sf.cmpStackedCore R L profile pl r t1 t2 t5 tW tD tA tL) ψ - sf.idealSpec ψ‖ ≤
      (stepErr K η + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) * ‖ψ‖ := by
  let g := sf.ghostAbove ∅
  let cfg := sf.withGhost g
  have hpl' : CorePools (configContext cfg) pl := (sf.pools_iff g).mp hpl
  have hfit' : CoreSitesFit L (configContext cfg) pl := (sf.sitesFit_iff g).mp hfit
  have hS := balancedProvider_exact R hP hpl' hfit' (r.toPolicy g) (coreLayout_admitted cfg profile).odd
  have hcmp := balancedProvider_policyCmp L R pl (r.toPolicy g)
  have h3 := SiteProvider.stage3_leadingCmp_error hP hS hcmp hpl' hfit' hc
    (coreStep3Layout cfg profile) (coreStep3_fits cfg profile)
  have h4 := SiteProvider.stage4_leadingCmp_error hP hS hcmp hpl' hfit' hc
    (coreLayout_admitted cfg profile)
  have hdC : (dataCarry (configContext cfg)).qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits) :=
    fun q hr hp => hpl'.not_dataCarry q hp hr
  have hstk := SiteProvider.coreFor_error_stacked hS hpl' (coreStep3Layout cfg profile)
    (coreStep3_fits cfg profile) (coreLayout_admitted cfg profile)
    (q1 := aqftSlot t1) (q2 := approxCTWith (policyMiddle L pl) t2) (q5 := aqftSlot t5)
    (aqftSlot_qftErrorOn _ t1 _) (approxCTWith_qftErrorOn hP pl t2 _ hdC hd hfit'.ct_carry) h3 h4
    (aqftSlot_qftErrorOn _ t5 _) ψ (sf.inputCode_le_pools hpl hψ)
  have hbal : evalLowCLM ((balancedProvider L R pl (r.toPolicy g)).sfCore sf profile) ψ =
      sf.approxSpec ψ := sf.balanced_sfCore_eval R hP profile hpl hfit r hcap hψ
  change ‖evalLowCLM (sf.cmpStackedCore R L profile pl r t1 t2 t5 tW tD tA tL) ψ -
    evalLowCLM ((balancedProvider L R pl (r.toPolicy g)).sfCore sf profile) ψ‖ ≤ _ at hstk
  rw [hbal] at hstk
  have hstk' : ‖evalLowCLM (sf.cmpStackedCore R L profile pl r t1 t2 t5 tW tD tA tL) ψ -
      sf.approxSpec ψ‖ ≤ sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL * ‖ψ‖ := by
    have e : sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL =
        ((ctBound (regSize (configContext cfg).work.active) t1 +
          2 * ctBound (regSize (dataCarry (configContext cfg))) t2 +
          ctBound (regSize (configContext cfg).work.active) t5 +
          cmpAllowance (configContext cfg) tW tD tA tL : ℚ) : ℝ) := rfl
    refine hstk.trans (le_of_eq ?_)
    rw [e]
    congr 1
    unfold cmpAllowance
    push_cast
    ring
  have hspec := sf.approxSpec_error_of hK hcap hψ
  calc ‖evalLowCLM (sf.cmpStackedCore R L profile pl r t1 t2 t5 tW tD tA tL) ψ - sf.idealSpec ψ‖
      ≤ ‖evalLowCLM (sf.cmpStackedCore R L profile pl r t1 t2 t5 tW tD tA tL) ψ - sf.approxSpec ψ‖ +
          ‖sf.approxSpec ψ - sf.idealSpec ψ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL * ‖ψ‖ + stepErr K η * ‖ψ‖ :=
        add_le_add hstk' hspec
    _ = (stepErr K η + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) * ‖ψ‖ := by ring

set_option maxRecDepth 8192 in
/-- **Round `j`, stacked core**: within `stepErr K η + ledger` of the ideal multiplier. -/
theorem cmpStackedRound_error {K : ℝ} (hK : ArithConst K) (hP : L.policy.Admissible)
    (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl)
    {t1 t2 t5 tW tD tA tL : ℕ} (hd : sf.DataFit L pl t2) (hc : sf.CmpFit L pl tW tD tA tL)
    (hcap : sf.LeafCapacity) (a : ℕ) (ha : Nat.Coprime a sf.N) (m j : ℕ) :
    ∀ φ ∈ ValidSpan (qs := Model.qs) sf.data.active sf.N sf.EntryZeroed,
      ‖evalLowCLM (sf.cmpStackedRound R L profile pl hpl hfit t1 t2 t5 tW tD tA tL a ha m j) φ -
          Model.qs.eval (Gate.idealCtrlModMul ((a ^ (2 ^ (m - 1 - j))) % sf.N) sf.N
            sf.data.active sf.ctrl) φ‖ ≤
        (stepErr K η + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) * ‖φ‖ := fun _ hφ =>
  (sf.roundCfg a ha m j).cmpStackedCore_error R hK hP profile hpl hfit hd hc.roundCfg _
    (sf.leafCapacity_withMultiplier (c := a ^ (2 ^ (m - 1 - j)) % sf.N)
      (hc := coprime_pow_mod a sf.N ha _) hcap) (sf.validSpan_le_inputCode hφ)

/-- **Stacked measured distance**: `≤ 2 m (stepErr K η + ledger)` (ℓ¹ on records). -/
theorem cmpStackedMeasured_dist {K : ℝ} (hK : ArithConst K) (hP : L.policy.Admissible)
    (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl)
    {t1 t2 t5 tW tD tA tL : ℕ} (hd : sf.DataFit L pl t2) (hc : sf.CmpFit L pl tW tD tA tL)
    (hcap : sf.LeafCapacity) (a : ℕ) (ha : Nat.Coprime a sf.N) (m : ℕ) {b0 : Model.qs.Basis}
    (hb0 : sf.CleanStart b0) :
    ∑ w : List.Vector Bool m,
        |recordProb ((sf.cmpStackedMeasured R L profile pl hpl hfit t1 t2 t5 tW tD tA tL a ha m).eval
            (MState.init (Model.qs.ket b0))) w.1 -
          recordProb ((semiclassicalIdeal a sf.N m sf.data.active sf.ctrl).eval
            (MState.init (Model.qs.ket (semiclassicalStartKet sf.data b0)))) w.1|
      ≤ 2 * ((m : ℝ) * (stepErr K η + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL)) := by
  have h := sf.measuredCircuit_dist
    (sf.cmpStackedRound R L profile pl hpl hfit t1 t2 t5 tW tD tA tL a ha m)
    (fun _ => stepErr K η + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) a ha m
    (fun j _ => sf.cmpStackedRound_error R hK hP profile pl hpl hfit hd hc hcap a ha m j) hb0
  unfold cmpStackedMeasured
  refine h.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

variable {x : ExtReg}

set_option maxRecDepth 8192 in
/-- **Step `(e, q)`, stacked core**: within `stepErr K η + ledger` on the coherent code. -/
theorem cmpStackedStep_error {K : ℝ} (hK : ArithConst K) (hP : L.policy.Admissible)
    (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl)
    {t1 t2 t5 tW tD tA tL : ℕ} (hd : sf.DataFit L pl t2) (hc : sf.CmpFit L pl tW tD tA tL)
    (hcap : sf.LeafCapacity) (hx : sf.CoherentLayout x) (a : ℕ) (ha : Nat.Coprime a sf.N)
    (e q : ℕ) (hq : q ∈ x.active.qubits) :
    ∀ φ ∈ sf.coherentCode x,
      ‖evalLowCLM (sf.cmpStackedStep R L profile pl hpl hfit t1 t2 t5 tW tD tA tL hx a ha e q) φ -
          evalHighCLM (Gate.idealCtrlModMul ((a ^ (2 ^ e)) % sf.N) sf.N sf.data.active q) φ‖ ≤
        (stepErr K η + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) * ‖φ‖ := by
  intro φ hφ
  rw [cmpStackedStep, dite_eq_left hq]
  exact (sf.stepCfg hx a ha e q hq).cmpStackedCore_error R hK hP profile (hpl.step hx hq) hfit hd
    (hc.stepCfg hx hq) _ (leafCapacity_step hcap hx (a := a) (ha := ha) (e := e) hq)
    (sf.coherentCode_le_inputCode hφ)

/-- **Stacked coherent distance**: `≤ |x| (stepErr K η + ledger)` to ForShor's ideal coherent
circuit. -/
theorem cmpStackedCoherent_dist {K : ℝ} (hK : ArithConst K) (hP : L.policy.Admissible)
    (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl)
    {t1 t2 t5 tW tD tA tL : ℕ} (hd : sf.DataFit L pl t2) (hc : sf.CmpFit L pl tW tD tA tL)
    (hcap : sf.LeafCapacity) (hx : sf.CoherentLayout x) (a : ℕ) (ha : Nat.Coprime a sf.N)
    (hq : L.GateWorkspaceOK (IQFT x)) {b0 : Model.qs.Basis}
    (hb0 : sf.CoherentStart x b0) :
    ‖LowerGateClass.evalL (qs := Model.qs)
          (sf.cmpStackedCoherent R L profile pl hpl hfit t1 t2 t5 tW tD tA tL hx a ha hq)
          (Model.qs.ket b0) -
        Model.qs.eval (orderFindingIdeal Model.qs a sf.N x sf.data) (Model.qs.ket b0)‖ ≤
      (regSize x.active : ℝ) * (stepErr K η + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) := by
  have h := sf.coherentCircuit_dist hx L hP hq
    (sf.cmpStackedStep R L profile pl hpl hfit t1 t2 t5 tW tD tA tL hx a ha)
    (fun _ => stepErr K η + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) a ha
    (fun i => sf.cmpStackedStep_error R hK hP profile pl hpl hfit hd hc hcap hx a ha i.1 _
      (List.get_mem _ _)) hb0
  refine h.trans_eq ?_
  rw [regSize_eq_length]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end StackedError

section StackedMeasuredSuccess
variable {L : PhaseProductLowerer} (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
  (inst : ShorOrderFindingInstance) (hNsf : sf.N = inst.N) (ha : Nat.Coprime inst.a sf.N)
  (hP : L.policy.Admissible) (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl)
  (hfit : sf.SitesFit L pl) {t1 t2 t5 tW tD tA tL : ℕ} (hd : sf.DataFit L pl t2)
  (hc : sf.CmpFit L pl tW tD tA tL) (hcap : sf.LeafCapacity) {b0 : Model.qs.Basis}
  (hb0 : sf.CleanStart b0)
include hT hNsf hP hd hc hcap hb0

/-- **Stacked measured order finding at a constant `K`**: ForShor's bound with the per-round
error `stepErr K η + ledger`. -/
theorem cmpStackedMeasured_success_of {K : ℝ} (hK : ArithConst K) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2))
        ((sf.cmpStackedMeasured R L profile pl hpl hfit t1 t2 t5 tW tD tA tL inst.a ha
          (Nat.log2 (2 * inst.N ^ 2))).eval (MState.init (Model.qs.ket b0)))
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
        - 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) *
          (Real.sqrt (2 * (K * η)) + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) := by
  have h := sf.measuredCircuit_success T hT inst hNsf
    (sf.cmpStackedRound R L profile pl hpl hfit t1 t2 t5 tW tD tA tL inst.a ha
      (Nat.log2 (2 * inst.N ^ 2)))
    (fun _ => stepErr K η + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL)
    (fun j _ => sf.cmpStackedRound_error R hK hP profile pl hpl hfit hd hc hcap inst.a ha _ j) hb0
  have hsum : ∑ j ∈ Finset.range (Nat.log2 (2 * inst.N ^ 2)),
      (fun _ => stepErr K η + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) j
      = ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) *
          (Real.sqrt (2 * (K * η)) + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) := by
    unfold stepErr
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum] at h
  unfold cmpStackedMeasured
  linarith

/-- **Stacked measured order finding at `shorPrecisionRounds`**: success
`≥ κ / (2 log(log₂ N + 1)) - 2 m · ledger`. -/
theorem cmpStackedMeasured_success_at_shorPrecision
    (hη : η ≤ shorPrecisionRounds inst.N (Nat.log2 (2 * inst.N ^ 2))) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2))
        ((sf.cmpStackedMeasured R L profile pl hpl hfit t1 t2 t5 tW tD tA tL inst.a ha
          (Nat.log2 (2 * inst.N ^ 2))).eval (MState.init (Model.qs.ket b0)))
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1))
        - 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL := by
  have h := sf.cmpStackedMeasured_success_of R T hT inst hNsf ha hP profile pl hpl hfit (t1 := t1)
    (t5 := t5) hd hc hcap hb0 arithConst_1600
  have hl := half_loss inst hη
  have e : 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) *
      (Real.sqrt (2 * (1600 * η)) + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) =
      2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * Real.sqrt (2 * (1600 * η)) +
        2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL := by
    ring
  linarith

end StackedMeasuredSuccess

section StackedCoherentSuccess
variable {L : PhaseProductLowerer} {x : ExtReg} (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
  (inst : ShorOrderFindingInstance) (hNsf : sf.N = inst.N) (ha : Nat.Coprime inst.a sf.N)
  (hP : L.policy.Admissible) (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl)
  (hfit : sf.SitesFit L pl) {t1 t2 t5 tW tD tA tL : ℕ} (hd : sf.DataFit L pl t2)
  (hc : sf.CmpFit L pl tW tD tA tL) (hcap : sf.LeafCapacity) (hx : sf.CoherentLayout x)
  (hq : L.GateWorkspaceOK (IQFT x)) (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
  (hn : regSize sf.data.active = Nat.log2 (2 * inst.N)) {b0 : Model.qs.Basis}
  (hb0 : sf.CoherentStart x b0)
include hT hNsf hP hd hc hcap hm hn hb0

/-- **Stacked coherent order finding at a constant `K`**: the loss is
`2 |x| (√(2Kη) + ledger)`. -/
theorem cmpStackedCoherent_success_of {K : ℝ} (hK : ArithConst K) :
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := x.active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
        (evalC := LowerGateClass.evalL (qs := Model.qs))
        (C := sf.cmpStackedCoherent R L profile pl hpl hfit t1 t2 t5 tW tD tA tL hx inst.a ha hq)
        (ψ := Model.qs.ket b0)
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
        2 * (regSize x.active : ℝ) *
          (Real.sqrt (2 * (K * η)) + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) := by
  have h := sf.coherentCircuit_success T hT inst hNsf hx L hP hq
    (sf.cmpStackedStep R L profile pl hpl hfit t1 t2 t5 tW tD tA tL hx inst.a ha)
    (fun _ => stepErr K η + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) ha
    (fun i => sf.cmpStackedStep_error R hK hP profile pl hpl hfit hd hc hcap hx inst.a ha i.1 _
      (List.get_mem _ _)) hm hn hb0
  have hsum : ∑ i ∈ Finset.range x.active.qubits.length,
      (fun _ => stepErr K η + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) i =
      (regSize x.active : ℝ) *
        (Real.sqrt (2 * (K * η)) + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) := by
    rw [regSize_eq_length]
    unfold stepErr
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum] at h
  change _ ≥ _ at h
  unfold cmpStackedCoherent
  linarith

/-- **Stacked coherent order finding at `shorPrecision`**: `≥ κ / (2 log(log₂ N + 1)) -
2 |x| · ledger`. -/
theorem cmpStackedCoherent_success_at_shorPrecision (hη : η ≤ shorPrecision inst.N x.active) :
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := x.active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
        (evalC := LowerGateClass.evalL (qs := Model.qs))
        (C := sf.cmpStackedCoherent R L profile pl hpl hfit t1 t2 t5 tW tD tA tL hx inst.a ha hq)
        (ψ := Model.qs.ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) -
        2 * (regSize x.active : ℝ) * sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL := by
  have h := sf.cmpStackedCoherent_success_of R T hT inst hNsf ha hP profile pl hpl hfit (t1 := t1)
    (t5 := t5) hd hc hcap hx hq hm hn hb0 arithConst_1600
  have hl := coherent_half_loss inst hm hη
  have e : 2 * (regSize x.active : ℝ) *
      (Real.sqrt (2 * (1600 * η)) + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) =
      2 * (regSize x.active : ℝ) * Real.sqrt (2 * (1600 * η)) +
        2 * (regSize x.active : ℝ) * sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL := by ring
  linarith

end StackedCoherentSuccess

/-! ### The stacked whole circuits' walks -/

section StackedPeak
variable {L : PhaseProductLowerer}

theorem cmpStackedCore_walk (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) {pl : PolicyPools}
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) {t1 t2 t5 tW tD tA tL : ℕ}
    (hd : sf.DataFit L pl t2) (hc : sf.CmpFit L pl tW tD tA tL) (r : sf.Phases L pl) :
    WalkFact (scratchFor L.policy.negation) sf.base (sf.cmpStackedCore R L profile pl r t1 t2 t5 tW tD tA tL)
      (sf.cmpStackedTerm R L F pl t2 tW tD tA tL) :=
  SiteProvider.core_walk (sf.withGhost (sf.ghostAbove ∅)) profile
    (cmpStacked_walks R hP F ((sf.pools_iff _).mp hpl) ((sf.sitesFit_iff _).mp hfit) hd hc
      (r.toPolicy _) (configContext_work_pos _ profile))

theorem cmpStackedCore_reach (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) {pl : PolicyPools} (hpl : sf.Pools pl)
    (r : sf.Phases L pl) (t1 t2 t5 tW tD tA tL : ℕ) :
    reach (sf.cmpStackedCore R L profile pl r t1 t2 t5 tW tD tA tL) ⊆ sf.owned :=
  SiteProvider.core_reach (sf.withGhost (sf.ghostAbove ∅)) profile
    (cmpStacked_foot R F (r.toPolicy (sf.ghostAbove ∅)) t1 t2 t5 tW tD tA tL)
    ((sf.pools_iff (sf.ghostAbove ∅)).mp hpl)

/-- **Stacked measured peak, frame form**: from every `MeasuredSpace` live set, if every round's
stacked term is `T`, the circuit returns and peaks at `|L| + (if m = 0 then 0 else T)`. -/
theorem cmpStackedMeasured_fact (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) {t1 t2 t5 tW tD tA tL : ℕ}
    (hd : sf.DataFit L pl t2) (hc : sf.CmpFit L pl tW tD tA tL) (a : ℕ) (ha : Nat.Coprime a sf.N)
    (m : ℕ) {Ls : Finset ℕ} (hL : sf.MeasuredSpace Ls) {T : ℕ}
    (hT : ∀ j, (sf.roundCfg a ha m j).cmpStackedTerm R L F pl t2 tW tD tA tL = T) :
    MFact L.policy (sf.cmpStackedMeasured R L profile pl hpl hfit t1 t2 t5 tW tD tA tL a ha m) Ls Ls
      (Ls.card + if m = 0 then 0 else T) :=
  measuredCircuit_fact _ _ (fun _ hq => hL.base_sub (sf.data_mem_base hq))
    (hL.base_sub sf.ctrl_mem_base) m fun j _ =>
      MFact.of_walk ((((sf.roundCfg a ha m j).cmpStackedCore_walk R hP F profile hpl hfit hd hc.roundCfg
        (Phases.ofFit (sf := sf.roundCfg a ha m j) hpl hfit)).congr (hT j)).of_superset_of_reach
          hL.base_sub ((sf.roundCfg a ha m j).cmpStackedCore_reach R F profile hpl _ t1 t2 t5 tW tD tA tL)
          hL.owned_live)

/-- **Stacked measured peak from the hybrid base** (`|base| = d + w + 4`). -/
theorem cmpStackedMeasured_peak (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) {t1 t2 t5 tW tD tA tL : ℕ}
    (hd : sf.DataFit L pl t2) (hc : sf.CmpFit L pl tW tD tA tL) (a : ℕ) (ha : Nat.Coprime a sf.N)
    (m : ℕ) {T : ℕ} (hT : ∀ j, (sf.roundCfg a ha m j).cmpStackedTerm R L F pl t2 tW tD tA tL = T) :
    MLowGate.after (sf.cmpStackedMeasured R L profile pl hpl hfit t1 t2 t5 tW tD tA tL a ha m)
        sf.base = sf.base ∧
      (sf.cmpStackedMeasured R L profile pl hpl hfit t1 t2 t5 tW tD tA tL a ha m).peakQubitsFor
          L.policy.negation sf.base =
        sf.data.width + sf.work.width + 4 + if m = 0 then 0 else T := by
  have h := sf.cmpStackedMeasured_fact R hP F profile pl hpl hfit (t1 := t1) (t5 := t5) hd hc a ha m
    sf.measuredSpace_base hT
  rw [sf.base_card] at h
  exact h

variable {x : ExtReg}

theorem cmpStackedStep_walk (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) {t1 t2 t5 tW tD tA tL : ℕ}
    (hd : sf.DataFit L pl t2) (hc : sf.CmpFit L pl tW tD tA tL) (hx : sf.CoherentLayout x)
    (a : ℕ) (ha : Nat.Coprime a sf.N) {T : ℕ}
    (hT : ∀ e q (hq : q ∈ x.active.qubits),
      (sf.stepCfg hx a ha e q hq).cmpStackedTerm R L F pl t2 tW tD tA tL = T)
    {e q : ℕ} (hq : q ∈ x.active.qubits) :
    WalkFact (scratchFor L.policy.negation) (sf.coherentLive x)
      (sf.cmpStackedStep R L profile pl hpl hfit t1 t2 t5 tW tD tA tL hx a ha e q) T := by
  rw [cmpStackedStep, dite_eq_left hq]
  exact (((sf.stepCfg hx a ha e q hq).cmpStackedCore_walk R hP F profile (hpl.step hx hq) hfit hd
    (hc.stepCfg hx hq) _).congr (hT e q hq)).of_superset_of_reach (stepCfg_base_sub hx hq)
    ((sf.stepCfg hx a ha e q hq).cmpStackedCore_reach R F profile (hpl.step hx hq) _
      t1 t2 t5 tW tD tA tL)
    (stepCfg_owned_live hx hq)

/-- **Stacked coherent peak** (equality): from `coherentLive x` the circuit returns and peaks at
`|x| + (d + w + 3) + max (if 0 < |x| then T else 0) (Rec.qftPeakOf F.peak.need |x|)`. -/
theorem cmpStackedCoherent_peak (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) {t1 t2 t5 tW tD tA tL : ℕ}
    (hd : sf.DataFit L pl t2) (hc : sf.CmpFit L pl tW tD tA tL) (hx : sf.CoherentLayout x)
    (a : ℕ) (ha : Nat.Coprime a sf.N) (hq : L.GateWorkspaceOK (IQFT x)) {T : ℕ}
    (hT : ∀ e q (hq : q ∈ x.active.qubits),
      (sf.stepCfg hx a ha e q hq).cmpStackedTerm R L F pl t2 tW tD tA tL = T) :
    after (sf.cmpStackedCoherent R L profile pl hpl hfit t1 t2 t5 tW tD tA tL hx a ha hq) true
        (sf.coherentLive x) = sf.coherentLive x ∧
      (sf.cmpStackedCoherent R L profile pl hpl hfit t1 t2 t5 tW tD tA tL hx a ha hq).peakQubitsFor
          L.policy.negation (sf.coherentLive x) =
        x.width + (sf.data.width + sf.work.width + 3) +
          max (if 0 < x.width then T else 0) (Rec.qftPeakOf F.peak.need x.width) := by
  obtain ⟨h1, h2, -⟩ := coherentCircuit_walk hP F _ hq active_sub_coherentLive
    (fun _ hq => data_mem_coherentLive hq) (coherentLive_reserve hx)
    (fun _ => sf.cmpStackedStep_walk R hP F profile pl hpl hfit (t1 := t1) (t5 := t5) hd hc hx a ha hT
      (List.get_mem _ _))
    true
  exact ⟨h1, h2.trans (by rw [coherentLive_card hx])⟩

end StackedPeak

end ScratchFreeConfig

#print axioms ScratchFreeConfig.balancedCore_error
#print axioms ScratchFreeConfig.balancedRound_error
#print axioms ScratchFreeConfig.balancedMeasured_dist
#print axioms ScratchFreeConfig.balancedMeasured_success_of
#print axioms ScratchFreeConfig.balancedMeasured_success_at_shorPrecision
#print axioms ScratchFreeConfig.balancedStep_error
#print axioms ScratchFreeConfig.balancedCoherent_dist
#print axioms ScratchFreeConfig.balancedCoherent_success_of
#print axioms ScratchFreeConfig.balancedCoherent_success_at_shorPrecision
#print axioms ScratchFreeConfig.CmpFit.roundCfg
#print axioms ScratchFreeConfig.CmpFit.stepCfg
#print axioms ScratchFreeConfig.cmpStackedAllowance_roundCfg
#print axioms ScratchFreeConfig.cmpStackedAllowance_stepCfg
#print axioms ScratchFreeConfig.cmpStackedCore_error
#print axioms ScratchFreeConfig.cmpStackedRound_error
#print axioms ScratchFreeConfig.cmpStackedMeasured_dist
#print axioms ScratchFreeConfig.cmpStackedStep_error
#print axioms ScratchFreeConfig.cmpStackedCoherent_dist
#print axioms ScratchFreeConfig.cmpStackedMeasured_success_of
#print axioms ScratchFreeConfig.cmpStackedMeasured_success_at_shorPrecision
#print axioms ScratchFreeConfig.cmpStackedCoherent_success_of
#print axioms ScratchFreeConfig.cmpStackedCoherent_success_at_shorPrecision
#print axioms ScratchFreeConfig.cmpStackedCore_walk
#print axioms ScratchFreeConfig.cmpStackedCore_reach
#print axioms ScratchFreeConfig.cmpStackedMeasured_fact
#print axioms ScratchFreeConfig.cmpStackedMeasured_peak
#print axioms ScratchFreeConfig.cmpStackedStep_walk
#print axioms ScratchFreeConfig.cmpStackedCoherent_peak

/-! ## The uniform constant (the forms of ForShor's `Shor_correct_semiclassical_ghostfree` and
`ShorCorrectApproxLoweredUniform`) -/

/-- **Balanced measured order finding, uniform constant**: one `K ≤ 1600`, chosen first, serves
the exact balanced core and the fully stacked core, for every configuration, balancing rule,
policy, pools and instance. -/
theorem balancedMeasured_success (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (sf : ScratchFreeConfig η) (R : Balanced.Rule) (inst : ShorOrderFindingInstance)
        (_ : sf.N = inst.N) (ha : Nat.Coprime inst.a sf.N) (L : PhaseProductLowerer), L.policy.Admissible →
        ∀ (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl),
        sf.LeafCapacity → ∀ (b0 : Model.qs.Basis), sf.CleanStart b0 →
        (probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
            (2 ^ Nat.log2 (2 * inst.N ^ 2))
            ((sf.balancedMeasured R L profile pl hpl hfit inst.a ha (Nat.log2 (2 * inst.N ^ 2))).eval
              (MState.init (Model.qs.ket b0)))
          ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
            - 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * Real.sqrt (2 * (K * η))) ∧
        ∀ (t1 t2 t5 tW tD tA tL : ℕ), sf.DataFit L pl t2 → sf.CmpFit L pl tW tD tA tL →
        probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
            (2 ^ Nat.log2 (2 * inst.N ^ 2))
            ((sf.cmpStackedMeasured R L profile pl hpl hfit t1 t2 t5 tW tD tA tL inst.a ha
              (Nat.log2 (2 * inst.N ^ 2))).eval (MState.init (Model.qs.ket b0)))
          ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
            - 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) *
              (Real.sqrt (2 * (K * η)) + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) := by
  obtain ⟨K, hK0, hK, harith⟩ := arithConst_exists
  refine ⟨K, hK0, hK, fun η sf R inst hNsf ha L hP profile pl hpl hfit hcap b0 hb0 => ⟨?_, ?_⟩⟩
  · exact sf.balancedMeasured_success_of R T hT inst hNsf ha hP profile pl hpl hfit hcap hb0 harith
  · intro t1 t2 t5 tW tD tA tL hd hc
    exact sf.cmpStackedMeasured_success_of R T hT inst hNsf ha hP profile pl hpl hfit hd hc hcap hb0
      harith

/-- **Balanced coherent order finding, uniform constant**: one `K ≤ 1600` for the exact balanced
core and the fully stacked core. -/
theorem balancedCoherent_success (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (sf : ScratchFreeConfig η) (R : Balanced.Rule) (x : ExtReg)
        (inst : ShorOrderFindingInstance) (_ : sf.N = inst.N) (ha : Nat.Coprime inst.a sf.N)
        (L : PhaseProductLowerer), L.policy.Admissible →
        ∀ (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl),
        sf.LeafCapacity → ∀ (hx : sf.CoherentLayout x) (hq : L.GateWorkspaceOK (IQFT x)),
        regSize x.active = Nat.log2 (2 * inst.N ^ 2) →
        regSize sf.data.active = Nat.log2 (2 * inst.N) →
        ∀ (b0 : Model.qs.Basis), sf.CoherentStart x b0 →
        (probability_of_success (qs := Model.qs) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := x.active)
            (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
            (evalC := LowerGateClass.evalL (qs := Model.qs))
            (C := sf.balancedCoherent R L profile pl hpl hfit hx inst.a ha hq) (ψ := Model.qs.ket b0)
          ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
            2 * (regSize x.active : ℝ) * Real.sqrt (2 * (K * η))) ∧
        ∀ (t1 t2 t5 tW tD tA tL : ℕ), sf.DataFit L pl t2 → sf.CmpFit L pl tW tD tA tL →
        probability_of_success (qs := Model.qs) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := x.active)
            (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
            (evalC := LowerGateClass.evalL (qs := Model.qs))
            (C := sf.cmpStackedCoherent R L profile pl hpl hfit t1 t2 t5 tW tD tA tL hx inst.a ha hq)
            (ψ := Model.qs.ket b0)
          ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
            2 * (regSize x.active : ℝ) *
              (Real.sqrt (2 * (K * η)) + sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL) := by
  obtain ⟨K, hK0, hK, harith⟩ := arithConst_exists
  refine ⟨K, hK0, hK, fun η sf R x inst hNsf ha L hP profile pl hpl hfit hcap hx hq hm hn b0 hb0 =>
    ⟨?_, fun t1 t2 t5 tW tD tA tL hd hc => ?_⟩⟩
  · exact sf.balancedCoherent_success_of R T hT inst hNsf ha hP profile pl hpl hfit hcap hx hq hm hn
      hb0 harith
  · exact sf.cmpStackedCoherent_success_of R T hT inst hNsf ha hP profile pl hpl hfit hd hc hcap hx
      hq hm hn hb0 harith

/-! ## 2048 numerals at the exact width rule (kernel) -/

theorem exact_x_terms_facts :
    Rec.qftPeakOf (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact).peak.need 4096 = 71 ∧
      Rec.qftPeakOf (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact).peak.need 4095 = 72 :=
  ⟨exact_terms.2.2.2.2.2.1, exact_terms.2.2.2.2.2.2⟩

theorem approxQftPeak_exact :
    approxQftPeak (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) 85 2347 = 53 ∧ approxQftPeak (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) 85 2049 = 53 ∧
      approxQftPeak (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) 85 2050 = 53 ∧
      approxQftPeak (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) 38 2153 = 45 ∧
      approxQftPeak (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) 38 2049 = 45 ∧
      approxQftPeak (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) 38 2050 = 45 := by
  simp only [approxQftPeak_eq_fuel]
  decide +kernel

theorem poolNeed_exact_cmp :
    poolNeed standardLowererExact (cmpSiteWidths 2048 2347 0 85 85 85 85) = (439, 439) ∧
      poolNeed standardLowererExact (cmpSiteWidths 2048 2153 0 38 38 38 38) = (218, 218) := by
  simp only [poolNeed_eq_budget]
  decide +kernel

theorem poolNeed_exact_approx :
    poolNeed standardLowererExact (approxSiteWidths 2048 2347 85 85 85) = (439, 439) ∧
      poolNeed standardLowererExact (approxSiteWidths 2048 2153 38 38 38) = (218, 218) := by
  simp only [poolNeed_eq_budget]
  decide +kernel

section ExactCtx
variable {ctx : ArithmeticContext} {pl : PolicyPools}

/-- **The stacked core's retained terms at exact widths**: under the exact-width core fit
(pools `(14336, 14335)`), `CmpApproxSitesFit` and the `data` family's fit hold at the measured
cutoffs (`85` at `w = 2347`, `38` at `w = 2153`; needs `(439, 439)` / `(218, 218)`). -/
theorem stackedFits_exact (hb : Bench2048 ctx) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit standardLowererExact ctx pl) :
    (ctx.work.width = 2347 → CmpApproxSitesFit standardLowererExact ctx pl 85 85 85 85 ∧
      ApproxSitesFit standardLowererExact ctx pl 85 85 85) ∧
    (ctx.work.width = 2153 → CmpApproxSitesFit standardLowererExact ctx pl 38 38 38 38 ∧
      ApproxSitesFit standardLowererExact ctx pl 38 38 38) := by
  obtain ⟨hX, hZ⟩ := (coreSitesFit_exact_iff hb hpl).mp hfit
  obtain ⟨c1, c2⟩ := poolNeed_exact_cmp
  obtain ⟨a1, a2⟩ := poolNeed_exact_approx
  have hv := valuation_eq_zero_of_odd ctx hb.odd
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rw [cmpApproxSitesFit_iff_widthFit hpl (by omega), hb.data, h, hv, widthFit_iff_poolNeed, c1]
    exact ⟨by omega, by omega⟩
  · rw [approxSitesFit_iff_widthFit hpl, hb.data, h, widthFit_iff_poolNeed, a1]
    exact ⟨by omega, by omega⟩
  · rw [cmpApproxSitesFit_iff_widthFit hpl (by omega), hb.data, h, hv, widthFit_iff_poolNeed, c2]
    exact ⟨by omega, by omega⟩
  · rw [approxSitesFit_iff_widthFit hpl, hb.data, h, widthFit_iff_poolNeed, a2]
    exact ⟨by omega, by omega⟩

/-- **The fully stacked core's term at exact widths**: `390` (`w = 2347`, cutoffs `85`) and `194`
(`w = 2153`, cutoffs `38`), the balanced root R1 site dominating every transform term
(`approxQftPeak` `53` / `45`). -/
theorem cmpStackedTerms_total_exact (hb : Bench2048 ctx) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit standardLowererExact ctx pl) :
    (ctx.work.width = 2347 →
      (cmpStackedTerms standardPolicy2Exact Balanced.defaultRule ctx pl 85 85 85 85 85).total
        (coreLayout ctx).highWork = 390) ∧
    (ctx.work.width = 2153 →
      (cmpStackedTerms standardPolicy2Exact Balanced.defaultRule ctx pl 38 38 38 38 38).total
        (coreLayout ctx).highWork = 194) := by
  obtain ⟨hX, hZ⟩ := (coreSitesFit_exact_iff hb hpl).mp hfit
  obtain ⟨q1, q2, q3, q4, p3, -, -⟩ := exact_terms
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := approxQftPeak_exact
  have ef : regSize (qubitReg ctx.flag) = 1 := rfl
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := widths_2347 hb hw
    have s1 := sitePeak_exact_2049_2348 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1)
      (by omega) (by omega)
    have s2 := sitePeak_exact_2348_2050 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1)
      (by omega) (by omega)
    have s5 := sitePeak_exact_2050_2348 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1)
      (by omega) (by omega)
    simp only [CoreTerms.total, bodyTerm, cmpStackedTerms, stackedTerms, balancedTerms, policyTerms,
      e1, e2, e3, e4, e5, e6, e7, ef, Nat.reduceAdd, s1, s2, s5, q1, q3, q4, p3, a1, a2, a3,
      ↓reduceIte]
    rfl
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := widths_2153 hb hw
    have s1 := sitePeak_exact_2049_2154 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1)
      (by omega) (by omega)
    have s2 := sitePeak_exact_2154_2050 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1)
      (by omega) (by omega)
    have s5 := sitePeak_exact_2050_2154 (cx := regSize pl.X - 1) (cz := regSize pl.Z - 1)
      (by omega) (by omega)
    simp only [CoreTerms.total, bodyTerm, cmpStackedTerms, stackedTerms, balancedTerms, policyTerms,
      e1, e2, e3, e4, e5, e6, e7, ef, Nat.reduceAdd, s1, s2, s5, q2, q3, q4, p3, a4, a5, a6,
      ↓reduceIte]
    rfl

end ExactCtx

/-! ## 2048 facts on any scratch-free configuration -/

namespace ScratchFreeConfig

variable {η : ℝ} (sf : ScratchFreeConfig η) {pl : PolicyPools}

/-- The stacked core's premises at exact widths follow from the core's own fit. -/
theorem stackedFits_exact' (hd : sf.data.width = 2048) (hodd : sf.N % 2 = 1) (hpl : sf.Pools pl)
    (hfit : sf.SitesFit standardLowererExact pl) :
    (sf.work.width = 2347 → sf.DataFit standardLowererExact pl 85 ∧
      sf.CmpFit standardLowererExact pl 85 85 85 85) ∧
    (sf.work.width = 2153 → sf.DataFit standardLowererExact pl 38 ∧
      sf.CmpFit standardLowererExact pl 38 38 38 38) := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hb : Bench2048 (sf.ghostCtx (sf.ghostAbove ∅)) := ⟨hd, Or.inl hw, hodd⟩
    obtain ⟨hc, ha⟩ := (stackedFits_exact hb hpl hfit).1 hw
    exact ⟨fun p hp => ha p (List.mem_append_left _ (List.mem_append_right _ hp)), hc⟩
  · have hb : Bench2048 (sf.ghostCtx (sf.ghostAbove ∅)) := ⟨hd, Or.inr hw, hodd⟩
    obtain ⟨hc, ha⟩ := (stackedFits_exact hb hpl hfit).2 hw
    exact ⟨fun p hp => ha p (List.mem_append_left _ (List.mem_append_right _ hp)), hc⟩

/-- The stacked core's premises at `standardPolicy2` (scan widths), from
`cmpApproxSitesFit_of_coreSitesFit_2048`. -/
theorem stackedFits_standard (hd : sf.data.width = 2048) (hodd : sf.N % 2 = 1) (hpl : sf.Pools pl)
    (hfit : sf.SitesFit standardLowerer pl) :
    (sf.work.width = 2347 → sf.DataFit standardLowerer pl 85 ∧
      sf.CmpFit standardLowerer pl 85 85 85 85) ∧
    (sf.work.width = 2153 → sf.DataFit standardLowerer pl 38 ∧
      sf.CmpFit standardLowerer pl 38 38 38 38) := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hb : Bench2048 (sf.ghostCtx (sf.ghostAbove ∅)) := ⟨hd, Or.inl hw, hodd⟩
    obtain ⟨hc, ha⟩ := (cmpApproxSitesFit_of_coreSitesFit_2048 hb hpl hfit).1 hw
    exact ⟨fun p hp => ha p (List.mem_append_left _ (List.mem_append_right _ hp)), hc⟩
  · have hb : Bench2048 (sf.ghostCtx (sf.ghostAbove ∅)) := ⟨hd, Or.inr hw, hodd⟩
    obtain ⟨hc, ha⟩ := (cmpApproxSitesFit_of_coreSitesFit_2048 hb hpl hfit).2 hw
    exact ⟨fun p hp => ha p (List.mem_append_left _ (List.mem_append_right _ hp)), hc⟩

/-- The ledger in the ghost context's terms (definitional). -/
theorem cmpStackedAllowance_eq (t1 t2 t5 tW tD tA tL : ℕ) :
    sf.cmpStackedAllowance t1 t2 t5 tW tD tA tL =
      ((ctBound (regSize (sf.ghostCtx (sf.ghostAbove ∅)).work.active) t1 +
        2 * ctBound (regSize (dataCarry (sf.ghostCtx (sf.ghostAbove ∅)))) t2 +
        ctBound (regSize (sf.ghostCtx (sf.ghostAbove ∅)).work.active) t5 +
        cmpAllowance (sf.ghostCtx (sf.ghostAbove ∅)) tW tD tA tL : ℚ) : ℝ) := rfl

/-- **The stacked ledger at 2048**: `≤ 2^-73` (`w = 2347`, every cutoff `85`), `≤ 2^-25`
(`w = 2153`, every cutoff `38`); policy-independent (`cmpStacked_allowance_2347/2153`). -/
theorem cmpStackedAllowance_2048 (hd : sf.data.width = 2048) (hodd : sf.N % 2 = 1) :
    (sf.work.width = 2347 → sf.cmpStackedAllowance 85 85 85 85 85 85 85 ≤ 1 / 2 ^ 73) ∧
    (sf.work.width = 2153 → sf.cmpStackedAllowance 38 38 38 38 38 38 38 ≤ 1 / 2 ^ 25) := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hb : Bench2048 (sf.ghostCtx (sf.ghostAbove ∅)) := ⟨hd, Or.inl hw, hodd⟩
    have h := cmpStacked_allowance_2347 hb hw
    rw [cmpStackedAllowance_eq]
    exact (Rat.cast_le.mpr h).trans_eq (by push_cast; ring)
  · have hb : Bench2048 (sf.ghostCtx (sf.ghostAbove ∅)) := ⟨hd, Or.inr hw, hodd⟩
    have h := cmpStacked_allowance_2153 hb hw
    rw [cmpStackedAllowance_eq]
    exact (Rat.cast_le.mpr h).trans_eq (by push_cast; ring)

/-- **The stacked term at exact widths**: `390` / `194`. -/
theorem cmpStackedTerm_exact (hd : sf.data.width = 2048) (hodd : sf.N % 2 = 1) (hpl : sf.Pools pl)
    (hfit : sf.SitesFit standardLowererExact pl) :
    (sf.work.width = 2347 →
      sf.cmpStackedTerm Balanced.defaultRule standardLowererExact (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) pl 85 85 85 85 85 = 390) ∧
    (sf.work.width = 2153 →
      sf.cmpStackedTerm Balanced.defaultRule standardLowererExact (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) pl 38 38 38 38 38 = 194) := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hb : Bench2048 (sf.ghostCtx (sf.ghostAbove ∅)) := ⟨hd, Or.inl hw, hodd⟩
    show (cmpStackedTermsOf _ _ _ _ _ _ _ _ _ _).total _ = _
    rw [← cmpStackedTerms_eq_cmpStackedTermsOf]
    exact (cmpStackedTerms_total_exact hb hpl hfit).1 hw
  · have hb : Bench2048 (sf.ghostCtx (sf.ghostAbove ∅)) := ⟨hd, Or.inr hw, hodd⟩
    show (cmpStackedTermsOf _ _ _ _ _ _ _ _ _ _).total _ = _
    rw [← cmpStackedTerms_eq_cmpStackedTermsOf]
    exact (cmpStackedTerms_total_exact hb hpl hfit).2 hw

/-- **The stacked term at `standardPolicy2` (scan widths)**: `558` / `358`, from the peak
equalities (`cmpStackedCore_peak_standard_2347/2153` against `cmpStackedCore_peak`). -/
theorem cmpStackedTerm_standard (profile : sf.Profile) (hd : sf.data.width = 2048)
    (hodd : sf.N % 2 = 1) (hpl : sf.Pools pl) (hfit : sf.SitesFit standardLowerer pl) :
    (sf.work.width = 2347 →
      sf.cmpStackedTerm Balanced.defaultRule standardLowerer (PhaseProductLowerer.ofPolicyFacts standardPolicy2) pl 85 85 85 85 85 = 558) ∧
    (sf.work.width = 2153 →
      sf.cmpStackedTerm Balanced.defaultRule standardLowerer (PhaseProductLowerer.ofPolicyFacts standardPolicy2) pl 38 38 38 38 38 = 358) := by
  have hpl' : CorePools (configContext (sf.withGhost (sf.ghostAbove ∅))) pl :=
    (sf.pools_iff (sf.ghostAbove ∅)).mp hpl
  have hfit' : CoreSitesFit standardLowerer (configContext (sf.withGhost (sf.ghostAbove ∅))) pl :=
    (sf.sitesFit_iff (sf.ghostAbove ∅)).mp hfit
  have hP : standardLowerer.policy.Admissible := standardPolicy_admissible 2 (by decide)
  have hcard : (hybridBase (configContext (sf.withGhost (sf.ghostAbove ∅)))).card =
      2048 + sf.work.width + 4 := by
    rw [hybridBase_card (sf.ghostAbove_iso ∅)]
    change sf.data.width + sf.work.width + 4 = _
    rw [hd]
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hb : Bench2048 (configContext (sf.withGhost (sf.ghostAbove ∅))) := ⟨hd, Or.inl hw, hodd⟩
    have hw' : (configContext (sf.withGhost (sf.ghostAbove ∅))).work.width = 2347 := hw
    obtain ⟨hc, -⟩ := cmpApproxSitesFit_of_coreSitesFit_2048 hb hpl' hfit'
    have h1 := cmpStackedCore_peak_standard_2347 (sf.withGhost (sf.ghostAbove ∅)) profile
      (sf.ghostAbove_iso ∅) hb pl hpl' hfit'
      ((Phases.ofFit (sf := sf) hpl hfit).toPolicy (sf.ghostAbove ∅)) hw' 85 85
    rw [cmpStackedCore_peak Balanced.defaultRule hP (PhaseProductLowerer.ofPolicyFacts standardPolicy2) (sf.withGhost (sf.ghostAbove ∅)) profile pl hpl'
      hfit' (stacked_fit_2347 (sf.withGhost (sf.ghostAbove ∅)) hb hw' pl hpl' hfit') (hc hw').1
      ((Phases.ofFit (sf := sf) hpl hfit).toPolicy (sf.ghostAbove ∅)), hcard, hw] at h1
    show (cmpStackedTermsOf standardLowerer (PhaseProductLowerer.ofPolicyFacts standardPolicy2) Balanced.defaultRule
      (configContext (sf.withGhost (sf.ghostAbove ∅))) pl 85 85 85 85 85).total
      (coreLayout (configContext (sf.withGhost (sf.ghostAbove ∅)))).highWork = 558
    omega
  · have hb : Bench2048 (configContext (sf.withGhost (sf.ghostAbove ∅))) := ⟨hd, Or.inr hw, hodd⟩
    have hw' : (configContext (sf.withGhost (sf.ghostAbove ∅))).work.width = 2153 := hw
    obtain ⟨-, hc⟩ := cmpApproxSitesFit_of_coreSitesFit_2048 hb hpl' hfit'
    have hafit2 : ∀ p ∈ approxSplits 38 (dataCarry (configContext (sf.withGhost (sf.ghostAbove ∅)))),
        PoolFit standardLowerer pl p.1 p.2 :=
      fun p hp => (hc hw').2 p (List.mem_append_left _ (List.mem_append_right _ hp))
    have h1 := cmpStackedCore_peak_standard_2153 (sf.withGhost (sf.ghostAbove ∅)) profile
      (sf.ghostAbove_iso ∅) hb pl hpl' hfit'
      ((Phases.ofFit (sf := sf) hpl hfit).toPolicy (sf.ghostAbove ∅)) hw' 85 85
    rw [cmpStackedCore_peak Balanced.defaultRule hP (PhaseProductLowerer.ofPolicyFacts standardPolicy2) (sf.withGhost (sf.ghostAbove ∅)) profile pl hpl'
      hfit' hafit2 (hc hw').1 ((Phases.ofFit (sf := sf) hpl hfit).toPolicy (sf.ghostAbove ∅)), hcard,
      hw] at h1
    show (cmpStackedTermsOf standardLowerer (PhaseProductLowerer.ofPolicyFacts standardPolicy2) Balanced.defaultRule
      (configContext (sf.withGhost (sf.ghostAbove ∅))) pl 38 38 38 38 38).total
      (coreLayout (configContext (sf.withGhost (sf.ghostAbove ∅)))).highWork = 358
    omega

end ScratchFreeConfig

#print axioms balancedMeasured_success
#print axioms balancedCoherent_success
#print axioms approxQftPeak_exact
#print axioms poolNeed_exact_cmp
#print axioms poolNeed_exact_approx
#print axioms stackedFits_exact
#print axioms cmpStackedTerms_total_exact
#print axioms ScratchFreeConfig.stackedFits_exact'
#print axioms ScratchFreeConfig.stackedFits_standard
#print axioms ScratchFreeConfig.cmpStackedAllowance_eq
#print axioms ScratchFreeConfig.cmpStackedAllowance_2048
#print axioms ScratchFreeConfig.cmpStackedTerm_exact
#print axioms ScratchFreeConfig.cmpStackedTerm_standard

/-! ## 2048 on the reference layout (ForShor's reference register family), every odd 2048-bit `N`

The configurations are `measured2048` (one recycled control) and `coherent2048`
(exponent register `x N R`); the circuits are `BalancedReference2048`'s `balancedMeasured` / `balancedCoherent` and the
stacked ones above, on the canonical pools. Success is at ForShor's precision condition, which
holds at both levels (`referencePrecision_le_shorPrecisionRounds`), so it carries no precision
premise. -/

section Bench2048

/-- **Balanced measured circuit at 2048, any admissible policy with a fit**: success
`≥ κ / (2 log(log₂ N + 1))`, return to the base, and peak `2048 + w + 4 + T0` when every round's
balanced term is `T0`. -/
theorem balancedMeasured2048_of (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) {ℓ : ℕ} (hℓ : Level2048 ℓ)
    {R : ReserveSizes} (hR : R.Ready) {ctrl : ℕ} (hctrl : ControlOutside inst.N ℓ R ctrl)
    {L : PhaseProductLowerer} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) {nx nz : ℕ}
    (hf : CorePools (ctx2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
        (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl nx nz) ∧
      CoreSitesFit L (ctx2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
        (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl nx nz))
    {b0 : Model.qs.Basis} (hb0 : (measured2048 hN hR hctrl).CleanStart b0) {T0 : ℕ}
    (hT0 : ∀ j, ((measured2048 hN hR hctrl).roundCfg inst.a (instCoprime inst)
      (Nat.log2 (2 * inst.N ^ 2)) j).balancedTerm Balanced.defaultRule L F
        (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl nx nz) = T0) :
    let C := (measured2048 hN hR hctrl).balancedMeasured Balanced.defaultRule L
      (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
      (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl nx nz) hf.1 hf.2 inst.a
      (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2)) (C.eval (MState.init (Model.qs.ket b0)))
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) ∧
    MLowGate.after C (measured2048 hN hR hctrl).base = (measured2048 hN hR hctrl).base ∧
    C.peakQubitsFor L.policy.negation (measured2048 hN hR hctrl).base =
      2048 + workWidth inst.N ℓ + 4 + T0 := by
  intro C
  obtain ⟨hd, hw, -⟩ := measured2048_widths hN hR hctrl
  have h := (measured2048 hN hR hctrl).balancedMeasured_peak Balanced.defaultRule hP F
    (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl) _ hf.1 hf.2 inst.a (instCoprime inst)
    (Nat.log2 (2 * inst.N ^ 2)) hT0
  rw [hd, hw] at h
  simp only [rounds_ne_zero_2048 hN, ↓reduceIte] at h
  exact ⟨(measured2048 hN hR hctrl).balancedMeasured_success_at_shorPrecision Balanced.defaultRule T
    hT inst rfl (instCoprime inst) hP _ _ hf.1 hf.2 (measured2048_leafCapacity hN hR hctrl) hb0
    (referencePrecision_le_shorPrecisionRounds hN hℓ), h.1, h.2⟩

/-- **The board's measured route, exact widths** (`standardPolicy2Exact`, pools
`(14336, 14335)`): the balanced measured circuit succeeds with probability
`≥ κ / (2 log(log₂ N + 1))` and peaks at `4399 + 390 = 4789` (`w = 2347`) / `4205 + 194 = 4399`
(`w = 2153`), every odd 2048-bit `N`, any reserves holding the pools. -/
theorem balancedMeasured2048_exact (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ}
    (hℓ : Level2048 ℓ) {R : ReserveSizes} (hR : R.Ready) {ctrl : ℕ}
    (hctrl : ControlOutside inst.N ℓ R ctrl) (hx : 14337 ≤ R.data) (hz : 14336 ≤ R.work)
    {b0 : Model.qs.Basis} (hb0 : (measured2048 hN hR hctrl).CleanStart b0) :
    let hf := fit2048_exact hN hR (Nat.coprime_one_left inst.N) hctrl hodd hℓ hx hz
    let C := (measured2048 hN hR hctrl).balancedMeasured Balanced.defaultRule standardLowererExact
      (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
      (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 14336 14335) hf.1 hf.2 inst.a
      (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2)) (C.eval (MState.init (Model.qs.ket b0)))
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) ∧
    MLowGate.after C (measured2048 hN hR hctrl).base = (measured2048 hN hR hctrl).base ∧
    (ℓ = Reference.m2048 →
      C.peakQubitsFor standardLowererExact.policy.negation (measured2048 hN hR hctrl).base = 4399 + 390) ∧
    (ℓ = m53 →
      C.peakQubitsFor standardLowererExact.policy.negation (measured2048 hN hR hctrl).base = 4205 + 194) := by
  intro hf C
  obtain ⟨hd, hw, -⟩ := measured2048_widths hN hR hctrl
  have hTe := fun j => ((measured2048 hN hR hctrl).roundCfg inst.a (instCoprime inst)
    (Nat.log2 (2 * inst.N ^ 2)) j).balancedTerm_exact hd hodd hf.1 hf.2
  rcases workWidth_level hN hℓ with h | h
  · obtain ⟨s, a, p⟩ := balancedMeasured2048_of T hT inst hN hℓ hR hctrl
      standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) hf hb0 (fun j => (hTe j).1 (hw.trans h))
    refine ⟨s, a, fun _ => by rw [p, h], fun e => ?_⟩
    rw [e, workWidth_m53 hN] at h
    omega
  · obtain ⟨s, a, p⟩ := balancedMeasured2048_of T hT inst hN hℓ hR hctrl
      standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) hf hb0 (fun j => (hTe j).2 (hw.trans h))
    refine ⟨s, a, fun e => ?_, fun _ => by rw [p, h]⟩
    rw [e, workWidth_m2048 hN] at h
    omega

/-- **The balanced measured circuit at scan widths** (`standardPolicy2`, ForShor's default width
rule, pools `(43008, 43007)`): success `≥ κ / (2 log(log₂ N + 1))`, peak `4399 + 558` /
`4205 + 358`. -/
theorem balancedMeasured2048_standard (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ}
    (hℓ : Level2048 ℓ) {R : ReserveSizes} (hR : R.Ready) {ctrl : ℕ}
    (hctrl : ControlOutside inst.N ℓ R ctrl) (hx : 43009 ≤ R.data) (hz : 43008 ≤ R.work)
    {b0 : Model.qs.Basis} (hb0 : (measured2048 hN hR hctrl).CleanStart b0) :
    let hf := fit2048_standard hN hR (Nat.coprime_one_left inst.N) hctrl hodd hℓ hx hz
    let C := (measured2048 hN hR hctrl).balancedMeasured Balanced.defaultRule standardLowerer
      (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
      (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 43008 43007) hf.1 hf.2 inst.a
      (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2)) (C.eval (MState.init (Model.qs.ket b0)))
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) ∧
    MLowGate.after C (measured2048 hN hR hctrl).base = (measured2048 hN hR hctrl).base ∧
    (ℓ = Reference.m2048 →
      C.peakQubitsFor standardLowerer.policy.negation (measured2048 hN hR hctrl).base = 4399 + 558) ∧
    (ℓ = m53 →
      C.peakQubitsFor standardLowerer.policy.negation (measured2048 hN hR hctrl).base = 4205 + 358) := by
  intro hf C
  obtain ⟨hd, hw, -⟩ := measured2048_widths hN hR hctrl
  have hTe := fun j => ((measured2048 hN hR hctrl).roundCfg inst.a (instCoprime inst)
    (Nat.log2 (2 * inst.N ^ 2)) j).balancedTerm_standard hd hodd hf.1 hf.2
  have hP : standardLowerer.policy.Admissible := standardPolicy_admissible 2 (by decide)
  rcases workWidth_level hN hℓ with h | h
  · obtain ⟨s, a, p⟩ := balancedMeasured2048_of T hT inst hN hℓ hR hctrl hP (PhaseProductLowerer.ofPolicyFacts standardPolicy2) hf hb0
      (fun j => (hTe j).1 (hw.trans h))
    refine ⟨s, a, fun _ => by rw [p, h], fun e => ?_⟩
    rw [e, workWidth_m53 hN] at h
    omega
  · obtain ⟨s, a, p⟩ := balancedMeasured2048_of T hT inst hN hℓ hR hctrl hP (PhaseProductLowerer.ofPolicyFacts standardPolicy2) hf hb0
      (fun j => (hTe j).2 (hw.trans h))
    refine ⟨s, a, fun e => ?_, fun _ => by rw [p, h]⟩
    rw [e, workWidth_m2048 hN] at h
    omega

/-- **Balanced coherent circuit at 2048, any admissible policy with a fit**: success
`≥ κ / (2 log(log₂ N + 1))`, return to the live set, peak
`xW + (2048 + w + 3) + max T0 (Rec.qftPeakOf F.peak.need xW)` when every step's balanced term is `T0`. -/
theorem balancedCoherent2048_of (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) {ℓ : ℕ} (hℓ : Level2048 ℓ)
    {R : ReserveSizes} (hR : R.Ready) {L : PhaseProductLowerer} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) {nx nz : ℕ}
    (hf : CorePools (ctx2048c ℓ hN hR) (canonicalPools (ctx2048c ℓ hN hR) nx nz) ∧
      CoreSitesFit L (ctx2048c ℓ hN hR) (canonicalPools (ctx2048c ℓ hN hR) nx nz))
    (hq : L.GateWorkspaceOK (IQFT (x inst.N R))) {b0 : Model.qs.Basis}
    (hb0 : (coherent2048 ℓ hN hR).CoherentStart (x inst.N R) b0) {T0 : ℕ}
    (hT0 : ∀ e q (hq : q ∈ (x inst.N R).active.qubits),
      ((coherent2048 ℓ hN hR).stepCfg (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) e q
        hq).balancedTerm Balanced.defaultRule L F (canonicalPools (ctx2048c ℓ hN hR) nx nz) = T0) :
    let C := (coherent2048 ℓ hN hR).balancedCoherent Balanced.defaultRule L (profile2048 hN hR _ _)
      (canonicalPools (ctx2048c ℓ hN hR) nx nz) hf.1 hf.2 (coherentLayout2048 ℓ hN hR) inst.a
      (instCoprime inst) hq
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := (x inst.N R).active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize (x inst.N R).active)
        (evalC := LowerGateClass.evalL (qs := Model.qs)) (C := C) (ψ := Model.qs.ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) ∧
    after C true (coherentLive2048 ℓ hN hR) = coherentLive2048 ℓ hN hR ∧
    C.peakQubitsFor L.policy.negation (coherentLive2048 ℓ hN hR) =
      xWidth inst.N + (2048 + workWidth inst.N ℓ + 3) + max T0 (Rec.qftPeakOf F.peak.need (xWidth inst.N)) := by
  intro C
  obtain ⟨hd, hw, -⟩ := coherent2048_widths ℓ hN hR
  have hx0 := xWidth_pos hN (R := R)
  rw [x_width] at hx0
  have h := (coherent2048 ℓ hN hR).balancedCoherent_peak Balanced.defaultRule hP F
    (profile2048 hN hR _ _) _ hf.1 hf.2 (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) hq hT0
  rw [hd, hw, x_width] at h
  simp only [hx0, ↓reduceIte] at h
  have hm : regSize (x inst.N R).active = Nat.log2 (2 * inst.N ^ 2) := x_width inst.N R
  have hn : regSize (coherent2048 ℓ hN hR).data.active = Nat.log2 (2 * inst.N) :=
    regSize_data_active inst.N R
  have hη : Reference.referencePrecision ℓ ≤ shorPrecision inst.N (x inst.N R).active := by
    rw [shorPrecision_eq_rounds, hm]
    exact referencePrecision_le_shorPrecisionRounds hN hℓ
  exact ⟨(coherent2048 ℓ hN hR).balancedCoherent_success_at_shorPrecision Balanced.defaultRule T hT
    inst rfl (instCoprime inst) hP (profile2048 hN hR _ _) _ hf.1 hf.2
    (coherent2048_leafCapacity ℓ hN hR) (coherentLayout2048 ℓ hN hR) hq hm hn hb0 hη, h.1, h.2⟩

/-- **The coherent route at exact widths** (`standardPolicy2Exact`, pools `(14336, 14335)`):
success `≥ κ / (2 log(log₂ N + 1))`, peak `8884 / 8883` (`w = 2347`, `xW = 4096 / 4095`) and
`8494 / 8493` (`w = 2153`). -/
theorem balancedCoherent2048_exact (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ}
    (hℓ : Level2048 ℓ) {R : ReserveSizes} (hR : R.Ready) (hx : 14337 ≤ R.data)
    (hz : 14336 ≤ R.work) (hq : standardLowererExact.GateWorkspaceOK (IQFT (x inst.N R)))
    {b0 : Model.qs.Basis} (hb0 : (coherent2048 ℓ hN hR).CoherentStart (x inst.N R) b0) :
    let hf := fit2048_exact hN hR (Nat.coprime_one_left inst.N)
      (firstControl_outside (ℓ := ℓ) (one_lt_of_is2048Bit hN)) hodd hℓ hx hz
    let C := (coherent2048 ℓ hN hR).balancedCoherent Balanced.defaultRule standardLowererExact
      (profile2048 hN hR _ _) (canonicalPools (ctx2048c ℓ hN hR) 14336 14335) hf.1 hf.2
      (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) hq
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := (x inst.N R).active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize (x inst.N R).active)
        (evalC := LowerGateClass.evalL (qs := Model.qs)) (C := C) (ψ := Model.qs.ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) ∧
    after C true (coherentLive2048 ℓ hN hR) = coherentLive2048 ℓ hN hR ∧
    (ℓ = Reference.m2048 →
      (xWidth inst.N = 4096 →
        C.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8884) ∧
      (xWidth inst.N = 4095 →
        C.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8883)) ∧
    (ℓ = m53 →
      (xWidth inst.N = 4096 →
        C.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8494) ∧
      (xWidth inst.N = 4095 →
        C.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8493)) := by
  intro hf C
  obtain ⟨hd, hw, -⟩ := coherent2048_widths ℓ hN hR
  obtain ⟨q6, q5⟩ := exact_x_terms_facts
  have hTe := fun e q (hq : q ∈ (x inst.N R).active.qubits) =>
    ((coherent2048 ℓ hN hR).stepCfg (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) e q
      hq).balancedTerm_exact hd hodd
      (ScratchFreeConfig.Pools.step (sf := coherent2048 ℓ hN hR) hf.1 (coherentLayout2048 ℓ hN hR) hq)
      hf.2
  rcases workWidth_level hN hℓ with h | h
  · obtain ⟨s, a, p⟩ := balancedCoherent2048_of T hT inst hN hℓ hR standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact)
      hf hq hb0 (fun e q hq => (hTe e q hq).1 (hw.trans h))
    refine ⟨s, a, fun _ => ⟨fun h4 => ?_, fun h3 => ?_⟩, fun e => ?_⟩
    · rw [p, h, h4, q6]
      rfl
    · rw [p, h, h3, q5]
      rfl
    · rw [e, workWidth_m53 hN] at h
      omega
  · obtain ⟨s, a, p⟩ := balancedCoherent2048_of T hT inst hN hℓ hR standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact)
      hf hq hb0 (fun e q hq => (hTe e q hq).2 (hw.trans h))
    refine ⟨s, a, fun e => ?_, fun _ => ⟨fun h4 => ?_, fun h3 => ?_⟩⟩
    · rw [e, workWidth_m2048 hN] at h
      omega
    · rw [p, h, h4, q6]
      rfl
    · rw [p, h, h3, q5]
      rfl

/-- **The coherent route at scan widths** (`standardPolicy2`, pools `(43008, 43007)`): success
`≥ κ / (2 log(log₂ N + 1))`, peak `9052 / 9051` (`w = 2347`) and `8658 / 8657` (`w = 2153`). -/
theorem balancedCoherent2048_standard (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ}
    (hℓ : Level2048 ℓ) {R : ReserveSizes} (hR : R.Ready) (hx : 43009 ≤ R.data)
    (hz : 43008 ≤ R.work) (hq : standardLowerer.GateWorkspaceOK (IQFT (x inst.N R)))
    {b0 : Model.qs.Basis} (hb0 : (coherent2048 ℓ hN hR).CoherentStart (x inst.N R) b0) :
    let hf := fit2048_standard hN hR (Nat.coprime_one_left inst.N)
      (firstControl_outside (ℓ := ℓ) (one_lt_of_is2048Bit hN)) hodd hℓ hx hz
    let C := (coherent2048 ℓ hN hR).balancedCoherent Balanced.defaultRule standardLowerer
      (profile2048 hN hR _ _) (canonicalPools (ctx2048c ℓ hN hR) 43008 43007) hf.1 hf.2
      (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) hq
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := (x inst.N R).active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize (x inst.N R).active)
        (evalC := LowerGateClass.evalL (qs := Model.qs)) (C := C) (ψ := Model.qs.ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) ∧
    after C true (coherentLive2048 ℓ hN hR) = coherentLive2048 ℓ hN hR ∧
    (ℓ = Reference.m2048 →
      (xWidth inst.N = 4096 →
        C.peakQubitsFor standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 9052) ∧
      (xWidth inst.N = 4095 →
        C.peakQubitsFor standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 9051)) ∧
    (ℓ = m53 →
      (xWidth inst.N = 4096 →
        C.peakQubitsFor standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 8658) ∧
      (xWidth inst.N = 4095 →
        C.peakQubitsFor standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 8657)) := by
  intro hf C
  obtain ⟨hd, hw, -⟩ := coherent2048_widths ℓ hN hR
  obtain ⟨q6, q5⟩ := qftPeak_standard_x_facts
  have hP : standardLowerer.policy.Admissible := standardPolicy_admissible 2 (by decide)
  have hTe := fun e q (hq : q ∈ (x inst.N R).active.qubits) =>
    ((coherent2048 ℓ hN hR).stepCfg (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) e q
      hq).balancedTerm_standard hd hodd
      (ScratchFreeConfig.Pools.step (sf := coherent2048 ℓ hN hR) hf.1 (coherentLayout2048 ℓ hN hR) hq)
      hf.2
  rcases workWidth_level hN hℓ with h | h
  · obtain ⟨s, a, p⟩ := balancedCoherent2048_of T hT inst hN hℓ hR hP (PhaseProductLowerer.ofPolicyFacts standardPolicy2) hf hq hb0
      (fun e q hq => (hTe e q hq).1 (hw.trans h))
    refine ⟨s, a, fun _ => ⟨fun h4 => ?_, fun h3 => ?_⟩, fun e => ?_⟩
    · rw [p, h, h4, q6]
      rfl
    · rw [p, h, h3, q5]
      rfl
    · rw [e, workWidth_m53 hN] at h
      omega
  · obtain ⟨s, a, p⟩ := balancedCoherent2048_of T hT inst hN hℓ hR hP (PhaseProductLowerer.ofPolicyFacts standardPolicy2) hf hq hb0
      (fun e q hq => (hTe e q hq).2 (hw.trans h))
    refine ⟨s, a, fun e => ?_, fun _ => ⟨fun h4 => ?_, fun h3 => ?_⟩⟩
    · rw [e, workWidth_m2048 hN] at h
      omega
    · rw [p, h, h4, q6]
      rfl
    · rw [p, h, h3, q5]
      rfl

end Bench2048

#print axioms balancedMeasured2048_of
#print axioms balancedMeasured2048_exact
#print axioms balancedMeasured2048_standard
#print axioms balancedCoherent2048_of
#print axioms balancedCoherent2048_exact
#print axioms balancedCoherent2048_standard

/-! ## The fully stacked core at 2048 (the reference layout) -/

section Stacked2048

/-- **Stacked measured circuit at 2048, any admissible policy with the fits**: success
`≥ κ / (2 log(log₂ N + 1)) - 2 m · ledger`, return to the base, peak `2048 + w + 4 + T0`. -/
theorem cmpStackedMeasured2048_of (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) {ℓ : ℕ} (hℓ : Level2048 ℓ)
    {R : ReserveSizes} (hR : R.Ready) {ctrl : ℕ} (hctrl : ControlOutside inst.N ℓ R ctrl)
    {L : PhaseProductLowerer} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) {nx nz : ℕ}
    (hf : CorePools (ctx2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
        (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl nx nz) ∧
      CoreSitesFit L (ctx2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
        (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl nx nz))
    {t1 t2 t5 tW tD tA tL : ℕ}
    (hd : (measured2048 hN hR hctrl).DataFit L
      (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl nx nz) t2)
    (hc : (measured2048 hN hR hctrl).CmpFit L
      (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl nx nz) tW tD tA tL)
    {b0 : Model.qs.Basis} (hb0 : (measured2048 hN hR hctrl).CleanStart b0) {T0 : ℕ}
    (hT0 : ∀ j, ((measured2048 hN hR hctrl).roundCfg inst.a (instCoprime inst)
      (Nat.log2 (2 * inst.N ^ 2)) j).cmpStackedTerm Balanced.defaultRule L F
        (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl nx nz) t2 tW tD tA tL = T0) :
    let C := (measured2048 hN hR hctrl).cmpStackedMeasured Balanced.defaultRule L
      (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
      (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl nx nz) hf.1 hf.2 t1 t2 t5 tW tD tA tL
      inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2)) (C.eval (MState.init (Model.qs.ket b0)))
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) -
        2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) *
          (measured2048 hN hR hctrl).cmpStackedAllowance t1 t2 t5 tW tD tA tL ∧
    MLowGate.after C (measured2048 hN hR hctrl).base = (measured2048 hN hR hctrl).base ∧
    C.peakQubitsFor L.policy.negation (measured2048 hN hR hctrl).base =
      2048 + workWidth inst.N ℓ + 4 + T0 := by
  intro C
  obtain ⟨hdw, hw, -⟩ := measured2048_widths hN hR hctrl
  have h := (measured2048 hN hR hctrl).cmpStackedMeasured_peak Balanced.defaultRule hP F
    (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl) _ hf.1 hf.2 (t1 := t1) (t5 := t5) hd hc
    inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2)) hT0
  rw [hdw, hw] at h
  simp only [rounds_ne_zero_2048 hN, ↓reduceIte] at h
  exact ⟨(measured2048 hN hR hctrl).cmpStackedMeasured_success_at_shorPrecision Balanced.defaultRule
    T hT inst rfl (instCoprime inst) hP _ _ hf.1 hf.2 (t1 := t1) (t5 := t5) hd hc
    (measured2048_leafCapacity hN hR hctrl)
    hb0 (referencePrecision_le_shorPrecisionRounds hN hℓ), h.1, h.2⟩

/-- **Stacked measured circuit at the board's width rule** (`standardPolicy2Exact`, pools
`(14336, 14335)`, every transform cutoff `85` at `w = 2347` and `38` at `w = 2153`): success
`≥ κ / (2 log(log₂ N + 1)) - 2 m 2^-73` / `- 2 m 2^-25`, peak `4399 + 390` / `4205 + 194` (the
same as the exact balanced core). -/
theorem cmpStackedMeasured2048_exact (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ}
    (hℓ : Level2048 ℓ) {R : ReserveSizes} (hR : R.Ready) {ctrl : ℕ}
    (hctrl : ControlOutside inst.N ℓ R ctrl) (hx : 14337 ≤ R.data) (hz : 14336 ≤ R.work)
    {b0 : Model.qs.Basis} (hb0 : (measured2048 hN hR hctrl).CleanStart b0) :
    let hf := fit2048_exact hN hR (Nat.coprime_one_left inst.N) hctrl hodd hℓ hx hz
    (ℓ = Reference.m2048 →
      let C := (measured2048 hN hR hctrl).cmpStackedMeasured Balanced.defaultRule
        standardLowererExact (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
        (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 14336 14335) hf.1 hf.2
        85 85 85 85 85 85 85 inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
      probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
          (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
          (2 ^ Nat.log2 (2 * inst.N ^ 2)) (C.eval (MState.init (Model.qs.ket b0)))
        ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) -
          2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * (1 / 2 ^ 73) ∧
      MLowGate.after C (measured2048 hN hR hctrl).base = (measured2048 hN hR hctrl).base ∧
      C.peakQubitsFor standardLowererExact.policy.negation (measured2048 hN hR hctrl).base = 4399 + 390) ∧
    (ℓ = m53 →
      let C := (measured2048 hN hR hctrl).cmpStackedMeasured Balanced.defaultRule
        standardLowererExact (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
        (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 14336 14335) hf.1 hf.2
        38 38 38 38 38 38 38 inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
      probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
          (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
          (2 ^ Nat.log2 (2 * inst.N ^ 2)) (C.eval (MState.init (Model.qs.ket b0)))
        ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) -
          2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * (1 / 2 ^ 25) ∧
      MLowGate.after C (measured2048 hN hR hctrl).base = (measured2048 hN hR hctrl).base ∧
      C.peakQubitsFor standardLowererExact.policy.negation (measured2048 hN hR hctrl).base = 4205 + 194) := by
  intro hf
  obtain ⟨hd, hw, -⟩ := measured2048_widths hN hR hctrl
  have hm0 : (0 : ℝ) ≤ 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) := by positivity
  refine ⟨fun e => ?_, fun e => ?_⟩
  · intro C
    have hw' : (measured2048 hN hR hctrl).work.width = 2347 := by rw [hw, e, workWidth_m2048 hN]
    obtain ⟨hd', hc'⟩ := ((measured2048 hN hR hctrl).stackedFits_exact' hd hodd hf.1 hf.2).1 hw'
    have hal := ((measured2048 hN hR hctrl).cmpStackedAllowance_2048 hd hodd).1 hw'
    obtain ⟨s, a, p⟩ := cmpStackedMeasured2048_of T hT inst hN hℓ hR hctrl
      standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) hf (t1 := 85) (t5 := 85) hd' hc' hb0
      (fun j => (((measured2048 hN hR hctrl).roundCfg inst.a (instCoprime inst) _
        j).cmpStackedTerm_exact hd hodd hf.1 hf.2).1 hw')
    refine ⟨?_, a, by rw [p, e, workWidth_m2048 hN]⟩
    have := mul_le_mul_of_nonneg_left hal hm0
    linarith
  · intro C
    have hw' : (measured2048 hN hR hctrl).work.width = 2153 := by rw [hw, e, workWidth_m53 hN]
    obtain ⟨hd', hc'⟩ := ((measured2048 hN hR hctrl).stackedFits_exact' hd hodd hf.1 hf.2).2 hw'
    have hal := ((measured2048 hN hR hctrl).cmpStackedAllowance_2048 hd hodd).2 hw'
    obtain ⟨s, a, p⟩ := cmpStackedMeasured2048_of T hT inst hN hℓ hR hctrl
      standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) hf (t1 := 38) (t5 := 38) hd' hc' hb0
      (fun j => (((measured2048 hN hR hctrl).roundCfg inst.a (instCoprime inst) _
        j).cmpStackedTerm_exact hd hodd hf.1 hf.2).2 hw')
    refine ⟨?_, a, by rw [p, e, workWidth_m53 hN]⟩
    have := mul_le_mul_of_nonneg_left hal hm0
    linarith

/-- **Stacked measured circuit at scan widths** (`standardPolicy2`, pools `(43008, 43007)`,
setting): success `≥ κ / (2 log(log₂ N + 1)) - 2 m 2^-73` / `- 2 m 2^-25`, peak `4399 + 558` /
`4205 + 358`. -/
theorem cmpStackedMeasured2048_standard (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ}
    (hℓ : Level2048 ℓ) {R : ReserveSizes} (hR : R.Ready) {ctrl : ℕ}
    (hctrl : ControlOutside inst.N ℓ R ctrl) (hx : 43009 ≤ R.data) (hz : 43008 ≤ R.work)
    {b0 : Model.qs.Basis} (hb0 : (measured2048 hN hR hctrl).CleanStart b0) :
    let hf := fit2048_standard hN hR (Nat.coprime_one_left inst.N) hctrl hodd hℓ hx hz
    (ℓ = Reference.m2048 →
      let C := (measured2048 hN hR hctrl).cmpStackedMeasured Balanced.defaultRule standardLowerer
        (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
        (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 43008 43007) hf.1 hf.2
        85 85 85 85 85 85 85 inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
      probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
          (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
          (2 ^ Nat.log2 (2 * inst.N ^ 2)) (C.eval (MState.init (Model.qs.ket b0)))
        ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) -
          2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * (1 / 2 ^ 73) ∧
      MLowGate.after C (measured2048 hN hR hctrl).base = (measured2048 hN hR hctrl).base ∧
      C.peakQubitsFor standardLowerer.policy.negation (measured2048 hN hR hctrl).base = 4399 + 558) ∧
    (ℓ = m53 →
      let C := (measured2048 hN hR hctrl).cmpStackedMeasured Balanced.defaultRule standardLowerer
        (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
        (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 43008 43007) hf.1 hf.2
        38 38 38 38 38 38 38 inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
      probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
          (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
          (2 ^ Nat.log2 (2 * inst.N ^ 2)) (C.eval (MState.init (Model.qs.ket b0)))
        ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) -
          2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * (1 / 2 ^ 25) ∧
      MLowGate.after C (measured2048 hN hR hctrl).base = (measured2048 hN hR hctrl).base ∧
      C.peakQubitsFor standardLowerer.policy.negation (measured2048 hN hR hctrl).base = 4205 + 358) := by
  intro hf
  obtain ⟨hd, hw, -⟩ := measured2048_widths hN hR hctrl
  have hm0 : (0 : ℝ) ≤ 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) := by positivity
  have hP : standardLowerer.policy.Admissible := standardPolicy_admissible 2 (by decide)
  refine ⟨fun e => ?_, fun e => ?_⟩
  · intro C
    have hw' : (measured2048 hN hR hctrl).work.width = 2347 := by rw [hw, e, workWidth_m2048 hN]
    obtain ⟨hd', hc'⟩ := ((measured2048 hN hR hctrl).stackedFits_standard hd hodd hf.1 hf.2).1 hw'
    have hal := ((measured2048 hN hR hctrl).cmpStackedAllowance_2048 hd hodd).1 hw'
    obtain ⟨s, a, p⟩ := cmpStackedMeasured2048_of T hT inst hN hℓ hR hctrl hP (PhaseProductLowerer.ofPolicyFacts standardPolicy2) hf (t1 := 85)
      (t5 := 85) hd' hc' hb0
      (fun j => (((measured2048 hN hR hctrl).roundCfg inst.a (instCoprime inst) _
        j).cmpStackedTerm_standard (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl) hd hodd
          hf.1 hf.2).1 hw')
    refine ⟨?_, a, by rw [p, e, workWidth_m2048 hN]⟩
    have := mul_le_mul_of_nonneg_left hal hm0
    linarith
  · intro C
    have hw' : (measured2048 hN hR hctrl).work.width = 2153 := by rw [hw, e, workWidth_m53 hN]
    obtain ⟨hd', hc'⟩ := ((measured2048 hN hR hctrl).stackedFits_standard hd hodd hf.1 hf.2).2 hw'
    have hal := ((measured2048 hN hR hctrl).cmpStackedAllowance_2048 hd hodd).2 hw'
    obtain ⟨s, a, p⟩ := cmpStackedMeasured2048_of T hT inst hN hℓ hR hctrl hP (PhaseProductLowerer.ofPolicyFacts standardPolicy2) hf (t1 := 38)
      (t5 := 38) hd' hc' hb0
      (fun j => (((measured2048 hN hR hctrl).roundCfg inst.a (instCoprime inst) _
        j).cmpStackedTerm_standard (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl) hd hodd
          hf.1 hf.2).2 hw')
    refine ⟨?_, a, by rw [p, e, workWidth_m53 hN]⟩
    have := mul_le_mul_of_nonneg_left hal hm0
    linarith

/-- **Stacked coherent circuit at 2048, any admissible policy with the fits**: success
`≥ κ / (2 log(log₂ N + 1)) - 2 xW · ledger`, return to the live set, peak
`xW + (2048 + w + 3) + max T0 (Rec.qftPeakOf F.peak.need xW)`. -/
theorem cmpStackedCoherent2048_of (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) {ℓ : ℕ} (hℓ : Level2048 ℓ)
    {R : ReserveSizes} (hR : R.Ready) {L : PhaseProductLowerer} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) {nx nz : ℕ}
    (hf : CorePools (ctx2048c ℓ hN hR) (canonicalPools (ctx2048c ℓ hN hR) nx nz) ∧
      CoreSitesFit L (ctx2048c ℓ hN hR) (canonicalPools (ctx2048c ℓ hN hR) nx nz))
    {t1 t2 t5 tW tD tA tL : ℕ}
    (hd : (coherent2048 ℓ hN hR).DataFit L (canonicalPools (ctx2048c ℓ hN hR) nx nz) t2)
    (hc : (coherent2048 ℓ hN hR).CmpFit L (canonicalPools (ctx2048c ℓ hN hR) nx nz) tW tD tA tL)
    (hq : L.GateWorkspaceOK (IQFT (x inst.N R))) {b0 : Model.qs.Basis}
    (hb0 : (coherent2048 ℓ hN hR).CoherentStart (x inst.N R) b0) {T0 : ℕ}
    (hT0 : ∀ e q (hq : q ∈ (x inst.N R).active.qubits),
      ((coherent2048 ℓ hN hR).stepCfg (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) e q
        hq).cmpStackedTerm Balanced.defaultRule L F (canonicalPools (ctx2048c ℓ hN hR) nx nz)
          t2 tW tD tA tL = T0) :
    let C := (coherent2048 ℓ hN hR).cmpStackedCoherent Balanced.defaultRule L
      (profile2048 hN hR _ _) (canonicalPools (ctx2048c ℓ hN hR) nx nz) hf.1 hf.2
      t1 t2 t5 tW tD tA tL (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) hq
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := (x inst.N R).active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize (x inst.N R).active)
        (evalC := LowerGateClass.evalL (qs := Model.qs)) (C := C) (ψ := Model.qs.ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) -
        2 * (xWidth inst.N : ℝ) * (coherent2048 ℓ hN hR).cmpStackedAllowance t1 t2 t5 tW tD tA tL ∧
    after C true (coherentLive2048 ℓ hN hR) = coherentLive2048 ℓ hN hR ∧
    C.peakQubitsFor L.policy.negation (coherentLive2048 ℓ hN hR) =
      xWidth inst.N + (2048 + workWidth inst.N ℓ + 3) + max T0 (Rec.qftPeakOf F.peak.need (xWidth inst.N)) := by
  intro C
  obtain ⟨hdw, hw, -⟩ := coherent2048_widths ℓ hN hR
  have hx0 := xWidth_pos hN (R := R)
  rw [x_width] at hx0
  have h := (coherent2048 ℓ hN hR).cmpStackedCoherent_peak Balanced.defaultRule hP F
    (profile2048 hN hR _ _) _ hf.1 hf.2 (t1 := t1) (t5 := t5) hd hc (coherentLayout2048 ℓ hN hR)
    inst.a (instCoprime inst) hq hT0
  rw [hdw, hw, x_width] at h
  simp only [hx0, ↓reduceIte] at h
  have hm : regSize (x inst.N R).active = Nat.log2 (2 * inst.N ^ 2) := x_width inst.N R
  have hn : regSize (coherent2048 ℓ hN hR).data.active = Nat.log2 (2 * inst.N) :=
    regSize_data_active inst.N R
  have hη : Reference.referencePrecision ℓ ≤ shorPrecision inst.N (x inst.N R).active := by
    rw [shorPrecision_eq_rounds, hm]
    exact referencePrecision_le_shorPrecisionRounds hN hℓ
  have hs := (coherent2048 ℓ hN hR).cmpStackedCoherent_success_at_shorPrecision Balanced.defaultRule
    T hT inst rfl (instCoprime inst) hP (profile2048 hN hR _ _) _ hf.1 hf.2 (t1 := t1) (t5 := t5) hd hc
    (coherent2048_leafCapacity ℓ hN hR) (coherentLayout2048 ℓ hN hR) hq hm hn hb0 hη
  have hxr : (regSize (x inst.N R).active : ℝ) = (xWidth inst.N : ℝ) := by
    exact_mod_cast x_width inst.N R
  rw [hxr] at hs
  exact ⟨hs, h.1, h.2⟩

/-- **Stacked coherent circuit at the board's width rule** (`standardPolicy2Exact`, pools
`(14336, 14335)`, cutoffs `85` / `38`): success `≥ κ / (2 log(log₂ N + 1)) - 2 xW 2^-73` /
`- 2 xW 2^-25`, peak `8884 / 8883` (`w = 2347`) and `8494 / 8493` (`w = 2153`). -/
theorem cmpStackedCoherent2048_exact (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ}
    (hℓ : Level2048 ℓ) {R : ReserveSizes} (hR : R.Ready) (hx : 14337 ≤ R.data)
    (hz : 14336 ≤ R.work) (hq : standardLowererExact.GateWorkspaceOK (IQFT (x inst.N R)))
    {b0 : Model.qs.Basis} (hb0 : (coherent2048 ℓ hN hR).CoherentStart (x inst.N R) b0) :
    let hf := fit2048_exact hN hR (Nat.coprime_one_left inst.N)
      (firstControl_outside (ℓ := ℓ) (one_lt_of_is2048Bit hN)) hodd hℓ hx hz
    (ℓ = Reference.m2048 →
      let C := (coherent2048 ℓ hN hR).cmpStackedCoherent Balanced.defaultRule standardLowererExact
        (profile2048 hN hR _ _) (canonicalPools (ctx2048c ℓ hN hR) 14336 14335) hf.1 hf.2
        85 85 85 85 85 85 85 (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) hq
      probability_of_success (qs := Model.qs) (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := (x inst.N R).active)
          (r := ord inst.a inst.N inst.coprime) (Q := ASize (x inst.N R).active)
          (evalC := LowerGateClass.evalL (qs := Model.qs)) (C := C) (ψ := Model.qs.ket b0)
        ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) - 2 * (xWidth inst.N : ℝ) * (1 / 2 ^ 73) ∧
      after C true (coherentLive2048 ℓ hN hR) = coherentLive2048 ℓ hN hR ∧
      (xWidth inst.N = 4096 →
        C.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8884) ∧
      (xWidth inst.N = 4095 →
        C.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8883)) ∧
    (ℓ = m53 →
      let C := (coherent2048 ℓ hN hR).cmpStackedCoherent Balanced.defaultRule standardLowererExact
        (profile2048 hN hR _ _) (canonicalPools (ctx2048c ℓ hN hR) 14336 14335) hf.1 hf.2
        38 38 38 38 38 38 38 (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) hq
      probability_of_success (qs := Model.qs) (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := (x inst.N R).active)
          (r := ord inst.a inst.N inst.coprime) (Q := ASize (x inst.N R).active)
          (evalC := LowerGateClass.evalL (qs := Model.qs)) (C := C) (ψ := Model.qs.ket b0)
        ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) - 2 * (xWidth inst.N : ℝ) * (1 / 2 ^ 25) ∧
      after C true (coherentLive2048 ℓ hN hR) = coherentLive2048 ℓ hN hR ∧
      (xWidth inst.N = 4096 →
        C.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8494) ∧
      (xWidth inst.N = 4095 →
        C.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8493)) := by
  intro hf
  obtain ⟨hd, hw, -⟩ := coherent2048_widths ℓ hN hR
  obtain ⟨q6, q5⟩ := exact_x_terms_facts
  have hm0 : (0 : ℝ) ≤ 2 * (xWidth inst.N : ℝ) := by positivity
  refine ⟨fun e => ?_, fun e => ?_⟩
  · intro C
    have hw' : (coherent2048 ℓ hN hR).work.width = 2347 := by rw [hw, e, workWidth_m2048 hN]
    obtain ⟨hd', hc'⟩ := ((coherent2048 ℓ hN hR).stackedFits_exact' hd hodd hf.1 hf.2).1 hw'
    have hal := ((coherent2048 ℓ hN hR).cmpStackedAllowance_2048 hd hodd).1 hw'
    obtain ⟨s, a, p⟩ := cmpStackedCoherent2048_of T hT inst hN hℓ hR standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact)
      hf (t1 := 85) (t5 := 85) hd' hc' hq hb0
      (fun e q hq => (((coherent2048 ℓ hN hR).stepCfg (coherentLayout2048 ℓ hN hR) inst.a
        (instCoprime inst) e q hq).cmpStackedTerm_exact hd hodd
        (ScratchFreeConfig.Pools.step (sf := coherent2048 ℓ hN hR) hf.1 (coherentLayout2048 ℓ hN hR)
          hq) hf.2).1 hw')
    refine ⟨?_, a, fun h4 => ?_, fun h3 => ?_⟩
    · have := mul_le_mul_of_nonneg_left hal hm0
      linarith
    · rw [p, e, workWidth_m2048 hN, h4, q6]
      rfl
    · rw [p, e, workWidth_m2048 hN, h3, q5]
      rfl
  · intro C
    have hw' : (coherent2048 ℓ hN hR).work.width = 2153 := by rw [hw, e, workWidth_m53 hN]
    obtain ⟨hd', hc'⟩ := ((coherent2048 ℓ hN hR).stackedFits_exact' hd hodd hf.1 hf.2).2 hw'
    have hal := ((coherent2048 ℓ hN hR).cmpStackedAllowance_2048 hd hodd).2 hw'
    obtain ⟨s, a, p⟩ := cmpStackedCoherent2048_of T hT inst hN hℓ hR standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact)
      hf (t1 := 38) (t5 := 38) hd' hc' hq hb0
      (fun e q hq => (((coherent2048 ℓ hN hR).stepCfg (coherentLayout2048 ℓ hN hR) inst.a
        (instCoprime inst) e q hq).cmpStackedTerm_exact hd hodd
        (ScratchFreeConfig.Pools.step (sf := coherent2048 ℓ hN hR) hf.1 (coherentLayout2048 ℓ hN hR)
          hq) hf.2).2 hw')
    refine ⟨?_, a, fun h4 => ?_, fun h3 => ?_⟩
    · have := mul_le_mul_of_nonneg_left hal hm0
      linarith
    · rw [p, e, workWidth_m53 hN, h4, q6]
      rfl
    · rw [p, e, workWidth_m53 hN, h3, q5]
      rfl

end Stacked2048

/-! ## The board's route on ForShor's exact-width reference layout (no premise)

ForShor's layout `allocateReferenceLayout standardLowererExact inst ℓ` holds the exact-width pools
(`referenceReserves_exact`) and the exponent QFT reserve, so the board statements need no premise
beyond the instance, its oddness, the level and the clean start. -/

/-- **The board's measured route (`--balanced`, exact widths) on ForShor's layout**: success
`≥ κ / (2 log(log₂ N + 1))` and peak `4789` (`w = 2347`) / `4399` (`w = 2153`). -/
theorem balancedMeasured_board_2048 (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ}
    (hℓ : Level2048 ℓ) {b0 : Model.qs.Basis} :
    let R := referenceReserves standardLowererExact inst ℓ
    let hR := referenceReserves_ready standardLowererExact inst ℓ
    let hctrl : ControlOutside inst.N ℓ R (refControl standardPolicy2Exact inst ℓ) :=
      firstControl_outside (one_lt_inst inst)
    let hs := referenceReserves_exact inst hN hℓ
    let hf := fit2048_exact hN hR (Nat.coprime_one_left inst.N) hctrl hodd hℓ hs.1 hs.2
    let C := (measured2048 hN hR hctrl).balancedMeasured Balanced.defaultRule standardLowererExact
      (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
      (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 14336 14335) hf.1 hf.2 inst.a
      (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
    (measured2048 hN hR hctrl).CleanStart b0 →
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2)) (C.eval (MState.init (Model.qs.ket b0)))
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) ∧
    MLowGate.after C (measured2048 hN hR hctrl).base = (measured2048 hN hR hctrl).base ∧
    (ℓ = Reference.m2048 →
      C.peakQubitsFor standardLowererExact.policy.negation (measured2048 hN hR hctrl).base = 4789) ∧
    (ℓ = m53 →
      C.peakQubitsFor standardLowererExact.policy.negation (measured2048 hN hR hctrl).base = 4399) := by
  intro R hR hctrl hs hf C hb0
  exact balancedMeasured2048_exact T hT inst hN hodd hℓ hR hctrl hs.1 hs.2 hb0

/-- **The board's coherent route (exact widths) on ForShor's layout**: success
`≥ κ / (2 log(log₂ N + 1))` and peak `8884 / 8883` (`w = 2347`, `xW = 4096 / 4095`),
`8494 / 8493` (`w = 2153`). -/
theorem balancedCoherent_board_2048 (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ}
    (hℓ : Level2048 ℓ) {b0 : Model.qs.Basis} :
    let R := referenceReserves standardLowererExact inst ℓ
    let hR := referenceReserves_ready standardLowererExact inst ℓ
    let hs := referenceReserves_exact inst hN hℓ
    let hq : standardLowererExact.GateWorkspaceOK (IQFT (x inst.N R)) :=
      (Reference.reference_gateWorkspaceOK standardPolicy2Exact inst ℓ).2.2.2
    let hf := fit2048_exact hN hR (Nat.coprime_one_left inst.N)
      (firstControl_outside (ℓ := ℓ) (one_lt_of_is2048Bit hN)) hodd hℓ hs.1 hs.2
    let C := (coherent2048 ℓ hN hR).balancedCoherent Balanced.defaultRule standardLowererExact
      (profile2048 hN hR _ _) (canonicalPools (ctx2048c ℓ hN hR) 14336 14335) hf.1 hf.2
      (coherentLayout2048 ℓ hN hR) inst.a (instCoprime inst) hq
    (coherent2048 ℓ hN hR).CoherentStart (x inst.N R) b0 →
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := (x inst.N R).active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize (x inst.N R).active)
        (evalC := LowerGateClass.evalL (qs := Model.qs)) (C := C) (ψ := Model.qs.ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) ∧
    after C true (coherentLive2048 ℓ hN hR) = coherentLive2048 ℓ hN hR ∧
    (ℓ = Reference.m2048 →
      (xWidth inst.N = 4096 →
        C.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8884) ∧
      (xWidth inst.N = 4095 →
        C.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8883)) ∧
    (ℓ = m53 →
      (xWidth inst.N = 4096 →
        C.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8494) ∧
      (xWidth inst.N = 4095 →
        C.peakQubitsFor standardLowererExact.policy.negation (coherentLive2048 ℓ hN hR) = 8493)) := by
  intro R hR hs hq hf C hb0
  exact balancedCoherent2048_exact T hT inst hN hodd hℓ hR hs.1 hs.2 hq hb0

#print axioms cmpStackedMeasured2048_of
#print axioms cmpStackedMeasured2048_exact
#print axioms cmpStackedMeasured2048_standard
#print axioms cmpStackedCoherent2048_of
#print axioms cmpStackedCoherent2048_exact
#print axioms balancedMeasured_board_2048
#print axioms balancedCoherent_board_2048

/-! ## Summary at the board's width rule: success, peak and the static layout

On the least scratch-free layout (`StaticLayout.sfConfig` at `minReserves`, exact widths: data
reserve `14337`, work reserve `14336`, i.e. the pools `(14336, 14335)` plus the carry bit and the
Step-4 helper; coherent exponent region with ForShor's QFT reserve under `standardLowererExact`),
the balanced circuit's success bound, its peak and the static allocation, every odd 2048-bit `N`,
both levels. -/

section Static
open StaticLayout

/-- The least scratch-free measured layout for `L`: the recycled control at qubit `0`, the data
and work blocks with the least reserves, the flag (template multiplier `1`). -/
noncomputable abbrev sfMeasuredMin (L : PhaseProductLowerer) (N ℓ : ℕ) (hN : 1 < N) :
    ScratchFreeConfig (Reference.referencePrecision ℓ) :=
  sfConfig N ℓ 1 (minReserves L N ℓ 0) hN (minReserves_data L N ℓ 0) (minReserves_work L N ℓ 0) 1
    (Nat.coprime_one_left N) 0 (by omega)

/-- The least scratch-free coherent layout for `L`: the exponent register with ForShor's QFT
reserve under `L`, then data, work, flag (template control `x_0`, multiplier `1`). -/
noncomputable abbrev sfCoherentMin (L : PhaseProductLowerer) (N ℓ : ℕ) (hN : 1 < N) :
    ScratchFreeConfig (Reference.referencePrecision ℓ) :=
  sfConfig N ℓ (xWidth N) (minReserves L N ℓ (coherentXReserve L N)) hN
    (minReserves_data L N ℓ _) (minReserves_work L N ℓ _) 1 (Nat.coprime_one_left N) 0
    (by have := one_le_xWidth hN; omega)

/-- Its exponent register. -/
abbrev sfXMin (L : PhaseProductLowerer) (N ℓ : ℕ) : ExtReg :=
  sfX (xWidth N) (minReserves L N ℓ (coherentXReserve L N))

theorem sfCoherentMin_layout (L : PhaseProductLowerer) (N ℓ : ℕ) (hN : 1 < N) :
    (sfCoherentMin L N ℓ hN).CoherentLayout (sfXMin L N ℓ) := by
  refine ⟨?_, ?_, ?_⟩
  · show ExtReg.OwnedDisjoint (sfX (xWidth N) (minReserves L N ℓ (coherentXReserve L N)))
      (sfData N (xWidth N) (minReserves L N ℓ (coherentXReserve L N)))
    rw [ExtReg.OwnedDisjoint, List.disjoint_left]
    intro q h1 h2
    rw [sfX, mem_block_iff] at h1
    rw [sfData, mem_block_iff] at h2
    unfold sfDataStart at h2
    omega
  · show ExtReg.OwnedDisjoint (sfX (xWidth N) (minReserves L N ℓ (coherentXReserve L N)))
      (sfWork N ℓ (xWidth N) (minReserves L N ℓ (coherentXReserve L N)))
    rw [ExtReg.OwnedDisjoint, List.disjoint_left]
    intro q h1 h2
    rw [sfX, mem_block_iff] at h1
    rw [sfWork, mem_block_iff] at h2
    unfold sfWorkStart sfDataStart at h2
    omega
  · show sfFlag N ℓ (xWidth N) (minReserves L N ℓ (coherentXReserve L N)) ∉
      (sfX (xWidth N) (minReserves L N ℓ (coherentXReserve L N))).ownedQubits
    intro h
    rw [sfX, mem_block_iff] at h
    unfold sfFlag sfWorkStart sfDataStart at h
    omega

/-- **The least reserves at exact widths**: data `14337`, work `14336`, both levels, every odd
2048-bit modulus. -/
theorem minReserves_exact_2048 {N : ℕ} (hN : Is2048Bit N) (hodd : N % 2 = 1) {ℓ : ℕ}
    (hℓ : Level2048 ℓ) (rx : ℕ) : minReserves standardLowererExact N ℓ rx = ⟨rx, 14337, 14336⟩ := by
  have h : poolNeed standardLowererExact (coreWidths N ℓ) = (14336, 14335) := by
    rw [coreWidths_2048 hN hodd]
    rcases workWidth_level hN hℓ with h | h <;> rw [h]
    · exact poolNeed_exact_2048.1
    · exact poolNeed_exact_2048.2
  rw [minReserves, h]
  rfl

/-- **The coherent exponent region at exact widths**: `xW + Rx = 16384` (ForShor's QFT reserve
under `standardLowererExact`: `12288` at `xW = 4096`, `12289` at `xW = 4095`). -/
theorem coherentX_exact {N : ℕ} (hN : Is2048Bit N) :
    xWidth N + coherentXReserve standardLowererExact N = 16384 := by
  have hn : standardLowererExact.need = Policy.reserveNeed standardPolicy2Exact := rfl
  rw [coherentXReserve, qftReserveNeed_eq_L, hn, ← reserveBudgetD_eq]
  rcases xWidth_2048 hN with h | h <;> rw [h] <;> decide +kernel

/-- **Balanced measured route at exact widths, summary** (the least scratch-free measured layout
for `standardLowererExact`): reserves `(0, 14337, 14336)`, static total `33070` (`w = 2347`) /
`32876` (`w = 2153`), the premises hold there and nowhere smaller in the family; on every pool
choice meeting them the balanced measured circuit succeeds with probability
`≥ κ / (2 log(log₂ N + 1))`, returns to its base and peaks at `4789` / `4399`. -/
theorem balancedMeasured_summary_2048 (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ}
    (hℓ : Level2048 ℓ) :
    let sf := sfMeasuredMin standardLowererExact inst.N ℓ (one_lt_of_is2048Bit hN)
    minReserves standardLowererExact inst.N ℓ 0 = ⟨0, 14337, 14336⟩ ∧
    (ℓ = Reference.m2048 →
      (sfAllocation inst.N ℓ 1 (minReserves standardLowererExact inst.N ℓ 0)).card = 33070) ∧
    (ℓ = m53 →
      (sfAllocation inst.N ℓ 1 (minReserves standardLowererExact inst.N ℓ 0)).card = 32876) ∧
    ((∃ pl, sf.Pools pl ∧ sf.SitesFit standardLowererExact pl) ∧ sf.LeafCapacity) ∧
    (∀ (R : SFReserves) (hd : 2 ≤ R.data) (hw : 1 ≤ R.work) (hctrl' : 0 < 1 + R.x), R.x = 0 →
      ((∃ pl, (sfConfig inst.N ℓ 1 R (one_lt_of_is2048Bit hN) hd hw 1 (Nat.coprime_one_left inst.N)
            0 hctrl').Pools pl ∧
          (sfConfig inst.N ℓ 1 R (one_lt_of_is2048Bit hN) hd hw 1 (Nat.coprime_one_left inst.N)
            0 hctrl').SitesFit standardLowererExact pl) ∧
        (sfConfig inst.N ℓ 1 R (one_lt_of_is2048Bit hN) hd hw 1 (Nat.coprime_one_left inst.N)
          0 hctrl').LeafCapacity) →
      (sfAllocation inst.N ℓ 1 (minReserves standardLowererExact inst.N ℓ 0)).card ≤
        (sfAllocation inst.N ℓ 1 R).card) ∧
    ∀ (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit standardLowererExact pl),
      let C := sf.balancedMeasured Balanced.defaultRule standardLowererExact sfConfig_profile pl hpl
        hfit inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
      (∀ b0 : Model.qs.Basis, sf.CleanStart b0 →
        probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
            (2 ^ Nat.log2 (2 * inst.N ^ 2)) (C.eval (MState.init (Model.qs.ket b0)))
          ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1))) ∧
      MLowGate.after C sf.base = sf.base ∧
      (ℓ = Reference.m2048 → C.peakQubitsFor standardLowererExact.policy.negation sf.base = 4789) ∧
      (ℓ = m53 → C.peakQubitsFor standardLowererExact.policy.negation sf.base = 4399) := by
  intro sf
  have hN1 := one_lt_of_is2048Bit hN
  have hctrl : (0 : ℕ) < 1 + 0 := by omega
  have sm := static_minimal standardLowererExact hN1 ℓ 1 0 (Nat.coprime_one_left inst.N) hctrl
  have hmin := minReserves_exact_2048 hN hodd hℓ 0
  have hd : sf.data.width = 2048 := by
    show (sfData inst.N 1 (minReserves standardLowererExact inst.N ℓ 0)).width = 2048
    rw [sfData, block_width, dataWidth_2048 hN]
  have hw : sf.work.width = workWidth inst.N ℓ := by
    show (sfWork inst.N ℓ 1 (minReserves standardLowererExact inst.N ℓ 0)).width = _
    rw [sfWork, block_width]
  refine ⟨hmin, fun e => ?_, fun e => ?_, sm.1, fun R hd' hw' hctrl' hx h => ?_, ?_⟩
  · rw [card_sfAllocation, hmin, dataWidth_2048 hN, e, workWidth_m2048 hN]
    rfl
  · rw [card_sfAllocation, hmin, dataWidth_2048 hN, e, workWidth_m53 hN]
    rfl
  · rw [sm.2.1]
    exact sm.2.2 R hd' hw' hctrl' hx h
  · intro pl hpl hfit C
    have hTe := fun j => ((sf.roundCfg inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
      j).balancedTerm_exact hd hodd hpl hfit)
    have hpk : ∀ {T0 : ℕ}, (∀ j, (sf.roundCfg inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
        j).balancedTerm Balanced.defaultRule standardLowererExact (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) pl = T0) →
        MLowGate.after C sf.base = sf.base ∧
          C.peakQubitsFor standardLowererExact.policy.negation sf.base = 2048 + workWidth inst.N ℓ + 4 + T0 := by
      intro T0 hT0
      have h := sf.balancedMeasured_peak Balanced.defaultRule standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact)
        sfConfig_profile pl hpl hfit inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2)) hT0
      rw [hd, hw] at h
      simp only [rounds_ne_zero_2048 hN, ↓reduceIte] at h
      exact h
    refine ⟨fun b0 hb0 => ?_, ?_, fun e => ?_, fun e => ?_⟩
    · exact sf.balancedMeasured_success_at_shorPrecision Balanced.defaultRule T hT inst rfl
        (instCoprime inst) standardPolicy2Exact_admissible sfConfig_profile pl hpl hfit sm.1.2 hb0
        (referencePrecision_le_shorPrecisionRounds hN hℓ)
    · rcases workWidth_level hN hℓ with h | h
      · exact (hpk fun j => (hTe j).1 (hw.trans h)).1
      · exact (hpk fun j => (hTe j).2 (hw.trans h)).1
    · have hw' : sf.work.width = 2347 := by rw [hw, e, workWidth_m2048 hN]
      rw [(hpk fun j => (hTe j).1 hw').2, e, workWidth_m2048 hN]
    · have hw' : sf.work.width = 2153 := by rw [hw, e, workWidth_m53 hN]
      rw [(hpk fun j => (hTe j).2 hw').2, e, workWidth_m53 hN]

/-- **Balanced coherent route at exact widths, summary** (the least scratch-free coherent layout
for `standardLowererExact`): reserves `(Rx, 14337, 14336)` with `xW + Rx = 16384`, static total
`49453` (`w = 2347`) / `49259` (`w = 2153`), the premises hold there and nowhere smaller in the
family; on every pool choice meeting them the balanced coherent circuit succeeds with probability
`≥ κ / (2 log(log₂ N + 1))`, returns to its live set and peaks at `8884 / 8883` (`w = 2347`,
`xW = 4096 / 4095`) and `8494 / 8493` (`w = 2153`). -/
theorem balancedCoherent_summary_2048 (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ}
    (hℓ : Level2048 ℓ) :
    let sf := sfCoherentMin standardLowererExact inst.N ℓ (one_lt_of_is2048Bit hN)
    let xr := sfXMin standardLowererExact inst.N ℓ
    let rx := coherentXReserve standardLowererExact inst.N
    minReserves standardLowererExact inst.N ℓ rx = ⟨rx, 14337, 14336⟩ ∧
    xWidth inst.N + rx = 16384 ∧
    (ℓ = Reference.m2048 →
      (sfAllocation inst.N ℓ (xWidth inst.N) (minReserves standardLowererExact inst.N ℓ rx)).card =
        49453) ∧
    (ℓ = m53 →
      (sfAllocation inst.N ℓ (xWidth inst.N) (minReserves standardLowererExact inst.N ℓ rx)).card =
        49259) ∧
    ((∃ pl, sf.Pools pl ∧ sf.SitesFit standardLowererExact pl) ∧ sf.LeafCapacity) ∧
    Policy.QFTReserveOK standardPolicy2Exact xr ∧
    (∀ (R : SFReserves) (hd : 2 ≤ R.data) (hw : 1 ≤ R.work) (hctrl' : 0 < xWidth inst.N + R.x),
      R.x = rx →
      ((∃ pl, (sfConfig inst.N ℓ (xWidth inst.N) R (one_lt_of_is2048Bit hN) hd hw 1
            (Nat.coprime_one_left inst.N) 0 hctrl').Pools pl ∧
          (sfConfig inst.N ℓ (xWidth inst.N) R (one_lt_of_is2048Bit hN) hd hw 1
            (Nat.coprime_one_left inst.N) 0 hctrl').SitesFit standardLowererExact pl) ∧
        (sfConfig inst.N ℓ (xWidth inst.N) R (one_lt_of_is2048Bit hN) hd hw 1
          (Nat.coprime_one_left inst.N) 0 hctrl').LeafCapacity) →
      (sfAllocation inst.N ℓ (xWidth inst.N) (minReserves standardLowererExact inst.N ℓ rx)).card ≤
        (sfAllocation inst.N ℓ (xWidth inst.N) R).card) ∧
    ∀ (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit standardLowererExact pl),
      let C := sf.balancedCoherent Balanced.defaultRule standardLowererExact sfConfig_profile pl hpl
        hfit (sfCoherentMin_layout standardLowererExact inst.N ℓ (one_lt_of_is2048Bit hN)) inst.a
        (instCoprime inst) (coherent_xReserveOK standardLowererExact inst.N ℓ)
      (∀ b0 : Model.qs.Basis, sf.CoherentStart xr b0 →
        probability_of_success (qs := Model.qs) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := xr.active)
            (r := ord inst.a inst.N inst.coprime) (Q := ASize xr.active)
            (evalC := LowerGateClass.evalL (qs := Model.qs)) (C := C) (ψ := Model.qs.ket b0)
          ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1))) ∧
      after C true (sf.coherentLive xr) = sf.coherentLive xr ∧
      (ℓ = Reference.m2048 →
        (xWidth inst.N = 4096 →
          C.peakQubitsFor standardLowererExact.policy.negation (sf.coherentLive xr) = 8884) ∧
        (xWidth inst.N = 4095 →
          C.peakQubitsFor standardLowererExact.policy.negation (sf.coherentLive xr) = 8883)) ∧
      (ℓ = m53 →
        (xWidth inst.N = 4096 →
          C.peakQubitsFor standardLowererExact.policy.negation (sf.coherentLive xr) = 8494) ∧
        (xWidth inst.N = 4095 →
          C.peakQubitsFor standardLowererExact.policy.negation (sf.coherentLive xr) = 8493)) := by
  intro sf xr rx
  have hN1 := one_lt_of_is2048Bit hN
  have hctrl : (0 : ℕ) < xWidth inst.N + rx := by have := one_le_xWidth hN1; omega
  have sm := static_minimal standardLowererExact hN1 ℓ (xWidth inst.N) rx (Nat.coprime_one_left inst.N)
    hctrl
  have hmin := minReserves_exact_2048 hN hodd hℓ rx
  have hX := coherentX_exact hN
  have hd : sf.data.width = 2048 := by
    show (sfData inst.N (xWidth inst.N) (minReserves standardLowererExact inst.N ℓ rx)).width = 2048
    rw [sfData, block_width, dataWidth_2048 hN]
  have hw : sf.work.width = workWidth inst.N ℓ := by
    show (sfWork inst.N ℓ (xWidth inst.N) (minReserves standardLowererExact inst.N ℓ rx)).width = _
    rw [sfWork, block_width]
  have hxw : xr.width = xWidth inst.N := by
    show (sfX (xWidth inst.N) (minReserves standardLowererExact inst.N ℓ rx)).width = _
    rw [sfX, block_width]
  have hx := sfCoherentMin_layout standardLowererExact inst.N ℓ hN1
  refine ⟨hmin, hX, fun e => ?_, fun e => ?_, sm.1, coherent_xReserveOK standardLowererExact inst.N ℓ,
    fun R hd' hw' hctrl' hrx h => ?_, ?_⟩
  · rw [card_sfAllocation, hmin, dataWidth_2048 hN, e, workWidth_m2048 hN]
    dsimp only
    omega
  · rw [card_sfAllocation, hmin, dataWidth_2048 hN, e, workWidth_m53 hN]
    dsimp only
    omega
  · rw [sm.2.1]
    exact sm.2.2 R hd' hw' hctrl' hrx h
  · intro pl hpl hfit C
    have hTe := fun e q (hq : q ∈ xr.active.qubits) =>
      ((sf.stepCfg hx inst.a (instCoprime inst) e q hq).balancedTerm_exact hd hodd
        (ScratchFreeConfig.Pools.step (sf := sf) hpl hx hq) hfit)
    have hx0 : 0 < xWidth inst.N := one_le_xWidth hN1
    have hpk : ∀ {T0 : ℕ}, (∀ e q (hq : q ∈ xr.active.qubits),
        (sf.stepCfg hx inst.a (instCoprime inst) e q hq).balancedTerm Balanced.defaultRule
          standardLowererExact (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact) pl = T0) →
        after C true (sf.coherentLive xr) = sf.coherentLive xr ∧
          C.peakQubitsFor standardLowererExact.policy.negation (sf.coherentLive xr) =
            xWidth inst.N + (2048 + workWidth inst.N ℓ + 3) +
              max T0 (Rec.qftPeak standardPolicy2Exact (xWidth inst.N)) := by
      intro T0 hT0
      have h := sf.balancedCoherent_peak Balanced.defaultRule standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact)
        sfConfig_profile pl hpl hfit hx inst.a (instCoprime inst)
        (coherent_xReserveOK standardLowererExact inst.N ℓ) hT0
      rw [hd, hw, hxw] at h
      simp only [hx0, ↓reduceIte] at h
      exact h
    obtain ⟨-, -, -, -, -, q6, q5⟩ := exact_terms
    have hm : regSize xr.active = Nat.log2 (2 * inst.N ^ 2) := by
      show regSize (sfX (xWidth inst.N) (minReserves standardLowererExact inst.N ℓ rx)).active = _
      rw [sfX, regSize_block_active]
      rfl
    have hn : regSize sf.data.active = Nat.log2 (2 * inst.N) := by
      show regSize (sfData inst.N (xWidth inst.N) (minReserves standardLowererExact inst.N ℓ rx)).active
        = _
      rw [sfData, regSize_block_active]
      rfl
    refine ⟨fun b0 hb0 => ?_, ?_, fun e => ⟨fun h4 => ?_, fun h3 => ?_⟩,
      fun e => ⟨fun h4 => ?_, fun h3 => ?_⟩⟩
    · have hη : Reference.referencePrecision ℓ ≤ shorPrecision inst.N xr.active := by
        rw [shorPrecision_eq_rounds, hm]
        exact referencePrecision_le_shorPrecisionRounds hN hℓ
      exact sf.balancedCoherent_success_at_shorPrecision Balanced.defaultRule T hT inst rfl
        (instCoprime inst) standardPolicy2Exact_admissible sfConfig_profile pl hpl hfit sm.1.2 hx
        (coherent_xReserveOK standardLowererExact inst.N ℓ) hm hn hb0 hη
    · rcases workWidth_level hN hℓ with h | h
      · exact (hpk fun e q hq => (hTe e q hq).1 (hw.trans h)).1
      · exact (hpk fun e q hq => (hTe e q hq).2 (hw.trans h)).1
    · have hw' : sf.work.width = 2347 := by rw [hw, e, workWidth_m2048 hN]
      rw [(hpk fun e q hq => (hTe e q hq).1 hw').2, e, workWidth_m2048 hN, h4, q6]
      rfl
    · have hw' : sf.work.width = 2347 := by rw [hw, e, workWidth_m2048 hN]
      rw [(hpk fun e q hq => (hTe e q hq).1 hw').2, e, workWidth_m2048 hN, h3, q5]
      rfl
    · have hw' : sf.work.width = 2153 := by rw [hw, e, workWidth_m53 hN]
      rw [(hpk fun e q hq => (hTe e q hq).2 hw').2, e, workWidth_m53 hN, h4, q6]
      rfl
    · have hw' : sf.work.width = 2153 := by rw [hw, e, workWidth_m53 hN]
      rw [(hpk fun e q hq => (hTe e q hq).2 hw').2, e, workWidth_m53 hN, h3, q5]
      rfl

/-- **The fully stacked core on the same least layout** (measured readout, exact widths): the
stacked premises follow from the core's fit, and on every pool choice meeting the premises the
stacked measured circuit (cutoffs `85` at `w = 2347`, `38` at `w = 2153`) succeeds with probability
`≥ κ / (2 log(log₂ N + 1)) - 2 m 2^-73` / `- 2 m 2^-25` and peaks at `4789` / `4399`. The static
layout is `balancedMeasured_summary_2048`'s. -/
theorem cmpStackedMeasured_summary_2048 (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ}
    (hℓ : Level2048 ℓ) :
    let sf := sfMeasuredMin standardLowererExact inst.N ℓ (one_lt_of_is2048Bit hN)
    ∀ (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit standardLowererExact pl),
      (ℓ = Reference.m2048 →
        let C := sf.cmpStackedMeasured Balanced.defaultRule standardLowererExact sfConfig_profile pl
          hpl hfit 85 85 85 85 85 85 85 inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
        (∀ b0 : Model.qs.Basis, sf.CleanStart b0 →
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
              (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
              (2 ^ Nat.log2 (2 * inst.N ^ 2)) (C.eval (MState.init (Model.qs.ket b0)))
            ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) -
              2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * (1 / 2 ^ 73)) ∧
        MLowGate.after C sf.base = sf.base ∧
        C.peakQubitsFor standardLowererExact.policy.negation sf.base = 4789) ∧
      (ℓ = m53 →
        let C := sf.cmpStackedMeasured Balanced.defaultRule standardLowererExact sfConfig_profile pl
          hpl hfit 38 38 38 38 38 38 38 inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
        (∀ b0 : Model.qs.Basis, sf.CleanStart b0 →
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
              (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
              (2 ^ Nat.log2 (2 * inst.N ^ 2)) (C.eval (MState.init (Model.qs.ket b0)))
            ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) -
              2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * (1 / 2 ^ 25)) ∧
        MLowGate.after C sf.base = sf.base ∧
        C.peakQubitsFor standardLowererExact.policy.negation sf.base = 4399) := by
  intro sf pl hpl hfit
  have hN1 := one_lt_of_is2048Bit hN
  have hctrl : (0 : ℕ) < 1 + 0 := by omega
  have sm := static_minimal standardLowererExact hN1 ℓ 1 0 (Nat.coprime_one_left inst.N) hctrl
  have hd : sf.data.width = 2048 := by
    show (sfData inst.N 1 (minReserves standardLowererExact inst.N ℓ 0)).width = 2048
    rw [sfData, block_width, dataWidth_2048 hN]
  have hw : sf.work.width = workWidth inst.N ℓ := by
    show (sfWork inst.N ℓ 1 (minReserves standardLowererExact inst.N ℓ 0)).width = _
    rw [sfWork, block_width]
  have hm0 : (0 : ℝ) ≤ 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) := by positivity
  have hη := referencePrecision_le_shorPrecisionRounds hN hℓ
  refine ⟨fun e => ?_, fun e => ?_⟩
  · intro C
    have hw' : sf.work.width = 2347 := by rw [hw, e, workWidth_m2048 hN]
    obtain ⟨hd', hc'⟩ := (sf.stackedFits_exact' hd hodd hpl hfit).1 hw'
    have hal := (sf.cmpStackedAllowance_2048 hd hodd).1 hw'
    have h := sf.cmpStackedMeasured_peak Balanced.defaultRule standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact)
      sfConfig_profile pl hpl hfit (t1 := 85) (t5 := 85) hd' hc' inst.a (instCoprime inst)
      (Nat.log2 (2 * inst.N ^ 2))
      (fun j => ((sf.roundCfg inst.a (instCoprime inst) _ j).cmpStackedTerm_exact hd hodd hpl
        hfit).1 hw')
    rw [hd, hw'] at h
    simp only [rounds_ne_zero_2048 hN, ↓reduceIte] at h
    refine ⟨fun b0 hb0 => ?_, h.1, h.2⟩
    have hs := sf.cmpStackedMeasured_success_at_shorPrecision Balanced.defaultRule T hT inst rfl
      (instCoprime inst) standardPolicy2Exact_admissible sfConfig_profile pl hpl hfit (t1 := 85)
      (t5 := 85) hd' hc' sm.1.2 hb0 hη
    have := mul_le_mul_of_nonneg_left hal hm0
    linarith
  · intro C
    have hw' : sf.work.width = 2153 := by rw [hw, e, workWidth_m53 hN]
    obtain ⟨hd', hc'⟩ := (sf.stackedFits_exact' hd hodd hpl hfit).2 hw'
    have hal := (sf.cmpStackedAllowance_2048 hd hodd).2 hw'
    have h := sf.cmpStackedMeasured_peak Balanced.defaultRule standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact)
      sfConfig_profile pl hpl hfit (t1 := 38) (t5 := 38) hd' hc' inst.a (instCoprime inst)
      (Nat.log2 (2 * inst.N ^ 2))
      (fun j => ((sf.roundCfg inst.a (instCoprime inst) _ j).cmpStackedTerm_exact hd hodd hpl
        hfit).2 hw')
    rw [hd, hw'] at h
    simp only [rounds_ne_zero_2048 hN, ↓reduceIte] at h
    refine ⟨fun b0 hb0 => ?_, h.1, h.2⟩
    have hs := sf.cmpStackedMeasured_success_at_shorPrecision Balanced.defaultRule T hT inst rfl
      (instCoprime inst) standardPolicy2Exact_admissible sfConfig_profile pl hpl hfit (t1 := 38)
      (t5 := 38) hd' hc' sm.1.2 hb0 hη
    have := mul_le_mul_of_nonneg_left hal hm0
    linarith

/-- **The fully stacked core on the same least coherent layout** (exact widths): success
`≥ κ / (2 log(log₂ N + 1)) - 2 xW 2^-73` / `- 2 xW 2^-25`, peak `8884 / 8883` (`w = 2347`) and
`8494 / 8493` (`w = 2153`). The static layout is `balancedCoherent_summary_2048`'s. -/
theorem cmpStackedCoherent_summary_2048 (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ}
    (hℓ : Level2048 ℓ) :
    let sf := sfCoherentMin standardLowererExact inst.N ℓ (one_lt_of_is2048Bit hN)
    let xr := sfXMin standardLowererExact inst.N ℓ
    ∀ (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit standardLowererExact pl),
      (ℓ = Reference.m2048 →
        let C := sf.cmpStackedCoherent Balanced.defaultRule standardLowererExact sfConfig_profile pl
          hpl hfit 85 85 85 85 85 85 85
          (sfCoherentMin_layout standardLowererExact inst.N ℓ (one_lt_of_is2048Bit hN)) inst.a
          (instCoprime inst) (coherent_xReserveOK standardLowererExact inst.N ℓ)
        (∀ b0 : Model.qs.Basis, sf.CoherentStart xr b0 →
          probability_of_success (qs := Model.qs) (T := T)
              (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := xr.active)
              (r := ord inst.a inst.N inst.coprime) (Q := ASize xr.active)
              (evalC := LowerGateClass.evalL (qs := Model.qs)) (C := C) (ψ := Model.qs.ket b0)
            ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) -
              2 * (xWidth inst.N : ℝ) * (1 / 2 ^ 73)) ∧
        after C true (sf.coherentLive xr) = sf.coherentLive xr ∧
        (xWidth inst.N = 4096 →
          C.peakQubitsFor standardLowererExact.policy.negation (sf.coherentLive xr) = 8884) ∧
        (xWidth inst.N = 4095 →
          C.peakQubitsFor standardLowererExact.policy.negation (sf.coherentLive xr) = 8883)) ∧
      (ℓ = m53 →
        let C := sf.cmpStackedCoherent Balanced.defaultRule standardLowererExact sfConfig_profile pl
          hpl hfit 38 38 38 38 38 38 38
          (sfCoherentMin_layout standardLowererExact inst.N ℓ (one_lt_of_is2048Bit hN)) inst.a
          (instCoprime inst) (coherent_xReserveOK standardLowererExact inst.N ℓ)
        (∀ b0 : Model.qs.Basis, sf.CoherentStart xr b0 →
          probability_of_success (qs := Model.qs) (T := T)
              (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := xr.active)
              (r := ord inst.a inst.N inst.coprime) (Q := ASize xr.active)
              (evalC := LowerGateClass.evalL (qs := Model.qs)) (C := C) (ψ := Model.qs.ket b0)
            ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) -
              2 * (xWidth inst.N : ℝ) * (1 / 2 ^ 25)) ∧
        after C true (sf.coherentLive xr) = sf.coherentLive xr ∧
        (xWidth inst.N = 4096 →
          C.peakQubitsFor standardLowererExact.policy.negation (sf.coherentLive xr) = 8494) ∧
        (xWidth inst.N = 4095 →
          C.peakQubitsFor standardLowererExact.policy.negation (sf.coherentLive xr) = 8493)) := by
  intro sf xr pl hpl hfit
  have hN1 := one_lt_of_is2048Bit hN
  have hctrl : (0 : ℕ) < xWidth inst.N + coherentXReserve standardLowererExact inst.N := by
    have := one_le_xWidth hN1; omega
  have sm := static_minimal standardLowererExact hN1 ℓ (xWidth inst.N)
    (coherentXReserve standardLowererExact inst.N) (Nat.coprime_one_left inst.N) hctrl
  have hd : sf.data.width = 2048 := by
    show (sfData inst.N (xWidth inst.N) (minReserves standardLowererExact inst.N ℓ _)).width = 2048
    rw [sfData, block_width, dataWidth_2048 hN]
  have hw : sf.work.width = workWidth inst.N ℓ := by
    show (sfWork inst.N ℓ (xWidth inst.N) (minReserves standardLowererExact inst.N ℓ _)).width = _
    rw [sfWork, block_width]
  have hxw : xr.width = xWidth inst.N := by
    show (sfX (xWidth inst.N) (minReserves standardLowererExact inst.N ℓ _)).width = _
    rw [sfX, block_width]
  have hx := sfCoherentMin_layout standardLowererExact inst.N ℓ hN1
  have hx0 : 0 < xWidth inst.N := one_le_xWidth hN1
  have hm : regSize xr.active = Nat.log2 (2 * inst.N ^ 2) := by
    show regSize (sfX (xWidth inst.N) (minReserves standardLowererExact inst.N ℓ _)).active = _
    rw [sfX, regSize_block_active]
    rfl
  have hn : regSize sf.data.active = Nat.log2 (2 * inst.N) := by
    show regSize (sfData inst.N (xWidth inst.N) (minReserves standardLowererExact inst.N ℓ _)).active
      = _
    rw [sfData, regSize_block_active]
    rfl
  have hη : Reference.referencePrecision ℓ ≤ shorPrecision inst.N xr.active := by
    rw [shorPrecision_eq_rounds, hm]
    exact referencePrecision_le_shorPrecisionRounds hN hℓ
  have hxr : (regSize xr.active : ℝ) = (xWidth inst.N : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ 2 * (xWidth inst.N : ℝ) := by positivity
  obtain ⟨q6, q5⟩ := exact_x_terms_facts
  have hq := coherent_xReserveOK standardLowererExact inst.N ℓ
  refine ⟨fun e => ?_, fun e => ?_⟩
  · intro C
    have hw' : sf.work.width = 2347 := by rw [hw, e, workWidth_m2048 hN]
    obtain ⟨hd', hc'⟩ := (sf.stackedFits_exact' hd hodd hpl hfit).1 hw'
    have hal := (sf.cmpStackedAllowance_2048 hd hodd).1 hw'
    have h := sf.cmpStackedCoherent_peak Balanced.defaultRule standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact)
      sfConfig_profile pl hpl hfit (t1 := 85) (t5 := 85) hd' hc' hx inst.a (instCoprime inst) hq
      (fun e q hq => ((sf.stepCfg hx inst.a (instCoprime inst) e q hq).cmpStackedTerm_exact hd hodd
        (ScratchFreeConfig.Pools.step (sf := sf) hpl hx hq) hfit).1 hw')
    rw [hd, hw', hxw] at h
    simp only [hx0, ↓reduceIte] at h
    refine ⟨fun b0 hb0 => ?_, h.1, fun h4 => ?_, fun h3 => ?_⟩
    · have hs := sf.cmpStackedCoherent_success_at_shorPrecision Balanced.defaultRule T hT inst rfl
        (instCoprime inst) standardPolicy2Exact_admissible sfConfig_profile pl hpl hfit (t1 := 85)
        (t5 := 85) hd' hc' sm.1.2 hx hq hm hn hb0 hη
      rw [hxr] at hs
      have := mul_le_mul_of_nonneg_left hal hm0
      linarith
    · rw [h.2, h4, q6]
      rfl
    · rw [h.2, h3, q5]
      rfl
  · intro C
    have hw' : sf.work.width = 2153 := by rw [hw, e, workWidth_m53 hN]
    obtain ⟨hd', hc'⟩ := (sf.stackedFits_exact' hd hodd hpl hfit).2 hw'
    have hal := (sf.cmpStackedAllowance_2048 hd hodd).2 hw'
    have h := sf.cmpStackedCoherent_peak Balanced.defaultRule standardPolicy2Exact_admissible (PhaseProductLowerer.ofPolicyFacts standardPolicy2Exact)
      sfConfig_profile pl hpl hfit (t1 := 38) (t5 := 38) hd' hc' hx inst.a (instCoprime inst) hq
      (fun e q hq => ((sf.stepCfg hx inst.a (instCoprime inst) e q hq).cmpStackedTerm_exact hd hodd
        (ScratchFreeConfig.Pools.step (sf := sf) hpl hx hq) hfit).2 hw')
    rw [hd, hw', hxw] at h
    simp only [hx0, ↓reduceIte] at h
    refine ⟨fun b0 hb0 => ?_, h.1, fun h4 => ?_, fun h3 => ?_⟩
    · have hs := sf.cmpStackedCoherent_success_at_shorPrecision Balanced.defaultRule T hT inst rfl
        (instCoprime inst) standardPolicy2Exact_admissible sfConfig_profile pl hpl hfit (t1 := 38)
        (t5 := 38) hd' hc' sm.1.2 hx hq hm hn hb0 hη
      rw [hxr] at hs
      have := mul_le_mul_of_nonneg_left hal hm0
      linarith
    · rw [h.2, h4, q6]
      rfl
    · rw [h.2, h3, q5]
      rfl

end Static

#print axioms sfCoherentMin_layout
#print axioms minReserves_exact_2048
#print axioms coherentX_exact
#print axioms balancedMeasured_summary_2048
#print axioms balancedCoherent_summary_2048
#print axioms cmpStackedMeasured_summary_2048
#print axioms cmpStackedCoherent_summary_2048

end Hybrid
