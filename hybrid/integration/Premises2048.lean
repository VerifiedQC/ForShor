import HybridLayout
import PolicyReducedEval
import ApproxPolicyCore

/-!
# The hybrid core at every 2048-bit modulus

The concrete 2048-bit configuration: the reference register family of `HybridLayout` at
`d = log2 (2N) = 2048`, at the precision levels `Reference.m2048` (`η = 2⁻¹⁵⁰`, `w = 2347`) and
`m53 = 2⁵³ − 3` (`η = 2⁻⁵³`, `w = 2153`), for every 2048-bit odd modulus `N`, every multiplier `c`
coprime to `N`, every control outside the arithmetic registers (every exponent qubit: the coherent
readout's `x_i`, the measured readout's recycled `x.active[0]`), and reserve sizes `R`.

The only premises left are on `R`:

* `R.Ready` (`3 ≤ R.data`, `2 ≤ R.work`, `2 ≤ R.scratch`): the readiness witness `P₀`; necessary
  and sufficient for `P₀Capacity` (`HybridLayout.p₀Capacity_iff`). Every ForShor reference layout
  has it (`HybridLayout.referenceReserves_ready`).
* The submission policy's pool need: `nx + 1 ≤ R.data`, `nz + 1 ≤ R.work` for a width-only fit
  `(nx, nz)`; for `standardLowerer` this is `43009 ≤ R.data ∧ 43008 ≤ R.work`, and it is the least
  (`standard_exists_iff`); for `P₀Lowerer` it is `2 ≤ R.data ∧ 2 ≤ R.work`, implied by `R.Ready`.

ForShor's reference layout built for `standardLowerer` already meets the `standardLowerer` need at
both levels (`referenceReserves_standard`): its data reserve is at least `2 + 43007` (Step 1's
product) and its work reserve at least `1 + 87764` (`w = 2347`) / `1 + 87958` (`w = 2153`)
(Step 4's product, which the hybrid does not run). So on that layout every premise holds with no
residual premise beyond `N` odd.
-/

namespace Hybrid

open Shor ArithmeticAQFT HybridLayout

/-! ## Precision levels and widths -/

/-- The level of `η = 2⁻⁵³` (`w = 2153`, `Hybrid/MeasuredBudgets.lean`). -/
def m53 : ℕ := 2 ^ 53 - 3

/-- The two benchmark levels. -/
def Level2048 (ℓ : ℕ) : Prop := ℓ = Reference.m2048 ∨ ℓ = m53

set_option exponentiation.threshold 400 in
theorem algorithm1ExtraBitsNat_m53 : Reference.algorithm1ExtraBitsNat m53 = 105 := by
  have hc : Nat.clog 2 ((m53 + 7) ^ 2) = 107 := by
    apply le_antisymm
    · rw [Nat.clog_le_iff_le_pow (by norm_num)]
      norm_num [m53]
    · rw [Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt (by norm_num)]
      norm_num [m53]
  rw [Reference.algorithm1ExtraBitsNat, hc]

theorem referencePrecision_m2048 :
    Reference.referencePrecision Reference.m2048 = 1 / (2 : ℝ) ^ 150 := by
  have h3 : (3 : ℕ) ≤ 2 ^ 150 := by norm_num
  unfold Reference.referencePrecision Reference.m2048
  rw [Nat.cast_sub h3]
  push_cast
  ring

theorem referencePrecision_m53 : Reference.referencePrecision m53 = 1 / (2 : ℝ) ^ 53 := by
  have h3 : (3 : ℕ) ≤ 2 ^ 53 := by norm_num
  unfold Reference.referencePrecision m53
  rw [Nat.cast_sub h3]
  push_cast
  ring

theorem one_lt_of_is2048Bit {N : ℕ} (hN : Is2048Bit N) : 1 < N :=
  (Nat.one_lt_two_pow (by norm_num)).trans_le hN.1

theorem dataWidth_2048 {N : ℕ} (hN : Is2048Bit N) : dataWidth N = 2048 :=
  QubitCount.log2_two_mul_eq hN

theorem workWidth_m2048 {N : ℕ} (hN : Is2048Bit N) : workWidth N Reference.m2048 = 2347 := by
  rw [workWidth, dataWidth_2048 hN, QubitCount.algorithm1ExtraBitsNat_m2048]

theorem workWidth_m53 {N : ℕ} (hN : Is2048Bit N) : workWidth N m53 = 2153 := by
  rw [workWidth, dataWidth_2048 hN, algorithm1ExtraBitsNat_m53]

theorem workWidth_level {N ℓ : ℕ} (hN : Is2048Bit N) (hℓ : Level2048 ℓ) :
    workWidth N ℓ = 2347 ∨ workWidth N ℓ = 2153 := by
  rcases hℓ with rfl | rfl
  · exact Or.inl (workWidth_m2048 hN)
  · exact Or.inr (workWidth_m53 hN)

/-- Every multiplier `a^(2^e) mod N` of either readout is coprime to `N`. -/
theorem multiplier_coprime (inst : ShorOrderFindingInstance) (e : ℕ) :
    Nat.Coprime (inst.a ^ (2 ^ e) % inst.N) inst.N := by
  have h : Nat.Coprime (inst.a ^ (2 ^ e)) inst.N := Nat.Coprime.pow_left _ inst.coprime
  change Nat.gcd _ _ = 1
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact h

/-! ## The configuration -/

section Bench
variable {N ℓ : ℕ} (hN : Is2048Bit N) {R : ReserveSizes} (hR : R.Ready) {c : ℕ}
  (hc : Nat.Coprime c N) {ctrl : ℕ} (hctrl : ControlOutside N ℓ R ctrl)

/-- **The concrete 2048-bit configuration.** -/
noncomputable abbrev cfg2048 : ModMulConfig (Reference.referencePrecision ℓ) :=
  config N ℓ R (one_lt_of_is2048Bit hN) hR.fits c hc ctrl hctrl

/-- Its arithmetic context. -/
noncomputable abbrev ctx2048 : ArithmeticContext := configContext (cfg2048 hN hR hc hctrl)

/-- The canonical pools of sizes `nx`, `nz` on it. -/
noncomputable abbrev pools2048 (nx nz : ℕ) : PolicyPools := canonicalPools (ctx2048 hN hR hc hctrl) nx nz

theorem profile2048 : FactoringProfile (ctx2048 hN hR hc hctrl) := factoringProfile

theorem iso2048 : FullControlIsolated (ctx2048 hN hR hc hctrl) := fullControlIsolated

theorem cap2048 : P₀Capacity (ctx2048 hN hR hc hctrl) := p₀Capacity hR

/-- **`Bench2048`**, for every odd 2048-bit modulus at either level. -/
theorem bench2048 (hodd : N % 2 = 1) (hℓ : Level2048 ℓ) : Bench2048 (ctx2048 hN hR hc hctrl) :=
  ⟨by rw [configContext_data_width, dataWidth_2048 hN],
    by rw [configContext_work_width]; exact workWidth_level hN hℓ, hodd⟩

theorem valuation2048 (hodd : N % 2 = 1) : valuation (ctx2048 hN hR hc hctrl) = 0 :=
  valuation_eq_zero_of_odd _ hodd

/-! ## Pools and site fit -/

/-- **Any policy**: from a width-only fit `(nx, nz)` at the 2048 widths and one more reserve
qubit than each pool, the canonical pools satisfy `CorePools` and `CoreSitesFit`. -/
theorem fit2048 (hodd : N % 2 = 1) {L : PhaseProductLowerer} {nx nz : ℕ}
    (hx : nx + 1 ≤ R.data) (hz : nz + 1 ≤ R.work)
    (hfit : WidthFit L (coreSiteWidths 2048 (workWidth N ℓ) 0) nx nz) :
    CorePools (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl nx nz) ∧
      CoreSitesFit L (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl nx nz) := by
  refine canonicalPools_fit hx hz ?_
  rw [dataWidth_2048 hN, valuation2048 hN hR hc hctrl hodd]
  exact hfit

/-- **`standardPolicy2`** on the canonical pools `(43008, 43007)`. -/
theorem fit2048_standard (hodd : N % 2 = 1) (hℓ : Level2048 ℓ)
    (hx : 43009 ≤ R.data) (hz : 43008 ≤ R.work) :
    CorePools (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl 43008 43007) ∧
      CoreSitesFit standardLowerer (ctx2048 hN hR hc hctrl)
        (pools2048 hN hR hc hctrl 43008 43007) :=
  canonicalPools_standard_2048 (bench2048 hN hR hc hctrl hodd hℓ) (iso2048 hN hR hc hctrl)
    (by rw [configContext_data_capacity]; exact hx) (by rw [configContext_work_capacity]; exact hz)

/-- **`P₀`** on the canonical pools `(1, 1)`: no premise beyond `R.Ready`. -/
theorem fit2048_P₀ (hodd : N % 2 = 1) (hℓ : Level2048 ℓ) :
    CorePools (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl 1 1) ∧
      CoreSitesFit P₀Lowerer (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl 1 1) :=
  canonicalPools_P₀_2048 (bench2048 hN hR hc hctrl hodd hℓ) (iso2048 hN hR hc hctrl)
    (by rw [configContext_data_capacity]; have := hR.data; omega)
    (by rw [configContext_work_capacity]; exact hR.work)

/-- **The `standardPolicy2` reserve is the least**: pools with `CorePools ∧ CoreSitesFit` exist
iff `43009 ≤ R.data ∧ 43008 ≤ R.work`. -/
theorem standard_exists_iff (hodd : N % 2 = 1) (hℓ : Level2048 ℓ) :
    (∃ pl, CorePools (ctx2048 hN hR hc hctrl) pl ∧
        CoreSitesFit standardLowerer (ctx2048 hN hR hc hctrl) pl) ↔
      43009 ≤ R.data ∧ 43008 ≤ R.work :=
  exists_corePools_fit_iff fun _ hpl =>
    coreSitesFit_standard_iff (bench2048 hN hR hc hctrl hodd hℓ) hpl

/-- The `P₀` pool need, `(2, 2)`, is also the least (and is implied by `R.Ready`). -/
theorem P₀_exists_iff (hodd : N % 2 = 1) (hℓ : Level2048 ℓ) :
    (∃ pl, CorePools (ctx2048 hN hR hc hctrl) pl ∧
        CoreSitesFit P₀Lowerer (ctx2048 hN hR hc hctrl) pl) ↔ 2 ≤ R.data ∧ 2 ≤ R.work :=
  exists_corePools_fit_iff fun _ hpl =>
    coreSitesFit_P₀_iff (bench2048 hN hR hc hctrl hodd hℓ) hpl

/-- **The approximate retained terms** at the measured cutoffs fit the `standardPolicy2` pools. -/
theorem approxFit2048_standard (hodd : N % 2 = 1) (hℓ : Level2048 ℓ)
    (hx : 43009 ≤ R.data) (hz : 43008 ≤ R.work) :
    (ℓ = Reference.m2048 → ApproxSitesFit standardLowerer (ctx2048 hN hR hc hctrl)
        (pools2048 hN hR hc hctrl 43008 43007) 85 85 85) ∧
      (ℓ = m53 → ApproxSitesFit standardLowerer (ctx2048 hN hR hc hctrl)
        (pools2048 hN hR hc hctrl 43008 43007) 38 38 38) := by
  have hb := bench2048 hN hR hc hctrl hodd hℓ
  have hpl := (fit2048_standard hN hR hc hctrl hodd hℓ hx hz).1
  have h := approxSitesFit_standard_iff hb hpl
  have sx : regSize (pools2048 hN hR hc hctrl 43008 43007).X = 43008 :=
    regSize_canonicalPools_X _ (by rw [configContext_data_capacity]; exact hx)
  have sz : regSize (pools2048 hN hR hc hctrl 43008 43007).Z = 43007 :=
    regSize_canonicalPools_Z _ (by rw [configContext_work_capacity]; exact hz)
  refine ⟨fun e => (h.1 ?_).mpr ?_, fun e => (h.2 ?_).mpr ?_⟩
  · rw [configContext_work_width, e, workWidth_m2048 hN]
  · rw [sx, sz]; omega
  · rw [configContext_work_width, e, workWidth_m53 hN]
  · rw [sx, sz]; omega

end Bench

/-- **`FullControlIsolated` for both readouts' controls**: every coherent exponent control `x_i`
and the measured readout's recycled control `x.active[0]`, at every 2048-bit modulus, every
multiplier, every level and every reserve. -/
theorem iso2048_readouts {N ℓ : ℕ} (hN : Is2048Bit N) {R : ReserveSizes} (hR : R.Ready) {c : ℕ}
    (hc : Nat.Coprime c N) :
    (∀ i : Fin (regSize (x N R).active),
      FullControlIsolated (ctx2048 hN hR hc (coherentControl_outside (ℓ := ℓ) i))) ∧
    FullControlIsolated
      (ctx2048 hN hR hc (firstControl_outside (ℓ := ℓ) (one_lt_of_is2048Bit hN))) :=
  ⟨fun _ => fullControlIsolated, fullControlIsolated⟩

section Bench
variable {N ℓ : ℕ} (hN : Is2048Bit N) {R : ReserveSizes} (hR : R.Ready) {c : ℕ}
  (hc : Nat.Coprime c N) {ctrl : ℕ} (hctrl : ControlOutside N ℓ R ctrl)

/-- **All premises of the core on the layout at once** for `standardPolicy2`. -/
theorem premises2048_standard (hodd : N % 2 = 1) (hℓ : Level2048 ℓ)
    (hx : 43009 ≤ R.data) (hz : 43008 ≤ R.work) :
    FactoringProfile (ctx2048 hN hR hc hctrl) ∧ FullControlIsolated (ctx2048 hN hR hc hctrl) ∧
      Bench2048 (ctx2048 hN hR hc hctrl) ∧ P₀Capacity (ctx2048 hN hR hc hctrl) ∧
      CorePools (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl 43008 43007) ∧
      CoreSitesFit standardLowerer (ctx2048 hN hR hc hctrl)
        (pools2048 hN hR hc hctrl 43008 43007) :=
  ⟨profile2048 hN hR hc hctrl, iso2048 hN hR hc hctrl, bench2048 hN hR hc hctrl hodd hℓ,
    cap2048 hN hR hc hctrl, fit2048_standard hN hR hc hctrl hodd hℓ hx hz⟩

/-- **All premises of the core on the layout at once** for `P₀`. -/
theorem premises2048_P₀ (hodd : N % 2 = 1) (hℓ : Level2048 ℓ) :
    FactoringProfile (ctx2048 hN hR hc hctrl) ∧ FullControlIsolated (ctx2048 hN hR hc hctrl) ∧
      Bench2048 (ctx2048 hN hR hc hctrl) ∧ P₀Capacity (ctx2048 hN hR hc hctrl) ∧
      CorePools (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl 1 1) ∧
      CoreSitesFit P₀Lowerer (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl 1 1) :=
  ⟨profile2048 hN hR hc hctrl, iso2048 hN hR hc hctrl, bench2048 hN hR hc hctrl hodd hℓ,
    cap2048 hN hR hc hctrl, fit2048_P₀ hN hR hc hctrl hodd hℓ⟩

/-! ## The main theorems at the 2048 configuration -/

/-- **`hybridCoreWith_eval` at every 2048-bit modulus**, for every admissible policy whose
width-only fit `(nx, nz)` the reserves hold. -/
theorem hybridCore2048_eval (hodd : N % 2 = 1) (L : PhaseProductLowerer) (hP : L.policy.Admissible)
    {nx nz : ℕ} (hx : nx + 1 ≤ R.data) (hz : nz + 1 ≤ R.work)
    (hfit : WidthFit L (coreSiteWidths 2048 (workWidth N ℓ) 0) nx nz)
    (r : PolicyPhases L (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl nx nz))
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (ctx2048 hN hR hc hctrl)) :
    LowerGateClass.evalL (qs := Model.qs)
        (hybridCoreWith L (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
          (pools2048 hN hR hc hctrl nx nz) r) ψ =
      Model.qs.eval (cfg2048 hN hR hc hctrl).approxGate ψ :=
  have h := fit2048 hN hR hc hctrl hodd hx hz hfit
  hybridCoreWith_eval L hP _ _ _ h.1 h.2 r (iso2048 hN hR hc hctrl) (cap2048 hN hR hc hctrl) hψ

theorem hybridCore2048_eval_standard (hodd : N % 2 = 1) (hℓ : Level2048 ℓ)
    (hx : 43009 ≤ R.data) (hz : 43008 ≤ R.work)
    (r : PolicyPhases standardLowerer (ctx2048 hN hR hc hctrl)
      (pools2048 hN hR hc hctrl 43008 43007))
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (ctx2048 hN hR hc hctrl)) :
    LowerGateClass.evalL (qs := Model.qs)
        (hybridCoreWith standardLowerer (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
          (pools2048 hN hR hc hctrl 43008 43007) r) ψ =
      Model.qs.eval (cfg2048 hN hR hc hctrl).approxGate ψ :=
  have h := fit2048_standard hN hR hc hctrl hodd hℓ hx hz
  hybridCoreWith_eval _ (standardPolicy_admissible 2 (by decide)) _ _ _ h.1 h.2 r
    (iso2048 hN hR hc hctrl) (cap2048 hN hR hc hctrl) hψ

theorem hybridCore2048_eval_P₀ (hodd : N % 2 = 1) (hℓ : Level2048 ℓ)
    (r : PolicyPhases P₀Lowerer (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl 1 1))
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (ctx2048 hN hR hc hctrl)) :
    LowerGateClass.evalL (qs := Model.qs)
        (hybridCoreWith P₀Lowerer (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
          (pools2048 hN hR hc hctrl 1 1) r) ψ =
      Model.qs.eval (cfg2048 hN hR hc hctrl).approxGate ψ :=
  have h := fit2048_P₀ hN hR hc hctrl hodd hℓ
  hybridCoreWith_eval _ P₀_admissible _ _ _ h.1 h.2 r (iso2048 hN hR hc hctrl)
    (cap2048 hN hR hc hctrl) hψ

set_option maxRecDepth 8192 in
/-- **`hybridCoreWith_reduced_intertwines` at every 2048-bit modulus.** -/
theorem hybridCore2048_reduced_intertwines (hodd : N % 2 = 1) (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) {nx nz : ℕ} (hx : nx + 1 ≤ R.data) (hz : nz + 1 ≤ R.work)
    (hfit : WidthFit L (coreSiteWidths 2048 (workWidth N ℓ) 0) nx nz)
    (r : PolicyPhases L (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl nx nz))
    (ψ : ScratchFreeState (ctx2048 hN hR hc hctrl).scratch.ownedQubits)
    (hψ : insertZeroState (ctx2048 hN hR hc hctrl).scratch.ownedQubits ψ ∈
      coreInputCode (ctx2048 hN hR hc hctrl)) :
    let removed := (ctx2048 hN hR hc hctrl).scratch.ownedQubits
    let core := hybridCoreWith L (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
      (pools2048 hN hR hc hctrl nx nz) r
    _root_.Disjoint core.usedQubits removed.toFinset ∧
      insertZeroState removed (evalReducedCore removed core ψ) =
        Model.qs.eval (cfg2048 hN hR hc hctrl).approxGate (insertZeroState removed ψ) :=
  have h := fit2048 hN hR hc hctrl hodd hx hz hfit
  hybridCoreWith_reduced_intertwines L hP F _ _ _ h.1 h.2 r (iso2048 hN hR hc hctrl)
    (cap2048 hN hR hc hctrl) ψ hψ

/-- **`hybridCoreWith_peak` at every 2048-bit modulus**, any admissible policy:
`(2048 + w + 4) + max hybridPhasePeaks`. -/
theorem hybridCore2048_peak (hodd : N % 2 = 1) (hℓ : Level2048 ℓ) (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) {nx nz : ℕ} (hx : nx + 1 ≤ R.data) (hz : nz + 1 ≤ R.work)
    (hfit : WidthFit L (coreSiteWidths 2048 (workWidth N ℓ) 0) nx nz)
    (r : PolicyPhases L (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl nx nz)) :
    (hybridCoreWith L (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
        (pools2048 hN hR hc hctrl nx nz) r).peakQubitsFor L.policy.negation
        (hybridBase (ctx2048 hN hR hc hctrl)) =
      2048 + workWidth N ℓ + 4 + (hybridPhasePeaksOf F.peak.need 2048 (workWidth N ℓ) 0).foldr max 0 := by
  have h := fit2048 hN hR hc hctrl hodd hx hz hfit
  rw [hybridCoreWith_peak_bench _ _ (iso2048 hN hR hc hctrl) (bench2048 hN hR hc hctrl hodd hℓ)
    _ h.1 hP F h.2 r, configContext_work_width]

/-- **`standardPolicy2`: `4399 + 1154` at `w = 2347`, `4205 + 574` at `w = 2153`.** -/
theorem hybridCore2048_peak_standard (hodd : N % 2 = 1) (hℓ : Level2048 ℓ)
    (hx : 43009 ≤ R.data) (hz : 43008 ≤ R.work)
    (r : PolicyPhases standardLowerer (ctx2048 hN hR hc hctrl)
      (pools2048 hN hR hc hctrl 43008 43007)) :
    (ℓ = Reference.m2048 →
      (hybridCoreWith standardLowerer (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
          (pools2048 hN hR hc hctrl 43008 43007) r).peakQubitsFor standardLowerer.policy.negation
          (hybridBase (ctx2048 hN hR hc hctrl)) = 4399 + 1154) ∧
    (ℓ = m53 →
      (hybridCoreWith standardLowerer (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
          (pools2048 hN hR hc hctrl 43008 43007) r).peakQubitsFor standardLowerer.policy.negation
          (hybridBase (ctx2048 hN hR hc hctrl)) = 4205 + 574) := by
  have h := fit2048_standard hN hR hc hctrl hodd hℓ hx hz
  have hb := bench2048 hN hR hc hctrl hodd hℓ
  refine ⟨fun e => ?_, fun e => ?_⟩
  · exact hybridCoreWith_peak_standard_2347 _ _ (iso2048 hN hR hc hctrl) hb _ h.1
      (by rw [configContext_work_width, e, workWidth_m2048 hN]) h.2 r
  · exact hybridCoreWith_peak_standard_2153 _ _ (iso2048 hN hR hc hctrl) hb _ h.1
      (by rw [configContext_work_width, e, workWidth_m53 hN]) h.2 r

/-- **`P₀`: `4399 + 2` at `w = 2347`, `4205 + 2` at `w = 2153`.** -/
theorem hybridCore2048_peak_P₀ (hodd : N % 2 = 1) (hℓ : Level2048 ℓ)
    (r : PolicyPhases P₀Lowerer (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl 1 1)) :
    (ℓ = Reference.m2048 →
      (hybridCoreWith P₀Lowerer (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
          (pools2048 hN hR hc hctrl 1 1) r).peakQubitsFor P₀Lowerer.policy.negation
          (hybridBase (ctx2048 hN hR hc hctrl)) = 4399 + 2) ∧
    (ℓ = m53 →
      (hybridCoreWith P₀Lowerer (cfg2048 hN hR hc hctrl) (profile2048 hN hR hc hctrl)
          (pools2048 hN hR hc hctrl 1 1) r).peakQubitsFor P₀Lowerer.policy.negation
          (hybridBase (ctx2048 hN hR hc hctrl)) = 4205 + 2) := by
  have h := fit2048_P₀ hN hR hc hctrl hodd hℓ
  have hp := hybridCoreWith_peak_P₀ _ (profile2048 hN hR hc hctrl) (iso2048 hN hR hc hctrl)
    (bench2048 hN hR hc hctrl hodd hℓ) _ h.1 h.2 r
  refine ⟨fun e => hp.1 ?_, fun e => hp.2 ?_⟩
  · rw [configContext_work_width, e, workWidth_m2048 hN]
  · rw [configContext_work_width, e, workWidth_m53 hN]

end Bench

/-! ## The approximate core -/

theorem regSize_work_2048 {N ℓ : ℕ} (hN : Is2048Bit N) {R : ReserveSizes} (hR : R.Ready) {c : ℕ}
    (hc : Nat.Coprime c N) {ctrl : ℕ} (hctrl : ControlOutside N ℓ R ctrl) :
    regSize (ctx2048 hN hR hc hctrl).work.active = workWidth N ℓ :=
  configContext_work_width

theorem regSize_dataCarry_2048 {N ℓ : ℕ} (hN : Is2048Bit N) {R : ReserveSizes} (hR : R.Ready)
    {c : ℕ} (hc : Nat.Coprime c N) {ctrl : ℕ} (hctrl : ControlOutside N ℓ R ctrl) :
    regSize ((ctx2048 hN hR hc hctrl).data.grow 1).active = 2049 := by
  change ((data N R).grow 1).width = 2049
  rw [dataCarry_width N R hR.fits, dataWidth_2048 hN]

/-- **`approxHybridCoreWith_error` at every 2048-bit modulus**, any admissible policy whose exact
(`nx, nz`) and approximate (`ax, az`) width-only fits the pools hold. -/
theorem approxHybridCore2048_error :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ {N ℓ : ℕ} (hN : Is2048Bit N), N % 2 = 1 →
      ∀ {R : ReserveSizes} (hR : R.Ready) {c : ℕ} (hc : Nat.Coprime c N) {ctrl : ℕ}
        (hctrl : ControlOutside N ℓ R ctrl) (L : PhaseProductLowerer), L.policy.Admissible →
      ∀ {nx nz : ℕ}, nx + 1 ≤ R.data → nz + 1 ≤ R.work →
        WidthFit L (coreSiteWidths 2048 (workWidth N ℓ) 0) nx nz →
      ∀ (t1 t2 t5 : ℕ), WidthFit L (approxSiteWidths 2048 (workWidth N ℓ) t1 t2 t5) nx nz →
      ∀ (r : PolicyPhases L (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl nx nz))
        (ψ : Model.State), ψ ∈ coreInputCode (ctx2048 hN hR hc hctrl) →
        ‖evalLowCLM (approxHybridCoreWith L (cfg2048 hN hR hc hctrl)
            (profile2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl nx nz) r t1 t2 t5) ψ -
          Model.qs.eval (cfg2048 hN hR hc hctrl).idealGate ψ‖ ≤
          (stepErr K (Reference.referencePrecision ℓ) + (ctBound (workWidth N ℓ) t1 : ℝ) +
            2 * (ctBound 2049 t2 : ℝ) + (ctBound (workWidth N ℓ) t5 : ℝ)) * ‖ψ‖ := by
  obtain ⟨K, hK, hmax, herr⟩ := approxHybridCoreWith_error
  refine ⟨K, hK, hmax, ?_⟩
  intro N ℓ hN hodd R hR c hc ctrl hctrl L hP nx nz hx hz hfit t1 t2 t5 hafit r ψ hψ
  have h := fit2048 hN hR hc hctrl hodd hx hz hfit
  have ha : ApproxSitesFit L (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl nx nz)
      t1 t2 t5 := by
    rw [approxSitesFit_iff_widthFit h.1, configContext_data_width, configContext_work_width,
      dataWidth_2048 hN,
      regSize_canonicalPools_X _ (by rw [configContext_data_capacity]; exact hx),
      regSize_canonicalPools_Z _ (by rw [configContext_work_capacity]; exact hz)]
    exact hafit
  have e := herr _ _ (profile2048 hN hR hc hctrl) L hP _ h.1 h.2 t1 t2 t5 ha r
    (iso2048 hN hR hc hctrl) (cap2048 hN hR hc hctrl) ψ hψ (coreInput_valid _ hψ)
  rw [regSize_work_2048 hN hR hc hctrl, regSize_dataCarry_2048 hN hR hc hctrl] at e
  exact e

set_option maxRecDepth 8192 in
/-- **`standardPolicy2` with the measured cutoffs**: `t = 85` at `η = 2⁻¹⁵⁰` (`w = 2347`) and
`t = 38` at `η = 2⁻⁵³` (`w = 2153`), on the `(43008, 43007)` pools. -/
theorem approxHybridCore2048_error_standard :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      (∀ {N : ℕ} (hN : Is2048Bit N), N % 2 = 1 →
        ∀ {R : ReserveSizes} (hR : R.Ready), 43009 ≤ R.data → 43008 ≤ R.work →
        ∀ {c : ℕ} (hc : Nat.Coprime c N) {ctrl : ℕ}
          (hctrl : ControlOutside N Reference.m2048 R ctrl)
          (r : PolicyPhases standardLowerer (ctx2048 hN hR hc hctrl)
            (pools2048 hN hR hc hctrl 43008 43007))
          (ψ : Model.State), ψ ∈ coreInputCode (ctx2048 hN hR hc hctrl) →
          ‖evalLowCLM (approxHybridCoreWith standardLowerer (cfg2048 hN hR hc hctrl)
              (profile2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl 43008 43007) r 85 85 85) ψ -
            Model.qs.eval (cfg2048 hN hR hc hctrl).idealGate ψ‖ ≤
            (stepErr K (1 / 2 ^ 150) + (ctBound 2347 85 : ℝ) + 2 * (ctBound 2049 85 : ℝ) +
              (ctBound 2347 85 : ℝ)) * ‖ψ‖) ∧
      (∀ {N : ℕ} (hN : Is2048Bit N), N % 2 = 1 →
        ∀ {R : ReserveSizes} (hR : R.Ready), 43009 ≤ R.data → 43008 ≤ R.work →
        ∀ {c : ℕ} (hc : Nat.Coprime c N) {ctrl : ℕ}
          (hctrl : ControlOutside N m53 R ctrl)
          (r : PolicyPhases standardLowerer (ctx2048 hN hR hc hctrl)
            (pools2048 hN hR hc hctrl 43008 43007))
          (ψ : Model.State), ψ ∈ coreInputCode (ctx2048 hN hR hc hctrl) →
          ‖evalLowCLM (approxHybridCoreWith standardLowerer (cfg2048 hN hR hc hctrl)
              (profile2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl 43008 43007) r 38 38 38) ψ -
            Model.qs.eval (cfg2048 hN hR hc hctrl).idealGate ψ‖ ≤
            (stepErr K (1 / 2 ^ 53) + (ctBound 2153 38 : ℝ) + 2 * (ctBound 2049 38 : ℝ) +
              (ctBound 2153 38 : ℝ)) * ‖ψ‖) := by
  obtain ⟨K, hK, hmax, herr⟩ := approxHybridCoreWith_error
  refine ⟨K, hK, hmax, ?_, ?_⟩
  · intro N hN hodd R hR hx hz c hc ctrl hctrl r ψ hψ
    have hℓ : Level2048 Reference.m2048 := Or.inl rfl
    have h := fit2048_standard hN hR hc hctrl hodd hℓ hx hz
    have ha := (approxFit2048_standard hN hR hc hctrl hodd hℓ hx hz).1 rfl
    have e := herr _ _ (profile2048 hN hR hc hctrl) _ (standardPolicy_admissible 2 (by decide)) _
      h.1 h.2 85 85 85 ha r (iso2048 hN hR hc hctrl) (cap2048 hN hR hc hctrl) ψ hψ
      (coreInput_valid _ hψ)
    rw [regSize_work_2048 hN hR hc hctrl, regSize_dataCarry_2048 hN hR hc hctrl,
      workWidth_m2048 hN] at e
    have hη : stepErr K (Reference.referencePrecision Reference.m2048) = stepErr K (1 / 2 ^ 150) := by
      rw [referencePrecision_m2048]
    rw [hη] at e
    exact e
  · intro N hN hodd R hR hx hz c hc ctrl hctrl r ψ hψ
    have hℓ : Level2048 m53 := Or.inr rfl
    have h := fit2048_standard hN hR hc hctrl hodd hℓ hx hz
    have ha := (approxFit2048_standard hN hR hc hctrl hodd hℓ hx hz).2 rfl
    have e := herr _ _ (profile2048 hN hR hc hctrl) _ (standardPolicy_admissible 2 (by decide)) _
      h.1 h.2 38 38 38 ha r (iso2048 hN hR hc hctrl) (cap2048 hN hR hc hctrl) ψ hψ
      (coreInput_valid _ hψ)
    rw [regSize_work_2048 hN hR hc hctrl, regSize_dataCarry_2048 hN hR hc hctrl,
      workWidth_m53 hN] at e
    have hη : stepErr K (Reference.referencePrecision m53) = stepErr K (1 / 2 ^ 53) := by
      rw [referencePrecision_m53]
    rw [hη] at e
    exact e

/-! ## ForShor's reference layout, as ForShor builds it -/

theorem reserveNeed_2049_2348 : Policy.reserveNeed standardPolicy2 2049 2348 = (43007, 42708) := by
  rw [← QubitCount.reserveBudgetD_eq]
  decide +kernel

theorem reserveNeed_2348_4399 : (Policy.reserveNeed standardPolicy2 2348 4399).1 = 87764 := by
  rw [← QubitCount.reserveBudgetD_eq]
  decide +kernel

theorem reserveNeed_2049_2154 : (Policy.reserveNeed standardPolicy2 2049 2154).1 = 43007 := by
  rw [← QubitCount.reserveBudgetD_eq]
  decide +kernel

theorem reserveNeed_2154_4205 : (Policy.reserveNeed standardPolicy2 2154 4205).1 = 87958 := by
  rw [← QubitCount.reserveBudgetD_eq]
  decide +kernel

theorem scratchWidth_2048 {N ℓ : ℕ} (hN : Is2048Bit N) :
    scratchWidth N ℓ = 2 + (2049 + workWidth N ℓ) := by
  have h := QubitCount.log2_succ_le hN
  unfold scratchWidth
  rw [dataWidth_2048 hN]
  omega

/-- The reserves of a reference layout bound Step 1's and Step 4's phase-product needs. -/
theorem referenceReserves_ge (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    2 + (L.need (dataWidth inst.N + 1) (workWidth inst.N m + 1)).1 ≤
        (referenceReserves L inst m).data ∧
      1 + (L.need (workWidth inst.N m + 1) (scratchWidth inst.N m + 1)).1 ≤
        (referenceReserves L inst m).work := by
  have hwd : (Reference.widthShell (Reference.referenceDataWidth inst)).width = dataWidth inst.N :=
    Reference.width_widthShell _
  have hww : (Reference.widthShell (Reference.referenceWorkWidth inst m)).width =
      workWidth inst.N m := Reference.width_widthShell _
  have hsw : (Reference.widthShell (Reference.referenceScratchWidth inst m)).width =
      scratchWidth inst.N m := Reference.width_widthShell _
  refine ⟨?_, ?_⟩
  · change _ ≤ max 2 (PhaseProductLowerer.Reference.referenceWorkspaceNeed L inst m).data
    unfold PhaseProductLowerer.Reference.referenceWorkspaceNeed shorWorkspaceNeedOf
      PhaseProductLowerer.Reference.referenceSiteReserve
    dsimp only
    rw [hwd, hww]
    omega
  · change _ ≤ max 1 (PhaseProductLowerer.Reference.referenceWorkspaceNeed L inst m).auxiliary
    unfold PhaseProductLowerer.Reference.referenceWorkspaceNeed shorWorkspaceNeedOf
      PhaseProductLowerer.Reference.referenceSiteReserve
    dsimp only
    rw [hww, hsw]
    omega

/-- **ForShor's reference layout for `standardPolicy2` holds the hybrid's `standardPolicy2`
pools**, at both levels, for every 2048-bit modulus: data reserve `≥ 2 + 43007`, work reserve
`≥ 1 + 87764` (`w = 2347`) / `≥ 1 + 87958` (`w = 2153`). -/
theorem referenceReserves_standard (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    {ℓ : ℕ} (hℓ : Level2048 ℓ) :
    43009 ≤ (referenceReserves standardLowerer inst ℓ).data ∧
      43008 ≤ (referenceReserves standardLowerer inst ℓ).work := by
  have h := referenceReserves_ge standardLowerer inst ℓ
  rw [scratchWidth_2048 hN, dataWidth_2048 hN] at h
  have e1 : standardLowerer.need 2049 2348 = (43007, 42708) := reserveNeed_2049_2348
  have e2 : (standardLowerer.need 2348 4399).1 = 87764 := reserveNeed_2348_4399
  have e3 : (standardLowerer.need 2049 2154).1 = 43007 := reserveNeed_2049_2154
  have e4 : (standardLowerer.need 2154 4205).1 = 87958 := reserveNeed_2154_4205
  rcases hℓ with rfl | rfl
  · rw [workWidth_m2048 hN, e1, e2] at h
    omega
  · rw [workWidth_m53 hN, e3, e4] at h
    omega

/-- **Every premise on ForShor's reference layout as built for `standardPolicy2`**, for every odd
2048-bit modulus, every multiplier coprime to it, both levels and every exponent control (the
coherent `x_i`; `i = 0` is the measured readout's recycled control). -/
theorem reference_premises_standard (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hodd : inst.N % 2 = 1) {ℓ : ℕ} (hℓ : Level2048 ℓ) {c : ℕ} (hc : Nat.Coprime c inst.N)
    (i : Fin (regSize (x inst.N (referenceReserves standardLowerer inst ℓ)).active)) :
    let hR := referenceReserves_ready standardLowerer inst ℓ
    let hctrl := coherentControl_outside (ℓ := ℓ) i
    FactoringProfile (ctx2048 hN hR hc hctrl) ∧ FullControlIsolated (ctx2048 hN hR hc hctrl) ∧
      Bench2048 (ctx2048 hN hR hc hctrl) ∧ P₀Capacity (ctx2048 hN hR hc hctrl) ∧
      CorePools (ctx2048 hN hR hc hctrl) (pools2048 hN hR hc hctrl 43008 43007) ∧
      CoreSitesFit standardLowerer (ctx2048 hN hR hc hctrl)
        (pools2048 hN hR hc hctrl 43008 43007) :=
  have h := referenceReserves_standard inst hN hℓ
  premises2048_standard hN _ hc _ hodd hℓ h.1 h.2

/-- The registers of that configuration are ForShor's own. -/
theorem reference_registers (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) {ℓ : ℕ} {c : ℕ} (hc : Nat.Coprime c inst.N) {ctrl : ℕ}
    (hctrl : ControlOutside inst.N ℓ (referenceReserves L inst ℓ) ctrl) :
    let hR := referenceReserves_ready L inst ℓ
    let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout L inst ℓ
    (ctx2048 hN hR hc hctrl).data = Lay.data ∧ (ctx2048 hN hR hc hctrl).work = Lay.work ∧
      (ctx2048 hN hR hc hctrl).scratch = Lay.scratch ∧ (ctx2048 hN hR hc hctrl).flag = Lay.flag :=
  ⟨rfl, rfl, rfl, rfl⟩

#print axioms algorithm1ExtraBitsNat_m53
#print axioms multiplier_coprime
#print axioms bench2048
#print axioms fit2048
#print axioms fit2048_standard
#print axioms fit2048_P₀
#print axioms standard_exists_iff
#print axioms P₀_exists_iff
#print axioms approxFit2048_standard
#print axioms iso2048_readouts
#print axioms premises2048_standard
#print axioms premises2048_P₀
#print axioms hybridCore2048_eval
#print axioms hybridCore2048_eval_standard
#print axioms hybridCore2048_eval_P₀
#print axioms hybridCore2048_reduced_intertwines
#print axioms hybridCore2048_peak
#print axioms hybridCore2048_peak_standard
#print axioms hybridCore2048_peak_P₀
#print axioms approxHybridCore2048_error
#print axioms approxHybridCore2048_error_standard
#print axioms referenceReserves_ge
#print axioms referenceReserves_standard
#print axioms reference_premises_standard
#print axioms reference_registers

end Hybrid
