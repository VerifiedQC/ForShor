import LowCore
import ScratchFreeConfig
import Premises2048
import ForShor.ShorVerification.Implementation.Readout.Proofs.GhostFreeSetup
import ForShor.ShorVerification.Implementation.Reference.Standard.Proofs.Readiness
import ForShor.ShorVerification.Implementation.Shor.Proofs.Correctness
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import ForShor.Lowering.Tree.Width

/-!
# The whole measured-readout (semiclassical) Shor circuit with the policy core

ForShor's semiclassical order-finding circuit `orderFindingSemiclassical` (`Readout/ShorStatement.lean`)
is `initY1` on the data register followed by `m` rounds on ONE recycled control qubit `c`, round `j`
being `H c ;; U j ;; ffPhase c j ;; H c ;; measureReset c` with `U j` the controlled multiplier by
`a^(2^(m-1-j)) mod N`. Here the same circuit is built in ForShor's lowered measurement language
`MLowGate`, with the policy-taking hybrid core substituted for `U j`, at `Model.qs`,
on the scratch-free configuration.

## The circuit

* `measuredCircuit y U c m = unitary (initY1Low y) ;; lowRounds U c m`: `initY1Low` is ForShor's
  `initY1` as a `LowGate` (`evalL_initY1Low`), `lowRounds` (`LowRounds.lean`) has ForShor's measure-reset and
  exact feed-forward phases (the measured route's exponent QFT).
* `ScratchFreeConfig.roundCfg a ha m j`: round `j`'s own configuration, the scratch-free
  configuration with multiplier `a^(2^(m-1-j)) mod N` (`withMultiplier`).
  `withMultiplier_widthOnly`: profile, pools, site fit, approximate fit, leaf capacity, base set,
  valuation, owned set, input code and entry-zero list do not depend on the multiplier, so one pool
  choice and one fit proof serve all rounds.
* `measuredHybrid P profile pl hpl hfit a ha m` (exact core) and
  `approxMeasuredHybrid … t1 t2 t5 a ha m` (approximate-CT core, lemma 8): round `j` runs
  `(roundCfg a ha m j).core` / `.approxCore` with the roots `Phases.ofFit hpl hfit`.

## Success (`lowRounds_dist_of_specs`)

* `hybridRound_error` / `approxHybridRound_error`: on `ValidSpan data N EntryZeroed` (inside the
  scratch-free input code, `validSpan_le_inputCode`) round `j` is within `stepErr K η` (exact) or
  `stepErr K η + ctBound w t1 + 2 ctBound (d+1) t2 + ctBound w t5` (approximate) of ForShor's ideal
  multiplier `idealCtrlModMul (a^(2^(m-1-j)) mod N)`, for any `ArithConst K`.
* `measuredHybrid_dist` / `approxMeasuredHybrid_dist`: the record distribution is within
  `2 ∑_{j<m} ε_j = 2 m ε` (ℓ¹) of ForShor's ideal semiclassical readout run from data `= 1`.
* `measuredHybrid_success` (`∃ K ≤ 1600`), `measuredHybrid_success_at_shorPrecision`, and the
  approximate versions: the conclusions of ForShor's ghost-free semiclassical theorems
  `Shor_correct_semiclassical_ghostfree` (`≥ κ / log(log₂ N + 1) - 2 m √(2Kη)`) and
  `Shor_correct_semiclassical_ghostfree_at_shorPrecision` / its lowered form
  `Shor_correct_semiclassical_lowered_ghostfree_at_shorPrecision` (`≥ κ / (2 log(log₂ N + 1))` at
  `η ≤ shorPrecisionRounds N m`), same `m = log₂(2N²)`, `Q = 2^m`, `r_found`, `verify`, `ord`, the
  same left side `probability_of_success_M`. The approximate core loses `2 m (ct allowance)` more.
  Proved from ForShor's own lemmas (`probability_of_success_M_ge_sub`,
  `semiclassical_success_eq_mass`, `successMass_ge_of_semantics`, `lowering_loss_le_half`);
  `GhostFree.lean` / `LoweredShor.lean` have no oleans in the package, so their theorems are not
  quoted as constants (the statement forms are copied).
* 2048: `measuredHybrid2048_success` (`∃ K ≤ 1600`), `measuredHybrid2048_success_level`
  (`≥ κ / (2 log(log₂ N + 1))` at both levels with no precision premise: `shorPrecisionRounds_2048`
  proves `2⁻⁵³ ≤ shorPrecisionRounds N (log₂(2N²))` for every 2048-bit `N`), and
  `approxMeasuredHybrid2048_success_standard` (`standardPolicy2`, `t = 85`, `w = 2347`).

## Peak (the frame lemma and `lowRounds_fact`)

* `measuredHybrid_fact`: from every `MeasuredSpace` live set `L` (`base ⊆ L`, live owned qubits in
  `base`) the whole circuit returns to `L` and peaks at `|L| + (if m = 0 then 0 else max hybridPhasePeaks)`;
  `measuredHybrid_peak` at `L = base` (control, flag, data, carry bit, work, Step-4 helper;
  `|base| = d + w + 4`), `measuredHybrid_peak_eq_core`: for `m ≠ 0` it equals one core's peak.
* 2048 (the reference layout, every odd 2048-bit `N`, every reserve size meeting the pool need):
  `measuredHybrid2048_peak` (any admissible policy), `measuredHybrid2048_peak_standard`
  (`4399 + 1154` at `w = 2347`, `4205 + 574` at `w = 2153`).
* ForShor's own measured reference on its reference layout (same registers, same control):
  `referenceMeasured_peak` (ForShor's `semiclassical_peak_eq`, its workspace hypothesis discharged by
  `refMeasured_workspaceOK`), `referenceMeasured_peak_2048` (`8796 + 6428` at `w = 2347`,
  `8408 + 6430` at `w = 2153`), and `measured_side_by_side_2048`.

## Scope

The approximate-CT core has no walk fact here, so only its success is stated here.
The `CleanStart` hypothesis (data zero, data reserve, work with reserve, flag and control zero) is
the scratch-free counterpart of ForShor's `SemiclassicalCleanInput` + `SemiclassicalWorkspaceCleanInput`.
-/

namespace Hybrid

open Shor Shor.Readout ArithmeticAQFT MeasureClass
open Shor.QubitCount

/-! ## The measured circuit with any `LowGate` multipliers -/

/-- ForShor's `initY1` (an `X` on the lowest data qubit) as a `LowGate`. -/
def initY1Low (y : Reg) : LowGate :=
  match y.qubits with
  | [] => .id
  | q :: _ => .X q

/-- **The whole measured circuit**: `initY1` on the data register, then `m` measured rounds on the
recycled control `c` with multipliers `U j` (ForShor's `orderFindingSemiclassical` shape). -/
def measuredCircuit (y : Reg) (U : ℕ → LowGate) (c m : ℕ) : MLowGate :=
  .seq (.unitary (initY1Low y)) (lowRounds U c m)

theorem evalL_initY1Low (y : Reg) (ψ : Model.qs.State) :
    LowerGateClass.evalL (qs := Model.qs) (initY1Low y) ψ = Model.qs.eval (initY1 y) ψ := by
  obtain ⟨l, hl⟩ := y
  cases l with
  | nil => exact (LowerGateClass.evalL_id ψ).trans (GateSemanticsCore.eval_id ψ).symm
  | cons q rest => exact LowerGateClass.evalL_X q ψ

/-- The run of the whole circuit is the run of the rounds from `initY1 |ψ⟩`. -/
theorem measuredCircuit_eval (y : Reg) (U : ℕ → LowGate) (c m : ℕ) (ψ : Model.qs.State) :
    (measuredCircuit y U c m).eval (MState.init ψ) =
      (lowRounds U c m).eval (MState.init (Model.qs.eval (initY1 y) ψ)) := by
  show (lowRounds U c m).eval ((MLowGate.unitary (initY1Low y)).eval (MState.init ψ)) = _
  congr 1
  funext r
  simp only [MLowGate.eval, MState.init]
  split_ifs
  · exact evalL_initY1Low y ψ
  · exact map_zero (lowL (qs := Model.qs) (initY1Low y))

section Peak

variable {P : ShorLoweringPolicy}

theorem initY1Low_fact {y : Reg} {L : Finset ℕ} (hy : ∀ q ∈ y.qubits, q ∈ L) :
    MFact P (.unitary (initY1Low y)) L L (L.card + 0) := by
  obtain ⟨l, hl⟩ := y
  cases l with
  | nil => exact MFact.of_walk (WalkFact.id (anc := scratchFor P.negation) (L := L))
  | cons q rest => exact MFact.of_walk (WalkFact.X P.negation (hy q (by simp)))

/-- **The whole measured circuit's peak.** With the data qubits and the control live and every
multiplier returning to `L` `e` above it, the circuit returns to `L` and peaks at
`|L| + (if m = 0 then 0 else e)`. -/
theorem measuredCircuit_fact (y : Reg) (U : ℕ → LowGate) {c : ℕ} {L : Finset ℕ} {e : ℕ}
    (hy : ∀ q ∈ y.qubits, q ∈ L) (hc : c ∈ L) (m : ℕ)
    (hU : ∀ j < m, MFact P (.unitary (U j)) L L (L.card + e)) :
    MFact P (measuredCircuit y U c m) L L (L.card + if m = 0 then 0 else e) :=
  (MFact.seq (initY1Low_fact hy) (lowRounds_fact_const U hc m hU)).congr_peak (by simp)

end Peak

/-- Success is stable under the ℓ¹ distance of the record distributions. -/
theorem success_ge_of_dist (T : ℕ → ℕ) (verify : ℕ → Bool) (m r : ℕ) (u v : MState Model.qs)
    {D B : ℝ} (hd : ∑ w : List.Vector Bool m, |recordProb u w.1 - recordProb v w.1| ≤ D)
    (hv : probability_of_success_M T verify m r (2 ^ m) v ≥ B) :
    probability_of_success_M T verify m r (2 ^ m) u ≥ B - D := by
  have := probability_of_success_M_ge_sub T verify m r (2 ^ m) rfl u v
  linarith

theorem instCoprime (inst : ShorOrderFindingInstance) : Nat.Coprime inst.a inst.N :=
  Nat.coprime_iff_gcd_eq_one.2 inst.coprime

theorem one_lt_inst (inst : ShorOrderFindingInstance) : 1 < inst.N := by
  have := inst.range
  omega

theorem log2_rounds_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Nat.log2 (2 * N ^ 2) := by
  rw [Nat.log2_eq_log_two]
  exact Nat.log_pos Nat.one_lt_two (by nlinarith)

/-- ForShor's per-multiplier constant at `1600` (`modMul_approx_valid_dist_1600`, re-proved in the
homogeneous `ArithConst` form). -/
theorem arithConst_1600 : ArithConst 1600 := by
  obtain ⟨K, _, hK, h⟩ := arithConst_exists
  intro η cfg ψ hψ
  refine (h η cfg ψ hψ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  unfold stepErr
  exact Real.sqrt_le_sqrt (by nlinarith [cfg.env.precision.1])

/-! ## Rounds on the scratch-free configuration -/

namespace ScratchFreeConfig

variable {η : ℝ} (sf : ScratchFreeConfig η)

/-- The configuration with another multiplier `c` (everything else unchanged). -/
def withMultiplier (c : ℕ) (hc : Nat.Coprime c sf.N) : ScratchFreeConfig η :=
  { sf with c := c, coprime := hc }

/-- Round `j` of `m`: the configuration multiplying by `a^(2^(m-1-j)) mod N`. -/
def roundCfg (a : ℕ) (ha : Nat.Coprime a sf.N) (m j : ℕ) : ScratchFreeConfig η :=
  sf.withMultiplier (a ^ (2 ^ (m - 1 - j)) % sf.N) (coprime_pow_mod a sf.N ha _)

/-- Every qubit the core's owned registers name (`coreOwned` without a context). -/
def owned : Finset ℕ :=
  (sf.ctrl :: sf.flag :: (sf.data.ownedQubits ++ sf.work.ownedQubits)).toFinset

/-- **Pools and fit are width-only**: profile, pools, site fit, approximate fit, leaf capacity,
base set, valuation, owned set, input code and entry-zero list of the configuration with any other
multiplier are those of `sf`. So one pool choice and one fit proof serve every round. -/
theorem withMultiplier_widthOnly (c : ℕ) (hc : Nat.Coprime c sf.N) (L : PhaseProductLowerer)
    (pl : PolicyPools) :
    ((sf.withMultiplier c hc).Profile ↔ sf.Profile) ∧
    ((sf.withMultiplier c hc).Pools pl ↔ sf.Pools pl) ∧
    ((sf.withMultiplier c hc).SitesFit L pl ↔ sf.SitesFit L pl) ∧
    (∀ t1 t2 t5, (sf.withMultiplier c hc).ApproxFit L pl t1 t2 t5 ↔ sf.ApproxFit L pl t1 t2 t5) ∧
    ((sf.withMultiplier c hc).LeafCapacity ↔ sf.LeafCapacity) ∧
    (sf.withMultiplier c hc).base = sf.base ∧
    (sf.withMultiplier c hc).valuation = sf.valuation ∧
    (sf.withMultiplier c hc).owned = sf.owned ∧
    (sf.withMultiplier c hc).inputCode = sf.inputCode ∧
    (sf.withMultiplier c hc).entryZero = sf.entryZero ∧
    (sf.withMultiplier c hc).data = sf.data ∧ (sf.withMultiplier c hc).work = sf.work ∧
    (sf.withMultiplier c hc).ctrl = sf.ctrl ∧ (sf.withMultiplier c hc).N = sf.N :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, fun _ _ _ => Iff.rfl,
    ⟨fun h => ⟨h.work, h.dataCarry⟩, fun h => ⟨h.work, h.dataCarry⟩⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem leafCapacity_withMultiplier {c : ℕ} {hc : Nat.Coprime c sf.N} (h : sf.LeafCapacity) :
    (sf.withMultiplier c hc).LeafCapacity :=
  ⟨h.work, h.dataCarry⟩

/-! ### The readout's side condition and the start -/

/-- The readout's side condition `L`: every `entryZero` qubit (data reserve, work with reserve,
flag) is zero. No scratch. -/
def EntryZeroed (b : Model.qs.Basis) : Prop :=
  ∀ q ∈ sf.entryZero, RegEncoding.bit q b = false

theorem validSpan_le_inputCode :
    ValidSpan (qs := Model.qs) sf.data.active sf.N sf.EntryZeroed ≤ sf.inputCode := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, ⟨hlt, hz⟩, rfl⟩
  exact Submodule.subset_span ⟨b, ⟨hlt, hz⟩, rfl⟩

theorem ctrl_not_mem_entryZero : sf.ctrl ∉ sf.entryZero := by
  simp only [entryZero, List.mem_append, List.mem_singleton, not_or]
  exact ⟨⟨fun h => sf.layout.2.2.2.1 (List.mem_append_right _ h), sf.layout.2.2.2.2.1⟩,
    sf.layout.2.2.2.2.2⟩

theorem ctrl_not_mem_data : sf.ctrl ∉ sf.data.active.qubits :=
  fun h => sf.layout.2.2.2.1 (List.mem_append_left _ h)

theorem data_not_mem_entryZero {q : ℕ} (hq : q ∈ sf.data.active.qubits) : q ∉ sf.entryZero := by
  simp only [entryZero, List.mem_append, List.mem_singleton, not_or]
  refine ⟨⟨fun h => sf.data.active_reserve_disjoint hq h,
    fun h => sf.circuit_workspace.2.2 (List.mem_append_left _ hq) h⟩, fun h => ?_⟩
  apply sf.layout.2.1
  rw [← h]
  exact List.mem_append_left _ hq

theorem entryZeroed_write_ctrl :
    ∀ x v, sf.EntryZeroed x → sf.EntryZeroed (RegEncoding.writeNat (qubitReg sf.ctrl) v x) := by
  intro x v hx q hq
  rw [RegEncoding.bit_writeNat_out _ _ _ _ (by
    rw [mem_qubitReg]; rintro rfl; exact sf.ctrl_not_mem_entryZero hq)]
  exact hx q hq

theorem entryZeroed_write_data :
    ∀ x v, sf.EntryZeroed x → sf.EntryZeroed (RegEncoding.writeNat sf.data.active v x) := by
  intro x v hx q hq
  rw [RegEncoding.bit_writeNat_out _ _ _ _ (fun h => sf.data_not_mem_entryZero h hq)]
  exact hx q hq

/-- The clean start of the measured circuit: data `0`, every `entryZero` qubit `0`, control `0`. -/
structure CleanStart (b0 : Model.qs.Basis) : Prop where
  data_zero : RegEncoding.toNat sf.data.active b0 = 0
  entry_zero : sf.EntryZeroed b0
  ctrl_zero : RegEncoding.bit sf.ctrl b0 = false

theorem regSize_data_pos : 0 < regSize sf.data.active := by
  by_contra h
  have h0 : regSize sf.data.active = 0 := by omega
  have hc := sf.data_capacity
  rw [ASize, h0, pow_zero] at hc
  have := sf.modulus_gt_one
  omega

/-- **The start.** `initY1 |b0⟩ = |b1⟩` with `b1 = b0 [data := 1]`; `b1` has data `1`, control `0`,
and `|b1⟩` is a unit vector of `InRangeOn ctrl data N EntryZeroed`. -/
theorem measuredStart {b0 : Model.qs.Basis} (hb0 : sf.CleanStart b0) :
    Model.qs.eval (initY1 sf.data.active) (Model.qs.ket b0) =
        Model.qs.ket (semiclassicalStartKet sf.data b0) ∧
      RegEncoding.toNat sf.data.active (semiclassicalStartKet (qs := Model.qs) sf.data b0) = 1 ∧
      RegEncoding.bit sf.ctrl (semiclassicalStartKet (qs := Model.qs) sf.data b0) = false ∧
      InRangeOn sf.ctrl sf.data.active sf.N sf.EntryZeroed
        (Model.qs.ket (semiclassicalStartKet sf.data b0)) ∧
      ‖Model.qs.ket (semiclassicalStartKet (qs := Model.qs) sf.data b0)‖ = 1 := by
  have hy1 : RegEncoding.toNat sf.data.active (semiclassicalStartKet (qs := Model.qs) sf.data b0) = 1 :=
    RegEncoding.toNat_writeNat_of_lt _ _ _ (lt_of_lt_of_le sf.modulus_gt_one sf.data_capacity)
  have hc1 : RegEncoding.bit sf.ctrl (semiclassicalStartKet (qs := Model.qs) sf.data b0) = false := by
    rw [semiclassicalStartKet, RegEncoding.bit_writeNat_out _ _ _ _ sf.ctrl_not_mem_data,
      hb0.ctrl_zero]
  have hP1 : sf.EntryZeroed (semiclassicalStartKet (qs := Model.qs) sf.data b0) :=
    sf.entryZeroed_write_data b0 1 hb0.entry_zero
  refine ⟨eval_initY1_start sf.data b0 sf.regSize_data_pos hb0.data_zero, hy1, hc1, ?_,
    ket_norm_one Model.qs _⟩
  exact Submodule.subset_span ⟨_, ⟨hc1, by rw [hy1]; exact sf.modulus_gt_one, hP1⟩, rfl⟩

/-! ### The cores of the rounds -/

/-- Round `j`'s exact policy core. -/
def hybridRound (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (a : ℕ) (ha : Nat.Coprime a sf.N) (m j : ℕ) :
    LowGate :=
  (sf.roundCfg a ha m j).core L profile pl (Phases.ofFit (sf := sf.roundCfg a ha m j) hpl hfit)

/-- Round `j`'s approximate-CT policy core (lemma 8). -/
def approxHybridRound (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (t1 t2 t5 : ℕ) (a : ℕ)
    (ha : Nat.Coprime a sf.N) (m j : ℕ) : LowGate :=
  (sf.roundCfg a ha m j).approxCore L profile pl
    (Phases.ofFit (sf := sf.roundCfg a ha m j) hpl hfit) t1 t2 t5

/-- **The whole measured-readout circuit with the exact policy core.** -/
def measuredHybrid (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (a : ℕ) (ha : Nat.Coprime a sf.N) (m : ℕ) :
    MLowGate :=
  measuredCircuit sf.data.active (sf.hybridRound L profile pl hpl hfit a ha m) sf.ctrl m

/-- **The whole measured-readout circuit with the approximate-CT policy core.** -/
def approxMeasuredHybrid (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (t1 t2 t5 : ℕ) (a : ℕ)
    (ha : Nat.Coprime a sf.N) (m : ℕ) : MLowGate :=
  measuredCircuit sf.data.active (sf.approxHybridRound L profile pl hpl hfit t1 t2 t5 a ha m)
    sf.ctrl m

theorem measuredHybrid_eq (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (a : ℕ) (ha : Nat.Coprime a sf.N) (m : ℕ) :
    sf.measuredHybrid L profile pl hpl hfit a ha m =
      measuredCircuit sf.data.active (sf.hybridRound L profile pl hpl hfit a ha m) sf.ctrl m := rfl

theorem approxMeasuredHybrid_eq (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (t1 t2 t5 : ℕ) (a : ℕ)
    (ha : Nat.Coprime a sf.N) (m : ℕ) :
    sf.approxMeasuredHybrid L profile pl hpl hfit t1 t2 t5 a ha m =
      measuredCircuit sf.data.active (sf.approxHybridRound L profile pl hpl hfit t1 t2 t5 a ha m)
        sf.ctrl m := rfl

/-! ### Per-round error against ForShor's ideal multiplier -/

set_option maxRecDepth 8192 in
/-- **Round `j`, exact core**: within `stepErr K η` of the ideal multiplier on the readout's valid
span. -/
theorem hybridRound_error {K : ℝ} (hK : ArithConst K) (L : PhaseProductLowerer) (hP : L.policy.Admissible)
    (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl)
    (hcap : sf.LeafCapacity) (a : ℕ) (ha : Nat.Coprime a sf.N) (m j : ℕ) :
    ∀ φ ∈ ValidSpan (qs := Model.qs) sf.data.active sf.N sf.EntryZeroed,
      ‖evalLowCLM (sf.hybridRound L profile pl hpl hfit a ha m j) φ -
          Model.qs.eval (Gate.idealCtrlModMul ((a ^ (2 ^ (m - 1 - j))) % sf.N) sf.N
            sf.data.active sf.ctrl) φ‖ ≤ stepErr K η * ‖φ‖ := by
  intro φ hφ
  have hin : φ ∈ (sf.roundCfg a ha m j).inputCode := sf.validSpan_le_inputCode hφ
  have hcap' := sf.leafCapacity_withMultiplier (c := a ^ (2 ^ (m - 1 - j)) % sf.N)
    (hc := coprime_pow_mod a sf.N ha _) hcap
  have he : evalLowCLM (sf.hybridRound L profile pl hpl hfit a ha m j) φ =
      (sf.roundCfg a ha m j).approxSpec φ :=
    (sf.roundCfg a ha m j).core_eval L hP profile pl hpl hfit
      (Phases.ofFit (sf := sf.roundCfg a ha m j) hpl hfit) hcap' hin
  rw [he]
  exact (sf.roundCfg a ha m j).approxSpec_error_of hK hcap' hin

/-- The approximate-CT allowance of one round (lemma 8): `ctBound w t1 + 2 ctBound (d+1) t2 +
ctBound w t5`. -/
noncomputable def ctAllowance (t1 t2 t5 : ℕ) : ℝ :=
  (ctBound (regSize sf.work.active) t1 : ℝ) +
    2 * (ctBound (regSize (sf.data.grow 1).active) t2 : ℝ) +
    (ctBound (regSize sf.work.active) t5 : ℝ)

set_option maxRecDepth 8192 in
/-- `approxCore_error` at a given arithmetic constant (re-proof of `ScratchFreeConfig.approxCore_error`
with the constant shared with the exact core). -/
theorem approxCore_error_of {K : ℝ} (hK : ArithConst K) (profile : sf.Profile)
    (L : PhaseProductLowerer) (hP : L.policy.Admissible) (pl : PolicyPools) (hpl : sf.Pools pl)
    (hfit : sf.SitesFit L pl) {t1 t2 t5 : ℕ} (hafit : sf.ApproxFit L pl t1 t2 t5)
    (r : sf.Phases L pl) (hcap : sf.LeafCapacity) {ψ : Model.State} (hψ : ψ ∈ sf.inputCode) :
    ‖evalLowCLM (sf.approxCore L profile pl r t1 t2 t5) ψ - sf.idealSpec ψ‖ ≤
      (stepErr K η + sf.ctAllowance t1 t2 t5) * ‖ψ‖ := by
  let g := sf.ghostAbove ∅
  have ha := approxHybridCoreWith_error_exact L hP (sf.withGhost g) profile pl hpl hfit hafit
    (r.toPolicy g) ψ (sf.inputCode_le_pools hpl hψ)
  have he : evalLowCLM (hybridCoreWith L (sf.withGhost g) profile pl (r.toPolicy g)) ψ =
      sf.approxSpec ψ := sf.core_eval L hP profile pl hpl hfit r hcap hψ
  rw [he] at ha
  have hb := sf.approxSpec_error_of hK hcap hψ
  change ‖evalLowCLM (approxHybridCoreWith L (sf.withGhost g) profile pl (r.toPolicy g) t1 t2 t5) ψ -
    sf.idealSpec ψ‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (sf.approxSpec ψ) _).trans ?_
  push_cast at ha
  have ha' : ‖evalLowCLM (approxHybridCoreWith L (sf.withGhost g) profile pl (r.toPolicy g)
      t1 t2 t5) ψ - sf.approxSpec ψ‖ ≤ ((ctBound (regSize sf.work.active) t1 : ℝ) +
        2 * (ctBound (regSize (sf.data.grow 1).active) t2 : ℝ) +
        (ctBound (regSize sf.work.active) t5 : ℝ)) * ‖ψ‖ := ha
  have e : (stepErr K η + sf.ctAllowance t1 t2 t5) * ‖ψ‖ = stepErr K η * ‖ψ‖ +
      ((ctBound (regSize sf.work.active) t1 : ℝ) +
        2 * (ctBound (regSize (sf.data.grow 1).active) t2 : ℝ) +
        (ctBound (regSize sf.work.active) t5 : ℝ)) * ‖ψ‖ := by
    unfold ctAllowance
    ring
  rw [e]
  linarith

set_option maxRecDepth 8192 in
/-- **Round `j`, approximate-CT core**: within `stepErr K η + ctAllowance` of the ideal multiplier
on the readout's valid span. -/
theorem approxHybridRound_error {K : ℝ} (hK : ArithConst K) (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl)
    (hfit : sf.SitesFit L pl) {t1 t2 t5 : ℕ} (hafit : sf.ApproxFit L pl t1 t2 t5)
    (hcap : sf.LeafCapacity) (a : ℕ) (ha : Nat.Coprime a sf.N) (m j : ℕ) :
    ∀ φ ∈ ValidSpan (qs := Model.qs) sf.data.active sf.N sf.EntryZeroed,
      ‖evalLowCLM (sf.approxHybridRound L profile pl hpl hfit t1 t2 t5 a ha m j) φ -
          Model.qs.eval (Gate.idealCtrlModMul ((a ^ (2 ^ (m - 1 - j))) % sf.N) sf.N
            sf.data.active sf.ctrl) φ‖ ≤ (stepErr K η + sf.ctAllowance t1 t2 t5) * ‖φ‖ := by
  intro φ hφ
  have hin : φ ∈ (sf.roundCfg a ha m j).inputCode := sf.validSpan_le_inputCode hφ
  have h := (sf.roundCfg a ha m j).approxCore_error_of hK profile L hP pl hpl hfit hafit
    (Phases.ofFit (sf := sf.roundCfg a ha m j) hpl hfit)
    (sf.leafCapacity_withMultiplier (c := a ^ (2 ^ (m - 1 - j)) % sf.N)
      (hc := coprime_pow_mod a sf.N ha _) hcap) hin
  exact h

/-! ### Distance of the record distributions -/

/-- **Measured circuit, any multipliers, ℓ¹ distance.** -/
theorem measuredCircuit_dist (U : ℕ → LowGate) (ε : ℕ → ℝ) (a : ℕ) (ha : Nat.Coprime a sf.N)
    (m : ℕ)
    (hU : ∀ j < m, ∀ φ ∈ ValidSpan (qs := Model.qs) sf.data.active sf.N sf.EntryZeroed,
      ‖evalLowCLM (U j) φ - Model.qs.eval (Gate.idealCtrlModMul ((a ^ (2 ^ (m - 1 - j))) % sf.N)
        sf.N sf.data.active sf.ctrl) φ‖ ≤ ε j * ‖φ‖)
    {b0 : Model.qs.Basis} (hb0 : sf.CleanStart b0) :
    ∑ w : List.Vector Bool m,
        |recordProb ((measuredCircuit sf.data.active U sf.ctrl m).eval
            (MState.init (Model.qs.ket b0))) w.1 -
          recordProb ((semiclassicalIdeal a sf.N m sf.data.active sf.ctrl).eval
            (MState.init (Model.qs.ket (semiclassicalStartKet sf.data b0)))) w.1|
      ≤ 2 * ∑ j ∈ Finset.range m, ε j := by
  obtain ⟨hinit, -, -, hin, hnorm⟩ := sf.measuredStart hb0
  rw [measuredCircuit_eval, hinit]
  exact lowRounds_dist_le_sum_errors_finite a sf.N m sf.data.active sf.ctrl sf.EntryZeroed
    sf.modulus_gt_one sf.data_capacity ha sf.ctrl_not_mem_data sf.entryZeroed_write_ctrl
    sf.entryZeroed_write_data _ hin hnorm U ε hU

/-- **Success bound, exact core**: the record distribution of the whole measured circuit is within
`2 m stepErr K η` (ℓ¹) of ForShor's ideal semiclassical readout (run from data `= 1`). -/
theorem measuredHybrid_dist {K : ℝ} (hK : ArithConst K) (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl)
    (hfit : sf.SitesFit L pl) (hcap : sf.LeafCapacity) (a : ℕ) (ha : Nat.Coprime a sf.N) (m : ℕ)
    {b0 : Model.qs.Basis} (hb0 : sf.CleanStart b0) :
    ∑ w : List.Vector Bool m,
        |recordProb ((sf.measuredHybrid L profile pl hpl hfit a ha m).eval
            (MState.init (Model.qs.ket b0))) w.1 -
          recordProb ((semiclassicalIdeal a sf.N m sf.data.active sf.ctrl).eval
            (MState.init (Model.qs.ket (semiclassicalStartKet sf.data b0)))) w.1|
      ≤ 2 * ((m : ℝ) * stepErr K η) := by
  have h := sf.measuredCircuit_dist (sf.hybridRound L profile pl hpl hfit a ha m)
    (fun _ => stepErr K η) a ha m
    (fun j _ => sf.hybridRound_error hK L hP profile pl hpl hfit hcap a ha m j) hb0
  rw [measuredHybrid_eq]
  refine h.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Success bound, approximate-CT core**: within `2 m (stepErr K η + ctAllowance)`. -/
theorem approxMeasuredHybrid_dist {K : ℝ} (hK : ArithConst K) (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl)
    (hfit : sf.SitesFit L pl) {t1 t2 t5 : ℕ} (hafit : sf.ApproxFit L pl t1 t2 t5)
    (hcap : sf.LeafCapacity) (a : ℕ) (ha : Nat.Coprime a sf.N) (m : ℕ)
    {b0 : Model.qs.Basis} (hb0 : sf.CleanStart b0) :
    ∑ w : List.Vector Bool m,
        |recordProb ((sf.approxMeasuredHybrid L profile pl hpl hfit t1 t2 t5 a ha m).eval
            (MState.init (Model.qs.ket b0))) w.1 -
          recordProb ((semiclassicalIdeal a sf.N m sf.data.active sf.ctrl).eval
            (MState.init (Model.qs.ket (semiclassicalStartKet sf.data b0)))) w.1|
      ≤ 2 * ((m : ℝ) * (stepErr K η + sf.ctAllowance t1 t2 t5)) := by
  have h := sf.measuredCircuit_dist (sf.approxHybridRound L profile pl hpl hfit t1 t2 t5 a ha m)
    (fun _ => stepErr K η + sf.ctAllowance t1 t2 t5) a ha m
    (fun j _ => sf.approxHybridRound_error hK L hP profile pl hpl hfit hafit hcap a ha m j) hb0
  rw [approxMeasuredHybrid_eq]
  refine h.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### The order-finding success probability -/

/-- **Success, any multipliers.** `m = log₂(2N²)` rounds, `Q = 2^m`, ForShor's `r_found`
post-processing: success `≥ κ / log(log₂ N + 1) - 2 ∑_{j<m} ε j`. -/
theorem measuredCircuit_success (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hNsf : sf.N = inst.N) (U : ℕ → LowGate) (ε : ℕ → ℝ)
    (hU : ∀ j < Nat.log2 (2 * inst.N ^ 2), ∀ φ ∈ ValidSpan (qs := Model.qs) sf.data.active sf.N
        sf.EntryZeroed,
      ‖evalLowCLM (U j) φ - Model.qs.eval (Gate.idealCtrlModMul
        ((inst.a ^ (2 ^ (Nat.log2 (2 * inst.N ^ 2) - 1 - j))) % sf.N) sf.N sf.data.active
          sf.ctrl) φ‖ ≤ ε j * ‖φ‖)
    {b0 : Model.qs.Basis} (hb0 : sf.CleanStart b0) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2))
        ((measuredCircuit sf.data.active U sf.ctrl (Nat.log2 (2 * inst.N ^ 2))).eval
          (MState.init (Model.qs.ket b0)))
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
        - 2 * ∑ j ∈ Finset.range (Nat.log2 (2 * inst.N ^ 2)), ε j := by
  have ha : Nat.Coprime inst.a sf.N := by rw [hNsf]; exact instCoprime inst
  obtain ⟨-, hy1, hc1, -, -⟩ := sf.measuredStart hb0
  refine success_ge_of_dist T _ _ _ _ _ (sf.measuredCircuit_dist U ε inst.a ha _ hU hb0) ?_
  rw [semiclassical_success_eq_mass T _ inst.a sf.N _ _ sf.data.active sf.ctrl _ sf.modulus_gt_one
    sf.data_capacity ha sf.ctrl_not_mem_data hy1 hc1, hNsf]
  exact successMass_ge_of_semantics Model.qs T hT inst

/-- The loss `2 m √(2 · 1600 · η)` is at most half the ideal bound below `shorPrecisionRounds`. -/
theorem half_loss (inst : ShorOrderFindingInstance) {η' : ℝ}
    (hη : η' ≤ shorPrecisionRounds inst.N (Nat.log2 (2 * inst.N ^ 2))) :
    2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * Real.sqrt (2 * (1600 * η'))
      ≤ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) - κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) := by
  have hN : 2 ≤ inst.N := by have := inst.range; omega
  have hx : 1 ≤ regSize (Reg.interval 0 (Nat.log2 (2 * inst.N ^ 2))) := by
    rw [regSize_interval]
    exact log2_rounds_pos hN
  have hloss := lowering_loss_le_half η' inst.N hN (Reg.interval 0 (Nat.log2 (2 * inst.N ^ 2))) hx
    (by rw [shorPrecision_eq_rounds, regSize_interval]; exact hη)
  rw [regSize_interval] at hloss
  have hlogNat : 0 < Nat.log2 inst.N := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_pos Nat.one_lt_two hN
  have hLpos : (0 : ℝ) < (Nat.log2 inst.N : ℝ) := by exact_mod_cast hlogNat
  have hhalf :
      κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) - κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1))
        = κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) := by
    field_simp
    ring
  linarith

section Success
variable (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance)
  (hNsf : sf.N = inst.N) (ha : Nat.Coprime inst.a sf.N) (L : PhaseProductLowerer)
  (hP : L.policy.Admissible) (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl)
  (hfit : sf.SitesFit L pl) (hcap : sf.LeafCapacity) {b0 : Model.qs.Basis}
  (hb0 : sf.CleanStart b0)
include hT hNsf hP hcap hb0

/-- **Order finding, exact core, at a given constant `K`**: the conclusion of ForShor's
`Shor_correct_semiclassical_ghostfree_of_modMul_bound`. -/
theorem measuredHybrid_success_of {K : ℝ} (hK : ArithConst K) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2))
        ((sf.measuredHybrid L profile pl hpl hfit inst.a ha (Nat.log2 (2 * inst.N ^ 2))).eval
          (MState.init (Model.qs.ket b0)))
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
        - 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * Real.sqrt (2 * (K * η)) := by
  have h := sf.measuredCircuit_success T hT inst hNsf
    (sf.hybridRound L profile pl hpl hfit inst.a ha (Nat.log2 (2 * inst.N ^ 2))) (fun _ => stepErr K η)
    (fun j _ => sf.hybridRound_error hK L hP profile pl hpl hfit hcap inst.a ha _ j) hb0
  have hsum : ∑ j ∈ Finset.range (Nat.log2 (2 * inst.N ^ 2)), (fun _ => stepErr K η) j
      = ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * Real.sqrt (2 * (K * η)) := by
    unfold stepErr
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum] at h
  rw [measuredHybrid_eq]
  linarith

/-- **Order finding, exact core, at `shorPrecisionRounds`**: the conclusion of ForShor's
`Shor_correct_semiclassical_ghostfree_at_shorPrecision` (and of its lowered form). -/
theorem measuredHybrid_success_at_shorPrecision
    (hη : η ≤ shorPrecisionRounds inst.N (Nat.log2 (2 * inst.N ^ 2))) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2))
        ((sf.measuredHybrid L profile pl hpl hfit inst.a ha (Nat.log2 (2 * inst.N ^ 2))).eval
          (MState.init (Model.qs.ket b0)))
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) := by
  have h := sf.measuredHybrid_success_of T hT inst hNsf ha L hP profile pl hpl hfit hcap hb0
    arithConst_1600
  have hl := half_loss inst hη
  linarith

/-- **Order finding, approximate-CT core, at a given constant `K`**: ForShor's bound with the
per-round error `stepErr K η + ctAllowance`. -/
theorem approxMeasuredHybrid_success_of {K : ℝ} (hK : ArithConst K) {t1 t2 t5 : ℕ}
    (hafit : sf.ApproxFit L pl t1 t2 t5) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2))
        ((sf.approxMeasuredHybrid L profile pl hpl hfit t1 t2 t5 inst.a ha
          (Nat.log2 (2 * inst.N ^ 2))).eval (MState.init (Model.qs.ket b0)))
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
        - 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) *
          (Real.sqrt (2 * (K * η)) + sf.ctAllowance t1 t2 t5) := by
  have h := sf.measuredCircuit_success T hT inst hNsf
    (sf.approxHybridRound L profile pl hpl hfit t1 t2 t5 inst.a ha (Nat.log2 (2 * inst.N ^ 2)))
    (fun _ => stepErr K η + sf.ctAllowance t1 t2 t5)
    (fun j _ => sf.approxHybridRound_error hK L hP profile pl hpl hfit hafit hcap inst.a ha _ j)
    hb0
  have hsum : ∑ j ∈ Finset.range (Nat.log2 (2 * inst.N ^ 2)),
      (fun _ => stepErr K η + sf.ctAllowance t1 t2 t5) j
      = ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) *
          (Real.sqrt (2 * (K * η)) + sf.ctAllowance t1 t2 t5) := by
    unfold stepErr
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum] at h
  rw [approxMeasuredHybrid_eq]
  linarith

/-- **Order finding, approximate-CT core, at `shorPrecisionRounds`**: success
`≥ κ / (2 log(log₂ N + 1)) - 2 m ctAllowance`. -/
theorem approxMeasuredHybrid_success_at_shorPrecision {t1 t2 t5 : ℕ}
    (hafit : sf.ApproxFit L pl t1 t2 t5)
    (hη : η ≤ shorPrecisionRounds inst.N (Nat.log2 (2 * inst.N ^ 2))) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2))
        ((sf.approxMeasuredHybrid L profile pl hpl hfit t1 t2 t5 inst.a ha
          (Nat.log2 (2 * inst.N ^ 2))).eval (MState.init (Model.qs.ket b0)))
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1))
        - 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * sf.ctAllowance t1 t2 t5 := by
  have h := sf.approxMeasuredHybrid_success_of T hT inst hNsf ha L hP profile pl hpl hfit hcap hb0
    arithConst_1600 hafit
  have hl := half_loss inst hη
  have e : 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) *
      (Real.sqrt (2 * (1600 * η)) + sf.ctAllowance t1 t2 t5) =
      2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * Real.sqrt (2 * (1600 * η)) +
        2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * sf.ctAllowance t1 t2 t5 := by ring
  linarith

end Success

/-- **Order finding, uniform constant** (the form of ForShor's
`Shor_correct_semiclassical_ghostfree`): one `K ≤ 1600`, chosen before everything, serves the exact
and the approximate core for every configuration, policy, pools and instance. -/
theorem measuredHybrid_success (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (sf : ScratchFreeConfig η) (inst : ShorOrderFindingInstance) (_ : sf.N = inst.N)
        (ha : Nat.Coprime inst.a sf.N) (L : PhaseProductLowerer), L.policy.Admissible →
        ∀ (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl),
        sf.LeafCapacity → ∀ (b0 : Model.qs.Basis), sf.CleanStart b0 →
        (probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
            (2 ^ Nat.log2 (2 * inst.N ^ 2))
            ((sf.measuredHybrid L profile pl hpl hfit inst.a ha (Nat.log2 (2 * inst.N ^ 2))).eval
              (MState.init (Model.qs.ket b0)))
          ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
            - 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) * Real.sqrt (2 * (K * η))) ∧
        ∀ (t1 t2 t5 : ℕ), sf.ApproxFit L pl t1 t2 t5 →
        probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
            (2 ^ Nat.log2 (2 * inst.N ^ 2))
            ((sf.approxMeasuredHybrid L profile pl hpl hfit t1 t2 t5 inst.a ha
              (Nat.log2 (2 * inst.N ^ 2))).eval (MState.init (Model.qs.ket b0)))
          ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
            - 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) *
              (Real.sqrt (2 * (K * η)) + sf.ctAllowance t1 t2 t5) := by
  obtain ⟨K, hK0, hK, harith⟩ := arithConst_exists
  refine ⟨K, hK0, hK, fun η sf inst hNsf ha L hP profile pl hpl hfit hcap b0 hb0 => ⟨?_, ?_⟩⟩
  · exact sf.measuredHybrid_success_of T hT inst hNsf ha L hP profile pl hpl hfit hcap hb0 harith
  · intro t1 t2 t5 hafit
    exact sf.approxMeasuredHybrid_success_of T hT inst hNsf ha L hP profile pl hpl hfit hcap hb0
      harith hafit

/-! ### The peak -/

section PeakSF
variable {L : PhaseProductLowerer}

/-- The scratch-free core's walk fact from `base` (lemma 12 via the ghost). -/
theorem core_walk (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (r : sf.Phases L pl) :
    WalkFact (scratchFor L.policy.negation) sf.base (sf.core L profile pl r)
      ((hybridPhasePeaksOf F.peak.need sf.data.width sf.work.width sf.valuation).foldr max 0) :=
  hybridCoreWith_walk hP F (sf.withGhost (sf.ghostAbove ∅)) profile pl hpl hfit
    (r.toPolicy (sf.ghostAbove ∅))

/-- Every qubit the scratch-free core's walk can make live is an owned qubit. -/
theorem core_reach (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl)
    (r : sf.Phases L pl) : reach (sf.core L profile pl r) ⊆ sf.owned :=
  hybridCoreWith_reach F (sf.withGhost (sf.ghostAbove ∅)) profile pl
    (r.toPolicy (sf.ghostAbove ∅)) hpl

/-- The live sets the measured circuit runs from: the base is live, and every live owned qubit
(control, flag, data and work with reserves, pools included) is a base qubit. -/
structure MeasuredSpace (L : Finset ℕ) : Prop where
  base_sub : sf.base ⊆ L
  owned_live : ∀ q ∈ L, q ∈ sf.owned → q ∈ sf.base

theorem measuredSpace_base : sf.MeasuredSpace sf.base := ⟨subset_rfl, fun _ h _ => h⟩

/-- Adding live qubits outside the owned registers (e.g. an idle exponent register) keeps a
`MeasuredSpace`. -/
theorem MeasuredSpace.union {L F : Finset ℕ} (h : sf.MeasuredSpace L)
    (hF : ∀ q ∈ F, q ∉ sf.owned) : sf.MeasuredSpace (L ∪ F) := by
  refine ⟨h.base_sub.trans Finset.subset_union_left, fun q hq ho => ?_⟩
  rcases Finset.mem_union.mp hq with hq | hq
  · exact h.owned_live q hq ho
  · exact absurd ho (hF q hq)

theorem data_mem_base {q : ℕ} (hq : q ∈ sf.data.active.qubits) : q ∈ sf.base := by
  simp only [base, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, mem_regQubitSet]
  tauto

theorem ctrl_mem_base : sf.ctrl ∈ sf.base := by
  simp only [base, Finset.mem_insert, true_or]

/-- **Peak, frame form.** From every `MeasuredSpace` live set `L`, the whole measured circuit
with the exact policy core returns to `L` and peaks at
`|L| + (if m = 0 then 0 else max hybridPhasePeaks)`: every round's core has the same term (the
peak terms are width-only). -/
theorem measuredHybrid_fact (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (a : ℕ) (ha : Nat.Coprime a sf.N) (m : ℕ)
    {Ls : Finset ℕ} (hL : sf.MeasuredSpace Ls) :
    MFact L.policy (sf.measuredHybrid L profile pl hpl hfit a ha m) Ls Ls
      (Ls.card + if m = 0 then 0 else
        (hybridPhasePeaksOf F.peak.need sf.data.width sf.work.width sf.valuation).foldr max 0) :=
  measuredCircuit_fact _ _ (fun _ hq => hL.base_sub (sf.data_mem_base hq))
    (hL.base_sub sf.ctrl_mem_base) m fun j _ =>
      MFact.of_walk (((sf.roundCfg a ha m j).core_walk hP F profile pl hpl hfit
        (Phases.ofFit (sf := sf.roundCfg a ha m j) hpl hfit)).of_superset_of_reach hL.base_sub
          ((sf.roundCfg a ha m j).core_reach F profile pl hpl _) hL.owned_live)

/-- **Peak from the hybrid base** (control, flag, data, carry bit, work, Step-4 helper), an
equality in ForShor's `MLowGate.peakQubitsFor L.policy.negation`: `d + w + 4 + max hybridPhasePeaks`
(for `m ≥ 1`), and the circuit returns to the base. -/
theorem measuredHybrid_peak (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (a : ℕ) (ha : Nat.Coprime a sf.N) (m : ℕ) :
    MLowGate.after (sf.measuredHybrid L profile pl hpl hfit a ha m) sf.base = sf.base ∧
      (sf.measuredHybrid L profile pl hpl hfit a ha m).peakQubitsFor L.policy.negation sf.base =
        sf.data.width + sf.work.width + 4 + if m = 0 then 0 else
          (hybridPhasePeaksOf F.peak.need sf.data.width sf.work.width sf.valuation).foldr max 0 := by
  have h := sf.measuredHybrid_fact hP F profile pl hpl hfit a ha m sf.measuredSpace_base
  rw [sf.base_card] at h
  exact h

/-- For `m ≥ 1` the whole circuit's peak is one round's core peak (`core_peak`). -/
theorem measuredHybrid_peak_eq_core (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (a : ℕ) (ha : Nat.Coprime a sf.N) {m : ℕ}
    (hm : m ≠ 0) (r : sf.Phases L pl) :
    (sf.measuredHybrid L profile pl hpl hfit a ha m).peakQubitsFor L.policy.negation sf.base =
      (sf.core L profile pl r).peakQubitsFor L.policy.negation sf.base := by
  rw [(sf.measuredHybrid_peak hP F profile pl hpl hfit a ha m).2, sf.core_peak hP F profile pl hpl hfit r,
    sf.base_card]
  simp only [hm, ↓reduceIte]

end PeakSF

end ScratchFreeConfig

/-! ## Universal `n`-bit instances (`n ∈ [128, 16384]`, the reference layout, every odd `n`-bit modulus) -/

section BenchN
open HybridLayout ForShor.Lowering.Tree

theorem one_lt_of_isNBit {n N : ℕ} (hn : inRange n) (hN : IsNBit n N) : 1 < N := by
  have hn1 : 1 ≤ n - 1 := by have := hn.1; omega
  exact (Nat.one_lt_two_pow (by omega)).trans_le hN.1

theorem dataWidth_of_isNBit {n N : ℕ} (hn : inRange n) (hN : IsNBit n N) : dataWidth N = n :=
  IsNBit.log2_two_mul (by have := hn.1; omega) hN

theorem rounds_ne_zero_of_isNBit {n N : ℕ} (hn : inRange n) (hN : IsNBit n N) :
    Nat.log2 (2 * N ^ 2) ≠ 0 :=
  (log2_rounds_pos (by have := one_lt_of_isNBit hn hN; omega)).ne'

variable {n N ℓ : ℕ} (hn : inRange n) (hN : IsNBit n N) {R : ReserveSizes} (hR : R.Ready)
  {c : ℕ} (hc : Nat.Coprime c N) {ctrl : ℕ} (hctrl : ControlOutside N ℓ R ctrl)

/-- **The concrete `n`-bit configuration.** -/
noncomputable abbrev cfgN : ModMulConfig (Reference.referencePrecision ℓ) :=
  config N ℓ R (one_lt_of_isNBit hn hN) hR.fits c hc ctrl hctrl

/-- Its arithmetic context. -/
noncomputable abbrev ctxN : ArithmeticContext := configContext (cfgN hn hN hR hc hctrl)

/-- The canonical pools of sizes `nx`, `nz` on it. -/
noncomputable abbrev poolsN (nx nz : ℕ) : PolicyPools :=
  canonicalPools (ctxN hn hN hR hc hctrl) nx nz

theorem profileN : FactoringProfile (ctxN hn hN hR hc hctrl) := factoringProfile

theorem isoN : FullControlIsolated (ctxN hn hN hR hc hctrl) := fullControlIsolated

theorem capN : P₀Capacity (ctxN hn hN hR hc hctrl) := p₀Capacity hR

theorem valuationN (hodd : N % 2 = 1) : valuation (ctxN hn hN hR hc hctrl) = 0 :=
  valuation_eq_zero_of_odd _ hodd

/-- **Any policy**: from a width-only fit `(nx, nz)` at the `n`-bit widths and one more reserve
qubit than each pool, the canonical pools satisfy `CorePools` and `CoreSitesFit`. -/
theorem fitN (hodd : N % 2 = 1) {L : PhaseProductLowerer} {nx nz : ℕ}
    (hx : nx + 1 ≤ R.data) (hz : nz + 1 ≤ R.work)
    (hfit : WidthFit L (coreSiteWidths n (workWidth N ℓ) 0) nx nz) :
    CorePools (ctxN hn hN hR hc hctrl) (poolsN hn hN hR hc hctrl nx nz) ∧
      CoreSitesFit L (ctxN hn hN hR hc hctrl) (poolsN hn hN hR hc hctrl nx nz) := by
  refine canonicalPools_fit hx hz ?_
  rw [dataWidth_of_isNBit hn hN, valuationN hn hN hR hc hctrl hodd]
  exact hfit

omit hc in
/-- The measured readout's scratch-free configuration at width `n`. -/
noncomputable abbrev measuredN : ScratchFreeConfig (Reference.referencePrecision ℓ) :=
  ScratchFreeConfig.ofModMul (cfgN hn hN hR (Nat.coprime_one_left N) hctrl)

omit hc in
theorem measuredN_roundCfg (a : ℕ) (ha : Nat.Coprime a N) (m j : ℕ) :
    (measuredN hn hN hR hctrl).roundCfg a ha m j =
      ScratchFreeConfig.ofModMul (cfgN hn hN hR (coprime_pow_mod a N ha (2 ^ (m - 1 - j))) hctrl) :=
  rfl

omit hc in
theorem measuredN_N : (measuredN hn hN hR hctrl).N = N := rfl

omit hc in
theorem measuredN_widths :
    (measuredN hn hN hR hctrl).data.width = n ∧
      (measuredN hn hN hR hctrl).work.width = workWidth N ℓ ∧
      (measuredN hn hN hR hctrl).valuation = valuation (ctxN hn hN hR (Nat.coprime_one_left N) hctrl) :=
  ⟨(data_width N R).trans (dataWidth_of_isNBit hn hN), work_width N ℓ R, rfl⟩

omit hc in
theorem measuredN_leafCapacity : (measuredN hn hN hR hctrl).LeafCapacity :=
  ScratchFreeConfig.leafCapacity_of _ (capN hn hN hR (Nat.coprime_one_left N) hctrl)

omit hc in
/-- **Peak at width `n`, any admissible policy** with a width-only fit the reserves hold: the whole
measured circuit with `m = log₂(2N²)` rounds peaks at `(n + w + 4) + max hybridPhasePeaks`. -/
theorem measuredHybridN_peak (hodd : N % 2 = 1) (L : PhaseProductLowerer) (hP : L.policy.Admissible)
    (F : PhaseProductLowerer.Facts L) {nx nz : ℕ} (hx : nx + 1 ≤ R.data) (hz : nz + 1 ≤ R.work)
    (hfit : WidthFit L (coreSiteWidths n (workWidth N ℓ) 0) nx nz)
    (a : ℕ) (ha : Nat.Coprime a N) :
    MLowGate.after ((measuredN hn hN hR hctrl).measuredHybrid L
        (profileN hn hN hR (Nat.coprime_one_left N) hctrl)
        (poolsN hn hN hR (Nat.coprime_one_left N) hctrl nx nz)
        (fitN hn hN hR (Nat.coprime_one_left N) hctrl hodd hx hz hfit).1
        (fitN hn hN hR (Nat.coprime_one_left N) hctrl hodd hx hz hfit).2 a ha
        (Nat.log2 (2 * N ^ 2))) (measuredN hn hN hR hctrl).base = (measuredN hn hN hR hctrl).base ∧
    ((measuredN hn hN hR hctrl).measuredHybrid L
        (profileN hn hN hR (Nat.coprime_one_left N) hctrl)
        (poolsN hn hN hR (Nat.coprime_one_left N) hctrl nx nz)
        (fitN hn hN hR (Nat.coprime_one_left N) hctrl hodd hx hz hfit).1
        (fitN hn hN hR (Nat.coprime_one_left N) hctrl hodd hx hz hfit).2 a ha
        (Nat.log2 (2 * N ^ 2))).peakQubitsFor L.policy.negation (measuredN hn hN hR hctrl).base =
      n + workWidth N ℓ + 4 + (hybridPhasePeaksOf F.peak.need n (workWidth N ℓ) 0).foldr max 0 := by
  have h := (measuredN hn hN hR hctrl).measuredHybrid_peak hP F
    (profileN hn hN hR (Nat.coprime_one_left N) hctrl)
    (poolsN hn hN hR (Nat.coprime_one_left N) hctrl nx nz)
    (fitN hn hN hR (Nat.coprime_one_left N) hctrl hodd hx hz hfit).1
    (fitN hn hN hR (Nat.coprime_one_left N) hctrl hodd hx hz hfit).2 a ha (Nat.log2 (2 * N ^ 2))
  obtain ⟨hd, hw, hv⟩ := measuredN_widths hn hN hR hctrl
  rw [hd, hw, hv, valuationN hn hN hR (Nat.coprime_one_left N) hctrl hodd] at h
  simp only [rounds_ne_zero_of_isNBit hn hN, ↓reduceIte] at h
  exact h

omit hn hN hR hc hctrl in
/-- **Order finding at any supported width `n`**, every odd `n`-bit instance, every admissible
policy with a width-only fit the reserves hold: one `K ≤ 1600` for all. -/
theorem measuredHybridN_success (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) :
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
              Real.sqrt (2 * (K * Reference.referencePrecision ℓ)) := by
  obtain ⟨K, hK0, hK, harith⟩ := arithConst_exists
  refine ⟨K, hK0, hK, ?_⟩
  intro n hn inst hN hodd ℓ R hR ctrl hctrl L hP nx nz hx hz hfit b0 hb0
  exact (measuredN hn hN hR hctrl).measuredHybrid_success_of T hT inst rfl _ L hP _ _ _ _
    (measuredN_leafCapacity hn hN hR hctrl) hb0 harith

omit hn hN hR hc hctrl in
/-- **Order finding at width `n` at `shorPrecisionRounds`**: success `≥ κ / (2 log(log₂ N + 1))`. -/
theorem measuredHybridN_success_at_shorPrecision (T : ℕ → ℕ)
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
  (measuredN hn hN hR hctrl).measuredHybrid_success_at_shorPrecision T hT inst rfl _ L hP _ _ _ _
    (measuredN_leafCapacity hn hN hR hctrl) hb0 hη

omit hn hN hR hc hctrl in
/-- **Order finding at width `n`, unconditional precision at `geometryLevel n`**:
discharges the precision premise via `geometryLevel_precision_universal`. -/
theorem measuredHybridN_success_geometryLevel (T : ℕ → ℕ)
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
  measuredHybridN_success_at_shorPrecision T hT hn inst hN hodd hR hctrl L hP hx hz hfit
    (geometryLevel_precision_universal hn hN) hb0

end BenchN

/-! ## The 2048-bit instances (the reference layout, every odd 2048-bit modulus) -/

section Bench2048
open HybridLayout

variable {N ℓ : ℕ} (hN : Is2048Bit N) {R : ReserveSizes} (hR : R.Ready) {ctrl : ℕ}
  (hctrl : ControlOutside N ℓ R ctrl)

/-- The measured readout's scratch-free configuration at 2048: the configuration on the reference
register family with template multiplier `1`, scratch forgotten (`ofModMul`). The rounds replace the
multiplier (`measured2048_roundCfg`). -/
noncomputable abbrev measured2048 : ScratchFreeConfig (Reference.referencePrecision ℓ) :=
  ScratchFreeConfig.ofModMul (cfg2048 hN hR (Nat.coprime_one_left N) hctrl)

/-- Round `j`'s configuration is the reference 2048 configuration with that round's multiplier. -/
theorem measured2048_roundCfg (a : ℕ) (ha : Nat.Coprime a N) (m j : ℕ) :
    (measured2048 hN hR hctrl).roundCfg a ha m j =
      ScratchFreeConfig.ofModMul (cfg2048 hN hR (coprime_pow_mod a N ha (2 ^ (m - 1 - j))) hctrl) :=
  rfl

theorem measured2048_N : (measured2048 hN hR hctrl).N = N := rfl

theorem measured2048_widths :
    (measured2048 hN hR hctrl).data.width = 2048 ∧
      (measured2048 hN hR hctrl).work.width = workWidth N ℓ ∧
      (measured2048 hN hR hctrl).valuation = valuation (ctx2048 hN hR (Nat.coprime_one_left N) hctrl) :=
  ⟨(data_width N R).trans (dataWidth_2048 hN), work_width N ℓ R, rfl⟩

theorem measured2048_leafCapacity : (measured2048 hN hR hctrl).LeafCapacity :=
  ScratchFreeConfig.leafCapacity_of _ (cap2048 hN hR (Nat.coprime_one_left N) hctrl)

theorem rounds_ne_zero_2048 {N : ℕ} (hN : Is2048Bit N) : Nat.log2 (2 * N ^ 2) ≠ 0 :=
  (log2_rounds_pos (by have := one_lt_of_is2048Bit hN; omega)).ne'

set_option exponentiation.threshold 2100 in
/-- **Peak at 2048, any admissible policy** with a width-only fit the reserves hold: the whole
measured circuit with `m = log₂(2N²)` rounds peaks at `(2048 + w + 4) + max hybridPhasePeaks`.
Corollary of `measuredHybridN_peak` at `n = 2048`. -/
theorem measuredHybrid2048_peak (hodd : N % 2 = 1) (L : PhaseProductLowerer) (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L)
    {nx nz : ℕ} (hx : nx + 1 ≤ R.data) (hz : nz + 1 ≤ R.work)
    (hfit : WidthFit L (coreSiteWidths 2048 (workWidth N ℓ) 0) nx nz)
    (a : ℕ) (ha : Nat.Coprime a N) :
    MLowGate.after ((measured2048 hN hR hctrl).measuredHybrid L
        (profile2048 hN hR (Nat.coprime_one_left N) hctrl)
        (pools2048 hN hR (Nat.coprime_one_left N) hctrl nx nz)
        (fit2048 hN hR (Nat.coprime_one_left N) hctrl hodd hx hz hfit).1
        (fit2048 hN hR (Nat.coprime_one_left N) hctrl hodd hx hz hfit).2 a ha
        (Nat.log2 (2 * N ^ 2))) (measured2048 hN hR hctrl).base = (measured2048 hN hR hctrl).base ∧
    ((measured2048 hN hR hctrl).measuredHybrid L
        (profile2048 hN hR (Nat.coprime_one_left N) hctrl)
        (pools2048 hN hR (Nat.coprime_one_left N) hctrl nx nz)
        (fit2048 hN hR (Nat.coprime_one_left N) hctrl hodd hx hz hfit).1
        (fit2048 hN hR (Nat.coprime_one_left N) hctrl hodd hx hz hfit).2 a ha
        (Nat.log2 (2 * N ^ 2))).peakQubitsFor L.policy.negation (measured2048 hN hR hctrl).base =
      2048 + workWidth N ℓ + 4 + (hybridPhasePeaksOf F.peak.need 2048 (workWidth N ℓ) 0).foldr max 0 :=
  measuredHybridN_peak (n := 2048) (by decide) hN hR hctrl hodd L hP F hx hz hfit a ha

/-- **Peak at 2048, `standardPolicy2`**: `4399 + 1154 = 5553` at `w = 2347`, `4205 + 574 = 4779`
at `w = 2153`, on the `(43008, 43007)` pools. -/
theorem measuredHybrid2048_peak_standard (hodd : N % 2 = 1) (hℓ : Level2048 ℓ)
    (hx : 43009 ≤ R.data) (hz : 43008 ≤ R.work) (a : ℕ) (ha : Nat.Coprime a N) :
    (ℓ = Reference.m2048 →
      ((measured2048 hN hR hctrl).measuredHybrid standardLowerer
          (profile2048 hN hR (Nat.coprime_one_left N) hctrl)
          (pools2048 hN hR (Nat.coprime_one_left N) hctrl 43008 43007)
          (fit2048_standard hN hR (Nat.coprime_one_left N) hctrl hodd hℓ hx hz).1
          (fit2048_standard hN hR (Nat.coprime_one_left N) hctrl hodd hℓ hx hz).2 a ha
          (Nat.log2 (2 * N ^ 2))).peakQubitsFor standardLowerer.policy.negation
          (measured2048 hN hR hctrl).base = 4399 + 1154) ∧
    (ℓ = m53 →
      ((measured2048 hN hR hctrl).measuredHybrid standardLowerer
          (profile2048 hN hR (Nat.coprime_one_left N) hctrl)
          (pools2048 hN hR (Nat.coprime_one_left N) hctrl 43008 43007)
          (fit2048_standard hN hR (Nat.coprime_one_left N) hctrl hodd hℓ hx hz).1
          (fit2048_standard hN hR (Nat.coprime_one_left N) hctrl hodd hℓ hx hz).2 a ha
          (Nat.log2 (2 * N ^ 2))).peakQubitsFor standardLowerer.policy.negation
          (measured2048 hN hR hctrl).base = 4205 + 574) := by
  have h := ((measured2048 hN hR hctrl).measuredHybrid_peak
    (standardPolicy_admissible 2 (by decide)) (PhaseProductLowerer.ofPolicyFacts standardPolicy2)
    (profile2048 hN hR (Nat.coprime_one_left N) hctrl)
    (pools2048 hN hR (Nat.coprime_one_left N) hctrl 43008 43007)
    (fit2048_standard hN hR (Nat.coprime_one_left N) hctrl hodd hℓ hx hz).1
    (fit2048_standard hN hR (Nat.coprime_one_left N) hctrl hodd hℓ hx hz).2 a ha
    (Nat.log2 (2 * N ^ 2))).2
  obtain ⟨hd, hw, hv⟩ := measured2048_widths hN hR hctrl
  rw [hd, hw, hv, valuation2048 hN hR (Nat.coprime_one_left N) hctrl hodd] at h
  simp only [rounds_ne_zero_2048 hN, ↓reduceIte] at h
  refine ⟨fun e => ?_, fun e => ?_⟩
  · subst e
    rw [workWidth_m2048 hN, foldr_max_standard_2347_facts] at h
    omega
  · subst e
    rw [workWidth_m53 hN, foldr_max_standard_2153_facts] at h
    omega

set_option exponentiation.threshold 2100 in
/-- **Order finding at 2048**, every odd 2048-bit instance, every admissible policy with a
width-only fit the reserves hold, exact and approximate core: one `K ≤ 1600` for all.
Corollary of `measuredHybridN_success` at `n = 2048`. -/
theorem measuredHybrid2048_success (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1)
        {ℓ : ℕ} {R : ReserveSizes} (hR : R.Ready) {ctrl : ℕ}
        (hctrl : ControlOutside inst.N ℓ R ctrl) (L : PhaseProductLowerer), L.policy.Admissible →
      ∀ {nx nz : ℕ} (hx : nx + 1 ≤ R.data) (hz : nz + 1 ≤ R.work)
        (hfit : WidthFit L (coreSiteWidths 2048 (workWidth inst.N ℓ) 0) nx nz)
        (b0 : Model.qs.Basis), (measured2048 hN hR hctrl).CleanStart b0 →
        probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
            (2 ^ Nat.log2 (2 * inst.N ^ 2))
            (((measured2048 hN hR hctrl).measuredHybrid L
                (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
                (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl nx nz)
                (fit2048 hN hR (Nat.coprime_one_left inst.N) hctrl hodd hx hz hfit).1
                (fit2048 hN hR (Nat.coprime_one_left inst.N) hctrl hodd hx hz hfit).2
                inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))).eval
              (MState.init (Model.qs.ket b0)))
          ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
            - 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) *
              Real.sqrt (2 * (K * Reference.referencePrecision ℓ)) := by
  obtain ⟨K, hK0, hK, h⟩ := measuredHybridN_success T hT
  exact ⟨K, hK0, hK, fun inst hN => h 2048 (by decide) inst hN⟩

set_option exponentiation.threshold 2100 in
/-- **Order finding at 2048 at `shorPrecisionRounds`**: success `≥ κ / (2 log(log₂ N + 1))`.
Corollary of `measuredHybridN_success_at_shorPrecision` at `n = 2048`. -/
theorem measuredHybrid2048_success_at_shorPrecision (T : ℕ → ℕ)
    (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ} {R : ReserveSizes} (hR : R.Ready)
    {ctrl : ℕ} (hctrl : ControlOutside inst.N ℓ R ctrl) (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) {nx nz : ℕ} (hx : nx + 1 ≤ R.data) (hz : nz + 1 ≤ R.work)
    (hfit : WidthFit L (coreSiteWidths 2048 (workWidth inst.N ℓ) 0) nx nz)
    (hη : Reference.referencePrecision ℓ ≤ shorPrecisionRounds inst.N (Nat.log2 (2 * inst.N ^ 2)))
    {b0 : Model.qs.Basis} (hb0 : (measured2048 hN hR hctrl).CleanStart b0) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2))
        (((measured2048 hN hR hctrl).measuredHybrid L
            (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
            (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl nx nz)
            (fit2048 hN hR (Nat.coprime_one_left inst.N) hctrl hodd hx hz hfit).1
            (fit2048 hN hR (Nat.coprime_one_left inst.N) hctrl hodd hx hz hfit).2
            inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))).eval
          (MState.init (Model.qs.ket b0)))
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) :=
  measuredHybridN_success_at_shorPrecision T hT (n := 2048) (by decide) inst hN hodd hR hctrl L
    hP hx hz hfit hη hb0

-- `Is2048Bit` unfolds to `2 ^ 2047 ≤ N`, past the default threshold of 256.
set_option exponentiation.threshold 2100 in
/-- **ForShor's precision condition holds at both 2048 levels**: for every 2048-bit modulus,
`2⁻⁵³ ≤ shorPrecisionRounds N (log₂(2N²))`: the `n = 2048` case of
`ForShor.Lowering.Tree.precision_universal` (`precisionExp 2048 = 53`). -/
theorem shorPrecisionRounds_2048 {N : ℕ} (hN : Is2048Bit N) :
    (1 : ℝ) / 2 ^ 53 ≤ shorPrecisionRounds N (Nat.log2 (2 * N ^ 2)) := by
  have h := ForShor.Lowering.Tree.precision_universal (n := 2048) (by decide) hN
  rw [ForShor.Lowering.Tree.precisionExp_2048] at h
  exact h

theorem referencePrecision_le_shorPrecisionRounds {N ℓ : ℕ} (hN : Is2048Bit N)
    (hℓ : Level2048 ℓ) :
    Reference.referencePrecision ℓ ≤ shorPrecisionRounds N (Nat.log2 (2 * N ^ 2)) := by
  refine le_trans ?_ (shorPrecisionRounds_2048 hN)
  rcases hℓ with rfl | rfl
  · rw [referencePrecision_m2048]
    norm_num
  · exact referencePrecision_m53.le

/-- **Order finding at 2048, unconditional precision**: at both levels (`w = 2347` and
`w = 2153`), every odd 2048-bit instance, every admissible policy with a width-only fit the reserves
hold, success `≥ κ / (2 log(log₂ N + 1))`. -/
theorem measuredHybrid2048_success_level (T : ℕ → ℕ)
    (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {ℓ : ℕ} (hℓ : Level2048 ℓ) {R : ReserveSizes}
    (hR : R.Ready) {ctrl : ℕ} (hctrl : ControlOutside inst.N ℓ R ctrl) (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) {nx nz : ℕ} (hx : nx + 1 ≤ R.data) (hz : nz + 1 ≤ R.work)
    (hfit : WidthFit L (coreSiteWidths 2048 (workWidth inst.N ℓ) 0) nx nz)
    {b0 : Model.qs.Basis} (hb0 : (measured2048 hN hR hctrl).CleanStart b0) :
    probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
        (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
        (2 ^ Nat.log2 (2 * inst.N ^ 2))
        (((measured2048 hN hR hctrl).measuredHybrid L
            (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
            (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl nx nz)
            (fit2048 hN hR (Nat.coprime_one_left inst.N) hctrl hodd hx hz hfit).1
            (fit2048 hN hR (Nat.coprime_one_left inst.N) hctrl hodd hx hz hfit).2
            inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))).eval
          (MState.init (Model.qs.ket b0)))
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) :=
  measuredHybrid2048_success_at_shorPrecision T hT inst hN hodd hR hctrl L hP hx hz hfit
    (referencePrecision_le_shorPrecisionRounds hN hℓ) hb0

/-- The approximate-CT allowance at 2048, `standardPolicy2`'s measured cutoffs. -/
theorem measured2048_ctAllowance (hℓ : ℓ = Reference.m2048) (t : ℕ) :
    (measured2048 hN hR hctrl).ctAllowance t t t =
      (ctBound 2347 t : ℝ) + 2 * (ctBound 2049 t : ℝ) + (ctBound 2347 t : ℝ) := by
  have hw : regSize (measured2048 hN hR hctrl).work.active = 2347 := by
    rw [← workWidth_m2048 hN, ← hℓ]
    exact regSize_work_2048 hN hR (Nat.coprime_one_left N) hctrl
  have hd : regSize ((measured2048 hN hR hctrl).data.grow 1).active = 2049 :=
    regSize_dataCarry_2048 hN hR (Nat.coprime_one_left N) hctrl
  rw [ScratchFreeConfig.ctAllowance, hw, hd]

/-- **Order finding at 2048, approximate-CT core, `standardPolicy2` at `w = 2347`, `t = 85`.** -/
theorem approxMeasuredHybrid2048_success_standard (T : ℕ → ℕ)
    (hT : ContinuedFractionSearchComplete T) :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1)
        {R : ReserveSizes} (hR : R.Ready) (hx : 43009 ≤ R.data) (hz : 43008 ≤ R.work) {ctrl : ℕ}
        (hctrl : ControlOutside inst.N Reference.m2048 R ctrl)
        (b0 : Model.qs.Basis), (measured2048 hN hR hctrl).CleanStart b0 →
        probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (Nat.log2 (2 * inst.N ^ 2)) (ord inst.a inst.N inst.coprime)
            (2 ^ Nat.log2 (2 * inst.N ^ 2))
            (((measured2048 hN hR hctrl).approxMeasuredHybrid standardLowerer
                (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
                (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 43008 43007)
                (fit2048_standard hN hR (Nat.coprime_one_left inst.N) hctrl hodd (Or.inl rfl)
                  hx hz).1
                (fit2048_standard hN hR (Nat.coprime_one_left inst.N) hctrl hodd (Or.inl rfl)
                  hx hz).2
                85 85 85 inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))).eval
              (MState.init (Model.qs.ket b0)))
          ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
            - 2 * ((Nat.log2 (2 * inst.N ^ 2) : ℕ) : ℝ) *
              (Real.sqrt (2 * (K * (1 / 2 ^ 150))) +
                ((ctBound 2347 85 : ℝ) + 2 * (ctBound 2049 85 : ℝ) + (ctBound 2347 85 : ℝ))) := by
  obtain ⟨K, hK0, hK, harith⟩ := arithConst_exists
  refine ⟨K, hK0, hK, ?_⟩
  intro inst hN hodd R hR hx hz ctrl hctrl b0 hb0
  have hfit := fit2048_standard hN hR (Nat.coprime_one_left inst.N) hctrl hodd (Or.inl rfl) hx hz
  have hafit : (measured2048 hN hR hctrl).ApproxFit standardLowerer
      (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 43008 43007) 85 85 85 :=
    (approxFit2048_standard hN hR (Nat.coprime_one_left inst.N) hctrl hodd (Or.inl rfl) hx hz).1 rfl
  have h := (measured2048 hN hR hctrl).approxMeasuredHybrid_success_of T hT inst rfl
    (instCoprime inst) standardLowerer (standardPolicy_admissible 2 (by decide))
    (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
    (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 43008 43007) hfit.1 hfit.2
    (measured2048_leafCapacity hN hR hctrl) hb0 harith hafit
  have e : Real.sqrt (2 * (K * Reference.referencePrecision Reference.m2048)) =
      Real.sqrt (2 * (K * (1 / 2 ^ 150))) := by
    rw [referencePrecision_m2048]
  rw [measured2048_ctAllowance hN hR hctrl rfl, e] at h
  exact h

end Bench2048

/-! ## ForShor's own measured reference, on its reference layout -/

section Reference
open HybridLayout

variable (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (ℓ : ℕ)

/-- The measured readout's control on ForShor's reference layout: its first exponent qubit
(ForShor's `Readout.referenceControl`, `firstControl`). -/
abbrev refControl : ℕ := firstControl inst.N (referenceReserves (PhaseProductLowerer.ofPolicy P) inst ℓ) (one_lt_inst inst)

private theorem reg_qubits_eq_get (r : Reg) (h : 0 < regSize r) :
    r.qubits = r.get ⟨0, h⟩ :: r.qubits.tail := by
  obtain ⟨l, hnd⟩ := r
  cases l with
  | nil => simp [regSize, Reg.width] at h
  | cons q rest => rfl

theorem refX_qubits_eq :
    (Reference.allocateReferenceLayout P inst ℓ).x.active.qubits =
      refControl P inst ℓ :: (Reference.allocateReferenceLayout P inst ℓ).x.active.qubits.tail :=
  reg_qubits_eq_get _ (x_active_pos _ (one_lt_inst inst))

/-- **ForShor's lowering workspace for its measured reference circuit** at the reference layout,
for every number of rounds (re-proof of ForShor's `referenceSemiclassicalWorkspaceOK`, whose module
has no oleans in the package). -/
theorem refMeasured_workspaceOK (m : ℕ) :
    MGate.WorkspaceOK P (orderFindingSemiclassical inst.a inst.N (refControl P inst ℓ) m
      (Reference.allocateReferenceLayout P inst ℓ).data
      (Reference.allocateReferenceLayout P inst ℓ).work
      (Reference.allocateReferenceLayout P inst ℓ).scratch
      (Reference.allocateReferenceLayout P inst ℓ).flag
      (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
      (Reference.reference_step4Workspace P inst ℓ)) := by
  have hws := Reference.reference_gateWorkspaceOK P inst ℓ
  have hcore : Policy.GateWorkspaceOK P
      (CmodMulInPlaceCore ((inst.a ^ (2 ^ 0)) % inst.N) inst.N (refControl P inst ℓ)
        (Reference.allocateReferenceLayout P inst ℓ).data
        (Reference.allocateReferenceLayout P inst ℓ).work
        (Reference.allocateReferenceLayout P inst ℓ).scratch
        (Reference.allocateReferenceLayout P inst ℓ).flag
        (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
        (Reference.reference_step4Workspace P inst ℓ)) := by
    have h3 := hws.2.2.1
    unfold modExpApproxValid at h3
    rw [refX_qubits_eq P inst ℓ] at h3
    exact h3.1
  have hr : ∀ k, MGate.WorkspaceOK P (readoutRounds
      (semiclassicalMultipliers inst.a inst.N (refControl P inst ℓ) m
        (Reference.allocateReferenceLayout P inst ℓ).data
        (Reference.allocateReferenceLayout P inst ℓ).work
        (Reference.allocateReferenceLayout P inst ℓ).scratch
        (Reference.allocateReferenceLayout P inst ℓ).flag
        (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
        (Reference.reference_step4Workspace P inst ℓ)) (refControl P inst ℓ) k) := by
    intro k
    induction k with
    | zero => exact trivial
    | succ k ih => exact ⟨ih, trivial, hcore, trivial, trivial, trivial⟩
  exact ⟨hws.2.1, hr m⟩

theorem refMeasured_layout :
    SemiclassicalLayout (refControl P inst ℓ) (Reference.allocateReferenceLayout P inst ℓ).data
      (Reference.allocateReferenceLayout P inst ℓ).work
      (Reference.allocateReferenceLayout P inst ℓ).scratch
      (Reference.allocateReferenceLayout P inst ℓ).flag :=
  have hctrl : ControlOutside inst.N ℓ (referenceReserves (PhaseProductLowerer.ofPolicy P) inst ℓ) (refControl P inst ℓ) :=
    firstControl_outside (one_lt_inst inst)
  ⟨hctrl.not_data, hctrl.not_work, hctrl.not_scratch, hctrl.ne_flag⟩

/-- **ForShor's measured reference peak** (`semiclassical_peak_eq`) on its reference layout, with
the measured control: from `orderFindingBaseSetSC` (control, data with carry bit, work, scratch,
flag) the lowered reference circuit peaks at
`(1 + (d + 1) + w + sW + 1) + (if m = 0 then 0 else orderFindingPeakSC P d w sW)`. -/
theorem referenceMeasured_peak (hP : P.Admissible) (m : ℕ) :
    MLowGate.after (orderFindingSemiclassicalLow P inst.a inst.N (refControl P inst ℓ) m
        (Reference.allocateReferenceLayout P inst ℓ).data
        (Reference.allocateReferenceLayout P inst ℓ).work
        (Reference.allocateReferenceLayout P inst ℓ).scratch
        (Reference.allocateReferenceLayout P inst ℓ).flag
        (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
        (Reference.reference_step4Workspace P inst ℓ) (refMeasured_workspaceOK P inst ℓ m))
        (orderFindingBaseSetSC (refControl P inst ℓ)
          (Reference.allocateReferenceLayout P inst ℓ).data
          (Reference.allocateReferenceLayout P inst ℓ).work
          (Reference.allocateReferenceLayout P inst ℓ).scratch
          (Reference.allocateReferenceLayout P inst ℓ).flag) =
      orderFindingBaseSetSC (refControl P inst ℓ)
          (Reference.allocateReferenceLayout P inst ℓ).data
          (Reference.allocateReferenceLayout P inst ℓ).work
          (Reference.allocateReferenceLayout P inst ℓ).scratch
          (Reference.allocateReferenceLayout P inst ℓ).flag ∧
    (orderFindingSemiclassicalLow P inst.a inst.N (refControl P inst ℓ) m
        (Reference.allocateReferenceLayout P inst ℓ).data
        (Reference.allocateReferenceLayout P inst ℓ).work
        (Reference.allocateReferenceLayout P inst ℓ).scratch
        (Reference.allocateReferenceLayout P inst ℓ).flag
        (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
        (Reference.reference_step4Workspace P inst ℓ) (refMeasured_workspaceOK P inst ℓ m)).peakQubitsFor
        P.negation (orderFindingBaseSetSC (refControl P inst ℓ)
          (Reference.allocateReferenceLayout P inst ℓ).data
          (Reference.allocateReferenceLayout P inst ℓ).work
          (Reference.allocateReferenceLayout P inst ℓ).scratch
          (Reference.allocateReferenceLayout P inst ℓ).flag) =
      (1 + (dataWidth inst.N + 1) + workWidth inst.N ℓ + scratchWidth inst.N ℓ + 1) +
        if m = 0 then 0 else
          Policy.orderFindingPeakSC P (dataWidth inst.N) (workWidth inst.N ℓ) (scratchWidth inst.N ℓ) := by
  have h := semiclassical_peak_eq P hP inst.a inst.N (refControl P inst ℓ) m
    (Reference.allocateReferenceLayout P inst ℓ).data (Reference.allocateReferenceLayout P inst ℓ).work
    (Reference.allocateReferenceLayout P inst ℓ).scratch (Reference.allocateReferenceLayout P inst ℓ).flag
    (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
    (Reference.reference_step4Workspace P inst ℓ) (refMeasured_workspaceOK P inst ℓ m)
    (refMeasured_layout P inst ℓ)
  rw [orderFindingBaseSetSC_card (y := (Reference.allocateReferenceLayout P inst ℓ).data)
    (work := (Reference.allocateReferenceLayout P inst ℓ).work)
    (scratch := (Reference.allocateReferenceLayout P inst ℓ).scratch)
    (flag := (Reference.allocateReferenceLayout P inst ℓ).flag)
    (Reference.reference_modMulCircuitWorkspaceOK P inst ℓ)
    (Reference.reference_step4Workspace P inst ℓ) (refMeasured_layout P inst ℓ)] at h
  have hd : (Reference.allocateReferenceLayout P inst ℓ).data.width = dataWidth inst.N :=
    data_width inst.N (referenceReserves (PhaseProductLowerer.ofPolicy P) inst ℓ)
  have hw : (Reference.allocateReferenceLayout P inst ℓ).work.width = workWidth inst.N ℓ :=
    work_width inst.N ℓ (referenceReserves (PhaseProductLowerer.ofPolicy P) inst ℓ)
  have hs : (Reference.allocateReferenceLayout P inst ℓ).scratch.width = scratchWidth inst.N ℓ :=
    scratch_width inst.N ℓ (referenceReserves (PhaseProductLowerer.ofPolicy P) inst ℓ)
  rw [hd, hw, hs] at h
  exact h

theorem orderFindingPeakSC_standard_2347 :
    Policy.orderFindingPeakSC standardPolicy2 2048 2347 4398 = 6428 := by
  rw [orderFindingPeakSC_eq standardPolicy2 2048 0 2347 0 4398 0, Rec.modMulPeakWith,
    baselineTerms_standard.1]
  rfl

theorem orderFindingPeakSC_standard_2153 :
    Policy.orderFindingPeakSC standardPolicy2 2048 2153 4204 = 6430 := by
  rw [orderFindingPeakSC_eq standardPolicy2 2048 0 2153 0 4204 0, Rec.modMulPeakWith,
    baselineTerms_standard.2]
  rfl

/-- **ForShor's measured reference at 2048, `standardPolicy2`**: `8796 + 6428 = 15224` at
`w = 2347` (scratch `4398`), `8408 + 6430 = 14838` at `w = 2153` (scratch `4204`), for every
2048-bit instance, with `m = log₂(2N²)` rounds. -/
theorem referenceMeasured_peak_2048 (hN : Is2048Bit inst.N) :
    (ℓ = Reference.m2048 →
      (orderFindingSemiclassicalLow standardPolicy2 inst.a inst.N (refControl standardPolicy2 inst ℓ)
          (Nat.log2 (2 * inst.N ^ 2))
          (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).data
          (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).work
          (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).scratch
          (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).flag
          (Reference.reference_modMulCircuitWorkspaceOK standardPolicy2 inst ℓ)
          (Reference.reference_step4Workspace standardPolicy2 inst ℓ)
          (refMeasured_workspaceOK standardPolicy2 inst ℓ _)).peakQubitsFor
          standardPolicy2.negation (orderFindingBaseSetSC (refControl standardPolicy2 inst ℓ)
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).data
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).work
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).scratch
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).flag) = 8796 + 6428) ∧
    (ℓ = m53 →
      (orderFindingSemiclassicalLow standardPolicy2 inst.a inst.N (refControl standardPolicy2 inst ℓ)
          (Nat.log2 (2 * inst.N ^ 2))
          (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).data
          (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).work
          (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).scratch
          (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).flag
          (Reference.reference_modMulCircuitWorkspaceOK standardPolicy2 inst ℓ)
          (Reference.reference_step4Workspace standardPolicy2 inst ℓ)
          (refMeasured_workspaceOK standardPolicy2 inst ℓ _)).peakQubitsFor
          standardPolicy2.negation (orderFindingBaseSetSC (refControl standardPolicy2 inst ℓ)
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).data
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).work
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).scratch
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).flag) = 8408 + 6430) := by
  have h := (referenceMeasured_peak standardPolicy2 inst ℓ (standardPolicy_admissible 2 (by decide))
    (Nat.log2 (2 * inst.N ^ 2))).2
  rw [scratchWidth_2048 hN, dataWidth_2048 hN] at h
  simp only [rounds_ne_zero_2048 hN, ↓reduceIte] at h
  refine ⟨fun e => ?_, fun e => ?_⟩
  · subst e
    rw [workWidth_m2048 hN, orderFindingPeakSC_standard_2347] at h
    omega
  · subst e
    rw [workWidth_m53 hN, orderFindingPeakSC_standard_2153] at h
    omega

/-- **Side by side on ForShor's reference layout** (built for `standardPolicy2`), every odd 2048-bit
instance, the same registers and the same measured control, `m = log₂(2N²)` rounds, both in ForShor's
`MLowGate.peakQubitsFor standardPolicy2.negation`: the measured circuit with the policy hybrid core
from its base (`4399 + 1154` at `w = 2347`, `4205 + 574` at `w = 2153`) and ForShor's own measured
reference from `orderFindingBaseSetSC` (`8796 + 6428`, `8408 + 6430`). -/
theorem measured_side_by_side_2048 (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1)
    (hℓ : Level2048 ℓ) :
    let R := referenceReserves standardLowerer inst ℓ
    let hR := referenceReserves_ready standardLowerer inst ℓ
    let hctrl : ControlOutside inst.N ℓ R (refControl standardPolicy2 inst ℓ) :=
      firstControl_outside (one_lt_inst inst)
    let hs := referenceReserves_standard inst hN hℓ
    let hyb := (measured2048 hN hR hctrl).measuredHybrid standardLowerer
      (profile2048 hN hR (Nat.coprime_one_left inst.N) hctrl)
      (pools2048 hN hR (Nat.coprime_one_left inst.N) hctrl 43008 43007)
      (fit2048_standard hN hR (Nat.coprime_one_left inst.N) hctrl hodd hℓ hs.1 hs.2).1
      (fit2048_standard hN hR (Nat.coprime_one_left inst.N) hctrl hodd hℓ hs.1 hs.2).2
      inst.a (instCoprime inst) (Nat.log2 (2 * inst.N ^ 2))
    let ref := orderFindingSemiclassicalLow standardPolicy2 inst.a inst.N
      (refControl standardPolicy2 inst ℓ) (Nat.log2 (2 * inst.N ^ 2))
      (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).data
      (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).work
      (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).scratch
      (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).flag
      (Reference.reference_modMulCircuitWorkspaceOK standardPolicy2 inst ℓ)
      (Reference.reference_step4Workspace standardPolicy2 inst ℓ)
      (refMeasured_workspaceOK standardPolicy2 inst ℓ _)
    let refBase := orderFindingBaseSetSC (refControl standardPolicy2 inst ℓ)
      (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).data
      (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).work
      (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).scratch
      (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).flag
    (ℓ = Reference.m2048 →
      hyb.peakQubitsFor standardPolicy2.negation (measured2048 hN hR hctrl).base = 4399 + 1154 ∧
      ref.peakQubitsFor standardPolicy2.negation refBase = 8796 + 6428) ∧
    (ℓ = m53 →
      hyb.peakQubitsFor standardPolicy2.negation (measured2048 hN hR hctrl).base = 4205 + 574 ∧
      ref.peakQubitsFor standardPolicy2.negation refBase = 8408 + 6430) := by
  intro R hR hctrl hs hyb ref refBase
  have h1 := measuredHybrid2048_peak_standard hN hR hctrl hodd hℓ hs.1 hs.2 inst.a (instCoprime inst)
  have h2 := referenceMeasured_peak_2048 inst ℓ hN
  exact ⟨fun e => ⟨h1.1 e, h2.1 e⟩, fun e => ⟨h1.2 e, h2.2 e⟩⟩

end Reference

#print axioms evalL_initY1Low
#print axioms measuredCircuit_eval
#print axioms measuredCircuit_fact
#print axioms arithConst_1600
#print axioms ScratchFreeConfig.withMultiplier_widthOnly
#print axioms ScratchFreeConfig.validSpan_le_inputCode
#print axioms ScratchFreeConfig.measuredStart
#print axioms ScratchFreeConfig.hybridRound_error
#print axioms ScratchFreeConfig.approxCore_error_of
#print axioms ScratchFreeConfig.approxHybridRound_error
#print axioms ScratchFreeConfig.measuredCircuit_dist
#print axioms ScratchFreeConfig.measuredHybrid_dist
#print axioms ScratchFreeConfig.approxMeasuredHybrid_dist
#print axioms ScratchFreeConfig.measuredCircuit_success
#print axioms ScratchFreeConfig.measuredHybrid_success_of
#print axioms ScratchFreeConfig.measuredHybrid_success_at_shorPrecision
#print axioms ScratchFreeConfig.approxMeasuredHybrid_success_of
#print axioms ScratchFreeConfig.approxMeasuredHybrid_success_at_shorPrecision
#print axioms ScratchFreeConfig.measuredHybrid_success
#print axioms ScratchFreeConfig.core_walk
#print axioms ScratchFreeConfig.core_reach
#print axioms ScratchFreeConfig.measuredHybrid_fact
#print axioms ScratchFreeConfig.measuredHybrid_peak
#print axioms ScratchFreeConfig.measuredHybrid_peak_eq_core
#print axioms measured2048_roundCfg
#print axioms measuredHybrid2048_peak
#print axioms measuredHybrid2048_peak_standard
#print axioms measuredHybrid2048_success
#print axioms measuredHybrid2048_success_at_shorPrecision
#print axioms shorPrecisionRounds_2048
#print axioms referencePrecision_le_shorPrecisionRounds
#print axioms measuredHybrid2048_success_level
#print axioms approxMeasuredHybrid2048_success_standard
#print axioms refMeasured_workspaceOK
#print axioms referenceMeasured_peak
#print axioms orderFindingPeakSC_standard_2347
#print axioms orderFindingPeakSC_standard_2153
#print axioms referenceMeasured_peak_2048
#print axioms measured_side_by_side_2048

end Hybrid
