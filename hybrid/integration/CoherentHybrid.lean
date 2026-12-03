import MeasuredHybrid
import ApproxPolicyPeakCore

/-!
# The whole coherent-readout Shor circuit with the policy core

ForShor's coherent order-finding circuit `orderFindingApprox` (`Shor/Statement.lean`) is
`H_reg x ;; initY1 y ;; modExpApproxValid … ;; IQFT x`, the exponentiation being one
`CmodMulInPlaceCore` per exponent qubit `x_i` (multiplier `a^(2^i) mod N`, control `x_i`), and its
lowered form is `L.lowerGate` of it. Here the same circuit is a `LowGate` with the
policy-taking hybrid core substituted for every controlled multiplier, at
`Model.qs`, on the scratch-free configuration, the exponent QFT being ForShor's
policy-lowered inverse QFT `L.lowerGate (IQFT x)`.

## The circuit

* `hRegLow r` (ForShor's `H_reg r`, `evalL_hRegLow`), `initY1Low` (`MeasuredHybrid.lean`),
  `lowSteps` (`LowTelescope.lean`), and `coherentCircuit x y A Q = hRegLow x ;; initY1Low y ;; lowSteps A 0 x ;; Q`.
* `ScratchFreeConfig.CoherentLayout sf x`: the exponent register `x` owns no data or work qubit
  and not the flag (ForShor's `ShorWorkspaceIsolation` + `exponent_data_disjoint`, without the
  scratch). `stepCfg`: step `e`'s configuration, control `q = x_e`, multiplier `a^(2^e) mod N`;
  the template's control and multiplier are irrelevant. `Pools.step`: one pool choice serves
  every step (the pools avoid every `x_i`); profile, site fit, approximate fit, leaf capacity,
  input code and peak terms are width-only (definitionally the template's).
* `coherentHybrid L … a ha hq` (exact core) and `approxCoherentHybrid … t1 t2 t5 a ha hq`
  (approximate-CT core): `coherentCircuit x.active data.active (step cores)
  (L.lowerGate (IQFT x) hq)`.

## Correctness (the controlled-power chain with the code preservation)

* `coherentCode x`: ForShor's `ValidSpan data N` with side condition `CoherentZeroed`
  (every `entryZero` qubit and every exponent-reserve qubit zero); **no scratch, no
  `CmpLtNWWorkspace`**. It lies in the scratch-free input code (`coherentCode_le_inputCode`).
* Code preservation: every ideal controlled multiplier maps the code into itself
  (`ideal_mem_coherentCode`), so the ideal chain stays in it (`highSteps_mem`); the prepared state
  `initY1 (H_reg x |b0⟩)` is a unit vector of it (`coherentPrepared_mem`); on it the exponent pools
  are clean, so the lowered inverse QFT is `IQFT x` there (`lowerIQFT_eval_of_mem`, ForShor's
  `Policy.lowerGate_correct`).
* `coherentCircuit_dist`: `‖C|b0⟩ − orderFindingIdeal|b0⟩‖ ≤ ∑_i ε_i` (`lowSteps_dist_le`
  on the code). `coherentHybrid_dist` / `approxCoherentHybrid_dist`: `ε_i = stepErr K η`
  (`+ ctAllowance`).
* Success in ForShor's coherent form (`ShorCorrectApproxLoweredUniform` / `ShorCorrectApproxLowered`
  with the circuit replaced, same `probability_of_success`, `Q = 2^|x|`, `evalL`):
  `coherentHybrid_success_of`, `coherentHybrid_success` (`∃ K ≤ 1600`),
  `coherentHybrid_success_at_shorPrecision` (`η ≤ shorPrecision N x` ⇒ `≥ κ / (2 log(log₂ N + 1))`),
  and the approximate versions. Proved from ForShor's `Shor_correct` (ideal circuit),
  `probMeas_weighted_dist` and `lowering_loss_le_half`.

## Peak (the controlled-power chain and the frame lemma)

* Live set `coherentLive x = x.active ∪ baseNoCtrl` (the hybrid base without its single control:
  flag, data, carry bit, work, Step-4 helper); `|coherentLive x| = |x| + d + w + 3`.
* `coherentHybrid_fact` / `coherentHybrid_peak` (**equality**, ForShor's `peakQubitsFor L.policy.negation`):
  `|x| + d + w + 3 + max (if 0 < |x| then max hybridPhasePeaks else 0) (Rec.qftPeakOf F.peak.need |x|)`, the
  exponent QFT's own term in the max; approximate core: `approxCoherentHybrid_peak` with
  `approxPhasePeaks`.
* 2048 (the reference layout, every odd 2048-bit `N`, both levels): `coherentHybrid2048_peak` (any policy),
  `coherentHybrid2048_peak_standard` (`8494 + 1154` / `8493 + 1154` at `w = 2347`, `xW = 4096 / 4095`;
  `8300 + 574` / `8299 + 574` at `w = 2153`), `coherentHybrid2048_peak_P₀` (`8494 + 2` … ).
  ForShor's reference coherent circuit on its layout: `referenceCoherent_peak_2048` (`19319 / 19318`
  at `w = 2347`, ForShor's `reference2048Peak`; `18933 / 18932` at `w = 2153`), and
  `coherent_side_by_side_2048`.
* Static layout: `StaticLayout.coherentTotal_eq` / `static_side_by_side_2048`
  (`135469` vs `270338` for `standardLowerer`).
-/

namespace Hybrid

open Shor Shor.Readout ArithmeticAQFT MeasureClass
open Shor.QubitCount

/-! ## The exponent Hadamards and the circuit shape -/

/-- ForShor's `H_reg r` as a `LowGate`. -/
def hRegLow (r : Reg) : LowGate := retainedHadamards r.qubits

private theorem foldH_eval :
    ∀ (l : List ℕ) (acc : LowGate) (g : Gate),
      (∀ ψ, LowerGateClass.evalL (qs := Model.qs) acc ψ = Model.qs.eval g ψ) →
      ∀ ψ, LowerGateClass.evalL (qs := Model.qs) (l.foldl (fun acc q => LowGate.H q ;; acc) acc) ψ =
        Model.qs.eval (l.foldl (fun acc q => Gate.H q ;; acc) g) ψ
  | [], _, _, h => h
  | q :: l, acc, g, h => foldH_eval l _ _ fun ψ => by
      rw [LowerGateClass.evalL_seq (qs := Model.qs), Model.qs.eval_seq, h]
      rfl

theorem evalL_hRegLow (r : Reg) (ψ : Model.State) :
    LowerGateClass.evalL (qs := Model.qs) (hRegLow r) ψ = Model.qs.eval (H_reg r) ψ :=
  foldH_eval r.qubits .id Gate.id
    (fun ψ => (LowerGateClass.evalL_id ψ).trans (GateSemanticsCore.eval_id ψ).symm) ψ

/-- **The whole coherent circuit** with multipliers `A e ctrl` (exponent position `e`, control
`ctrl`) and final exponent transform `Q`: ForShor's `orderFindingApprox` shape. -/
def coherentCircuit (x y : Reg) (A : ℕ → ℕ → LowGate) (Q : LowGate) : LowGate :=
  hRegLow x ;; (initY1Low y ;; (lowSteps A 0 x.qubits ;; Q))

theorem coherentCircuit_eval (x y : Reg) (A : ℕ → ℕ → LowGate) (Q : LowGate) (ψ : Model.State) :
    LowerGateClass.evalL (qs := Model.qs) (coherentCircuit x y A Q) ψ =
      LowerGateClass.evalL (qs := Model.qs) Q (LowerGateClass.evalL (qs := Model.qs)
        (lowSteps A 0 x.qubits) (Model.qs.eval (initY1 y) (Model.qs.eval (H_reg x) ψ))) := by
  rw [coherentCircuit, LowerGateClass.evalL_seq (qs := Model.qs),
    LowerGateClass.evalL_seq (qs := Model.qs), LowerGateClass.evalL_seq (qs := Model.qs),
    evalL_hRegLow, evalL_initY1Low]

/-- ForShor's ideal coherent circuit, unfolded. -/
theorem orderFindingIdeal_eval (a N : ℕ) (x y : ExtReg) (ψ : Model.State) :
    Model.qs.eval (orderFindingIdeal Model.qs a N x y) ψ =
      Model.qs.eval (IQFT x) (Model.qs.eval (modExpIdeal' Model.qs a N x.active y.active)
        (Model.qs.eval (initY1 y.active) (Model.qs.eval (H_reg x.active) ψ))) := by
  rw [orderFindingIdeal, Model.qs.eval_seq, Model.qs.eval_seq, Model.qs.eval_seq]

/-! ## The ideal chain stays in a preserved code -/

private theorem shift_succ' {n : ℕ} (e : ℕ) (i : Fin n) : e + 1 + i.1 = e + i.succ.1 := by
  rw [Fin.val_succ]
  omega

/-- If every ideal step maps `S` into `S`, so does the ideal chain. -/
theorem highSteps_mem (S : Submodule ℂ Model.State) (I : ℕ → ℕ → Gate) :
    ∀ (ctrls : List ℕ) (e : ℕ),
      (∀ i : Fin ctrls.length, ∀ ψ ∈ S, evalHighCLM (I (e + i.1) (ctrls.get i)) ψ ∈ S) →
      ∀ ψ ∈ S, evalHighCLM (highSteps I e ctrls) ψ ∈ S := by
  intro ctrls
  induction ctrls with
  | nil =>
    intro e _ ψ hψ
    rw [highSteps, evalHighCLM_apply, Model.qs.eval_id]
    exact hψ
  | cons ctrl ctrls ih =>
    intro e hI ψ hψ
    have h0 := hI ⟨0, by simp⟩ ψ hψ
    simp only [Nat.add_zero, List.get_eq_getElem, List.getElem_cons_zero] at h0
    have hI' : ∀ i : Fin ctrls.length, ∀ φ ∈ S,
        evalHighCLM (I (e + 1 + i.1) (ctrls.get i)) φ ∈ S := by
      intro i φ hφ
      rw [shift_succ' e i]
      exact hI i.succ φ hφ
    rw [highSteps, evalHighCLM_apply, Model.qs.eval_seq]
    exact ih (e + 1) hI' _ h0

/-! ## The success transfer -/

/-- The success probability is stable under the state distance (ForShor's
`probability_of_success_eval_dist`, for a `LowGate` circuit against a `Gate`). -/
theorem success_ge_of_eval_dist (T : ℕ → ℕ) (verify : ℕ → Bool) (x : Reg) (r Q : ℕ)
    (C : LowGate) (G : Gate) (ψ : Model.State) (hψ : ‖ψ‖ = 1) {ε : ℝ}
    (h : ‖LowerGateClass.evalL (qs := Model.qs) C ψ - Model.qs.eval G ψ‖ ≤ ε) :
    probability_of_success (qs := Model.qs) (T := T) (verify := verify) (x := x) (r := r) (Q := Q)
        (evalC := LowerGateClass.evalL (qs := Model.qs)) (C := C) (ψ := ψ) ≥
      probability_of_success (qs := Model.qs) (T := T) (verify := verify) (x := x) (r := r) (Q := Q)
        (evalC := Model.qs.eval) (C := G) (ψ := ψ) - 2 * ε := by
  have hw : ∀ o : Fin Q, 0 ≤ r_found T verify o.1 Q r ∧ r_found T verify o.1 Q r ≤ 1 := by
    intro o
    unfold r_found
    split <;> norm_num
  have hu : ‖LowerGateClass.evalL (qs := Model.qs) C ψ‖ = 1 := by
    rw [← evalLowCLM_apply, evalLow_norm, hψ]
  have hv : ‖Model.qs.eval G ψ‖ = 1 := by
    rw [← evalHighCLM_apply, evalHigh_norm, hψ]
  have hm : |(∑ o : Fin Q, r_found T verify o.1 Q r *
        MeasureClass.probMeas (qs := Model.qs) x o.1 (LowerGateClass.evalL (qs := Model.qs) C ψ)) -
      (∑ o : Fin Q, r_found T verify o.1 Q r *
        MeasureClass.probMeas (qs := Model.qs) x o.1 (Model.qs.eval G ψ))| ≤
      2 * ‖LowerGateClass.evalL (qs := Model.qs) C ψ - Model.qs.eval G ψ‖ :=
    probMeas_weighted_dist (qs := Model.qs) x Q (fun o => r_found T verify o.1 Q r) _ _ hw hu hv
  have hle := abs_le.mp (hm.trans (mul_le_mul_of_nonneg_left h (by norm_num)))
  unfold probability_of_success
  linarith [hle.1]

/-- The loss at `K = 1600` below `shorPrecision N x` is at most half the ideal bound
(ForShor's `lowering_loss_le_half`, with the `κ` halving). -/
theorem coherent_half_loss (inst : ShorOrderFindingInstance) {x : ExtReg} {η : ℝ}
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2)) (hη : η ≤ shorPrecision inst.N x.active) :
    2 * (regSize x.active : ℝ) * Real.sqrt (2 * (1600 * η)) ≤
      κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) - κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) := by
  have hN : 2 ≤ inst.N := by have := inst.range; omega
  have hx1 : 1 ≤ regSize x.active := by rw [hm]; exact log2_rounds_pos hN
  have hloss := lowering_loss_le_half η inst.N hN x.active hx1 hη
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

/-! ## The whole circuit's walk -/

theorem sup_range_const (n T : ℕ) :
    (Finset.range n).sup (fun _ => T) = if 0 < n then T else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · rw [ite_eq_left h, Finset.sup_const (Finset.nonempty_range_iff.mpr (by omega))]

/-- ForShor's lowered inverse exponent QFT: from a live set holding `x.active` and none of its
reserve, it returns to the set and peaks `Rec.qftPeakOf F.peak.need |x|` above it (`qftPeak_claim`, reversed). -/
theorem lowerIQFT_walk {L : PhaseProductLowerer} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) {x : ExtReg}
    (hq : L.GateWorkspaceOK (IQFT x)) {Ls : Finset ℕ} (hxL : regQubitSet x.active ⊆ Ls)
    (hres : _root_.Disjoint Ls (regQubitSet x.reserve)) :
    WalkFact (scratchFor L.policy.negation) Ls (L.lowerGate (IQFT x) hq) (Rec.qftPeakOf F.peak.need x.width) := by
  obtain ⟨a, p, w⟩ := qftPeak_claimL L F.peak.need F.peak.walk hP x hq Ls hxL hres
  exact (WalkFact.of_forward a p w).adj

/-- **The whole coherent circuit's walk.** From a live set `Ls` holding the exponent
register and the data register's low qubit, and none of the exponent reserve, if every step
returns to `Ls` with term `T`, the circuit returns to `Ls` and peaks at
`|Ls| + max (if 0 < |x| then T else 0) (Rec.qftPeakOf F.peak.need |x|)`: the exponent QFT's own term is in the
max (ForShor's `Rec.orderFindingPeakWith` shape). -/
theorem coherentCircuit_walk {L : PhaseProductLowerer} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) {x : ExtReg} {y : Reg}
    (A : ℕ → ℕ → LowGate) (hq : L.GateWorkspaceOK (IQFT x)) {Ls : Finset ℕ} {T : ℕ}
    (hxL : regQubitSet x.active ⊆ Ls) (hyL : ∀ q ∈ y.qubits, q ∈ Ls)
    (hres : _root_.Disjoint Ls (regQubitSet x.reserve))
    (hA : ∀ i : Fin x.active.qubits.length,
      WalkFact (scratchFor L.policy.negation) Ls (A i.1 (x.active.qubits.get i)) T) :
    WalkFact (scratchFor L.policy.negation) Ls
      (coherentCircuit x.active y A (L.lowerGate (IQFT x) hq))
      (max (if 0 < x.width then T else 0) (Rec.qftPeakOf F.peak.need x.width)) := by
  have fH : WalkFact (scratchFor L.policy.negation) Ls (hRegLow x.active) 0 :=
    retainedHadamards_fact L.policy.negation fun q hq => hxL (mem_regQubitSet.mpr hq)
  have fI : WalkFact (scratchFor L.policy.negation) Ls (initY1Low y) 0 := by
    obtain ⟨l, hl⟩ := y
    cases l with
    | nil => exact WalkFact.id
    | cons q rest => exact WalkFact.X L.policy.negation (hyL q (by simp))
  have fM : WalkFact (scratchFor L.policy.negation) Ls (lowSteps A 0 x.active.qubits)
      (if 0 < x.width then T else 0) :=
    (lowSteps_walk (anc := scratchFor L.policy.negation) A (fun _ => T) x.active.qubits 0
      fun i => by simpa only [Nat.zero_add] using hA i).congr
      (sup_range_const x.active.qubits.length T)
  have fQ := lowerIQFT_walk hP F hq hxL hres
  refine (fH.seq (fI.seq (fM.seq fQ))).congr ?_
  rw [max_eq_right (Nat.zero_le _), max_eq_right (Nat.zero_le _)]

/-! ## The scratch-free configurations of the steps -/

namespace ScratchFreeConfig

variable {η : ℝ} (sf : ScratchFreeConfig η)

/-- The exponent register's layout against the core's registers: it owns no data or work qubit
and not the flag (ForShor's `ShorWorkspaceIsolation` and `exponent_data_disjoint`, scratch
removed). -/
structure CoherentLayout (x : ExtReg) : Prop where
  x_data : ExtReg.OwnedDisjoint x sf.data
  x_work : ExtReg.OwnedDisjoint x sf.work
  flag_x : sf.flag ∉ x.ownedQubits

variable {sf} {x : ExtReg}

theorem CoherentLayout.not_data (hx : sf.CoherentLayout x) {q : ℕ} (hq : q ∈ x.ownedQubits) :
    q ∉ sf.data.ownedQubits :=
  fun h => hx.x_data hq h

theorem CoherentLayout.not_work (hx : sf.CoherentLayout x) {q : ℕ} (hq : q ∈ x.ownedQubits) :
    q ∉ sf.work.ownedQubits :=
  fun h => hx.x_work hq h

theorem CoherentLayout.ne_flag (hx : sf.CoherentLayout x) {q : ℕ} (hq : q ∈ x.ownedQubits) :
    q ≠ sf.flag :=
  fun h => hx.flag_x (h ▸ hq)

theorem mem_owned_of_active {q : ℕ} (hq : q ∈ x.active.qubits) : q ∈ x.ownedQubits :=
  List.mem_append_left _ hq

theorem mem_owned_of_reserve {q : ℕ} (hq : q ∈ x.reserve.qubits) : q ∈ x.ownedQubits :=
  List.mem_append_right _ hq

/-- Every exponent qubit, as a control, fits one multiplication (ForShor's `ModExpLayout`). -/
theorem CoherentLayout.ctrl_layout (hx : sf.CoherentLayout x) {q : ℕ}
    (hq : q ∈ x.active.qubits) : ModMulCoreLayout sf.data sf.work sf.flag q :=
  ⟨sf.layout.1, sf.layout.2.1, sf.layout.2.2.1, hx.not_data (mem_owned_of_active hq),
    hx.not_work (mem_owned_of_active hq), hx.ne_flag (mem_owned_of_active hq)⟩

theorem CoherentLayout.not_entryZero (hx : sf.CoherentLayout x) {q : ℕ}
    (hq : q ∈ x.ownedQubits) : q ∉ sf.entryZero := by
  simp only [entryZero, List.mem_append, List.mem_singleton, not_or]
  exact ⟨⟨fun h => hx.not_data hq (List.mem_append_right _ h), hx.not_work hq⟩, hx.ne_flag hq⟩

variable (sf)

/-- Step `e` of the chain: control `q` (the exponent qubit `x_e`), multiplier `a^(2^e) mod N`;
everything else is `sf`'s. -/
def stepCfg (hx : sf.CoherentLayout x) (a : ℕ) (ha : Nat.Coprime a sf.N) (e q : ℕ)
    (hq : q ∈ x.active.qubits) : ScratchFreeConfig η where
  N := sf.N
  data := sf.data
  work := sf.work
  c := a ^ (2 ^ e) % sf.N
  flag := sf.flag
  ctrl := q
  modulus_gt_one := sf.modulus_gt_one
  data_capacity := sf.data_capacity
  precision := sf.precision
  circuit_workspace := sf.circuit_workspace
  coprime := coprime_pow_mod a sf.N ha _
  layout := hx.ctrl_layout hq

variable {sf}

/-- **One pool choice for every step**: pools placed for the template are placed for every step
(they lie in the data and work reserves, which no exponent qubit owns). -/
theorem Pools.step {pl : PolicyPools} (hpl : sf.Pools pl) (hx : sf.CoherentLayout x) {a : ℕ}
    {ha : Nat.Coprime a sf.N} {e q : ℕ} (hq : q ∈ x.active.qubits) :
    (sf.stepCfg hx a ha e q hq).Pools pl := by
  refine ⟨hpl.1, hpl.2.1, fun r hr => ?_⟩
  obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := hpl.2.2 r hr
  refine ⟨h1, h2, h3, h4, ?_, h6, h7⟩
  intro he
  change r = q at he
  subst he
  rcases List.mem_append.mp hr with h | h
  · exact hx.not_data (mem_owned_of_active hq)
      (List.mem_append_right _ (List.mem_of_mem_drop (hpl.1 _ h)))
  · exact hx.not_work (mem_owned_of_active hq)
      (List.mem_append_right _ (List.mem_of_mem_drop (hpl.2.1 _ h)))

theorem leafCapacity_step (hcap : sf.LeafCapacity) (hx : sf.CoherentLayout x) {a : ℕ}
    {ha : Nat.Coprime a sf.N} {e q : ℕ} (hq : q ∈ x.active.qubits) :
    (sf.stepCfg hx a ha e q hq).LeafCapacity :=
  ⟨hcap.work, hcap.dataCarry⟩

variable (sf)

/-- The exact policy core of step `(e, q)` (`.id` off the exponent register, never used). -/
def coherentStep (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (hx : sf.CoherentLayout x) (a : ℕ)
    (ha : Nat.Coprime a sf.N) (e q : ℕ) : LowGate :=
  if hq : q ∈ x.active.qubits then
    (sf.stepCfg hx a ha e q hq).core L profile pl
      (Phases.ofFit (sf := sf.stepCfg hx a ha e q hq) (hpl.step hx hq) hfit)
  else .id

/-- The approximate-CT policy core of step `(e, q)` (lemma 8). -/
def approxCoherentStep (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (t1 t2 t5 : ℕ) (hx : sf.CoherentLayout x)
    (a : ℕ) (ha : Nat.Coprime a sf.N) (e q : ℕ) : LowGate :=
  if hq : q ∈ x.active.qubits then
    (sf.stepCfg hx a ha e q hq).approxCore L profile pl
      (Phases.ofFit (sf := sf.stepCfg hx a ha e q hq) (hpl.step hx hq) hfit) t1 t2 t5
  else .id

/-- **The whole coherent-readout circuit with the exact policy core**: exponent Hadamards,
`initY1`, one controlled policy core per exponent qubit, ForShor's policy-lowered inverse
exponent QFT. -/
def coherentHybrid (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (hx : sf.CoherentLayout x) (a : ℕ)
    (ha : Nat.Coprime a sf.N) (hq : L.GateWorkspaceOK (IQFT x)) : LowGate :=
  coherentCircuit x.active sf.data.active (sf.coherentStep L profile pl hpl hfit hx a ha)
    (L.lowerGate (IQFT x) hq)

/-- **The whole coherent-readout circuit with the approximate-CT policy core.** -/
def approxCoherentHybrid (L : PhaseProductLowerer) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (t1 t2 t5 : ℕ) (hx : sf.CoherentLayout x)
    (a : ℕ) (ha : Nat.Coprime a sf.N) (hq : L.GateWorkspaceOK (IQFT x)) : LowGate :=
  coherentCircuit x.active sf.data.active
    (sf.approxCoherentStep L profile pl hpl hfit t1 t2 t5 hx a ha) (L.lowerGate (IQFT x) hq)

/-- The exponent QFT's workspace condition is ForShor's QFT reserve condition on `x`. -/
theorem iqftWorkspaceOK_iff (L : PhaseProductLowerer) (x : ExtReg) :
    L.GateWorkspaceOK (IQFT x) ↔ L.QFTReserveOK x := Iff.rfl

/-! ### The code -/

/-- The side condition of the coherent code: every `entryZero` qubit (data reserve, work with
reserve, flag) and every exponent-reserve qubit is zero. No scratch. -/
structure CoherentZeroed (x : ExtReg) (b : Model.qs.Basis) : Prop where
  entry : sf.EntryZeroed b
  xres : ∀ q ∈ x.reserve.qubits, RegEncoding.bit q b = false

/-- **The coherent code**: legal residue on the data register, the side condition, every other
qubit (exponent register, controls) arbitrary. -/
noncomputable def coherentCode (x : ExtReg) : Submodule ℂ Model.State :=
  ValidSpan (qs := Model.qs) sf.data.active sf.N (sf.CoherentZeroed x)

theorem coherentCode_le_validSpan :
    sf.coherentCode x ≤ ValidSpan (qs := Model.qs) sf.data.active sf.N sf.EntryZeroed :=
  Submodule.span_mono (Set.image_mono fun _ hb => ⟨hb.1, hb.2.entry⟩)

/-- The coherent code lies in the scratch-free input code of every step. -/
theorem coherentCode_le_inputCode : sf.coherentCode x ≤ sf.inputCode :=
  sf.coherentCode_le_validSpan.trans sf.validSpan_le_inputCode

variable {sf}

/-- **Code preservation**: the ideal controlled multiplier by any unit, controlled by any exponent
qubit, maps the coherent code into itself (on kets it writes a residue into the data register). -/
theorem ideal_mem_coherentCode (hx : sf.CoherentLayout x) {c : ℕ} (hc : Nat.Coprime c sf.N)
    {q : ℕ} (hq : q ∈ x.active.qubits) {φ : Model.State} (hφ : φ ∈ sf.coherentCode x) :
    evalHighCLM (Gate.idealCtrlModMul c sf.N sf.data.active q) φ ∈ sf.coherentCode x := by
  unfold coherentCode ValidSpan at hφ ⊢
  induction hφ using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨b, ⟨hd, hP⟩, rfl⟩ := hm
    have hqd : q ∉ sf.data.active.qubits :=
      fun h => hx.not_data (mem_owned_of_active hq) (List.mem_append_left _ h)
    rw [evalHighCLM_apply, IdealCtrlModMulExactSemantics.eval_idealCtrlModMul_ket_exact c sf.N
      sf.data.active q b sf.modulus_gt_one sf.data_capacity hc hqd hd]
    have hv : (if RegEncoding.bit q b = true then c * RegEncoding.toNat sf.data.active b % sf.N
        else RegEncoding.toNat sf.data.active b) < sf.N := by
      split
      · exact Nat.mod_lt _ (by have := sf.modulus_gt_one; omega)
      · exact hd
    refine Submodule.subset_span ⟨_, ⟨?_, sf.entryZeroed_write_data b _ hP.entry, fun r hr => ?_⟩,
      rfl⟩
    · rw [RegEncoding.toNat_writeNat_of_lt _ _ _ (lt_of_lt_of_le hv sf.data_capacity)]
      exact hv
    · rw [RegEncoding.bit_writeNat_out _ _ _ _
        (fun h => hx.not_data (mem_owned_of_reserve hr) (List.mem_append_left _ h))]
      exact hP.xres r hr
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul z _ _ h => rw [map_smul]; exact Submodule.smul_mem _ z h

/-- The clean start of the coherent circuit: exponent register `0`, data `0`, every `entryZero`
qubit and every exponent-reserve qubit `0` (ForShor's `ShorApproxSetupMinimal` zero fields and
`ShorWorkspaceCleanInput`, without the scratch). -/
structure CoherentStart (x : ExtReg) (b0 : Model.qs.Basis) : Prop where
  x_zero : RegEncoding.toNat x.active b0 = 0
  data_zero : RegEncoding.toNat sf.data.active b0 = 0
  entry_zero : sf.EntryZeroed b0
  xres_zero : ∀ q ∈ x.reserve.qubits, RegEncoding.bit q b0 = false

/-- **The prepared state** `initY1 (H_reg x |b0⟩)` is in the coherent code. -/
theorem coherentPrepared_mem (hx : sf.CoherentLayout x) {b0 : Model.qs.Basis}
    (hb0 : sf.CoherentStart x b0) :
    Model.qs.eval (initY1 sf.data.active) (Model.qs.eval (H_reg x.active) (Model.qs.ket b0)) ∈
      sf.coherentCode x := by
  obtain ⟨β, hβ⟩ := RegisterHadamardSemantics.eval_Hreg_ket (qs := Model.qs) x.active b0
  have hH : Model.qs.eval (H_reg x.active) (Model.qs.ket b0) =
      ∑ t : Fin (ASize x.active), β t • Model.qs.ket (RegEncoding.writeNat x.active t.1 b0) := hβ
  rw [hH, ← evalHighCLM_apply, map_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hdx : Shor.Disjoint sf.data.active x.active := fun q h1 h2 =>
    hx.not_data (mem_owned_of_active h2) (List.mem_append_left _ h1)
  have hy0 : RegEncoding.toNat sf.data.active (RegEncoding.writeNat x.active t.1 b0) = 0 :=
    (RegEncoding.toNat_left_write_right _ _ hdx b0 t.1).trans hb0.data_zero
  rw [evalHighCLM_apply, initY1_eq_X_lowQubit _ sf.regSize_data_pos,
    PauliXSemantics.eval_X_low_zero_reg_ket Model.qs _ _ sf.regSize_data_pos hy0]
  have hE : sf.EntryZeroed (RegEncoding.writeNat x.active t.1 b0) := by
    intro q hq
    rw [RegEncoding.bit_writeNat_out _ _ _ _
      (fun h => hx.not_entryZero (mem_owned_of_active h) hq)]
    exact hb0.entry_zero q hq
  refine Submodule.subset_span ⟨_, ⟨?_, sf.entryZeroed_write_data _ 1 hE, fun q hq => ?_⟩, rfl⟩
  · rw [RegEncoding.toNat_writeNat_of_lt _ _ _ (lt_of_lt_of_le sf.modulus_gt_one sf.data_capacity)]
    exact sf.modulus_gt_one
  · rw [RegEncoding.bit_writeNat_out _ _ _ _
        (fun h => hx.not_data (mem_owned_of_reserve hq) (List.mem_append_left _ h)),
      RegEncoding.bit_writeNat_out _ _ _ _ (fun h => x.active_reserve_disjoint h hq)]
    exact hb0.xres_zero q hq

theorem coherentPrepared_norm (b0 : Model.qs.Basis) :
    ‖Model.qs.eval (initY1 sf.data.active) (Model.qs.eval (H_reg x.active) (Model.qs.ket b0))‖ =
      1 := by
  rw [← evalHighCLM_apply, evalHigh_norm, ← evalHighCLM_apply, evalHigh_norm]
  exact ket_norm_one Model.qs b0

/-- On the coherent code the exponent reserve is clean. -/
theorem clean_of_coherentCode {φ : Model.State} (hφ : φ ∈ sf.coherentCode x) :
    ThreeRegsCleanState Model.qs x.reserve x.reserve x.reserve φ := by
  unfold coherentCode ValidSpan at hφ
  induction hφ using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨b, ⟨-, hP⟩, rfl⟩ := hm
    have hz : FreshZero x.reserve b := (read_zero_iff x.reserve.qubits b).mpr hP.xres
    exact CleanClosure.ket b ⟨hz, hz, hz⟩
  | zero => exact CleanClosure.zero
  | add _ _ _ _ h1 h2 => exact CleanClosure.add h1 h2
  | smul z _ _ h => exact CleanClosure.smul z h

/-- **ForShor's lowered inverse exponent QFT is `IQFT x` on the coherent code** (its pools are
slices of the exponent reserve, clean there; `Policy.lowerGate_correct`). -/
theorem lowerIQFT_eval_of_mem (L : PhaseProductLowerer) (hP : L.policy.Admissible)
    (hq : L.GateWorkspaceOK (IQFT x)) {φ : Model.State} (hφ : φ ∈ sf.coherentCode x) :
    LowerGateClass.evalL (qs := Model.qs) (L.lowerGate (IQFT x) hq) φ =
      Model.qs.eval (IQFT x) φ := by
  have hd : Shor.Disjoint x.reserve x.active := fun q h1 h2 => x.active_reserve_disjoint h2 h1
  have hHigh := eval_IQFT_preserves_threeRegsCleanState x x.reserve x.reserve x.reserve hd hd hd
    (sf.clean_of_coherentCode hφ)
  have hQ := PhaseProductLowerer.threeRegsCleanState_to_QFTWorkspaceCleanState L x rfl hHigh
  have hclean : L.GateWorkspaceCleanState Model.qs (IQFT x) hq φ := by
    simpa [IQFT, PhaseProductLowerer.GateWorkspaceCleanState] using hQ
  exact PhaseProductLowerer.lowerGate_correct Model.qs L hP (IQFT x) hq φ hclean

/-! ### The distance to ForShor's ideal coherent circuit -/

variable (sf)

/-- **The coherent circuit, any multipliers.** If step `i` (control `x_i`) is `ε i`-close to the
ideal controlled multiplier by `a^(2^i) mod N` on the coherent code, the whole circuit run from a
clean start is within `∑_i ε i` of ForShor's ideal coherent circuit `orderFindingIdeal`. -/
theorem coherentCircuit_dist (hx : sf.CoherentLayout x) (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (hq : L.GateWorkspaceOK (IQFT x)) (A : ℕ → ℕ → LowGate)
    (ε : ℕ → ℝ) (a : ℕ) (ha : Nat.Coprime a sf.N)
    (hA : ∀ i : Fin x.active.qubits.length, ∀ φ ∈ sf.coherentCode x,
      ‖evalLowCLM (A i.1 (x.active.qubits.get i)) φ -
          evalHighCLM (Gate.idealCtrlModMul ((a ^ (2 ^ i.1)) % sf.N) sf.N sf.data.active
            (x.active.qubits.get i)) φ‖ ≤ ε i.1 * ‖φ‖)
    {b0 : Model.qs.Basis} (hb0 : sf.CoherentStart x b0) :
    ‖LowerGateClass.evalL (qs := Model.qs)
          (coherentCircuit x.active sf.data.active A (L.lowerGate (IQFT x) hq))
          (Model.qs.ket b0) -
        Model.qs.eval (orderFindingIdeal Model.qs a sf.N x sf.data) (Model.qs.ket b0)‖ ≤
      ∑ i ∈ Finset.range x.active.qubits.length, ε i := by
  set ψ := Model.qs.eval (initY1 sf.data.active) (Model.qs.eval (H_reg x.active) (Model.qs.ket b0))
    with hψdef
  have hψ : ψ ∈ sf.coherentCode x := coherentPrepared_mem hx hb0
  have hψn : ‖ψ‖ = 1 := coherentPrepared_norm b0
  let I : ℕ → ℕ → Gate := fun e c => Gate.idealCtrlModMul ((a ^ (2 ^ e)) % sf.N) sf.N
    sf.data.active c
  have hI : ∀ i : Fin x.active.qubits.length, ∀ φ ∈ sf.coherentCode x,
      evalHighCLM (I (0 + i.1) (x.active.qubits.get i)) φ ∈ sf.coherentCode x :=
    fun i φ hφ => ideal_mem_coherentCode hx (coprime_pow_mod a sf.N ha _) (List.get_mem _ _) hφ
  have hA' : ∀ i : Fin x.active.qubits.length, ∀ φ ∈ sf.coherentCode x,
      ‖evalLowCLM (A (0 + i.1) (x.active.qubits.get i)) φ -
        evalHighCLM (I (0 + i.1) (x.active.qubits.get i)) φ‖ ≤ ε (0 + i.1) * ‖φ‖ := by
    intro i φ hφ
    simpa only [Nat.zero_add] using hA i φ hφ
  have hd := lowSteps_dist_le _ A I ε x.active.qubits 0 hA' hI ψ hψ
  have hmem := highSteps_mem _ I x.active.qubits 0 hI ψ hψ
  have hmod : modExpIdeal' Model.qs a sf.N x.active sf.data.active = highSteps I 0 x.active.qubits :=
    highSteps_ideal Model.qs a sf.N sf.data.active 0 x.active.qubits
  rw [coherentCircuit_eval, orderFindingIdeal_eval, ← hψdef, hmod,
    ← evalHighCLM_apply (highSteps _ _ _), ← lowerIQFT_eval_of_mem L hP hq hmem,
    ← evalLowCLM_apply (lowSteps A 0 x.active.qubits) ψ]
  rw [← evalLowCLM_apply (L.lowerGate (IQFT x) hq),
    ← evalLowCLM_apply (L.lowerGate (IQFT x) hq), ← map_sub, evalLow_norm]
  rw [hψn, mul_one] at hd
  simpa only [Nat.zero_add] using hd

/-! ### The steps' errors -/

set_option maxRecDepth 8192 in
/-- **Step `(e, q)`, exact core**: within `stepErr K η` of the ideal controlled multiplier by
`a^(2^e) mod N` (control `q`) on the coherent code. -/
theorem coherentStep_error {K : ℝ} (hK : ArithConst K) (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl)
    (hfit : sf.SitesFit L pl) (hcap : sf.LeafCapacity) (hx : sf.CoherentLayout x) (a : ℕ)
    (ha : Nat.Coprime a sf.N) (e q : ℕ) (hq : q ∈ x.active.qubits) :
    ∀ φ ∈ sf.coherentCode x,
      ‖evalLowCLM (sf.coherentStep L profile pl hpl hfit hx a ha e q) φ -
          evalHighCLM (Gate.idealCtrlModMul ((a ^ (2 ^ e)) % sf.N) sf.N sf.data.active q) φ‖ ≤
        stepErr K η * ‖φ‖ := by
  intro φ hφ
  have hin : φ ∈ (sf.stepCfg hx a ha e q hq).inputCode := sf.coherentCode_le_inputCode hφ
  have hcap' := leafCapacity_step hcap hx (a := a) (ha := ha) (e := e) hq
  have he : evalLowCLM (sf.coherentStep L profile pl hpl hfit hx a ha e q) φ =
      (sf.stepCfg hx a ha e q hq).approxSpec φ := by
    rw [coherentStep, dite_eq_left hq]
    exact (sf.stepCfg hx a ha e q hq).core_eval L hP profile pl (hpl.step hx hq) hfit _ hcap' hin
  rw [he]
  exact (sf.stepCfg hx a ha e q hq).approxSpec_error_of hK hcap' hin

set_option maxRecDepth 8192 in
/-- **Step `(e, q)`, approximate-CT core**: within `stepErr K η + ctAllowance`. -/
theorem approxCoherentStep_error {K : ℝ} (hK : ArithConst K) (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl)
    (hfit : sf.SitesFit L pl) {t1 t2 t5 : ℕ} (hafit : sf.ApproxFit L pl t1 t2 t5)
    (hcap : sf.LeafCapacity) (hx : sf.CoherentLayout x) (a : ℕ) (ha : Nat.Coprime a sf.N)
    (e q : ℕ) (hq : q ∈ x.active.qubits) :
    ∀ φ ∈ sf.coherentCode x,
      ‖evalLowCLM (sf.approxCoherentStep L profile pl hpl hfit t1 t2 t5 hx a ha e q) φ -
          evalHighCLM (Gate.idealCtrlModMul ((a ^ (2 ^ e)) % sf.N) sf.N sf.data.active q) φ‖ ≤
        (stepErr K η + sf.ctAllowance t1 t2 t5) * ‖φ‖ := by
  intro φ hφ
  have hin : φ ∈ (sf.stepCfg hx a ha e q hq).inputCode := sf.coherentCode_le_inputCode hφ
  have hcap' := leafCapacity_step hcap hx (a := a) (ha := ha) (e := e) hq
  rw [approxCoherentStep, dite_eq_left hq]
  exact (sf.stepCfg hx a ha e q hq).approxCore_error_of hK profile L hP pl (hpl.step hx hq) hfit
    hafit _ hcap' hin

/-! ### Distance -/

theorem regSize_eq_length (r : Reg) : (regSize r : ℝ) = (r.qubits.length : ℝ) := rfl

/-- **Distance, exact core**: the whole coherent circuit with the policy cores is within
`|x| · stepErr K η` of ForShor's ideal coherent circuit. -/
theorem coherentHybrid_dist {K : ℝ} (hK : ArithConst K) (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl)
    (hfit : sf.SitesFit L pl) (hcap : sf.LeafCapacity) (hx : sf.CoherentLayout x) (a : ℕ)
    (ha : Nat.Coprime a sf.N) (hq : L.GateWorkspaceOK (IQFT x)) {b0 : Model.qs.Basis}
    (hb0 : sf.CoherentStart x b0) :
    ‖LowerGateClass.evalL (qs := Model.qs) (sf.coherentHybrid L profile pl hpl hfit hx a ha hq)
          (Model.qs.ket b0) -
        Model.qs.eval (orderFindingIdeal Model.qs a sf.N x sf.data) (Model.qs.ket b0)‖ ≤
      (regSize x.active : ℝ) * stepErr K η := by
  have h := sf.coherentCircuit_dist hx L hP hq (sf.coherentStep L profile pl hpl hfit hx a ha)
    (fun _ => stepErr K η) a ha
    (fun i => sf.coherentStep_error hK L hP profile pl hpl hfit hcap hx a ha i.1 _
      (List.get_mem _ _)) hb0
  refine h.trans_eq ?_
  rw [regSize_eq_length]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Distance, approximate-CT core**: within `|x| · (stepErr K η + ctAllowance)`. -/
theorem approxCoherentHybrid_dist {K : ℝ} (hK : ArithConst K) (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl)
    (hfit : sf.SitesFit L pl) {t1 t2 t5 : ℕ} (hafit : sf.ApproxFit L pl t1 t2 t5)
    (hcap : sf.LeafCapacity) (hx : sf.CoherentLayout x) (a : ℕ) (ha : Nat.Coprime a sf.N)
    (hq : L.GateWorkspaceOK (IQFT x)) {b0 : Model.qs.Basis}
    (hb0 : sf.CoherentStart x b0) :
    ‖LowerGateClass.evalL (qs := Model.qs)
          (sf.approxCoherentHybrid L profile pl hpl hfit t1 t2 t5 hx a ha hq) (Model.qs.ket b0) -
        Model.qs.eval (orderFindingIdeal Model.qs a sf.N x sf.data) (Model.qs.ket b0)‖ ≤
      (regSize x.active : ℝ) * (stepErr K η + sf.ctAllowance t1 t2 t5) := by
  have h := sf.coherentCircuit_dist hx L hP hq
    (sf.approxCoherentStep L profile pl hpl hfit t1 t2 t5 hx a ha)
    (fun _ => stepErr K η + sf.ctAllowance t1 t2 t5) a ha
    (fun i => sf.approxCoherentStep_error hK L hP profile pl hpl hfit hafit hcap hx a ha i.1 _
      (List.get_mem _ _)) hb0
  refine h.trans_eq ?_
  rw [regSize_eq_length]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### Order-finding success in ForShor's coherent form -/

/-- **Success, any multipliers**: with ForShor's register sizes `|x| = log₂(2N²)`,
`|data| = log₂(2N)`, the coherent circuit's success probability (measuring `x`, `Q = 2^|x|`,
ForShor's `r_found`) is at least `κ / log(log₂ N + 1) - 2 ∑_i ε_i` (ForShor's `Shor_correct` for
the ideal circuit, and the distance). -/
theorem coherentCircuit_success (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hNsf : sf.N = inst.N) (hx : sf.CoherentLayout x)
    (L : PhaseProductLowerer) (hP : L.policy.Admissible) (hq : L.GateWorkspaceOK (IQFT x))
    (A : ℕ → ℕ → LowGate) (ε : ℕ → ℝ) (ha : Nat.Coprime inst.a sf.N)
    (hA : ∀ i : Fin x.active.qubits.length, ∀ φ ∈ sf.coherentCode x,
      ‖evalLowCLM (A i.1 (x.active.qubits.get i)) φ -
          evalHighCLM (Gate.idealCtrlModMul ((inst.a ^ (2 ^ i.1)) % sf.N) sf.N sf.data.active
            (x.active.qubits.get i)) φ‖ ≤ ε i.1 * ‖φ‖)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize sf.data.active = Nat.log2 (2 * inst.N))
    {b0 : Model.qs.Basis} (hb0 : sf.CoherentStart x b0) :
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := x.active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
        (evalC := LowerGateClass.evalL (qs := Model.qs))
        (C := coherentCircuit x.active sf.data.active A (L.lowerGate (IQFT x) hq))
        (ψ := Model.qs.ket b0)
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
        2 * ∑ i ∈ Finset.range x.active.qubits.length, ε i := by
  have hd := sf.coherentCircuit_dist hx L hP hq A ε inst.a ha hA hb0
  rw [hNsf] at hd
  have hinput : IdealOrderFindingInput Model.qs x sf.data b0 :=
    ⟨hb0.x_zero, hb0.data_zero, hx.x_data⟩
  have hideal := Shor_correct (qs := Model.qs) T hT inst x sf.data b0 hm hn hinput
  unfold ShorCorrect at hideal
  have ht := success_ge_of_eval_dist T (fun d => decide ((inst.a ^ d) % inst.N = 1)) x.active
    (ord inst.a inst.N inst.coprime) (ASize x.active) _ _ _ (ket_norm_one Model.qs b0) hd
  linarith

section Success
variable (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance)
  (hNsf : sf.N = inst.N) (ha : Nat.Coprime inst.a sf.N) (L : PhaseProductLowerer)
  (hP : L.policy.Admissible) (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl)
  (hfit : sf.SitesFit L pl) (hcap : sf.LeafCapacity) (hx : sf.CoherentLayout x)
  (hq : L.GateWorkspaceOK (IQFT x)) (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
  (hn : regSize sf.data.active = Nat.log2 (2 * inst.N)) {b0 : Model.qs.Basis}
  (hb0 : sf.CoherentStart x b0)
include hT hNsf hP hcap hm hn hb0

/-- **Order finding, exact core, at a constant `K`**: the conclusion of ForShor's
`ShorCorrectApproxLoweredUniform` (`≥ κ / log(log₂ N + 1) - 2 |x| √(2Kη)`) for the coherent
circuit with the policy cores. -/
theorem coherentHybrid_success_of {K : ℝ} (hK : ArithConst K) :
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := x.active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
        (evalC := LowerGateClass.evalL (qs := Model.qs))
        (C := sf.coherentHybrid L profile pl hpl hfit hx inst.a ha hq) (ψ := Model.qs.ket b0)
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
        2 * (regSize x.active : ℝ) * Real.sqrt (2 * (K * η)) := by
  have h := sf.coherentCircuit_success T hT inst hNsf hx L hP hq
    (sf.coherentStep L profile pl hpl hfit hx inst.a ha) (fun _ => stepErr K η) ha
    (fun i => sf.coherentStep_error hK L hP profile pl hpl hfit hcap hx inst.a ha i.1 _
      (List.get_mem _ _)) hm hn hb0
  have hsum : ∑ i ∈ Finset.range x.active.qubits.length, (fun _ => stepErr K η) i =
      (regSize x.active : ℝ) * Real.sqrt (2 * (K * η)) := by
    rw [regSize_eq_length]
    unfold stepErr
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum] at h
  change _ ≥ _ at h
  unfold coherentHybrid
  linarith

/-- **Order finding, approximate-CT core, at a constant `K`**: the loss gains
`2 |x| · ctAllowance`. -/
theorem approxCoherentHybrid_success_of {K : ℝ} (hK : ArithConst K) {t1 t2 t5 : ℕ}
    (hafit : sf.ApproxFit L pl t1 t2 t5) :
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := x.active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
        (evalC := LowerGateClass.evalL (qs := Model.qs))
        (C := sf.approxCoherentHybrid L profile pl hpl hfit t1 t2 t5 hx inst.a ha hq)
        (ψ := Model.qs.ket b0)
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
        2 * (regSize x.active : ℝ) * (Real.sqrt (2 * (K * η)) + sf.ctAllowance t1 t2 t5) := by
  have h := sf.coherentCircuit_success T hT inst hNsf hx L hP hq
    (sf.approxCoherentStep L profile pl hpl hfit t1 t2 t5 hx inst.a ha)
    (fun _ => stepErr K η + sf.ctAllowance t1 t2 t5) ha
    (fun i => sf.approxCoherentStep_error hK L hP profile pl hpl hfit hafit hcap hx inst.a ha i.1 _
      (List.get_mem _ _)) hm hn hb0
  have hsum : ∑ i ∈ Finset.range x.active.qubits.length,
      (fun _ => stepErr K η + sf.ctAllowance t1 t2 t5) i =
      (regSize x.active : ℝ) * (Real.sqrt (2 * (K * η)) + sf.ctAllowance t1 t2 t5) := by
    rw [regSize_eq_length]
    unfold stepErr
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum] at h
  unfold approxCoherentHybrid
  linarith

/-- **Order finding, exact core, at `shorPrecision`**: the conclusion of ForShor's
`ShorCorrectApproxLowered` (`η ≤ shorPrecision N x` ⇒ `≥ κ / (2 log(log₂ N + 1))`). -/
theorem coherentHybrid_success_at_shorPrecision (hη : η ≤ shorPrecision inst.N x.active) :
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := x.active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
        (evalC := LowerGateClass.evalL (qs := Model.qs))
        (C := sf.coherentHybrid L profile pl hpl hfit hx inst.a ha hq) (ψ := Model.qs.ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) := by
  have h := sf.coherentHybrid_success_of T hT inst hNsf ha L hP profile pl hpl hfit hcap hx hq hm
    hn hb0 arithConst_1600
  have hl := coherent_half_loss inst hm hη
  linarith

/-- **Order finding, approximate-CT core, at `shorPrecision`**: `≥ κ / (2 log(log₂ N + 1)) -
2 |x| ctAllowance`. -/
theorem approxCoherentHybrid_success_at_shorPrecision {t1 t2 t5 : ℕ}
    (hafit : sf.ApproxFit L pl t1 t2 t5) (hη : η ≤ shorPrecision inst.N x.active) :
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := x.active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
        (evalC := LowerGateClass.evalL (qs := Model.qs))
        (C := sf.approxCoherentHybrid L profile pl hpl hfit t1 t2 t5 hx inst.a ha hq)
        (ψ := Model.qs.ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) -
        2 * (regSize x.active : ℝ) * sf.ctAllowance t1 t2 t5 := by
  have h := sf.approxCoherentHybrid_success_of T hT inst hNsf ha L hP profile pl hpl hfit hcap hx
    hq hm hn hb0 arithConst_1600 hafit
  have hl := coherent_half_loss inst hm hη
  have e : 2 * (regSize x.active : ℝ) * (Real.sqrt (2 * (1600 * η)) + sf.ctAllowance t1 t2 t5) =
      2 * (regSize x.active : ℝ) * Real.sqrt (2 * (1600 * η)) +
        2 * (regSize x.active : ℝ) * sf.ctAllowance t1 t2 t5 := by ring
  linarith

end Success

/-! ### The peak -/

/-- The hybrid base without its control: flag, data, carry bit, work, Step-4 helper. -/
def baseNoCtrl : Finset ℕ :=
  insert sf.flag (regQubitSet sf.data.active ∪ {sf.dataTop} ∪ regQubitSet sf.work.active ∪
    {sf.step4Helper})

theorem base_eq_insert : sf.base = insert sf.ctrl sf.baseNoCtrl := rfl

theorem mem_baseNoCtrl {q : ℕ} :
    q ∈ sf.baseNoCtrl ↔ q = sf.flag ∨ q ∈ sf.data.active.qubits ∨ q = sf.dataTop ∨
      q ∈ sf.work.active.qubits ∨ q = sf.step4Helper := by
  simp only [baseNoCtrl, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
    mem_regQubitSet]
  tauto

/-- Every qubit of `baseNoCtrl` is owned by the data or work register, or is the flag. -/
theorem baseNoCtrl_owned {q : ℕ} (h : q ∈ sf.baseNoCtrl) :
    q = sf.flag ∨ q ∈ sf.data.ownedQubits ∨ q ∈ sf.work.ownedQubits := by
  rcases sf.mem_baseNoCtrl.mp h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.mem_append_left _ h))
  · exact Or.inr (Or.inl (List.mem_append_right _ (h ▸ sf.dataTop_mem)))
  · exact Or.inr (Or.inr (List.mem_append_left _ h))
  · exact Or.inr (Or.inr (List.mem_append_right _ (h ▸ sf.step4Helper_mem)))

theorem ctrl_not_mem_baseNoCtrl : sf.ctrl ∉ sf.baseNoCtrl := fun h => by
  rcases sf.baseNoCtrl_owned h with h | h | h
  · exact sf.layout.2.2.2.2.2 h
  · exact sf.layout.2.2.2.1 h
  · exact sf.layout.2.2.2.2.1 h

/-- `|baseNoCtrl| = d + w + 3`. -/
theorem baseNoCtrl_card : sf.baseNoCtrl.card = sf.data.width + sf.work.width + 3 := by
  have h := sf.base_card
  rw [base_eq_insert, Finset.card_insert_of_notMem sf.ctrl_not_mem_baseNoCtrl] at h
  omega

/-- **The coherent circuit's live set**: the exponent register and the hybrid base without its
control. -/
def coherentLive (x : ExtReg) : Finset ℕ := regQubitSet x.active ∪ sf.baseNoCtrl

variable {sf}

theorem CoherentLayout.not_mem_baseNoCtrl (hx : sf.CoherentLayout x) {q : ℕ}
    (hq : q ∈ x.ownedQubits) : q ∉ sf.baseNoCtrl := fun h => by
  rcases sf.baseNoCtrl_owned h with h | h | h
  · exact hx.ne_flag hq h
  · exact hx.not_data hq h
  · exact hx.not_work hq h

/-- `|coherentLive x| = |x| + d + w + 3`. -/
theorem coherentLive_card (hx : sf.CoherentLayout x) :
    (sf.coherentLive x).card = x.width + (sf.data.width + sf.work.width + 3) := by
  have hd : _root_.Disjoint (regQubitSet x.active) sf.baseNoCtrl :=
    Finset.disjoint_left.mpr fun q h1 h2 =>
      hx.not_mem_baseNoCtrl (mem_owned_of_active (mem_regQubitSet.mp h1)) h2
  rw [coherentLive, Finset.card_union_of_disjoint hd, card_regQubitSet, baseNoCtrl_card]
  rfl

theorem coherentLive_reserve (hx : sf.CoherentLayout x) :
    _root_.Disjoint (sf.coherentLive x) (regQubitSet x.reserve) :=
  Finset.disjoint_left.mpr fun q hL hr => by
    have hr' := mem_regQubitSet.mp hr
    rcases Finset.mem_union.mp hL with h | h
    · exact x.active_reserve_disjoint (mem_regQubitSet.mp h) hr'
    · exact hx.not_mem_baseNoCtrl (mem_owned_of_reserve hr') h

theorem active_sub_coherentLive : regQubitSet x.active ⊆ sf.coherentLive x :=
  Finset.subset_union_left

theorem data_mem_coherentLive {q : ℕ} (hq : q ∈ sf.data.active.qubits) :
    q ∈ sf.coherentLive x :=
  Finset.mem_union_right _ (sf.mem_baseNoCtrl.mpr (Or.inr (Or.inl hq)))

theorem stepCfg_base (hx : sf.CoherentLayout x) {a : ℕ} {ha : Nat.Coprime a sf.N} {e q : ℕ}
    (hq : q ∈ x.active.qubits) : (sf.stepCfg hx a ha e q hq).base = insert q sf.baseNoCtrl := rfl

/-- Every step's base (its control and `baseNoCtrl`) is live. -/
theorem stepCfg_base_sub (hx : sf.CoherentLayout x) {a : ℕ} {ha : Nat.Coprime a sf.N} {e q : ℕ}
    (hq : q ∈ x.active.qubits) : (sf.stepCfg hx a ha e q hq).base ⊆ sf.coherentLive x := by
  rw [stepCfg_base hx hq]
  exact Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_left _ (mem_regQubitSet.mpr hq), Finset.subset_union_right⟩

/-- The only live qubits a step owns are its base: the other exponent qubits are not owned by it
(the frame lemma, `CoreFrame.lean`). -/
theorem stepCfg_owned_live (hx : sf.CoherentLayout x) {a : ℕ} {ha : Nat.Coprime a sf.N}
    {e q : ℕ} (hq : q ∈ x.active.qubits) :
    ∀ r ∈ sf.coherentLive x, r ∈ (sf.stepCfg hx a ha e q hq).owned →
      r ∈ (sf.stepCfg hx a ha e q hq).base := by
  intro r hr ho
  rw [stepCfg_base hx hq]
  rcases Finset.mem_union.mp hr with h | h
  · have hrx := mem_owned_of_active (mem_regQubitSet.mp h)
    simp only [owned, stepCfg, List.mem_toFinset, List.mem_cons, List.mem_append] at ho
    rcases ho with ho | ho | ho | ho
    · rw [ho]
      exact Finset.mem_insert_self _ _
    · exact absurd ho (hx.ne_flag hrx)
    · exact absurd ho (hx.not_data hrx)
    · exact absurd ho (hx.not_work hrx)
  · exact Finset.mem_insert_of_mem h

/-- The scratch-free approximate core's walk fact from `base` (via the ghost). -/
theorem approxCore_walk' {L : PhaseProductLowerer} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile)
    (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) {t1 t2 t5 : ℕ}
    (hafit : sf.ApproxFit L pl t1 t2 t5) (r : sf.Phases L pl) :
    WalkFact (scratchFor L.policy.negation) sf.base (sf.approxCore L profile pl r t1 t2 t5)
      ((approxPhasePeaksOf F.peak.need sf.data.width sf.work.width sf.valuation t1 t2 t5).foldr max 0) :=
  approxHybridCoreWith_walk hP F (sf.withGhost (sf.ghostAbove ∅)) profile pl hpl hfit hafit
    (r.toPolicy (sf.ghostAbove ∅))

theorem approxCore_reach' {L : PhaseProductLowerer} (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (r : sf.Phases L pl) (t1 t2 t5 : ℕ) :
    reach (sf.approxCore L profile pl r t1 t2 t5) ⊆ sf.owned :=
  approxHybridCoreWith_reach F (sf.withGhost (sf.ghostAbove ∅)) profile pl
    (r.toPolicy (sf.ghostAbove ∅)) hpl t1 t2 t5

variable {L : PhaseProductLowerer}

/-- Every exact step returns to the coherent live set with the core's term (the term is
width-only, the same for every step). -/
theorem coherentStep_walk (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (hx : sf.CoherentLayout x) (a : ℕ)
    (ha : Nat.Coprime a sf.N) {e q : ℕ} (hq : q ∈ x.active.qubits) :
    WalkFact (scratchFor L.policy.negation) (sf.coherentLive x)
      (sf.coherentStep L profile pl hpl hfit hx a ha e q)
      ((hybridPhasePeaksOf F.peak.need sf.data.width sf.work.width sf.valuation).foldr max 0) := by
  rw [coherentStep, dite_eq_left hq]
  exact ((sf.stepCfg hx a ha e q hq).core_walk hP F profile pl (hpl.step hx hq) hfit _).of_superset_of_reach
    (stepCfg_base_sub hx hq) ((sf.stepCfg hx a ha e q hq).core_reach F profile pl (hpl.step hx hq) _)
    (stepCfg_owned_live hx hq)

/-- The same for the approximate-CT steps. -/
theorem approxCoherentStep_walk (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) {t1 t2 t5 : ℕ}
    (hafit : sf.ApproxFit L pl t1 t2 t5) (hx : sf.CoherentLayout x) (a : ℕ)
    (ha : Nat.Coprime a sf.N) {e q : ℕ} (hq : q ∈ x.active.qubits) :
    WalkFact (scratchFor L.policy.negation) (sf.coherentLive x)
      (sf.approxCoherentStep L profile pl hpl hfit t1 t2 t5 hx a ha e q)
      ((approxPhasePeaksOf F.peak.need sf.data.width sf.work.width sf.valuation t1 t2 t5).foldr max 0) := by
  rw [approxCoherentStep, dite_eq_left hq]
  exact (approxCore_walk' (sf := sf.stepCfg hx a ha e q hq) hP F profile pl (hpl.step hx hq) hfit
    hafit _).of_superset_of_reach (stepCfg_base_sub hx hq)
    (approxCore_reach' (sf := sf.stepCfg hx a ha e q hq) F profile pl (hpl.step hx hq) _ t1 t2 t5)
    (stepCfg_owned_live hx hq)

/-- **Peak, walk form, exact core.** From `coherentLive x` the whole coherent circuit returns
to `coherentLive x`, peaks at `|coherentLive x| + max (if 0 < |x| then max hybridPhasePeaks else 0)
(Rec.qftPeakOf F.peak.need |x|)` and is well formed, in both directions. -/
theorem coherentHybrid_fact (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (hx : sf.CoherentLayout x) (a : ℕ)
    (ha : Nat.Coprime a sf.N) (hq : L.GateWorkspaceOK (IQFT x)) :
    WalkFact (scratchFor L.policy.negation) (sf.coherentLive x)
      (sf.coherentHybrid L profile pl hpl hfit hx a ha hq)
      (max (if 0 < x.width then
          (hybridPhasePeaksOf F.peak.need sf.data.width sf.work.width sf.valuation).foldr max 0 else 0)
        (Rec.qftPeakOf F.peak.need x.width)) :=
  coherentCircuit_walk hP F _ hq active_sub_coherentLive (fun _ hq => data_mem_coherentLive hq)
    (coherentLive_reserve hx) fun _ => coherentStep_walk hP F profile pl hpl hfit hx a ha
      (List.get_mem _ _)

/-- **Peak, exact core** (an equality in ForShor's `peakQubitsFor L.policy.negation`): from
`coherentLive x` (exponent register, flag, data, carry bit, work, Step-4 helper) the whole
coherent circuit returns to it and peaks at
`|x| + (d + w + 3) + max (if 0 < |x| then max hybridPhasePeaks else 0) (Rec.qftPeakOf F.peak.need |x|)`. -/
theorem coherentHybrid_peak (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) (hx : sf.CoherentLayout x) (a : ℕ)
    (ha : Nat.Coprime a sf.N) (hq : L.GateWorkspaceOK (IQFT x)) :
    after (sf.coherentHybrid L profile pl hpl hfit hx a ha hq) true (sf.coherentLive x) =
        sf.coherentLive x ∧
      (sf.coherentHybrid L profile pl hpl hfit hx a ha hq).peakQubitsFor L.policy.negation
          (sf.coherentLive x) =
        x.width + (sf.data.width + sf.work.width + 3) +
          max (if 0 < x.width then
              (hybridPhasePeaksOf F.peak.need sf.data.width sf.work.width sf.valuation).foldr max 0 else 0)
            (Rec.qftPeakOf F.peak.need x.width) ∧
      WellFormed (sf.coherentHybrid L profile pl hpl hfit hx a ha hq) true (sf.coherentLive x) := by
  obtain ⟨h1, h2, h3⟩ := coherentHybrid_fact hP F profile pl hpl hfit hx a ha hq true
  exact ⟨h1, h2.trans (by rw [coherentLive_card hx]), h3⟩

/-- **Peak, approximate-CT core**: the same with `approxPhasePeaks`. -/
theorem approxCoherentHybrid_peak (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (profile : sf.Profile) (pl : PolicyPools)
    (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl) {t1 t2 t5 : ℕ}
    (hafit : sf.ApproxFit L pl t1 t2 t5) (hx : sf.CoherentLayout x) (a : ℕ)
    (ha : Nat.Coprime a sf.N) (hq : L.GateWorkspaceOK (IQFT x)) :
    after (sf.approxCoherentHybrid L profile pl hpl hfit t1 t2 t5 hx a ha hq) true
        (sf.coherentLive x) = sf.coherentLive x ∧
      (sf.approxCoherentHybrid L profile pl hpl hfit t1 t2 t5 hx a ha hq).peakQubitsFor L.policy.negation
          (sf.coherentLive x) =
        x.width + (sf.data.width + sf.work.width + 3) +
          max (if 0 < x.width then
              (approxPhasePeaksOf F.peak.need sf.data.width sf.work.width sf.valuation t1 t2 t5).foldr max 0
            else 0)
            (Rec.qftPeakOf F.peak.need x.width) ∧
      WellFormed (sf.approxCoherentHybrid L profile pl hpl hfit t1 t2 t5 hx a ha hq) true
        (sf.coherentLive x) := by
  obtain ⟨h1, h2, h3⟩ := coherentCircuit_walk hP F _ hq active_sub_coherentLive
    (fun _ hq => data_mem_coherentLive hq) (coherentLive_reserve hx)
    (fun _ => approxCoherentStep_walk hP F profile pl hpl hfit hafit hx a ha (List.get_mem _ _)) true
  exact ⟨h1, h2.trans (by rw [coherentLive_card hx]), h3⟩

end ScratchFreeConfig

/-- **Order finding, uniform constant** (the form of ForShor's
`ShorCorrectApproxLoweredUniform`): one `K ≤ 1600`, chosen first, serves the exact and the
approximate coherent circuit for every configuration, exponent register, policy, pools and
instance. -/
theorem coherentHybrid_success (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (sf : ScratchFreeConfig η) (x : ExtReg) (inst : ShorOrderFindingInstance)
        (_ : sf.N = inst.N) (ha : Nat.Coprime inst.a sf.N) (L : PhaseProductLowerer), L.policy.Admissible →
        ∀ (profile : sf.Profile) (pl : PolicyPools) (hpl : sf.Pools pl) (hfit : sf.SitesFit L pl),
        sf.LeafCapacity → ∀ (hx : sf.CoherentLayout x) (hq : L.GateWorkspaceOK (IQFT x)),
        regSize x.active = Nat.log2 (2 * inst.N ^ 2) →
        regSize sf.data.active = Nat.log2 (2 * inst.N) →
        ∀ (b0 : Model.qs.Basis), sf.CoherentStart x b0 →
        (probability_of_success (qs := Model.qs) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := x.active)
            (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
            (evalC := LowerGateClass.evalL (qs := Model.qs))
            (C := sf.coherentHybrid L profile pl hpl hfit hx inst.a ha hq) (ψ := Model.qs.ket b0)
          ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
            2 * (regSize x.active : ℝ) * Real.sqrt (2 * (K * η))) ∧
        ∀ (t1 t2 t5 : ℕ), sf.ApproxFit L pl t1 t2 t5 →
        probability_of_success (qs := Model.qs) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := x.active)
            (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
            (evalC := LowerGateClass.evalL (qs := Model.qs))
            (C := sf.approxCoherentHybrid L profile pl hpl hfit t1 t2 t5 hx inst.a ha hq)
            (ψ := Model.qs.ket b0)
          ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
            2 * (regSize x.active : ℝ) * (Real.sqrt (2 * (K * η)) + sf.ctAllowance t1 t2 t5) := by
  obtain ⟨K, hK0, hK, harith⟩ := arithConst_exists
  refine ⟨K, hK0, hK, fun η sf x inst hNsf ha L hP profile pl hpl hfit hcap hx hq hm hn b0 hb0 =>
    ⟨?_, fun t1 t2 t5 hafit => ?_⟩⟩
  · exact sf.coherentHybrid_success_of T hT inst hNsf ha L hP profile pl hpl hfit hcap hx hq hm hn
      hb0 harith
  · exact sf.approxCoherentHybrid_success_of T hT inst hNsf ha L hP profile pl hpl hfit hcap hx hq
      hm hn hb0 harith hafit

/-! ## The 2048-bit instances (the reference layout, every odd 2048-bit modulus) -/

section Bench2048
open HybridLayout

/-- The coherent readout's template configuration at 2048: the configuration on the reference
register family with multiplier `1` and control `x_0`, scratch forgotten (`ofModMul`). The steps
replace control and multiplier (`coherent2048_stepCfg`). -/
noncomputable abbrev coherent2048 {N : ℕ} (ℓ : ℕ) (hN : Is2048Bit N) {R : ReserveSizes}
    (hR : R.Ready) : ScratchFreeConfig (Reference.referencePrecision ℓ) :=
  ScratchFreeConfig.ofModMul (cfg2048 hN hR (Nat.coprime_one_left N)
    (firstControl_outside (ℓ := ℓ) (one_lt_of_is2048Bit hN)))

/-- The template's context (`ctx2048` at multiplier `1`, control `x_0`). -/
noncomputable abbrev ctx2048c {N : ℕ} (ℓ : ℕ) (hN : Is2048Bit N) {R : ReserveSizes}
    (hR : R.Ready) : ArithmeticContext :=
  ctx2048 hN hR (Nat.coprime_one_left N) (firstControl_outside (ℓ := ℓ) (one_lt_of_is2048Bit hN))

variable {N : ℕ} (ℓ : ℕ) (hN : Is2048Bit N) {R : ReserveSizes} (hR : R.Ready)

theorem coherentLayout2048 : (coherent2048 ℓ hN hR).CoherentLayout (x N R) :=
  ⟨x_data_disjoint N R, x_work_disjoint N ℓ R, flag_not_x N ℓ R⟩

/-- Step `(e, x_i)`'s configuration is the reference 2048 configuration with that multiplier and that
control, scratch forgotten. -/
theorem coherent2048_stepCfg (a : ℕ) (ha : Nat.Coprime a N) (e q : ℕ)
    (hq : q ∈ (x N R).active.qubits) :
    (coherent2048 ℓ hN hR).stepCfg (coherentLayout2048 ℓ hN hR) a ha e q hq =
      ScratchFreeConfig.ofModMul (cfg2048 hN hR (coprime_pow_mod a N ha (2 ^ e))
        (controlOutside_of_mem_x (ℓ := ℓ) (ScratchFreeConfig.mem_owned_of_active hq))) :=
  rfl

theorem coherent2048_widths :
    (coherent2048 ℓ hN hR).data.width = 2048 ∧
      (coherent2048 ℓ hN hR).work.width = workWidth N ℓ ∧
      (coherent2048 ℓ hN hR).valuation = valuation (ctx2048c ℓ hN hR) :=
  ⟨(data_width N R).trans (dataWidth_2048 hN), work_width N ℓ R, rfl⟩

theorem coherent2048_leafCapacity : (coherent2048 ℓ hN hR).LeafCapacity :=
  ScratchFreeConfig.leafCapacity_of _ (cap2048 hN hR _ _)

omit hR in
include hN in
theorem xWidth_pos : 0 < (x N R).width := x_active_pos R (one_lt_of_is2048Bit hN)

include hN in
theorem xWidth_2048 : xWidth N = 4095 ∨ xWidth N = 4096 := by
  have := log2_two_mul_sq_bounds hN
  unfold xWidth
  omega

/-- **At 2048**: the whole coherent circuit with the exact policy core on the reference layout, every
pool pair with `CorePools ∧ CoreSitesFit` on the template context (one pool choice for every step). -/
noncomputable abbrev coherentHybrid2048 (L : PhaseProductLowerer) {nx nz : ℕ}
    (hfit : CorePools (ctx2048c ℓ hN hR) (canonicalPools (ctx2048c ℓ hN hR) nx nz) ∧
      CoreSitesFit L (ctx2048c ℓ hN hR) (canonicalPools (ctx2048c ℓ hN hR) nx nz))
    (a : ℕ) (ha : Nat.Coprime a N) (hq : L.GateWorkspaceOK (IQFT (x N R))) : LowGate :=
  (coherent2048 ℓ hN hR).coherentHybrid L (profile2048 hN hR _ _)
    (canonicalPools (ctx2048c ℓ hN hR) nx nz) hfit.1 hfit.2 (coherentLayout2048 ℓ hN hR) a ha hq

/-- **At 2048, approximate-CT core.** -/
noncomputable abbrev approxCoherentHybrid2048 (L : PhaseProductLowerer) {nx nz : ℕ}
    (hfit : CorePools (ctx2048c ℓ hN hR) (canonicalPools (ctx2048c ℓ hN hR) nx nz) ∧
      CoreSitesFit L (ctx2048c ℓ hN hR) (canonicalPools (ctx2048c ℓ hN hR) nx nz))
    (t1 t2 t5 : ℕ) (a : ℕ) (ha : Nat.Coprime a N) (hq : L.GateWorkspaceOK (IQFT (x N R))) :
    LowGate :=
  (coherent2048 ℓ hN hR).approxCoherentHybrid L (profile2048 hN hR _ _)
    (canonicalPools (ctx2048c ℓ hN hR) nx nz) hfit.1 hfit.2 t1 t2 t5 (coherentLayout2048 ℓ hN hR)
    a ha hq

/-- The live set at 2048: the exponent register and the hybrid base without its control. -/
noncomputable abbrev coherentLive2048 : Finset ℕ := (coherent2048 ℓ hN hR).coherentLive (x N R)

/-- `|coherentLive2048| = xW + 2048 + w + 3`. -/
theorem coherentLive2048_card :
    (coherentLive2048 ℓ hN hR).card = xWidth N + (2048 + workWidth N ℓ + 3) := by
  rw [ScratchFreeConfig.coherentLive_card (coherentLayout2048 ℓ hN hR)]
  obtain ⟨hd, hw, -⟩ := coherent2048_widths ℓ hN hR
  rw [hd, hw, x_width]

variable {ℓ}

/-- **Peak at 2048, any admissible policy** (an equality): with any pools on which the policy
fits, the whole coherent circuit returns to its live set and peaks at
`xW + (2048 + w + 3) + max (max hybridPhasePeaks) (Rec.qftPeakOf F.peak.need xW)`. -/
theorem coherentHybrid2048_peak (hodd : N % 2 = 1) (L : PhaseProductLowerer) (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L)
    {nx nz : ℕ}
    (hfit : CorePools (ctx2048c ℓ hN hR) (canonicalPools (ctx2048c ℓ hN hR) nx nz) ∧
      CoreSitesFit L (ctx2048c ℓ hN hR) (canonicalPools (ctx2048c ℓ hN hR) nx nz))
    (a : ℕ) (ha : Nat.Coprime a N) (hq : L.GateWorkspaceOK (IQFT (x N R))) :
    after (coherentHybrid2048 ℓ hN hR L hfit a ha hq) true (coherentLive2048 ℓ hN hR) =
        coherentLive2048 ℓ hN hR ∧
      (coherentHybrid2048 ℓ hN hR L hfit a ha hq).peakQubitsFor L.policy.negation
          (coherentLive2048 ℓ hN hR) =
        xWidth N + (2048 + workWidth N ℓ + 3) +
          max ((hybridPhasePeaksOf F.peak.need 2048 (workWidth N ℓ) 0).foldr max 0) (Rec.qftPeakOf F.peak.need (xWidth N)) := by
  have h := (coherent2048 ℓ hN hR).coherentHybrid_peak hP F (profile2048 hN hR _ _)
    (canonicalPools (ctx2048c ℓ hN hR) nx nz) hfit.1 hfit.2 (coherentLayout2048 ℓ hN hR) a ha hq
  obtain ⟨hd, hw, hv⟩ := coherent2048_widths ℓ hN hR
  have hx0 := xWidth_pos hN (R := R)
  rw [x_width] at hx0
  rw [hd, hw, hv, valuation2048 hN hR _ _ hodd, x_width] at h
  simp only [hx0, ↓reduceIte] at h
  exact ⟨h.1, h.2.1⟩

/-- The approximate-CT version: `max (max approxPhasePeaks) (Rec.qftPeakOf F.peak.need xW)`. -/
theorem approxCoherentHybrid2048_peak (hodd : N % 2 = 1) (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) {nx nz : ℕ}
    (hfit : CorePools (ctx2048c ℓ hN hR) (canonicalPools (ctx2048c ℓ hN hR) nx nz) ∧
      CoreSitesFit L (ctx2048c ℓ hN hR) (canonicalPools (ctx2048c ℓ hN hR) nx nz))
    {t1 t2 t5 : ℕ}
    (hafit : ApproxSitesFit L (ctx2048c ℓ hN hR) (canonicalPools (ctx2048c ℓ hN hR) nx nz) t1 t2 t5)
    (a : ℕ) (ha : Nat.Coprime a N) (hq : L.GateWorkspaceOK (IQFT (x N R))) :
    (approxCoherentHybrid2048 ℓ hN hR L hfit t1 t2 t5 a ha hq).peakQubitsFor L.policy.negation
        (coherentLive2048 ℓ hN hR) =
      xWidth N + (2048 + workWidth N ℓ + 3) +
        max ((approxPhasePeaksOf F.peak.need 2048 (workWidth N ℓ) 0 t1 t2 t5).foldr max 0)
          (Rec.qftPeakOf F.peak.need (xWidth N)) := by
  have h := (coherent2048 ℓ hN hR).approxCoherentHybrid_peak hP F (profile2048 hN hR _ _)
    (canonicalPools (ctx2048c ℓ hN hR) nx nz) hfit.1 hfit.2 hafit (coherentLayout2048 ℓ hN hR) a ha
    hq
  obtain ⟨hd, hw, hv⟩ := coherent2048_widths ℓ hN hR
  have hx0 := xWidth_pos hN (R := R)
  rw [x_width] at hx0
  rw [hd, hw, hv, valuation2048 hN hR _ _ hodd, x_width] at h
  simp only [hx0, ↓reduceIte] at h
  exact h.2.1

/-! ### Numerals -/

/-- The exponent QFT's own peak term at the two 2048 exponent widths. -/
theorem qftPeak_standard_x : Rec.qftPeak standardPolicy2 4096 = 227 ∧
    Rec.qftPeak standardPolicy2 4095 = 228 := by
  rw [← qftPeakD_eq]
  decide +kernel

theorem qftPeak_standard_x_facts :
    Rec.qftPeakOf (PhaseProductLowerer.ofPolicyFacts standardPolicy2).peak.need 4096 = 227 ∧
      Rec.qftPeakOf (PhaseProductLowerer.ofPolicyFacts standardPolicy2).peak.need 4095 = 228 :=
  qftPeak_standard_x

theorem qftPeak_P₀_x : Rec.qftPeak P₀ 4096 = 2 ∧ Rec.qftPeak P₀ 4095 = 2 := by
  rw [← qftPeakD_eq]
  decide +kernel

/-- **Peak at 2048, `standardPolicy2`**, every odd 2048-bit `N`, on the `(43008, 43007)` pools,
any reserve meeting them and the exponent QFT reserve: `8494 + 1154` / `8493 + 1154` at `w = 2347`
(`xW = 4096 / 4095`), `8300 + 574` / `8299 + 574` at `w = 2153`. The exponent QFT term
(`227` / `228`) is below the core's (root R1 = `1154` / `574`). -/
theorem coherentHybrid2048_peak_standard (hodd : N % 2 = 1) (hℓ : Level2048 ℓ)
    (hx : 43009 ≤ R.data) (hz : 43008 ≤ R.work) (a : ℕ) (ha : Nat.Coprime a N)
    (hq : standardLowerer.GateWorkspaceOK (IQFT (x N R))) :
    (ℓ = Reference.m2048 →
      (xWidth N = 4096 →
        (coherentHybrid2048 ℓ hN hR standardLowerer
          (fit2048_standard hN hR _ _ hodd hℓ hx hz) a ha hq).peakQubitsFor
          standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 8494 + 1154) ∧
      (xWidth N = 4095 →
        (coherentHybrid2048 ℓ hN hR standardLowerer
          (fit2048_standard hN hR _ _ hodd hℓ hx hz) a ha hq).peakQubitsFor
          standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 8493 + 1154)) ∧
    (ℓ = m53 →
      (xWidth N = 4096 →
        (coherentHybrid2048 ℓ hN hR standardLowerer
          (fit2048_standard hN hR _ _ hodd hℓ hx hz) a ha hq).peakQubitsFor
          standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 8300 + 574) ∧
      (xWidth N = 4095 →
        (coherentHybrid2048 ℓ hN hR standardLowerer
          (fit2048_standard hN hR _ _ hodd hℓ hx hz) a ha hq).peakQubitsFor
          standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 8299 + 574)) := by
  have h := (coherentHybrid2048_peak hN hR hodd standardLowerer
    (standardPolicy_admissible 2 (by decide)) (PhaseProductLowerer.ofPolicyFacts standardPolicy2) (fit2048_standard hN hR _ _ hodd hℓ hx hz) a ha hq).2
  obtain ⟨q6, q5⟩ := qftPeak_standard_x_facts
  refine ⟨fun e => ⟨fun hx4 => ?_, fun hx3 => ?_⟩, fun e => ⟨fun hx4 => ?_, fun hx3 => ?_⟩⟩
  · subst e
    rw [workWidth_m2048 hN, foldr_max_standard_2347_facts, hx4, q6] at h
    exact h.trans rfl
  · subst e
    rw [workWidth_m2048 hN, foldr_max_standard_2347_facts, hx3, q5] at h
    exact h.trans rfl
  · subst e
    rw [workWidth_m53 hN, foldr_max_standard_2153_facts, hx4, q6] at h
    exact h.trans rfl
  · subst e
    rw [workWidth_m53 hN, foldr_max_standard_2153_facts, hx3, q5] at h
    exact h.trans rfl

/-- The exponent QFT workspace under `P₀`: two reserve qubits suffice. -/
theorem iqftOK_P₀ (hrx : 2 ≤ R.x) : P₀Lowerer.GateWorkspaceOK (IQFT (x N R)) :=
  (qftReserveOK_P₀_iff _).mpr fun _ => by rw [x_capacity]; exact hrx

/-- **Peak at 2048, `P₀`** (the empty-band witness as the submission), on the `(1, 1)` pools
(no premise beyond `R.Ready` and two exponent-reserve qubits): `xW + 4398 + 2` at `w = 2347`,
`xW + 4204 + 2` at `w = 2153` (`8496` / `8302` for `xW = 4096`). -/
theorem coherentHybrid2048_peak_P₀ (hodd : N % 2 = 1) (hℓ : Level2048 ℓ) (hrx : 2 ≤ R.x)
    (a : ℕ) (ha : Nat.Coprime a N) :
    (ℓ = Reference.m2048 →
      (coherentHybrid2048 ℓ hN hR P₀Lowerer (fit2048_P₀ hN hR _ _ hodd hℓ) a ha
        (iqftOK_P₀ hrx)).peakQubitsFor P₀Lowerer.policy.negation (coherentLive2048 ℓ hN hR) = xWidth N + 4398 + 2) ∧
    (ℓ = m53 →
      (coherentHybrid2048 ℓ hN hR P₀Lowerer (fit2048_P₀ hN hR _ _ hodd hℓ) a ha
        (iqftOK_P₀ hrx)).peakQubitsFor P₀Lowerer.policy.negation (coherentLive2048 ℓ hN hR) = xWidth N + 4204 + 2) := by
  have h := (coherentHybrid2048_peak hN hR hodd P₀Lowerer P₀_admissible (PhaseProductLowerer.ofPolicyFacts P₀) (fit2048_P₀ hN hR _ _ hodd hℓ) a ha
    (iqftOK_P₀ hrx)).2
  have hq2 : Rec.qftPeakOf (PhaseProductLowerer.ofPolicyFacts P₀).peak.need (xWidth N) = 2 := by
    rcases xWidth_2048 hN with e | e <;> rw [e]
    · exact qftPeak_P₀_x.2
    · exact qftPeak_P₀_x.1
  rw [hq2] at h
  refine ⟨fun e => ?_, fun e => ?_⟩
  · subst e
    rw [workWidth_m2048 hN, foldr_max_P₀_2048_facts (Or.inl rfl)] at h
    rw [h, max_self]
  · subst e
    rw [workWidth_m53 hN, foldr_max_P₀_2048_facts (Or.inr rfl)] at h
    rw [h, max_self]

/-- **Approximate-CT peak at 2048, `standardPolicy2`** at the measured cutoffs (`t = 85` at
`w = 2347`, `t = 38` at `w = 2153`): the same numbers as the exact core. -/
theorem approxCoherentHybrid2048_peak_standard (hodd : N % 2 = 1) (hℓ : Level2048 ℓ)
    (hx : 43009 ≤ R.data) (hz : 43008 ≤ R.work) (a : ℕ) (ha : Nat.Coprime a N)
    (hq : standardLowerer.GateWorkspaceOK (IQFT (x N R))) :
    (ℓ = Reference.m2048 → xWidth N = 4096 →
      (approxCoherentHybrid2048 ℓ hN hR standardLowerer
        (fit2048_standard hN hR _ _ hodd hℓ hx hz) 85 85 85 a ha hq).peakQubitsFor
        standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 8494 + 1154) ∧
    (ℓ = m53 → xWidth N = 4096 →
      (approxCoherentHybrid2048 ℓ hN hR standardLowerer
        (fit2048_standard hN hR _ _ hodd hℓ hx hz) 38 38 38 a ha hq).peakQubitsFor
        standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 8300 + 574) := by
  obtain ⟨q6, -⟩ := qftPeak_standard_x_facts
  refine ⟨fun e hx4 => ?_, fun e hx4 => ?_⟩
  · have h := approxCoherentHybrid2048_peak hN hR hodd standardLowerer
      (standardPolicy_admissible 2 (by decide)) (PhaseProductLowerer.ofPolicyFacts standardPolicy2)
      (fit2048_standard hN hR _ _ hodd hℓ hx hz)
      ((approxFit2048_standard hN hR _ _ hodd hℓ hx hz).1 e) a ha hq
    subst e
    rw [workWidth_m2048 hN, foldr_approx_standard_2347_facts, hx4, q6] at h
    exact h.trans rfl
  · have h := approxCoherentHybrid2048_peak hN hR hodd standardLowerer
      (standardPolicy_admissible 2 (by decide)) (PhaseProductLowerer.ofPolicyFacts standardPolicy2)
      (fit2048_standard hN hR _ _ hodd hℓ hx hz)
      ((approxFit2048_standard hN hR _ _ hodd hℓ hx hz).2 e) a ha hq
    subst e
    rw [workWidth_m53 hN, foldr_approx_standard_2153_facts, hx4, q6] at h
    exact h.trans rfl

/-! ### Success at 2048 -/

/-- **Order finding at 2048, unconditional precision**: at both levels, every odd 2048-bit
instance, every admissible policy with pools it fits and the exponent QFT reserve,
success `≥ κ / (2 log(log₂ N + 1))`. -/
theorem coherentHybrid2048_success_level (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hℓ : Level2048 ℓ) {R : ReserveSizes}
    (hR : R.Ready) (L : PhaseProductLowerer) (hP : L.policy.Admissible) {nx nz : ℕ}
    (hfit : CorePools (ctx2048c ℓ hN hR) (canonicalPools (ctx2048c ℓ hN hR) nx nz) ∧
      CoreSitesFit L (ctx2048c ℓ hN hR) (canonicalPools (ctx2048c ℓ hN hR) nx nz))
    (hq : L.GateWorkspaceOK (IQFT (x inst.N R))) {b0 : Model.qs.Basis}
    (hb0 : (coherent2048 ℓ hN hR).CoherentStart (x inst.N R) b0) :
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := (x inst.N R).active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize (x inst.N R).active)
        (evalC := LowerGateClass.evalL (qs := Model.qs))
        (C := coherentHybrid2048 ℓ hN hR L hfit inst.a (instCoprime inst) hq)
        (ψ := Model.qs.ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) := by
  have hm : regSize (x inst.N R).active = Nat.log2 (2 * inst.N ^ 2) := x_width inst.N R
  have hn : regSize (coherent2048 ℓ hN hR).data.active = Nat.log2 (2 * inst.N) :=
    regSize_data_active inst.N R
  have hη : Reference.referencePrecision ℓ ≤ shorPrecision inst.N (x inst.N R).active := by
    rw [shorPrecision_eq_rounds, hm]
    exact referencePrecision_le_shorPrecisionRounds hN hℓ
  exact (coherent2048 ℓ hN hR).coherentHybrid_success_at_shorPrecision T hT inst rfl
    (instCoprime inst) L hP (profile2048 hN hR _ _) _ hfit.1 hfit.2
    (coherent2048_leafCapacity ℓ hN hR)
    (coherentLayout2048 ℓ hN hR) hq hm hn hb0 hη

theorem coherent2048_ctAllowance (hℓ : ℓ = Reference.m2048) (t : ℕ) :
    (coherent2048 ℓ hN hR).ctAllowance t t t =
      (ctBound 2347 t : ℝ) + 2 * (ctBound 2049 t : ℝ) + (ctBound 2347 t : ℝ) :=
  measured2048_ctAllowance hN hR (firstControl_outside (one_lt_of_is2048Bit hN)) hℓ t

/-- **Order finding at 2048, approximate-CT core, `standardPolicy2`, `w = 2347`, `t = 85`**:
success `≥ κ / (2 log(log₂ N + 1)) - 2 xW (ctBound 2347 85 + 2 ctBound 2049 85 + ctBound 2347 85)`. -/
theorem approxCoherentHybrid2048_success_standard (T : ℕ → ℕ)
    (hT : ContinuedFractionSearchComplete T) (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) {R : ReserveSizes} (hR : R.Ready)
    (hx : 43009 ≤ R.data) (hz : 43008 ≤ R.work)
    (hq : standardLowerer.GateWorkspaceOK (IQFT (x inst.N R))) {b0 : Model.qs.Basis}
    (hb0 : (coherent2048 Reference.m2048 hN hR).CoherentStart (x inst.N R) b0) :
    probability_of_success (qs := Model.qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1)) (x := (x inst.N R).active)
        (r := ord inst.a inst.N inst.coprime) (Q := ASize (x inst.N R).active)
        (evalC := LowerGateClass.evalL (qs := Model.qs))
        (C := approxCoherentHybrid2048 Reference.m2048 hN hR standardLowerer
          (fit2048_standard hN hR _ _ hodd (Or.inl rfl) hx hz) 85 85 85 inst.a (instCoprime inst) hq)
        (ψ := Model.qs.ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) -
        2 * (xWidth inst.N : ℝ) *
          ((ctBound 2347 85 : ℝ) + 2 * (ctBound 2049 85 : ℝ) + (ctBound 2347 85 : ℝ)) := by
  have hm : regSize (x inst.N R).active = Nat.log2 (2 * inst.N ^ 2) := x_width inst.N R
  have hn : regSize (coherent2048 Reference.m2048 hN hR).data.active = Nat.log2 (2 * inst.N) :=
    regSize_data_active inst.N R
  have hη : Reference.referencePrecision Reference.m2048 ≤
      shorPrecision inst.N (x inst.N R).active := by
    rw [shorPrecision_eq_rounds, hm]
    exact referencePrecision_le_shorPrecisionRounds hN (Or.inl rfl)
  have hfit := fit2048_standard hN hR (Nat.coprime_one_left inst.N)
    (firstControl_outside (ℓ := Reference.m2048) (one_lt_of_is2048Bit hN)) hodd (Or.inl rfl) hx hz
  have hafit := (approxFit2048_standard hN hR (Nat.coprime_one_left inst.N)
    (firstControl_outside (ℓ := Reference.m2048) (one_lt_of_is2048Bit hN)) hodd (Or.inl rfl)
    hx hz).1 rfl
  have h := (coherent2048 Reference.m2048 hN hR).approxCoherentHybrid_success_at_shorPrecision T hT
    inst rfl (instCoprime inst) standardLowerer (standardPolicy_admissible 2 (by decide))
    (profile2048 hN hR _ _) _ hfit.1 hfit.2 (coherent2048_leafCapacity Reference.m2048 hN hR)
    (coherentLayout2048 Reference.m2048 hN hR) hq hm hn hb0 hafit hη
  rw [coherent2048_ctAllowance hN hR rfl] at h
  have hw : (regSize (x inst.N R).active : ℝ) = (xWidth inst.N : ℝ) := by
    exact_mod_cast x_width inst.N R
  rw [hw] at h
  exact h

end Bench2048

/-! ## ForShor's own coherent reference, on its reference layout -/

section Reference
open HybridLayout

theorem orderFindingPeak_standard_2153 :
    Policy.orderFindingPeak standardPolicy2 4096 2048 2153 4204 = 6430 ∧
      Policy.orderFindingPeak standardPolicy2 4095 2048 2153 4204 = 6430 := by
  decide +kernel

/-- **ForShor's coherent reference peak at 2048, `standardPolicy2`** (ForShor's
`referencePeakFormula`, i.e. `reference2048Peak` at `w = 2347`): from `orderFindingBaseSet`
(exponent register, data with carry bit, work, scratch, flag) the lowered reference circuit peaks at
`19319` / `19318` (`xW = 4096 / 4095`) at `w = 2347` and `18933` / `18932` at `w = 2153`. -/
theorem referenceCoherent_peak_2048 (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (ℓ : ℕ) :
    (ℓ = Reference.m2048 →
      (xWidth inst.N = 4096 →
        (Reference.referenceShorCircuit standardPolicy2 inst ℓ).peakQubitsFor
          standardLowerer.policy.negation (orderFindingBaseSet
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).x
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).data
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).work
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).scratch
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).flag) = 19319) ∧
      (xWidth inst.N = 4095 →
        (Reference.referenceShorCircuit standardPolicy2 inst ℓ).peakQubitsFor
          standardLowerer.policy.negation (orderFindingBaseSet
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).x
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).data
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).work
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).scratch
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).flag) = 19318)) ∧
    (ℓ = m53 →
      (xWidth inst.N = 4096 →
        (Reference.referenceShorCircuit standardPolicy2 inst ℓ).peakQubitsFor
          standardLowerer.policy.negation (orderFindingBaseSet
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).x
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).data
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).work
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).scratch
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).flag) = 18933) ∧
      (xWidth inst.N = 4095 →
        (Reference.referenceShorCircuit standardPolicy2 inst ℓ).peakQubitsFor
          standardLowerer.policy.negation (orderFindingBaseSet
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).x
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).data
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).work
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).scratch
            (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).flag) = 18932)) := by
  have hp := referencePeakFormula standardPolicy2 (standardPolicy_admissible 2 (by decide)) inst ℓ
  dsimp only at hp
  rw [Policy.orderFindingQubits] at hp
  have hd : Reference.referenceDataWidth inst = 2048 := dataWidth_2048 hN
  have hxw : Reference.referenceXWidth inst = xWidth inst.N := rfl
  have hsw : Reference.referenceScratchWidth inst ℓ = 2 + (2049 + workWidth inst.N ℓ) :=
    scratchWidth_2048 hN
  have hww : Reference.referenceWorkWidth inst ℓ = workWidth inst.N ℓ := rfl
  rw [hsw, hww, hd, hxw] at hp
  refine ⟨fun e => ⟨fun hx => ?_, fun hx => ?_⟩, fun e => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · subst e
    rw [workWidth_m2048 hN, hx, orderFindingPeak_2048 (Or.inr rfl)] at hp
    exact hp.trans rfl
  · subst e
    rw [workWidth_m2048 hN, hx, orderFindingPeak_2048 (Or.inl rfl)] at hp
    exact hp.trans rfl
  · subst e
    rw [workWidth_m53 hN, hx, orderFindingPeak_standard_2153.1] at hp
    exact hp.trans rfl
  · subst e
    rw [workWidth_m53 hN, hx, orderFindingPeak_standard_2153.2] at hp
    exact hp.trans rfl

/-- **Side by side on ForShor's reference layout** (built for `standardPolicy2`), every odd
2048-bit instance, the same registers (the hybrid ignores the scratch), the same exponent controls,
both in ForShor's `LowGate.peakQubitsFor standardLowerer.policy.negation`: the coherent circuit with the
policy hybrid core from its live set (`8494 + 1154` / `8493 + 1154` at `w = 2347`, `8300 + 574` /
`8299 + 574` at `w = 2153`, for `xW = 4096 / 4095`) and ForShor's own coherent reference from
`orderFindingBaseSet` (`19319` / `19318`, `18933` / `18932`). -/
theorem coherent_side_by_side_2048 (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hodd : inst.N % 2 = 1) {ℓ : ℕ} (hℓ : Level2048 ℓ) :
    let R := referenceReserves standardLowerer inst ℓ
    let hR := referenceReserves_ready standardLowerer inst ℓ
    let hs := referenceReserves_standard inst hN hℓ
    let hq : standardLowerer.GateWorkspaceOK (IQFT (x inst.N R)) :=
      (Reference.reference_gateWorkspaceOK standardPolicy2 inst ℓ).2.2.2
    let hyb := coherentHybrid2048 ℓ hN hR standardLowerer
      (fit2048_standard hN hR _ _ hodd hℓ hs.1 hs.2) inst.a (instCoprime inst) hq
    let ref := Reference.referenceShorCircuit standardPolicy2 inst ℓ
    let refBase := orderFindingBaseSet (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).x
      (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).data
      (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).work
      (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).scratch
      (Reference.allocateReferenceLayout standardPolicy2 inst ℓ).flag
    (ℓ = Reference.m2048 →
      (xWidth inst.N = 4096 →
        hyb.peakQubitsFor standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 8494 + 1154 ∧
        ref.peakQubitsFor standardLowerer.policy.negation refBase = 19319) ∧
      (xWidth inst.N = 4095 →
        hyb.peakQubitsFor standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 8493 + 1154 ∧
        ref.peakQubitsFor standardLowerer.policy.negation refBase = 19318)) ∧
    (ℓ = m53 →
      (xWidth inst.N = 4096 →
        hyb.peakQubitsFor standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 8300 + 574 ∧
        ref.peakQubitsFor standardLowerer.policy.negation refBase = 18933) ∧
      (xWidth inst.N = 4095 →
        hyb.peakQubitsFor standardLowerer.policy.negation (coherentLive2048 ℓ hN hR) = 8299 + 574 ∧
        ref.peakQubitsFor standardLowerer.policy.negation refBase = 18932)) := by
  intro R hR hs hq hyb ref refBase
  have h1 := coherentHybrid2048_peak_standard hN hR hodd hℓ hs.1 hs.2 inst.a (instCoprime inst) hq
  have h2 := referenceCoherent_peak_2048 inst hN ℓ
  exact ⟨fun e => ⟨fun h => ⟨(h1.1 e).1 h, (h2.1 e).1 h⟩, fun h => ⟨(h1.1 e).2 h, (h2.1 e).2 h⟩⟩,
    fun e => ⟨fun h => ⟨(h1.2 e).1 h, (h2.2 e).1 h⟩, fun h => ⟨(h1.2 e).2 h, (h2.2 e).2 h⟩⟩⟩

/-- ForShor's own headline statement at `w = 2347` agrees: `reference2048Peak` (default negation)
gives the same `19319` / `19318` on the same layout. -/
theorem referenceCoherent_peak_eq_forshor (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let layout := Reference.allocateReferenceLayout standardPolicy2 inst Reference.m2048
    let L0 := orderFindingBaseSet layout.x layout.data layout.work layout.scratch layout.flag
    let g := Reference.referenceShorCircuit standardPolicy2 inst Reference.m2048
    (Reference.referenceXWidth inst = 4096 → g.peakQubits L0 = 19319) ∧
      (Reference.referenceXWidth inst = 4095 → g.peakQubits L0 = 19318) :=
  ⟨(reference2048Peak inst hN).2.2.2.2.1, (reference2048Peak inst hN).2.2.2.2.2.1⟩

end Reference

#print axioms evalL_hRegLow
#print axioms coherentCircuit_eval
#print axioms orderFindingIdeal_eval
#print axioms highSteps_mem
#print axioms success_ge_of_eval_dist
#print axioms coherent_half_loss
#print axioms sup_range_const
#print axioms lowerIQFT_walk
#print axioms coherentCircuit_walk
#print axioms ScratchFreeConfig.CoherentLayout.not_data
#print axioms ScratchFreeConfig.CoherentLayout.not_work
#print axioms ScratchFreeConfig.CoherentLayout.ne_flag
#print axioms ScratchFreeConfig.mem_owned_of_active
#print axioms ScratchFreeConfig.mem_owned_of_reserve
#print axioms ScratchFreeConfig.CoherentLayout.ctrl_layout
#print axioms ScratchFreeConfig.CoherentLayout.not_entryZero
#print axioms ScratchFreeConfig.Pools.step
#print axioms ScratchFreeConfig.leafCapacity_step
#print axioms ScratchFreeConfig.iqftWorkspaceOK_iff
#print axioms ScratchFreeConfig.coherentCode_le_validSpan
#print axioms ScratchFreeConfig.coherentCode_le_inputCode
#print axioms ScratchFreeConfig.ideal_mem_coherentCode
#print axioms ScratchFreeConfig.coherentPrepared_mem
#print axioms ScratchFreeConfig.coherentPrepared_norm
#print axioms ScratchFreeConfig.clean_of_coherentCode
#print axioms ScratchFreeConfig.lowerIQFT_eval_of_mem
#print axioms ScratchFreeConfig.coherentCircuit_dist
#print axioms ScratchFreeConfig.coherentStep_error
#print axioms ScratchFreeConfig.approxCoherentStep_error
#print axioms ScratchFreeConfig.regSize_eq_length
#print axioms ScratchFreeConfig.coherentHybrid_dist
#print axioms ScratchFreeConfig.approxCoherentHybrid_dist
#print axioms ScratchFreeConfig.coherentCircuit_success
#print axioms ScratchFreeConfig.coherentHybrid_success_of
#print axioms ScratchFreeConfig.approxCoherentHybrid_success_of
#print axioms ScratchFreeConfig.coherentHybrid_success_at_shorPrecision
#print axioms ScratchFreeConfig.approxCoherentHybrid_success_at_shorPrecision
#print axioms ScratchFreeConfig.base_eq_insert
#print axioms ScratchFreeConfig.mem_baseNoCtrl
#print axioms ScratchFreeConfig.baseNoCtrl_owned
#print axioms ScratchFreeConfig.ctrl_not_mem_baseNoCtrl
#print axioms ScratchFreeConfig.baseNoCtrl_card
#print axioms ScratchFreeConfig.CoherentLayout.not_mem_baseNoCtrl
#print axioms ScratchFreeConfig.coherentLive_card
#print axioms ScratchFreeConfig.coherentLive_reserve
#print axioms ScratchFreeConfig.active_sub_coherentLive
#print axioms ScratchFreeConfig.data_mem_coherentLive
#print axioms ScratchFreeConfig.stepCfg_base
#print axioms ScratchFreeConfig.stepCfg_base_sub
#print axioms ScratchFreeConfig.stepCfg_owned_live
#print axioms ScratchFreeConfig.approxCore_walk'
#print axioms ScratchFreeConfig.approxCore_reach'
#print axioms ScratchFreeConfig.coherentStep_walk
#print axioms ScratchFreeConfig.approxCoherentStep_walk
#print axioms ScratchFreeConfig.coherentHybrid_fact
#print axioms ScratchFreeConfig.coherentHybrid_peak
#print axioms ScratchFreeConfig.approxCoherentHybrid_peak
#print axioms coherentHybrid_success
#print axioms coherentLayout2048
#print axioms coherent2048_stepCfg
#print axioms coherent2048_widths
#print axioms coherent2048_leafCapacity
#print axioms xWidth_pos
#print axioms xWidth_2048
#print axioms coherentLive2048_card
#print axioms coherentHybrid2048_peak
#print axioms approxCoherentHybrid2048_peak
#print axioms qftPeak_standard_x
#print axioms qftPeak_P₀_x
#print axioms coherentHybrid2048_peak_standard
#print axioms iqftOK_P₀
#print axioms coherentHybrid2048_peak_P₀
#print axioms approxCoherentHybrid2048_peak_standard
#print axioms coherentHybrid2048_success_level
#print axioms coherent2048_ctAllowance
#print axioms approxCoherentHybrid2048_success_standard
#print axioms orderFindingPeak_standard_2153
#print axioms referenceCoherent_peak_2048
#print axioms coherent_side_by_side_2048
#print axioms referenceCoherent_peak_eq_forshor

end Hybrid
