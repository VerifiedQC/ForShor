/-
Provenance (W1 tasks T3–T5, shared lemmas). Copied, proofs unchanged:
* sections `Block` and `Window` of `bridge/PTPJoin.lean` (`norm_sq_sum_of_orthogonal`, `norm_sum_le_of_blocks`,
  `modMul_step_scaled`, `PTP_BlockAgree`, `ptp_window_step`; file commit a335b6c);
* sections `Generic` and `PhaseGates` of `bridge/ShortDLPBridge/Window.lean` (clean-closure algebra, `opL` dropped,
  `xorConst_eq_xs`, `eval_CPPU`, `eval_adj_CPPU`, `eval_CSPP_zero`; file commit 638452f),
from `projects/quantum_wiring/extensions/shortdlp_submissions` (HEAD 6fb11a4; written against ForShor a4628e5).
Namespaces `ShortDLPBridge`, `ShortDLPBridge.Window` → `Shor.W1.Step`. `PTP_BlockAgree` keeps its QW name.
-/
import ForShor.ShorVerification.Implementation.ModularExponentiation.Proofs.FinalModMul
import ForShor.Extensions.W1.Frame
import ForShor.Extensions.W1.Lookup
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# W1: shared lemmas of the window proof

The block-diagonal step (`ptp_window_step`: blocks orthogonal, errors orthogonal, each block a ForShor
`CmodMulInPlaceCore` ⇒ `‖W ψ − Wid ψ‖ ≤ stepErr 1600 η · ‖ψ‖`), the clean-closure algebra, and ForShor's
`CPhaseProdUsing` as a `CSignedPhaseProd` on grown registers.
-/

open Shor Shor.W1.Frame

namespace Shor.W1.Step

open Shor.W1.Lookup (xorConst)

section Block

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem norm_sq_sum_of_orthogonal {ι : Type*} [DecidableEq ι] (s : Finset ι) (e : ι → E)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (e i) (e j) = 0) :
    ‖∑ i ∈ s, e i‖ ^ 2 = ∑ i ∈ s, ‖e i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hin : inner ℂ (e a) (∑ i ∈ s, e i) = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      exact he a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun h => ha (h ▸ hj))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, @norm_add_sq ℂ, hin,
      ih (fun i hi j hj => he i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]
    simp

/-- Orthogonal blocks: if the inputs `c i` are pairwise orthogonal, the errors `e i` are pairwise
orthogonal, and each error is at most `δ` times its input, the total error is at most `δ` times the
total input. Step 5 of the proof in design §5.3. -/
theorem norm_sum_le_of_blocks {ι : Type*} [DecidableEq ι] (s : Finset ι) (c e : ι → E) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (c i) (c j) = 0)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (e i) (e j) = 0)
    (hb : ∀ i ∈ s, ‖e i‖ ≤ δ * ‖c i‖) :
    ‖∑ i ∈ s, e i‖ ≤ δ * ‖∑ i ∈ s, c i‖ := by
  have hsq : ‖∑ i ∈ s, e i‖ ^ 2 ≤ (δ * ‖∑ i ∈ s, c i‖) ^ 2 := by
    rw [norm_sq_sum_of_orthogonal s e he, mul_pow, norm_sq_sum_of_orthogonal s c hc,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb i hi) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _)) two_ne_zero).mp hsq

end Block

section Window

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- ForShor's per-multiplication bound (`modMul_approx_valid_dist_uniform`,
`Proofs/FinalModMul.lean:102-109`) for a valid state of any norm, at the constant `1600`. -/
theorem modMul_step_scaled {η : ℝ} (cfg : ModMulConfig η) (c : qs.State)
    (hc : cfg.ValidState qs c) :
    ‖qs.eval cfg.approxGate c - qs.eval cfg.idealGate c‖ ≤ stepErr 1600 η * ‖c‖ := by
  obtain ⟨K, _hK0, hK, hb⟩ := modMul_approx_valid_dist_uniform qs
  have hη : 0 ≤ η := le_of_lt cfg.env.precision.1
  have hmono : stepErr K η ≤ stepErr 1600 η := by
    unfold stepErr
    apply Real.sqrt_le_sqrt
    nlinarith
  by_cases h0 : c = 0
  · subst h0
    rw [QSemantics.eval_zero, QSemantics.eval_zero]
    simp
  · have hn : 0 < ‖c‖ := norm_pos_iff.mpr h0
    have hne : ((‖c‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hu1 : ‖(((‖c‖ : ℝ) : ℂ)⁻¹) • c‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
      exact inv_mul_cancel₀ hn.ne'
    have huv : cfg.ValidState qs ((((‖c‖ : ℝ) : ℂ)⁻¹) • c) := by
      unfold ModMulConfig.ValidState at hc ⊢
      exact Submodule.smul_mem _ _ hc
    have hcu : (((‖c‖ : ℝ) : ℂ)) • ((((‖c‖ : ℝ) : ℂ)⁻¹) • c) = c := by
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    have e1 : ∀ G : Gate, qs.eval G c =
        (((‖c‖ : ℝ) : ℂ)) • qs.eval G ((((‖c‖ : ℝ) : ℂ)⁻¹) • c) := fun G => by
      rw [← QSemantics.eval_smul qs G, hcu]
    have h1 := (hb η cfg _ ⟨huv, hu1⟩).trans hmono
    rw [e1 cfg.approxGate, e1 cfg.idealGate, ← smul_sub, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hn, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 hn.le

/-- **Block agreement** (hypothesis of the window step). On each block `v` of the input, the
windowed composite `W` acts as ForShor's `CmodMulInPlaceCore` of the configuration `cfg v` (its
constant is `K(v)`, its control an address qubit set in `v`), and `Wid` as ForShor's ideal gate.
Design §5.3, proof steps 2 and 3.

Status: a named statement here; proved for the windowed composite in `ShortDLPBridge/Window.lean`
(`ptp_block_agree`, from `block_agree` and `ideal_block`): the lookups are ForShor gates, the
ForShor gates of Algorithm 1 commute with the table flips (`eval_xs_comm`), and the phase loads are
`CPhaseProdUsing` on each block (`ptp_J4`, `ptp_J4_zero`). -/
def PTP_BlockAgree {η : ℝ} {ι : Type*} (s : Finset ι) (W Wid : qs.State →ₗ[ℂ] qs.State)
    (comp : ι → qs.State) (cfg : ι → ModMulConfig η) : Prop :=
  ∀ v ∈ s, W (comp v) = qs.eval (cfg v).approxGate (comp v) ∧
    Wid (comp v) = qs.eval (cfg v).idealGate (comp v)

/-- **The one-multiplication step of design §5.3, conditional.** The input is a finite sum of
blocks `comp v` (the components at address value `v`). If

* each block is valid for its configuration (design: "each `ψ_v` is valid"),
* `W` and `Wid` agree with ForShor's approximate and ideal gates block by block (`PTP_BlockAgree`),
* the blocks are pairwise orthogonal, and so are the block errors (design step 1: every operation
  is diagonal in the address; both are hypotheses here, not derived),

then `‖W ψ − Wid ψ‖ ≤ stepErr 1600 η · ‖ψ‖ = √(3200 η) · ‖ψ‖`. The configurations may differ in
constant and control from block to block, as in the design. -/
theorem ptp_window_step {η : ℝ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (W Wid : qs.State →ₗ[ℂ] qs.State) (comp : ι → qs.State) (cfg : ι → ModMulConfig η)
    (hvalid : ∀ v ∈ s, (cfg v).ValidState qs (comp v))
    (hagree : PTP_BlockAgree qs s W Wid comp cfg)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (comp i) (comp j) = 0)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      inner ℂ (W (comp i) - Wid (comp i)) (W (comp j) - Wid (comp j)) = 0) :
    ‖W (∑ v ∈ s, comp v) - Wid (∑ v ∈ s, comp v)‖ ≤ stepErr 1600 η * ‖∑ v ∈ s, comp v‖ := by
  have hsum : W (∑ v ∈ s, comp v) - Wid (∑ v ∈ s, comp v) =
      ∑ v ∈ s, (W (comp v) - Wid (comp v)) := by
    rw [map_sum, map_sum, Finset.sum_sub_distrib]
  rw [hsum]
  refine norm_sum_le_of_blocks s comp _ _ (Real.sqrt_nonneg _) hc he (fun v hv => ?_)
  rw [(hagree v hv).1, (hagree v hv).2]
  exact modMul_step_scaled qs (cfg v) _ (hvalid v hv)

end Window

section Generic

variable {qs : QSemantics} [RegEncoding qs.Basis]

theorem cc_mono {P Q : qs.Basis → Prop} (h : ∀ b, P b → Q b) {ψ : qs.State}
    (hψ : CleanClosure P ψ) : CleanClosure Q ψ := by
  induction hψ with
  | zero => exact CleanClosure.zero
  | ket b hb => exact CleanClosure.ket b (h b hb)
  | add _ _ ih1 ih2 => exact CleanClosure.add ih1 ih2
  | smul a _ ih => exact CleanClosure.smul a ih

theorem cc_map {P Q : qs.Basis → Prop} (F : qs.State →ₗ[ℂ] qs.State)
    (hF : ∀ b, P b → CleanClosure Q (F (qs.ket b))) {ψ : qs.State} (hψ : CleanClosure P ψ) :
    CleanClosure Q (F ψ) := by
  induction hψ with
  | zero => rw [map_zero]; exact CleanClosure.zero
  | ket b hb => exact hF b hb
  | add _ _ ih1 ih2 => rw [map_add]; exact CleanClosure.add ih1 ih2
  | smul a _ ih => rw [map_smul]; exact CleanClosure.smul a ih

theorem cc_sub {P : qs.Basis → Prop} {ψ φ : qs.State} (h1 : CleanClosure P ψ)
    (h2 : CleanClosure P φ) : CleanClosure P (ψ - φ) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ φ]
  exact CleanClosure.add h1 (CleanClosure.smul _ h2)

/-- Closures of predicates with no common basis state are orthogonal. -/
theorem inner_cc {P Q : qs.Basis → Prop} (hPQ : ∀ b b', P b → Q b' → b ≠ b') {ψ φ : qs.State}
    (hψ : CleanClosure P ψ) (hφ : CleanClosure Q φ) : inner ℂ ψ φ = 0 := by
  induction hψ with
  | zero => exact inner_zero_left _
  | ket b hb =>
    induction hφ with
    | zero => exact inner_zero_right _
    | ket b' hb' => exact qs.ket_inner_eq_zero_of_ne (hPQ b b' hb hb')
    | add _ _ ih1 ih2 => rw [inner_add_right, ih1, ih2, add_zero]
    | smul a _ ih => rw [inner_smul_right, ih, mul_zero]
  | add _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
  | smul a _ ih => rw [inner_smul_left, ih, mul_zero]

theorem cc_of_mem_span {P : qs.Basis → Prop} {ψ : qs.State}
    (h : ψ ∈ Submodule.span ℂ {φ | ∃ b, P b ∧ φ = qs.ket b}) : CleanClosure P ψ := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact CleanClosure.ket b hb
  | zero => exact CleanClosure.zero
  | add _ _ _ _ h1 h2 => exact CleanClosure.add h1 h2
  | smul a _ _ h => exact CleanClosure.smul a h

theorem mem_span_of_cc {P : qs.Basis → Prop} {ψ : qs.State} (h : CleanClosure P ψ) :
    ψ ∈ Submodule.span ℂ {φ | ∃ b, P b ∧ φ = qs.ket b} := by
  induction h with
  | zero => exact Submodule.zero_mem _
  | ket b hb => exact Submodule.subset_span ⟨b, hb, rfl⟩
  | add _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
  | smul a _ ih => exact Submodule.smul_mem _ a ih


theorem agree_toNat {S : List ℕ} {r : Reg} (hr : ∀ q ∈ r.qubits, q ∉ S) {b b' : qs.Basis}
    (h : Agree S b b') : RegEncoding.toNat r b = RegEncoding.toNat r b' :=
  Frame.toNat_congr r fun q hq => (h q (hr q hq)).symm

/-- `xorConst L m` is the `X` string on its targets. -/
theorem xorConst_eq_xs (L : Reg) (m : ℕ) : xorConst L m = Gate.xs (Lookup.xorTargets L m) := by
  unfold xorConst Lookup.xorGates
  induction Lookup.xorTargets L m with
  | nil => rfl
  | cons q l ih => simp [Lookup.seqList, Gate.xs, ih]

end Generic

section PhaseGates

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem eval_CPPU {x z : Reg} (c : ℕ) (phi : Angle) (ws : Gate.PhaseProdWorkspace x z)
    (ψ : qs.State) :
    qs.eval (Gate.CPhaseProdUsing c phi x z ws) ψ =
      qs.eval (Gate.CSignedPhaseProd c phi (ws.xExt.grow 1) (ws.zExt.grow 1)) ψ := by
  simp only [Gate.CPhaseProdUsing, eval_seq, ExtensionSemantics.eval_zeroExtend,
    ExtensionSemantics.eval_zeroDealloc]

theorem eval_adj_of_id {G : Gate} (h : ∀ ψ : qs.State, qs.eval G ψ = ψ) (ψ : qs.State) :
    qs.eval (Gate.adj G) ψ = ψ := by
  conv_lhs => rw [← h ψ]
  exact eval_adj_apply G ψ

theorem eval_adj_CSPP (c : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State) :
    qs.eval (Gate.adj (Gate.CSignedPhaseProd c phi x z)) ψ =
      qs.eval (Gate.CSignedPhaseProd c (-phi) x z) ψ := by
  have h := linearMap_ext_ket (f := evalL (qs := qs) (Gate.adj (Gate.CSignedPhaseProd c phi x z)))
    (g := evalL (Gate.CSignedPhaseProd c (-phi) x z)) (fun b => by
      rw [evalL_apply, evalL_apply, eval_adj_CSignedPhaseProd_ket,
        PhaseSemantics.eval_CSignedPhaseProd_ket])
  exact LinearMap.congr_fun h ψ

theorem eval_adj_CPPU {x z : Reg} (c : ℕ) (phi : Angle) (ws : Gate.PhaseProdWorkspace x z)
    (ψ : qs.State) :
    qs.eval (Gate.adj (Gate.CPhaseProdUsing c phi x z ws)) ψ =
      qs.eval (Gate.CSignedPhaseProd c (-phi) (ws.xExt.grow 1) (ws.zExt.grow 1)) ψ := by
  simp only [Gate.CPhaseProdUsing]
  rw [eval_adj_seq _ _ rfl rfl, eval_adj_seq _ _ rfl rfl, eval_adj_seq _ _ rfl rfl,
    eval_adj_seq _ _ rfl rfl,
    eval_adj_of_id (ExtensionSemantics.eval_zeroDealloc _ _),
    eval_adj_of_id (ExtensionSemantics.eval_zeroDealloc _ _),
    eval_adj_of_id (ExtensionSemantics.eval_zeroExtend _ _),
    eval_adj_of_id (ExtensionSemantics.eval_zeroExtend _ _), eval_adj_CSPP]

theorem eval_CSPP_zero (c : ℕ) {phi : Angle} (hphi : phi = 0) (x z : ExtReg) (ψ : qs.State) :
    qs.eval (Gate.CSignedPhaseProd c phi x z) ψ = ψ := by
  have h := linearMap_ext_ket (f := evalL (qs := qs) (Gate.CSignedPhaseProd c phi x z))
    (g := LinearMap.id) (fun b => by
      rw [evalL_apply, PhaseSemantics.eval_CSignedPhaseProd_ket, LinearMap.id_apply, hphi]
      split_ifs <;> simp)
  exact LinearMap.congr_fun h ψ

end PhaseGates

end Shor.W1.Step

/-! ## Axioms (pinned) -/

/-- info: 'Shor.W1.Step.ptp_window_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Step.ptp_window_step
