/-
Provenance (W1 round 6, by hand). The sharp error term (`scope/ERROR_TERM.md`): ForShor's Algorithm-1 bound at a
free window `ε` (the `Alg1W` fork, `Alg1W.modMul_approx_valid_dist_sharp`, with VE-P4's sharp QPE tail), lifted to
the W1 window, chain and coherent distance.
-/
import ForShor.Extensions.W1.Alg1W.FinalModMul
import ForShor.Extensions.W1.CoherentMSB

/-!
# W1 with the sharp error term

* `winErr ε data work = 2√(1/(2(L − 1))) + 2πε`, `L = 2^|work| · ε / 2^|data|`: IF's per-window `Efin` term.
* `WinOK ε data work`: the free window, `0 < ε < 1/2` and `L > 1`. It does not constrain the circuit: any `ε`
  with `WinOK` may be chosen for the analysis of the same W1 circuit.
* `modMul_step_sharp`: ForShor's controlled modular multiplier is within `winErr ε` of ideal (any norm).
* `Setup.window_bound_sharp`, `chain_bound_list_sharp`: one window, and a chain of `M` windows (`M · winErr ε`).
* `w1CoherentDistMSB_sharp`: the coherent W1 order-finding state is within `M · winErr ε` of Shor's ideal one.
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Pieces Shor.W1.Step Shor.W1.Setup Shor.W1.Chain Shor.W1.CoherentMSB

namespace Shor.W1.Sharp

/-- The free analysis window. -/
abbrev WinOK (ε : ℝ) (data work : Reg) : Prop := Alg1W.Algorithm1Precision ε data work

/-- **The sharp per-window error** `2√(1/(2(L − 1))) + 2πε`, `L = 2^|work| · (ε / 2^|data|)`. -/
noncomputable def winErr (ε : ℝ) (data work : Reg) : ℝ :=
  2 * Real.sqrt (1 / (2 * ((ASize work : ℝ) * (ε / (ASize data : ℝ)) - 1))) + 2 * Real.pi * ε

theorem winErr_nonneg {ε : ℝ} {data work : Reg} (h : WinOK ε data work) : 0 ≤ winErr ε data work := by
  unfold winErr
  have := h.1
  positivity

/-- ForShor's configuration, re-read at the free window `ε` (same registers, same gates). -/
def cfgW {η ε : ℝ} (cfg : ModMulConfig η) (h : WinOK ε cfg.env.data.active cfg.env.work.active) :
    Alg1W.ModMulConfig ε where
  env := { N := cfg.env.N, data := cfg.env.data, work := cfg.env.work, scratch := cfg.env.scratch
           modulus_gt_one := cfg.env.modulus_gt_one, data_capacity := cfg.env.data_capacity, precision := h
           circuit_workspace := cfg.env.circuit_workspace }
  c := cfg.c
  flag := cfg.flag
  ctrl := cfg.ctrl
  coprime := cfg.coprime
  layout := cfg.layout
  step4_workspace := cfg.step4_workspace

section Step

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- **The sharp per-multiplication bound**, for a valid state of any norm. -/
theorem modMul_step_sharp {η ε : ℝ} (cfg : ModMulConfig η) (h : WinOK ε cfg.env.data.active cfg.env.work.active)
    (c : qs.State) (hc : cfg.ValidState qs c) :
    ‖qs.eval cfg.approxGate c - qs.eval cfg.idealGate c‖ ≤
      winErr ε cfg.env.data.active cfg.env.work.active * ‖c‖ := by
  have hb := Alg1W.modMul_approx_valid_dist_sharp qs ε (cfgW cfg h)
  have hA : (cfgW cfg h).approxGate = cfg.approxGate := rfl
  have hI : (cfgW cfg h).idealGate = cfg.idealGate := rfl
  have hE : Alg1W.sharpErr (cfgW cfg h) = winErr ε cfg.env.data.active cfg.env.work.active := rfl
  rw [hA, hI, hE] at hb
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
    have h1 := hb _ ⟨huv, hu1⟩
    rw [e1 cfg.approxGate, e1 cfg.idealGate, ← smul_sub, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hn, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 hn.le

end Step

end Shor.W1.Sharp

namespace Shor.W1.Setup

open Shor.W1.Sharp

variable {η : ℝ} (s : Setup η)
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- **The sharp one-window theorem.** On the span of the valid kets, the W1 window is within
`winErr ε · ‖ψ‖` of the ideal window, for every free window `ε`. -/
theorem window_bound_sharp {ε : ℝ} (hε : WinOK ε s.env.data.active s.env.work.active) {ψ : qs.State}
    (hψ : ψ ∈ Submodule.span ℂ {φ | ∃ b, s.Valid qs b ∧ φ = qs.ket b}) :
    ‖s.W qs ψ - qs.eval s.idealWindow ψ‖ ≤ winErr ε s.env.data.active s.env.work.active * ‖ψ‖ := by
  obtain ⟨comp, hcomp, rfl⟩ := s.decompose hψ
  have hne : ∀ i j : ℕ, i ≠ j → ∀ b b' : qs.Basis, RegEncoding.toNat s.A b = i →
      RegEncoding.toNat s.A b' = j → b ≠ b' := by
    rintro i j hij b b' hb hb' rfl
    exact hij (hb.symm.trans hb')
  have hsum : s.W qs (∑ v ∈ Finset.range (2 ^ s.A.width), comp v) -
      evalL s.idealWindow (∑ v ∈ Finset.range (2 ^ s.A.width), comp v) =
      ∑ v ∈ Finset.range (2 ^ s.A.width), (s.W qs (comp v) - evalL s.idealWindow (comp v)) := by
    rw [map_sum, map_sum, Finset.sum_sub_distrib]
  change ‖s.W qs (∑ v ∈ Finset.range (2 ^ s.A.width), comp v) -
      evalL s.idealWindow (∑ v ∈ Finset.range (2 ^ s.A.width), comp v)‖ ≤ _
  rw [hsum]
  refine norm_sum_le_of_blocks _ comp _ _ (winErr_nonneg hε)
    (fun i _ j _ hij => inner_cc (fun b b' hb hb' => hne i j hij b b' hb.2 hb'.2) (hcomp i) (hcomp j))
    (fun i _ j _ hij => inner_cc (fun b b' hb hb' => hne i j hij b b' hb hb')
      (s.err_cc (hcomp i)) (s.err_cc (hcomp j))) (fun v hv => ?_)
  obtain ⟨h1, h2⟩ := s.ptp_block_agree comp hcomp v hv
  rw [h1, h2]
  exact modMul_step_sharp qs (s.cfg v) hε _ (s.valid_cc (hcomp v))

end Shor.W1.Setup

namespace Shor.W1.Sharp

variable {η : ℝ} {B : ChainBase η}
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- **The sharp chain bound** (any window order). -/
theorem chain_bound_list_sharp {ε : ℝ} (hε : WinOK ε B.env.data.active B.env.work.active) (l : List (Win B))
    {ψ : qs.State} (hψ : ψ ∈ B.ValidSpan qs []) :
    ‖chainW qs l ψ - qs.eval (chainI l) ψ‖ ≤
      l.length * winErr ε B.env.data.active B.env.work.active * ‖ψ‖ := by
  induction l generalizing ψ with
  | nil => simp [eval_chainI_nil]
  | cons w l ih =>
    rw [chainW_cons, eval_chainI_cons]
    set a := w.setup.W qs ψ
    set i := qs.eval w.setup.idealWindow ψ
    have h1 : ‖chainW qs l a - chainW qs l i‖ ≤ winErr ε B.env.data.active B.env.work.active * ‖ψ‖ := by
      rw [← map_sub, chainW_norm]
      exact w.setup.window_bound_sharp hε (validSpan_window w hψ)
    have h2 : ‖chainW qs l i - qs.eval (chainI l) i‖ ≤
        l.length * winErr ε B.env.data.active B.env.work.active * ‖ψ‖ := by
      have := ih (ideal_validSpan w (Z := []) (by simp) hψ)
      rwa [eval_norm] at this
    calc ‖chainW qs l a - qs.eval (chainI l) i‖
        ≤ ‖chainW qs l a - chainW qs l i‖ + ‖chainW qs l i - qs.eval (chainI l) i‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ winErr ε B.env.data.active B.env.work.active * ‖ψ‖ +
            l.length * winErr ε B.env.data.active B.env.work.active * ‖ψ‖ := add_le_add h1 h2
      _ = (w :: l).length * winErr ε B.env.data.active B.env.work.active * ‖ψ‖ := by
            push_cast [List.length_cons]; ring

/-- **The sharp coherent distance, most significant window first** (`W1CoherentDistMSB` with `M · winErr ε`). -/
theorem w1CoherentDistMSB_sharp {ε : ℝ} (hε : WinOK ε B.env.data.active B.env.work.active) (wm : List (Win B))
    (inst : ShorOrderFindingInstance) (x : ExtReg) (b0 b1 : qs.Basis)
    (hx : wm.reverse.flatMap (fun w => w.A.qubits) = x.active.qubits)
    (hk : ConstsFrom inst.a 0 wm.reverse) (hN : inst.N = B.env.N)
    (hb1 : qs.eval (initY1 B.env.data.active) (qs.ket b0) = qs.ket b1) (hv : B.Valid qs [] b1) :
    ‖qs.eval (coherentWindows x (gateOf wm) wm.length) (qs.ket b1) -
        qs.eval (orderFindingIdeal (qs := qs) inst.a inst.N x B.env.data) (qs.ket b0)‖ ≤
      wm.length * winErr ε B.env.data.active B.env.work.active := by
  have hX : XFree B x.active := xFree_of_tiling wm.reverse x.active hx
  set ψ := qs.eval (H_reg x.active) (qs.ket b1) with hψdef
  have hψv : CleanClosure (B.Valid qs []) ψ := H_valid hX (CleanClosure.ket b1 hv)
  have hψn : ‖ψ‖ = 1 := by rw [hψdef, eval_norm_preserved qs, ket_norm_one qs b1]
  have hdisj : ∀ q ∈ B.env.data.active.qubits, q ∉ x.active.qubits :=
    fun q hq hx' => hX.data q hx' (List.mem_append_left _ hq)
  unfold coherentWindows
  have e1 : qs.eval (H_reg x.active ;; Lookup.seqList ((List.range wm.length).map (gateOf wm)) ;; IQFT x)
      (qs.ket b1) = qs.eval (IQFT x) (qs.eval (Lookup.seqList (wm.map fun w => w.setup.WG)) ψ) := by
    simp only [eval_seq, range_map_gateOf]
    rfl
  have e2 : qs.eval (orderFindingIdeal (qs := qs) inst.a inst.N x B.env.data) (qs.ket b0) =
      qs.eval (IQFT x) (qs.eval (modExpIdeal' qs inst.a inst.N x.active B.env.data.active) ψ) := by
    simp only [orderFindingIdeal, eval_seq]
    rw [initY1_comm_H _ _ hdisj, hb1]
  rw [e1, e2]
  apply dist_eval_common_suffix_le qs (IQFT x)
  rw [seq_WG_eq wm (cc_mono (fun _ hb => BAF_of_valid (Basis := qs.Basis) hb) hψv)]
  have hI : qs.eval (modExpIdeal' qs inst.a inst.N x.active B.env.data.active) ψ = qs.eval (chainI wm) ψ := by
    rw [hN, ← congrFun (ChainSetup.ideal_chain_eq ⟨B, wm.reverse⟩ inst.a x.active hx hk) ψ]
    exact chainI_reverse wm (cc_mono (fun _ hb => hb.1.1.1) hψv)
  rw [hI]
  have hb := chain_bound_list_sharp hε wm (B := B) (mem_span_of_cc hψv)
  rw [hψn, mul_one] at hb
  exact hb

end Shor.W1.Sharp

/-! ## Axioms (pinned) -/

/-- info: 'Shor.W1.Sharp.w1CoherentDistMSB_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Sharp.w1CoherentDistMSB_sharp
