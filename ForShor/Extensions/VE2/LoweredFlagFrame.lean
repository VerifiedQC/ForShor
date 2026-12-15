import ForShor.Extensions.VE2.LoweredWinInv
import ForShor.Extensions.VE2.LoweredPGFrame
import ForShor.Extensions.VE2.LoweredGradSites

/-! Exact frame for Q1 p7, p8 and p8m. The flag may vary while the
    address-bank correlation and both kinds of helper storage are protected. -/
namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}
  {qs : QSemantics} [RegEncoding qs.Basis]

private def held (R : RunLayout) (s : Setup η) :=
  R.cat.qubits ++ R.hp.qubits ++ R.bank.qubits ++ s.w.anc.qubits ++ [s.fq] ++
  s.acc.qubits ++ s.pad.qubits ++ s.car.qubits ++ s.w.A.qubits

private theorem held_flag (h : R.Linked S) (hi : i < R.sched.length) :
    (held R (S i)).Disjoint (qubitReg (S i).w.flag).qubits := by
  intro q hm hq
  have own : (S i).w.own q := Or.inr (Or.inr (Or.inr (List.mem_singleton.mp hq)))
  obtain ⟨u⟩ := (h.window i hi).signed
  rw [held, (h.window i hi).bank] at hm
  simp only [List.mem_append, List.mem_singleton] at hm
  rcases hm with (((((((hc | hp) | hb) | ha) | hf) | hu) | hu) | hu) | ha
  · exact h.not_own hi (List.mem_append_left _ hc) own
  · exact h.not_own hi (List.mem_append_right _ hp) own
  · exact (S i).bank_own q hb own
  · exact (S i).w.anc_not_own ha own
  · exact (S i).fq_own (hf ▸ own)
  · exact (u.ws_out q (by simp [hu])).1 own
  · exact (u.ws_out q (by simp [hu])).1 own
  · exact (u.ws_out q (by simp [hu])).1 own
  · exact (S i).w.A_not_own ha own

private theorem held_dc (h : R.Linked S) (hi : i < R.sched.length) :
    (held R (S i)).Disjoint ((S i).w.env.data.grow 1).active.qubits := by
  intro q hm hq
  refine h.pg_disjoint hi (a := q) ?_ (List.mem_append_right _ (List.mem_reverse.mpr hq))
  simp only [held, pgBits, List.mem_append] at hm ⊢
  tauto

private theorem keep {r : Reg} (hd : (held R (S i)).Disjoint r.qubits) (x : qs.Basis) (v : ℕ)
    (hx : RegEncoding.toNat R.cat x = 0 ∧ R.winJ qs S i x) :
    RegEncoding.toNat R.cat (RegEncoding.writeNat r v x) = 0 ∧ R.winJ qs S i (RegEncoding.writeNat r v x) := by
  have same (t : Reg) (ht : t.qubits ⊆ held R (S i)) :
      RegEncoding.toNat t (RegEncoding.writeNat r v x) = RegEncoding.toNat t x :=
    W1.Lookup.toNat_writeNat_disjoint (fun _ h => hd (ht h)) v x
  unfold winJ Setup.U4Clean
  rw [same R.cat (by intro q h; simp [held, h]), same R.hp (by intro q h; simp [held, h]),
    same R.bank (by intro q h; simp [held, h]), same (S i).w.A (by intro q h; simp [held, h]),
    same (S i).w.anc (by intro q h; simp [held, h]),
    RegEncoding.bit_writeNat_out _ _ _ _ (hd (by simp [held] : (S i).fq ∈ held R (S i))),
    same (S i).acc (by intro q h; simp [held, h]), same (S i).pad (by intro q h; simp [held, h]),
    same (S i).car (by intro q h; simp [held, h])]
  exact hx

variable [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

theorem Linked.flag_p7 (h : R.Linked S) (hi : i < R.sched.length) (φ : qs.State)
    (hc : R.winInv qs S i 7 φ) : R.winInv qs S i 8 (qs.eval (S i).w.G3 φ) := by
  change Prep qs R.cat (fun x => R.winJ qs S i x ∧ RegEncoding.bit R.flag x = false) φ at hc
  change Prep qs R.cat (R.winJ qs S i) _
  refine Prep.map _ (h.piece_comm hi ((S i).w.piece_G3 (S i).w.flag)) (fun χ hχ => ?_) hc
  refine cc_map_of_ket (qs.eval (S i).w.G3) (qs.eval_add _) (qs.eval_smul _)
    (fun x hx => ?_) hχ
  have hf : RegEncoding.toNat (qubitReg (S i).w.flag) x = 0 := by
    rw [sf_toNat_qubitReg, ← (h.window i hi).flag, hx.2.2]; rfl
  have out : QubitOutside (S i).w.flag ((S i).w.env.data.grow 1).active :=
    fun hq => (S i).w.flag_not_data ((S i).w.dataGrow_owned hq)
  rw [W1.Setup.G3, eval_step3_clean_ket (qs := qs) _ _ _ _ x out hf]
  exact .ket _ (keep (held_flag h hi) _ _ (keep (held_dc h hi) _ _ ⟨hx.1, hx.2.1⟩))

private theorem flag_support (h : R.Linked S) (hi : i < R.sched.length) :
    R.cat.qubits.Disjoint (Gate.H (S i).w.flag).support := by
  intro q hq hw
  simp only [Gate.support, Gate.writes, Gate.reads, List.append_nil, List.mem_singleton] at hw
  exact h.not_own hi (List.mem_append_left _ hq) (.inr (.inr (.inr hw)))

theorem Linked.flag_p8 (h : R.Linked S) (hi : i < R.sched.length) (φ : qs.State)
    (hc : R.winInv qs S i 8 φ) : R.winIa qs S i (qs.eval (Gate.H (S i).w.flag) φ) := by
  change Prep qs R.cat (R.winJ qs S i) φ at hc
  refine Prep.map _ (GradFrame.gate_comm (G := Gate.H _) rfl (flag_support h hi)) (fun χ hχ => ?_) hc
  refine cc_map_of_ket (qs.eval (Gate.H (S i).w.flag)) (qs.eval_add _) (qs.eval_smul _)
    (fun x hx => ?_) hχ
  rw [HadamardSemantics.eval_H_ket]
  exact .smul _ (.add (.ket _ (keep (held_flag h hi) x 0 hx)) (.smul _ (.ket _ (keep (held_flag h hi) x 1 hx))))

private theorem prep_miss (cat : Reg) {q : ℕ} (hq : q ∉ cat.qubits) :
    q ∉ (Grad.prepGrad cat).lowFootprint := by
  have aux (j : ℕ) (hj : j ≤ cat.width) : q ∉ (Grad.sf_pre cat j).lowFootprint := by
    induction j with
    | zero => simp [Grad.sf_pre, LowGate.lowFootprint]
    | succ j ih =>
      have ne : q ≠ W1.Lookup.qAt cat j := fun e => hq (e.symm ▸ W1.Lookup.qAt_mem cat hj)
      simp [Grad.sf_pre_succ, Grad.sf_step, LowGate.lowFootprint, ih (by omega), ne]
  exact aux cat.width le_rfl

private theorem reset_comm (h : R.Linked S) (hi : i < R.sched.length) (z : Bool) (χ : qs.State) :
    measureResetBranch (S i).w.flag z (LowerGateClass.evalL (Grad.prepGrad R.cat) χ) =
      LowerGateClass.evalL (Grad.prepGrad R.cat) (measureResetBranch (S i).w.flag z χ) := by
  have miss : (S i).w.flag ∉ R.cat.qubits := fun hc =>
    h.not_own hi (List.mem_append_left _ hc) W1.Pieces.own_f
  have proj := Shor.Readout.lowGate_commProj (qs := qs) (Grad.prepGrad R.cat) (prep_miss _ miss)
  have dx : R.cat.qubits.Disjoint (Gate.X (S i).w.flag).support := flag_support h hi
  cases z <;> simp only [measureResetBranch, Bool.false_eq_true, ite_false, ite_true,
    ← proj _ _, GradFrame.gate_comm (G := Gate.X _) rfl dx]

theorem Linked.flag_p8m (h : R.Linked S) (hi : i < R.sched.length) (φ : qs.State) (z : Bool)
    (hc : R.winIa qs S i φ) : R.winIb qs S i z (measureResetBranch (S i).w.flag z φ) := by
  refine Prep.map _ (reset_comm h hi z) (fun χ hχ => ?_) hc
  refine cc_map_of_ket _ (Shor.Readout.measureResetBranch_add_loc _ _)
    (Shor.Readout.measureResetBranch_smul_loc _ _) (fun x hx => ?_) hχ
  rw [sf_mrb_ket]
  split
  · have hz := keep (held_flag h hi) x 0 hx
    refine .ket _ ⟨hz.1, hz.2, ?_⟩
    rw [(h.window i hi).flag, sf_bit_setq_self _ 0 (by decide)]
    rfl
  · exact .zero

#print axioms Linked.flag_p7
#print axioms Linked.flag_p8
#print axioms Linked.flag_p8m
end Shor.VE2.Native.RunLayout
