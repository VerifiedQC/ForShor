import ForShor.Extensions.VE2.LoweredWinInterior
import ForShor.Extensions.VE2.LoweredGradSites
import ForShor.Extensions.VE2.Proofs.MiddleActsOff
import ForShor.Extensions.VE2.Proofs.U4Step
import ForShor.Extensions.VE2.Proofs.U4Circuit

/-! Q1 p8t. The outcome-one correction is diagonal on *reset* kets,
    without requiring that the pre-measurement flag agreed with the predicate. -/
namespace Shor.VE2.Native.RunLayout
open LowerGateClass (evalL evalL_seq evalL_H)

variable {η : ℝ} {s : Setup η} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs]

private def pred4 (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis] (b : qs.Basis) :=
  U4.u4Pred s.w.env.N (regSize s.w.env.work.active) s.g
    (RegEncoding.toNat (s.w.env.data.grow 1).active b) (RegEncoding.toNat s.w.env.work.active b)

omit [LowerGateClass qs] [MeasureClass qs] in
theorem signed_of_instance (u : s.U4Inst) :
    U4.SignedU4Spec qs s.sU4 s.w.env.N (regSize s.w.env.work.active) s.g
      (s.w.env.data.grow 1) s.w.env.work s.w.flag (s.U4Clean qs) := by
  rw [u.sU4_eq]
  exact Reference.ve_p13_main qs _ u.n _ _ s.w.env.work.active (s.w.env.data.grow 1).active
    s.acc s.pad s.car _ u.N_lt rfl u.dc_width u.acc_width u.pad_width u.car_width u.nodup u.flag_out

private theorem correction_ket (u : s.U4Inst) (b : qs.Basis)
    (hb : s.U4Clean qs b) (hf : RegEncoding.bit s.w.flag b = false) :
    evalL (u4G s) (qs.ket b) = (if pred4 s qs b then (-1 : ℂ) else 1) • qs.ket b := by
  have out (r : Reg) (hr : r.qubits ⊆ s.w.env.work.active.qubits ++
      (s.w.env.data.grow 1).active.qubits ++ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits) :
      r.qubits.Disjoint (qubitReg s.w.flag).qubits := by
    intro q hq hflag
    exact u.flag_out (List.mem_singleton.mp hflag ▸ hr hq)
  have stable (x : qs.Basis) (v : ℕ) (hx : s.U4Clean qs x) :
      s.U4Clean qs (RegEncoding.writeNat (qubitReg s.w.flag) v x) := by
    unfold Setup.U4Clean
    rw [W1.Lookup.toNat_writeNat_disjoint (out s.acc (by intro q h; simp [h])),
        W1.Lookup.toNat_writeNat_disjoint (out s.pad (by intro q h; simp [h])),
        W1.Lookup.toNat_writeNat_disjoint (out s.car (by intro q h; simp [h]))]
    exact hx
  have indep (x : qs.Basis) (v : ℕ) :
      pred4 s qs (RegEncoding.writeNat (qubitReg s.w.flag) v x) = pred4 s qs x := by
    unfold pred4
    rw [W1.Lookup.toNat_writeNat_disjoint (out (s.w.env.data.grow 1).active (by intro q h; simp [h])),
        W1.Lookup.toNat_writeNat_disjoint (out s.w.env.work.active (by intro q h; simp [h]))]
  have xorLaw (x : qs.Basis) (hx : s.U4Clean qs x) : qs.eval s.sU4 (qs.ket x) =
      qs.ket (RegEncoding.writeNat (qubitReg s.w.flag)
        (if RegEncoding.bit s.w.flag x = pred4 s qs x then 0 else 1) x) := by
    rw [signed_of_instance u x hx]
    unfold pred4
    cases RegEncoding.bit s.w.flag x <;> cases U4.u4Pred s.w.env.N (regSize s.w.env.work.active) s.g
      (RegEncoding.toNat (s.w.env.data.grow 1).active x) (RegEncoding.toNat s.w.env.work.active x) <;> rfl
  have reset : sf_setq s.w.flag 0 b = b := by
    have zero : RegEncoding.toNat (qubitReg s.w.flag) b = 0 := by rw [sf_toNat_qubitReg, hf]; rfl
    rw [sf_setq, ← zero, RegEncoding.writeNat_toNat]
  have e := sf4_corr_w0 (qs := qs) s.L s.L_adm s.w.flag s.sU4 s.sU4_classical
    (pred4 s qs) (s.U4Clean qs) stable indep xorLaw b hb
  rw [reset] at e
  exact e

theorem Linked.flag_cat (h : R.Linked S) (hi : i < R.sched.length) :
    (S i).w.flag ∉ R.cat.qubits := fun hm => h.not_own hi (List.mem_append_left _ hm) W1.Pieces.own_f

private theorem correction_comm (h : R.Linked S) (hi : i < R.sched.length) (χ : qs.State) :
    evalL (u4G (S i)) (evalL (Grad.prepGrad R.cat) χ) = evalL (Grad.prepGrad R.cat) (evalL (u4G (S i)) χ) := by
  obtain ⟨u⟩ := (h.window i hi).signed
  have good := (S i).sf_C2_good_sU4 u
  have disj : R.cat.qubits.Disjoint (S i).sU4.support := by
    intro q hq hs
    have hc : q ∈ R.cat.qubits ++ R.hp.qubits := List.mem_append_left _ hq
    rcases good.2.1 q hs with ho | hj | hw
    · exact h.not_own hi hc ho
    · rw [← (S i).word0] at hj
      have hb : q ∈ (S i).bank.qubits := List.mem_of_mem_drop (List.mem_of_mem_take hj)
      exact h.separation hi hc (by simp [compactWires, hb])
    · apply h.separation hi hc
      simp only [compactWires, privateWires, List.mem_append, List.mem_cons] at hw ⊢
      tauto
  have dx : R.cat.qubits.Disjoint (Gate.X (S i).w.flag).support := by
    intro q hq hs
    simp [Gate.support, Gate.writes, Gate.reads] at hs
    exact h.flag_cat hi (hs ▸ hq)
  have dh : R.cat.qubits.Disjoint (Gate.H (S i).w.flag).support := dx
  have hx (φ : qs.State) : evalL (lowC (S i).L (Gate.X (S i).w.flag) trivial) φ =
      qs.eval (Gate.X (S i).w.flag) φ := LowerGateClass.evalL_X _ _
  simp only [u4G, evalL_seq, hx, evalL_lowC (S i).L_adm, evalL_H]
  rw [GradFrame.gate_comm (G := Gate.X _) rfl dx, GradFrame.gate_comm (G := Gate.H _) rfl dh,
    GradFrame.gate_comm good.1 disj, GradFrame.gate_comm (G := Gate.H _) rfl dh,
    GradFrame.gate_comm (G := Gate.X _) rfl dx]

/-- Every correlated predicate forcing the U4 scratch and reset flag clean
    survives the compact correction on the catalyst-prepared span. -/
theorem Linked.correction_prepared (h : R.Linked S) (hi : i < R.sched.length)
    {Q : qs.Basis → Prop} (clean : ∀ x, Q x → (S i).U4Clean qs x ∧ RegEncoding.bit (S i).w.flag x = false)
    {φ : qs.State} (hφ : Prep qs R.cat Q φ) : Prep qs R.cat Q (evalL (u4G (S i)) φ) := by
  obtain ⟨u⟩ := (h.window i hi).signed
  refine Prep.map _ (correction_comm h hi) (fun χ hc => ?_) hφ
  refine cc_map_of_ket _ (LowerGateClass.evalL_add _) (LowerGateClass.evalL_smul _) (fun x hx => ?_) hc
  obtain ⟨hu, hf⟩ := clean x hx.2
  rw [correction_ket u x hu hf]
  exact .smul _ (.ket _ hx)

#print axioms signed_of_instance
#print axioms Linked.correction_prepared
end Shor.VE2.Native.RunLayout
