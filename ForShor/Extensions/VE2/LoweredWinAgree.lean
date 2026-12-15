import ForShor.Extensions.VE2.LoweredWinBank
import ForShor.Extensions.VE2.LoweredPeak
import ForShor.Extensions.VE2.LoweredRunT
import ForShor.Extensions.VE2.NativeLookup
import ForShor.Extensions.VE2.NativeQFT
import ForShor.Extensions.VE2.NativeU3

/-! Native lookup, QFT and U3 agreement on Q1's actual compact window inputs. -/
namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}
  {qs : QSemantics} [RegEncoding qs.Basis]

private theorem take_hp_zero (k : ℕ) {x : qs.Basis} (hx : RegEncoding.toNat R.hp x = 0) :
    RegEncoding.toNat (R.hp.take k) x = 0 :=
  W1.Setup.toNat_zero_of_bits _ fun q hq =>
    W1.Setup.bits_zero_of_toNat_zero _ hx q (List.mem_of_mem_take hq)

private theorem cat_hp (h : R.Shape) : R.cat.qubits.Disjoint R.hp.qubits :=
  fun _ hc => hp_disj h (mem_main.mpr (by simp [hc]))

variable [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

theorem Linked.win_aLk (h : R.Linked S) (hi : i < R.sched.length) :
    ∀ φ, R.winInv qs S i 1 φ →
      LowerGateClass.evalL (NProg.coh (R.lookupP i (R.sched.getD i 0))) φ = qs.eval (S i).qroamG φ ∧
      AndOK (R.lookupP i (R.sched.getD i 0)) φ := by
  have w := h.window i hi
  obtain ⟨_, haV, ht, loAnc, hiAnc, loBank, hiBank⟩ := (S i).sf_N1_layout
  have sep : ((S i).w.A.qubits ++ (S i).bank.qubits).Disjoint
      (R.hp.take (R.sched.getD i 0 - R.k - 1)).qubits := by
    intro q hq ht
    apply h.separation hi (List.mem_append_right _ (List.mem_of_mem_take ht))
    rcases List.mem_append.mp hq with ha | hb
    · simp [compactWires, ha]
    · simp [compactWires, hb]
  rw [(S i).A_split, List.disjoint_append_left, List.disjoint_append_left] at sep
  have hc : R.sched.getD i 0 = 27 ∨ R.sched.getD i 0 = 26 := by
    rw [h.shape.sched] at hi ⊢
    exact sched31_mem i hi
  have hp := h.shape.hp
  refine aLk_of (sf_C3 qs) R i (S i) (R.winInv qs S i 1) w.hi w.lo w.bank w.word w.table
    (S i).Alo_Ahi.symm hiBank sep.1.2 loBank sep.1.1 sep.2 hiAnc loAnc (S i).bank_anc
    (S i).bank_width ?_ ?_ haV ht (h.win_lookup_domain hi)
  · rw [← w.hi, Ahi, A, width_drop, width_take, width_take, h.shape.pool, h.shape.k]
    omega
  · rw [width_take, h.shape.k]
    omega

-- Both directions use the same prepared preimage and the same p−2 clean carries.
private theorem Linked.win_qft (h : R.Linked S) (hi : i < R.sched.length) (ws : List ℕ)
    (hw : ws = (S i).workQ ∨ ws = (S i).dcQ) {φ : qs.State}
    (hφ : Prep qs R.cat (fun x => R.winJ qs S i x ∧ RegEncoding.bit R.flag x = false) φ) :
    (LowerGateClass.evalL (NProg.coh (R.qftP ws)) φ =
      LowerGateClass.evalL (GradQFT.pgQFT ws (S i).p) φ ∧ AndOK (R.qftP ws) φ) ∧
    (LowerGateClass.evalL (NProg.coh (NProg.adj (R.qftP ws))) φ =
      LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT ws (S i).p)) φ ∧ AndOK (NProg.adj (R.qftP ws)) φ) := by
  have w := h.window i hi
  have hs : ws.Nodup ∧ 1 ≤ ws.length := by
    rw [← (h.pg_operands hi).1, ← (h.pg_operands hi).2] at hw
    rcases hw with rfl | rfl
    · exact ⟨List.nodup_reverse.mpr R.work.nodup, by simp [workQ, len_work h.shape]⟩
    · have hd : R.dc.Nodup := by rw [w.dc]; exact Reg.nodup _
      exact ⟨List.nodup_reverse.mpr hd, by simp [dcQ, len_dc h.shape]⟩
  have sep : ws.Disjoint (R.cat.qubits ++ R.pgBits (S i)) := by
    intro q hq hc
    apply h.pg_disjoint hi hc
    rcases hw with rfl | rfl
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ hq
  let hel := R.hp.take (R.p - 2)
  have nd : (ws ++ R.cat.qubits ++ hel.qubits).Nodup := by
    refine List.Nodup.append (List.Nodup.append hs.1 R.cat.nodup
      (fun _ hq hc => sep hq (List.mem_append_left _ hc))) hel.nodup ?_
    intro q hq ht
    have hp : q ∈ R.hp.qubits := List.mem_of_mem_take ht
    rcases List.mem_append.mp hq with hw | hc
    · exact sep hw (List.mem_append_right _ (by simp [pgBits, hp]))
    · exact cat_hp h.shape hc hp
  have hh : hel.width = R.p - 2 := by
    have := h.shape.hp
    unfold hel
    rw [width_take, h.shape.p]
    omega
  rw [← w.precision]
  exact aQ_of (nativeQFTGrad_proof qs) ⟨ws, hs.1⟩ R.cat hel R.p hs.2
    (by rw [h.shape.p]; decide) (by rw [h.shape.p, h.shape.cat]; decide) hh nd
    (fun _ hx => take_hp_zero _ hx.1.1) hφ

theorem Linked.win_aQ1 (h : R.Linked S) (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 3 φ) :
    LowerGateClass.evalL (NProg.coh (NProg.adj (R.qftP R.workQ))) φ =
      LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT (S i).workQ (S i).p)) φ ∧
      AndOK (NProg.adj (R.qftP R.workQ)) φ := by
  rw [(h.pg_operands hi).1]
  exact (h.win_qft hi _ (.inl rfl) hφ).2

theorem Linked.win_aQ2 (h : R.Linked S) (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 4 φ) :
    LowerGateClass.evalL (NProg.coh (R.qftP R.dcQ)) φ =
      LowerGateClass.evalL (GradQFT.pgQFT (S i).dcQ (S i).p) φ ∧ AndOK (R.qftP R.dcQ) φ := by
  rw [(h.pg_operands hi).2]
  exact (h.win_qft hi _ (.inr rfl) hφ).1

theorem Linked.win_aQ3 (h : R.Linked S) (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 6 φ) :
    LowerGateClass.evalL (NProg.coh (NProg.adj (R.qftP R.dcQ))) φ =
      LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT (S i).dcQ (S i).p)) φ ∧
      AndOK (NProg.adj (R.qftP R.dcQ)) φ := by
  rw [(h.pg_operands hi).2]
  exact (h.win_qft hi _ (.inr rfl) hφ).2

theorem Linked.win_aQ4 (h : R.Linked S) (hi : i < R.sched.length) (φ : qs.State)
    (hφ : R.winInv qs S i 9 φ) :
    LowerGateClass.evalL (NProg.coh (R.qftP R.workQ)) φ =
      LowerGateClass.evalL (GradQFT.pgQFT (S i).workQ (S i).p) φ ∧ AndOK (R.qftP R.workQ) φ := by
  rw [(h.pg_operands hi).1]
  exact (h.win_qft hi _ (.inl rfl) hφ).1

theorem Linked.win_aU3 (h : R.Linked S) (hi : i < R.sched.length) :
    ∀ φ, R.winInv qs S i 7 φ →
      LowerGateClass.evalL (NProg.coh R.u3P) φ = qs.eval (S i).w.G3 φ ∧ AndOK R.u3P φ := by
  have w := h.window i hi
  let d := ((S i).w.env.data.grow 1).active
  have hf : (S i).w.flag ∉ d.qubits := fun hm => (S i).w.flag_not_data ((S i).w.dataGrow_owned hm)
  have hf' : R.flag ∉ R.cat.qubits ++ R.hp.qubits := by
    rw [w.flag]
    exact fun hm => h.not_own hi hm (.inr (.inr (.inr rfl)))
  refine aU3_of (sf_NativeU3Ket qs) R (S i) (R.winInv qs S i 7) d w.dc.symm w.flag w.modulus
    (by rw [h.shape.n]; decide) ?_ ?_ ?_ ?_ rfl hf ?_
  · change ((S i).w.env.data.grow 1).active.qubits.length = _
    rw [← w.dc, len_dc h.shape, h.shape.n]
  · have := h.shape.hp
    rw [width_take, h.shape.n]
    omega
  · have hn : R.N < 2 ^ R.n := by rw [h.shape.N, h.shape.n]; exact ifN_bits.2
    exact hn.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ R.n))
  · refine List.Nodup.append (List.Nodup.append d.nodup (Reg.nodup _) ?_) (by simp) ?_
    · exact fun _ hd ht => h.not_own hi (List.mem_append_right _ (List.mem_of_mem_take ht))
        (.inl ((S i).w.dataGrow_owned hd))
    · intro q hq hflag
      obtain rfl := List.mem_singleton.mp hflag
      rcases List.mem_append.mp hq with hd | ht
      · exact hf (w.flag ▸ hd)
      · exact hf' (List.mem_append_right _ (List.mem_of_mem_take ht))
  · intro φ hφ
    rw [R.winInv_loaded S i 7 (by decide)] at hφ
    refine Prep.cc ?_ (Prep.mono (Q := R.pgScratch (S i) qs (S i).B) ?_ hφ)
    · intro x k hx
      have hfc : (qubitReg R.flag).qubits.Disjoint R.cat.qubits := by
        intro q hq hc
        obtain rfl := List.mem_singleton.mp hq
        exact hf' (List.mem_append_left _ hc)
      have hhc : (R.hp.take (2 * R.n + 1)).qubits.Disjoint R.cat.qubits :=
        fun _ ht hc => cat_hp h.shape hc (List.mem_of_mem_take ht)
      rw [W1.Lookup.toNat_writeNat_disjoint hfc, W1.Lookup.toNat_writeNat_disjoint hhc]
      exact hx
    · intro x hx
      refine ⟨W1.Setup.toNat_zero_of_bits _ ?_, take_hp_zero _ hx.1⟩
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact hx.2.2.1

#print axioms Linked.win_aLk
#print axioms Linked.win_aQ1
#print axioms Linked.win_aQ2
#print axioms Linked.win_aQ3
#print axioms Linked.win_aQ4
#print axioms Linked.win_aU3
end Shor.VE2.Native.RunLayout
