import ForShor.Extensions.VE2.PulseState

open Shor Shor.W1 Shor.VE2.Native.RunLayout

namespace Shor.VE2.Native.Forward.Pulse

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
variable {R : RunLayout} {Ψ : MState qs}

omit [LowerGateClass qs] [MeasureClass qs] in
theorem hp_of_idle (h : Z (idle R) Ψ) : Z R.hp.qubits Ψ :=
  fun _ hm => h _ (List.mem_cons_of_mem _ hm)

theorem qft_keep (h : R.Shape) (l : List ℕ) (hl : l = R.dcQ ∨ l = R.workQ)
    (hz : Z (idle R) Ψ) : Z (idle R) ((R.qftP l).toX.eval Ψ) ∧
      Z (idle R) ((R.qftP l).adj.toX.eval Ψ) := by
  let a := R.hp.qubits.take (R.p-2)
  have h0 : Clean a.toFinset Ψ := (hp_of_idle hz).take _
  have hq := qftP h l hl
  let S := fun x => x ∉ idle R ∨ x ∈ a
  have hw : Within S (R.qftP l) := by
    refine within_qftN _ _ _ _ (by rw [h.p]; decide) (by rw [List.length_reverse,len_cat h,h.p]; decide)
      (by have := len_hp h; rw [List.length_take,h.p]; omega) ?_ ?_ (fun _ hm => Or.inr hm)
    · intro x hx
      rcases hl with rfl | rfl
      · exact Or.inl (not_idle h (R.dcQ_iface _ hx) (fun e => (partitions h).2.1 (e ▸ List.mem_reverse.mp hx)))
      · exact Or.inl (not_idle h (R.workQ_iface _ hx) (fun e => (partitions h).2.2.1 (e ▸ List.mem_reverse.mp hx)))
    · intro x hx
      have hm := List.mem_reverse.mp hx
      exact Or.inl (not_idle h (R.cat_iface hm) (fun e => (partitions h).2.2.2.2.1 (e ▸ hm)))
  have keep (p : NProg) (w : Within S p) (rule : Rule a a p) : Z (idle R) (p.toX.eval Ψ) := by
    intro t ht
    by_cases hm : t ∈ a
    · exact rule.returns h0 _ (List.mem_toFinset.mpr hm)
    · exact keep_prog (hz _ ht) p (fun o ho ht' => (w o ho t ht').elim (fun h => h ht) hm)
  exact ⟨keep _ hw hq.1, keep _ (within_adj hw) hq.2⟩

theorem u3_keep (h : R.Shape) {k : ℕ} (hl : Len k Ψ) (hz : Z (idle R) Ψ) :
    Z R.hp.qubits (R.u3P.toX.eval Ψ) := by
  let dc : Reg := ⟨R.dc,(partitions h).1⟩
  let H := R.hp.take (2*R.n+1)
  have hf := offHP h R.flag_iface
  have hd : (dc.qubits ++ H.qubits ++ [R.flag]).Nodup := by
    have hdis : dc.qubits.Disjoint H.qubits := fun _ a b => offHP h (R.dc_iface a) (List.mem_of_mem_take b)
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨dc.nodup,H.nodup,fun _ a _ b e => hdis a (e.symm ▸ b)⟩,
      by simp, ?_⟩
    intro x hx y hy e
    rw [List.mem_singleton.mp hy] at e
    rw [e] at hx
    exact (List.mem_append.mp hx).elim (partitions h).2.1 (fun hh => hf (List.mem_of_mem_take hh))
  have widen (x n : ℕ) (lt : x < 2^n) : x < 2^(n+1) :=
    lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
  apply pure_keep (pure_u3N _ _ _ _ _) hl hz
  intro x hx
  obtain ⟨he,ha⟩ := sf_NativeU3Ket qs R.n R.N dc H R.flag (by rw [h.n]; decide)
    (by change R.dc.length = _; rw [len_dc h,h.n])
    (by have := h.hp; unfold H; rw [width_take,h.n,min_eq_left (by omega)])
    (by rw [h.N,h.n]; exact widen ifN 2048 ifN_bits.2) hd x (hx _ List.mem_cons_self)
    ((sf_toNat_eq_zero_iff _ _).mpr (fun _ hm => hx _ (List.mem_cons_of_mem _ (List.mem_of_mem_take hm))))
  refine ⟨ha,fun t ht => ?_⟩
  change ZeroAt t (LowerGateClass.evalL (NProg.coh (u3N R.n R.N dc.qubits R.flag H.qubits)) (qs.ket x))
  rw [he]
  refine CleanClosure.ket _ ?_
  rw [bit_writeNat_qubitReg_ne (show t ≠ R.flag from fun e => hf (e ▸ ht)),
    RegEncoding.bit_writeNat_out _ _ _ _ (show t ∉ dc.qubits from fun hq => offHP h (R.dc_iface hq) ht)]
  exact hx _ (List.mem_cons_of_mem _ ht)

theorem site_keep [GateSemanticsFacts qs] {η : ℝ} {S : ℕ → Setup η} {i : ℕ} (h : R.PhaseInputs S qs i)
    {g : LowGate} (hg : g ∈ [R.site1 i,R.site2 i,R.site5 i]) (hz : Z (idle R) Ψ) :
    Z (idle R) ((MLowGateX.unitary g).eval Ψ) := fun _ ht r => h.preserves hg (hz _ ht r)

end Shor.VE2.Native.Forward.Pulse

#print axioms Shor.VE2.Native.Forward.Pulse.qft_keep
#print axioms Shor.VE2.Native.Forward.Pulse.u3_keep
