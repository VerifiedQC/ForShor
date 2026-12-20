import ForShor.Extensions.VE2.LoweredLayout
import ForShor.Extensions.W1.Proofs.RunLow
import ForShor.Extensions.VE2.ParticipantPulseLink

/-! V8 ideal-prefix invariant. The active data is bounded, not reset to one.
Apart from it, the catalyst and the still-live address bits, every wire is as
in the original prepared ket. In particular the private workspaces need not
be identical (or pairwise disjoint) between different windows. -/
namespace Shor.VE2.Native.RunLayout
open W1.Frame W1.Step

variable (R : RunLayout) (qs : QSemantics) [RegEncoding qs.Basis]

def IdealLive (b : qs.Basis) (T : List ℕ) (x : qs.Basis) : Prop :=
  RegEncoding.toNat R.data x < R.N ∧ ∀ q, q ∉ R.data.qubits → q ∉ R.cat.qubits → q ∉ T →
    RegEncoding.bit q x = RegEncoding.bit q b

variable {η : ℝ} {S : ℕ → Setup η} {i : ℕ} {R qs} {b x : qs.Basis} {T : List ℕ}

private def core (R : RunLayout) := R.dc ++ R.work.qubits ++ [R.flag] ++ R.bank.qubits

private theorem core_disjoint (h : R.Shape) : (R.cat.qubits ++ R.pool.qubits).Disjoint (core R) := by
  have hn : (core R ++ R.cat.qubits ++ R.pool.qubits).Nodup := (List.nodup_append.mp h.nodup).1
  rw [List.append_assoc] at hn
  exact fun _ hc ho => (List.nodup_append.mp hn).2.2 _ ho _ hc rfl

theorem Shape.pool_data (h : R.Shape) : R.pool.qubits.Disjoint R.data.qubits := by
  intro q hq hd
  exact core_disjoint h (List.mem_append_right _ hq) (by simp [core, dc, hd])

theorem Shape.cat_data (h : R.Shape) : R.cat.qubits.Disjoint R.data.qubits := by
  intro q hq hd
  exact core_disjoint h (List.mem_append_left _ hq) (by simp [core, dc, hd])

theorem Shape.pool_cat (h : R.Shape) : R.pool.qubits.Disjoint R.cat.qubits := by
  have hn := (List.nodup_append.mp (List.nodup_append.mp h.nodup).1).2.2
  exact fun q hp hc => hn q (List.mem_append_right _ hc) q hp rfl

theorem PulseLink.addr_sub (h : R.PulseLink S) (hi : i < R.sched.length) :
    (S i).w.A.qubits ⊆ R.pool.qubits := by
  rw [← (h.link.window i hi).addr]
  exact List.take_subset _ _

theorem Linked.addr_sub (h : R.Linked S) (hi : i < R.sched.length) :
    (S i).w.A.qubits ⊆ R.pool.qubits := h.pulseLink.addr_sub hi

theorem IdealLive.hp (hx : R.IdealLive qs b T x) (h : R.Shape) (ht : T ⊆ R.pool.qubits) :
    RegEncoding.toNat R.hp x = RegEncoding.toNat R.hp b := by
  apply toNat_congr
  intro q hq
  have out := fun hm => (List.nodup_append.mp h.nodup).2.2 q hm q hq rfl
  apply hx.2
  · exact fun hd => out (by simp [hd])
  · exact fun hc => out (by simp [hc])
  · exact fun ha => out (by simp [ht ha])

private theorem away (h : R.PulseLink S) (hi : i < R.sched.length) {q : ℕ}
    (hq : q ∈ R.cat.qubits ++ R.pool.qubits) :
    ¬ (S i).w.own q ∧ q ∉ (S i).bank.qubits ∧ q ∉ privateWires (S i) := by
  have w := h.link.window i hi
  have hp : q ∉ privateWires (S i) := w.separate (by
    rcases List.mem_append.mp hq with hc | hc <;> simp [hc])
  have ho : q ∉ core R := core_disjoint (R := {R with sched := sched31}) h.geometry hq
  unfold core at ho
  rw [w.dc, w.work, w.flag, w.bank] at ho
  simp only [List.mem_append, List.mem_singleton, not_or] at ho
  refine ⟨?_, ho.2, hp⟩
  simp only [privateWires, List.mem_cons, List.mem_append, not_or] at hp
  rintro (hd | hw | hs | hf)
  · rw [← Gate.ExtReg.ownedQubits_grow (S i).w.env.data 1] at hd
    exact (List.mem_append.mp hd).elim ho.1.1.1 hp.2.2
  · exact (List.mem_append.mp hw).elim ho.1.1.2 hp.2.1.2
  · exact hp.2.1.1.2 hs
  · exact ho.1.2 hf

private theorem valid_of_fixed (s : Setup η) (u : s.U4Inst) (hb : s.Valid qs b)
    (hd : RegEncoding.toNat s.w.env.data.active x < s.w.env.N)
    (fixed : ∀ q, q ∉ s.w.env.data.active.qubits →
      s.w.own q ∨ q ∈ s.bank.qubits ∨ q ∈ privateWires s → RegEncoding.bit q x = RegEncoding.bit q b) :
    s.Valid qs x := by
  obtain ⟨⟨⟨⟨_, hdf, hw, hwf, hf⟩, hs, hsf⟩, hl, ha⟩, hk, hq, hac, hpad, hcar⟩ := hb
  have zero (r : Reg) (hr : RegEncoding.toNat r b = 0)
      (off : ∀ q ∈ r.qubits, q ∉ s.w.env.data.active.qubits)
      (mem : ∀ q ∈ r.qubits, s.w.own q ∨ q ∈ s.bank.qubits ∨ q ∈ privateWires s) :
      RegEncoding.toNat r x = 0 :=
    (toNat_congr r fun q h => fixed q (off q h) (mem q h)).trans hr
  have work (r : Reg) (hr : RegEncoding.toNat r b = 0) (sub : r.qubits ⊆ s.w.env.work.ownedQubits) :=
    zero r hr (fun _ h ho => s.w.data_work_disj (s.w.data_owned ho) (sub h))
      (fun _ h => .inl (.inr (.inl (sub h))))
  have scratch (r : Reg) (hr : RegEncoding.toNat r b = 0) (sub : r.qubits ⊆ s.w.env.scratch.ownedQubits) :=
    zero r hr (fun _ h ho => s.w.data_scratch (s.w.data_owned ho) (sub h))
      (fun _ h => .inl (.inr (.inr (.inl (sub h)))))
  have extra (r : Reg) (hr : RegEncoding.toNat r b = 0)
      (sub : r.qubits ⊆ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits) :=
    zero r hr (fun q h ho => (u.ws_out q (sub h)).1 (.inl (s.w.data_owned ho)))
      (fun q h => .inr (.inr (by
        have := sub h
        simp only [privateWires, List.mem_cons, List.mem_append] at this ⊢
        tauto)))
  refine ⟨⟨⟨⟨hd, ?_, work _ hw (fun _ h => s.w.work_owned h), ?_, ?_⟩,
    scratch _ hs (fun _ h => List.mem_append_left _ h), ?_⟩, ?_, ?_⟩, ?_, ?_,
    extra _ hac (by intro q h; simp [h]), extra _ hpad (by intro q h; simp [h]),
    extra _ hcar (by intro q h; simp [h])⟩
  · exact zero _ hdf (fun _ h ho => s.w.env.data.active_reserve_disjoint ho (List.mem_of_mem_take h))
      (fun _ h => .inl (.inl (List.mem_append_right _ (List.mem_of_mem_take h))))
  · exact work _ hwf (fun _ h => List.mem_append_right _ (List.mem_of_mem_take h))
  · exact zero _ hf (fun _ h ho => s.w.flag_not_data (List.mem_singleton.mp h ▸ s.w.data_owned ho))
      (fun _ h => .inl (.inr (.inr (.inr (List.mem_singleton.mp h)))))
  · exact scratch _ hsf (fun _ h => List.mem_append_right _ (List.mem_of_mem_take h))
  · apply zero _ hl (fun _ h ho => s.w.L_data h (s.w.data_owned ho))
    intro q h
    rw [← s.word0] at h
    exact .inr (.inl (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  · exact zero _ ha (fun _ h ho => s.w.anc_data h (s.w.data_owned ho))
      (fun _ h => .inr (.inr (by simp [privateWires, h])))
  · exact zero _ hk (fun q h ho => s.bank_own q h (.inl (s.w.data_owned ho))) (fun _ h => .inr (.inl h))
  · exact (fixed s.fq (fun h => s.fq_own (.inl (s.w.data_owned h)))
      (.inr (.inr (by simp [privateWires])))).trans hq

/-- The same basis state is valid for *every* linked window. -/
theorem PulseLink.live_valid (h : R.PulseLink S) (init : R.Prepared S qs b) (hi : i < R.sched.length)
    (ht : T ⊆ R.pool.qubits) (hx : R.IdealLive qs b T x) : (S i).Valid qs x := by
  have w := h.link.window i hi
  obtain ⟨u⟩ := w.signed
  refine valid_of_fixed _ u (init.valid i hi) (by rw [← w.data, ← w.modulus]; exact hx.1) ?_
  intro q hd hm
  have no : q ∉ R.cat.qubits ++ R.pool.qubits := by
    intro hq
    obtain ⟨a, c, d⟩ := away h hi hq
    exact hm.elim a (fun e => e.elim c d)
  rw [← w.data] at hd
  exact hx.2 q hd (fun hc => no (List.mem_append_left _ hc))
    (fun hp => no (List.mem_append_right _ (ht hp)))

theorem Linked.live_valid (h : R.Linked S) (init : R.Prepared S qs b) (hi : i < R.sched.length)
    (ht : T ⊆ R.pool.qubits) (hx : R.IdealLive qs b T x) : (S i).Valid qs x :=
  h.pulseLink.live_valid init hi ht hx

theorem IdealLive.congr (h : R.Shape) (ht : T ⊆ R.pool.qubits) {x y : qs.Basis}
    (he : Agree T x y) : R.IdealLive qs b T x ↔ R.IdealLive qs b T y := by
  have hd := toNat_congr R.data (b := y) (b' := x) fun q hq => he q (fun hv => h.pool_data (ht hv) hq)
  unfold IdealLive
  rw [hd]
  exact and_congr_right fun _ => ⟨fun f q a c d => (he q d).trans (f q a c d),
    fun f q a c d => (he q d).symm.trans (f q a c d)⟩

variable [GateSemanticsFacts qs]

/-- Reuse the W1 ideal multiplication formula on the *current* data value. -/
theorem PulseLink.ideal_live (h : R.PulseLink S) (hi : i < R.sched.length) {φ : qs.State}
    (hφ : CleanClosure (R.IdealLive qs b T) φ) :
    CleanClosure (R.IdealLive qs b T) (qs.eval (S i).w.idealWindow φ) := by
  refine cc_map (evalL (S i).w.idealWindow) (fun x hx => ?_) hφ
  have w := h.link.window i hi
  have hd := hx.1
  rw [w.data, w.modulus] at hd
  rw [evalL_apply, W1.Setup.idealWindow, (S i).w.ideal_prefix x hd _ le_rfl]
  apply CleanClosure.ket
  constructor
  · rw [w.data, w.modulus, RegEncoding.toNat_writeNat_of_lt _ _ _
      ((S i).w.data_lt_ASize (Nat.mod_lt _ (S i).w.N_pos))]
    exact Nat.mod_lt _ (S i).w.N_pos
  · intro q hdq hc ht
    rw [← w.data, RegEncoding.bit_writeNat_out _ _ _ _ hdq]
    exact hx.2 q hdq hc ht

theorem Linked.ideal_live (h : R.Linked S) (hi : i < R.sched.length) {φ : qs.State}
    (hφ : CleanClosure (R.IdealLive qs b T) φ) :
    CleanClosure (R.IdealLive qs b T) (qs.eval (S i).w.idealWindow φ) :=
  h.pulseLink.ideal_live hi hφ

#print axioms Linked.live_valid
#print axioms Linked.ideal_live
end Shor.VE2.Native.RunLayout
