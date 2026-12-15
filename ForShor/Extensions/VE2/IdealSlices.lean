import ForShor.Extensions.VE2.LoweredHelperFrame
import ForShor.Extensions.VE2.IdealLive
import ForShor.Extensions.VE2.IdealTail
import ForShor.Extensions.W1.Proofs.Run

/-! A coherent comparison chain for the actual linked multipliers. The ideal
readout only touches the data and pool. Its virtual exponent can therefore be
placed on clean helper wires, disjoint even from the compact W1 workspaces. -/
namespace Shor.VE2.Native.RunLayout
open W1 W1.Chain W1.Run

variable {η : ℝ} {R : RunLayout} {S : ℕ → VE2.Setup η} {inst : ShorOrderFindingInstance}

def exponent (R : RunLayout) := ExtReg.ofReg (R.hp.take 4096)

theorem Shape.exponent_size (h : R.Shape) : regSize R.exponent.active = 4096 :=
  List.length_take_of_le (le_trans (by decide : 4096 ≤ 16395) h.hp)

theorem Linked.pool_exponent (h : R.Linked S) : R.pool.qubits.Disjoint R.exponent.active.qubits :=
  fun q hp hx => (List.nodup_append.mp h.shape.nodup).2.2 q (List.mem_append_right _ hp)
    q (List.mem_of_mem_take hx) rfl

theorem Linked.start (h : R.Linked S) : 0 < R.sched.length := by simp [h.shape.sched, sched31]

/-- Only the common modulus and active data from this base enter the ideal gates. -/
def idealBase (S : ℕ → VE2.Setup η) : ChainBase η :=
  let s := (S 0).w
  ⟨s.env, s.flag, s.step4, s.L1, s.L5, s.L1_width, s.L5_width, s.L15, s.anc,
    s.L_anc, s.L_data, s.L_work, s.L_scratch, s.anc_data, s.anc_work, s.anc_scratch,
    s.flag_L, s.flag_anc, s.Pt, s.Pt_check, s.P, s.P_adm⟩

theorem Linked.base_data (h : R.Linked S) : (idealBase S).env.data.active = R.data :=
  (h.window 0 h.start).data.symm

theorem Linked.base_N (h : R.Linked S) : (idealBase S).env.N = R.N :=
  (h.window 0 h.start).modulus.symm

theorem Linked.hp_L (h : R.Linked S) :
    R.hp.qubits.Disjoint ((idealBase S).L1.qubits ++ (idealBase S).L5.qubits) := by
  intro q hq hl
  change q ∈ (S 0).w.Lj.qubits at hl
  rw [← (S 0).word0] at hl
  have hb : q ∈ (S 0).bank.qubits := List.mem_of_mem_drop (List.mem_of_mem_take hl)
  exact h.separation h.start (List.mem_append_right _ hq) (by simp [compactWires, hb])

theorem Linked.pool_L (h : R.Linked S) :
    R.pool.qubits.Disjoint ((idealBase S).L1.qubits ++ (idealBase S).L5.qubits) := by
  intro q hp hl
  change q ∈ (S 0).w.Lj.qubits at hl
  rw [← (S 0).word0] at hl
  have hb : q ∈ (S 0).bank.qubits := List.mem_of_mem_drop (List.mem_of_mem_take hl)
  rw [← (h.window 0 h.start).bank] at hb
  exact (List.nodup_append.mp (List.nodup_append.mp h.shape.nodup).1).2.2 q (by simp [hb]) q hp rfl

theorem Linked.first_width (h : R.Linked S) : (S 0).w.A.width = 27 := by
  rw [← (h.window 0 h.start).width, h.shape.sched]
  rfl

def slice (R : RunLayout) (S : ℕ → VE2.Setup η) (i : ℕ) : Reg :=
  (R.hp.drop (4096 - windowOffset (Run.addr S) i - (Run.addr S i).width)).take (Run.addr S i).width

theorem Linked.slice_width (h : R.Linked S) {i : ℕ} (hi : i < R.sched.length) :
    (R.slice S i).width = (Run.addr S i).width := by
  apply List.length_take_of_le
  simp only [Reg.drop, List.length_drop]
  have hl : windowOffset (Run.addr S) R.sched.length = 4096 := h.length_eq
  have hb := windowOffset_succ_le (Run.addr S) hi
  have hh : 16395 ≤ R.hp.qubits.length := h.shape.hp
  omega

theorem slice_sub {i : ℕ} : (R.slice S i).qubits ⊆ R.hp.qubits :=
  fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem Linked.slice_at (h : R.Linked S) (i : ℕ) (hi : i < R.sched.length) (t : ℕ)
    (ht : t < (Run.addr S i).width) : Lookup.qAt (R.slice S i) t =
      Lookup.qAt R.exponent.active (windowOffset (Run.addr S) R.sched.length -
        windowOffset (Run.addr S) i - (Run.addr S i).width + t) := by
  have hl : windowOffset (Run.addr S) R.sched.length = 4096 := h.length_eq
  have hb := windowOffset_succ_le (Run.addr S) hi
  have hk : 4096 - windowOffset (Run.addr S) i - (Run.addr S i).width + t < 4096 := by omega
  rw [hl]
  simp only [Lookup.qAt, slice, exponent, ExtReg.ofReg, Reg.take, Reg.drop,
    List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ht, List.getElem?_take_of_lt hk,
    List.getElem?_drop]

def Linked.virtual (h : R.Linked S) (i : Fin R.sched.length) : Win (idealBase S) where
  A := R.slice S i
  A_pos := by rw [h.slice_width i.isLt]; exact (S i).w.A_pos
  anc_width := by
    rw [h.slice_width i.isLt]
    have hle : (Run.addr S i).width ≤ R.pool.width := by
      change (S i).w.A.width ≤ R.pool.width
      rw [← (h.window i i.isLt).addr]
      change (R.pool.qubits.take _).length ≤ R.pool.qubits.length
      rw [List.length_take]
      exact min_le_right _ _
    rw [h.shape.pool, ← h.first_width] at hle
    exact hle.trans (S 0).w.anc_width
  k := (S i).w.k
  k_coprime := by
    rw [h.slice_width i.isLt, h.base_N, (h.window i i.isLt).modulus]
    exact (S i).w.k_coprime
  layout := by
    intro j
    have hq : (R.slice S i).get j ∈ R.hp.qubits := slice_sub (List.get_mem _ j)
    have ho := h.not_own h.start (List.mem_append_right _ hq)
    obtain ⟨hd, hf, hw, -⟩ := (S 0).w.layout ⟨0, (S 0).w.A_pos⟩
    exact ⟨hd, hf, hw, fun hm => ho (.inl hm), fun hm => ho (.inr (.inl hm)),
      fun hm => ho (.inr (.inr (.inr hm)))⟩
  A_scratch := fun _ hq hm => h.not_own h.start (List.mem_append_right _ (slice_sub hq))
    (.inr (.inr (.inl hm)))
  A_L := fun _ hq => h.hp_L (slice_sub hq)
  A_anc := by
    intro q hq ha
    change q ∈ (S 0).w.anc.qubits at ha
    exact h.separation h.start (List.mem_append_right _ (slice_sub hq))
      (by simp [compactWires, privateWires, ha])

def Linked.wm (h : R.Linked S) := List.ofFn h.virtual

variable (h : R.Linked S)

theorem Linked.wm_length : h.wm.length = R.sched.length := List.length_ofFn

theorem Linked.wm_get {i : ℕ} (hi : i < h.wm.length) :
    h.wm.get ⟨i, hi⟩ = h.virtual ⟨i, h.wm_length ▸ hi⟩ := by
  rw [List.get_eq_getElem]; exact List.getElem_ofFn hi

theorem Linked.wm_addr {i : ℕ} (hi : i < R.sched.length) : addrOf h.wm i = R.slice S i := by
  rw [addrOf, dite_eq_left (by rwa [h.wm_length]), h.wm_get]; rfl

theorem Linked.wm_offset {i : ℕ} (hi : i ≤ R.sched.length) :
    windowOffset (addrOf h.wm) i = windowOffset (Run.addr S) i := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := lt_of_lt_of_le (Finset.mem_range.mp hj) hi
  rw [h.wm_addr hj', h.slice_width hj']

theorem Linked.hreg : regSize R.exponent.active = windowOffset (addrOf h.wm) h.wm.length := by
  rw [h.wm_length, h.wm_offset le_rfl, h.shape.exponent_size]
  exact h.length_eq.symm

theorem Linked.hslices (i : ℕ) (hi : i < h.wm.length) (t : ℕ) (ht : t < (addrOf h.wm i).width) :
    Lookup.qAt (addrOf h.wm i) t = Lookup.qAt R.exponent.active
      (windowOffset (addrOf h.wm) h.wm.length - windowOffset (addrOf h.wm) i - (addrOf h.wm i).width + t) := by
  rw [h.wm_length] at hi ⊢
  rw [h.wm_addr hi, h.slice_width hi] at ht
  rw [h.wm_addr hi, h.slice_width hi, h.wm_offset le_rfl, h.wm_offset hi.le]
  exact h.slice_at i hi t ht

theorem ForInstance.consts (f : R.ForInstance S inst) : W1ConstsMSB inst.a f.linked.wm := by
  intro i hi t ht
  have hi' : i < R.sched.length := by rwa [← f.linked.wm_length]
  have hw : (addrOf f.linked.wm i).width = R.sched.getD i 0 := by
    rw [f.linked.wm_addr hi', f.linked.slice_width hi']
    exact (f.linked.window i hi').width.symm
  rw [hw] at ht
  have hk : kOf f.linked.wm i = (S i).w.k := by
    rw [kOf, dite_eq_left hi, f.linked.wm_get]; rfl
  rw [hk, hw, f.linked.wm_length, f.linked.wm_offset le_rfl,
    f.linked.wm_offset hi'.le, f.linked.base_N, f.modulus]
  have off (j : ℕ) (hj : j ≤ R.sched.length) : windowOffset (Run.addr S) j = R.offset j :=
    (f.linked.offset_eq hj).symm
  rw [off _ le_rfl, off _ hi'.le, offset, List.take_length]
  exact f.powers i hi' t ht

end Shor.VE2.Native.RunLayout

#print axioms Shor.VE2.Native.RunLayout.Linked.hreg
#print axioms Shor.VE2.Native.RunLayout.Linked.hslices
#print axioms Shor.VE2.Native.RunLayout.ForInstance.consts
