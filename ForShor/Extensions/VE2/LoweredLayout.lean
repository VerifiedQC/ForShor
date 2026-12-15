import ForShor.Extensions.VE2.LoweredSlots
import ForShor.Extensions.VE2.U4Circuit
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowFootprintReach

/-! Selected31 linkage. A layout belongs to a family of measured VE2 windows,
not just to a list of arities. Virtual comparison scratch is distinct from the
native helpers: the Gate-level U4 and the native row plan have different widths.
The D4 sites here are the *abstract* gates, not expansions of the source trees. -/
namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} (R : RunLayout)

/-- Exactly the three input sets advertised by `RunLayout.comps`. In particular
    a site cannot implement an extra operation on hp, even one it later undoes. -/
structure LocalSites (i : ℕ) : Prop where
  u1 : (R.site1 i).ownedFoot ⊆ (R.data.qubits ++ R.L1 ++ R.work.qubits ++ R.cat.qubits).toFinset
  u2 : (R.site2 i).ownedFoot ⊆ (R.work.qubits ++ R.dc ++ R.cat.qubits).toFinset
  u5 : (R.site5 i).ownedFoot ⊆ (R.dc ++ R.L5 ++ R.work.qubits ++ R.cat.qubits).toFinset

def privateWires (s : Setup η) := s.fq :: (s.w.anc.qubits ++ s.acc.qubits ++ s.pad.qubits ++
  s.car.qubits ++ s.w.env.scratch.ownedQubits ++ s.w.env.work.reserve.qubits ++
  (s.w.env.data.grow 1).reserve.qubits)

structure MatchWindow (i : ℕ) (s : Setup η) : Prop where
  modulus : R.N = s.w.env.N
  data : R.data = s.w.env.data.active
  dc : R.dc = (s.w.env.data.grow 1).active.qubits
  work : R.work = s.w.env.work.active
  flag : R.flag = s.w.flag
  bank : R.bank = s.bank
  addr : R.A (R.sched.getD i 0) = s.w.A
  width : R.sched.getD i 0 = s.w.A.width
  lo : R.Alo (R.sched.getD i 0) = s.Alo
  hi : R.Ahi (R.sched.getD i 0) = s.Ahi
  split : R.k = s.Alo.width
  word : R.W = s.Wd
  angle : R.L1 = s.w.L1.qubits
  angle5 : R.L5 = s.w.L5.qubits
  table : R.T i = s.w.Tj
  precision : R.p = s.p
  guardBits : R.g = s.g
  signed : Nonempty s.U4Inst
  separate : (R.cat.qubits ++ R.hp.qubits ++ R.pool.qubits).Disjoint (privateWires s)
  site1 : R.site1 i = s.site1
  site2 : R.site2 i = s.site2
  site5 : R.site5 i = s.site5
  physical : R.LocalSites i

structure Linked (S : ℕ → Setup η) : Prop where
  shape : R.Shape
  slots : R.Slots
  window : ∀ i < R.sched.length, R.MatchWindow i (S i)

/-- The multiplier family of the success instance, in W1.RunENV.kE order.
    This is separate from `Linked` so a caller can reuse its own instance. -/
structure ForInstance (S : ℕ → Setup η) (inst : ShorOrderFindingInstance) : Prop where
  linked : R.Linked S
  modulus : R.N = inst.N
  powers : ∀ i < R.sched.length, ∀ j < R.sched.getD i 0,
    (S i).w.k j = inst.a ^ (2 ^ (R.sched.sum - R.offset i - R.sched.getD i 0 + j)) % inst.N

/-- External initialization, before the run's catalyst preparation. -/
structure Prepared (S : ℕ → Setup η) (qs : QSemantics) [RegEncoding qs.Basis] (b : qs.Basis) : Prop where
  data : RegEncoding.toNat R.data b = 1
  carry : RegEncoding.bit R.carry b = false
  work : RegEncoding.toNat R.work b = 0
  flag : RegEncoding.bit R.flag b = false
  bank : RegEncoding.toNat R.bank b = 0
  cat : RegEncoding.toNat R.cat b = 0
  pool : RegEncoding.toNat R.pool b = 0
  hp : RegEncoding.toNat R.hp b = 0
  valid : ∀ i < R.sched.length, (S i).Valid qs b

variable {R} {S : ℕ → Setup η} {s : Setup η} {i : ℕ}

theorem MatchWindow.junk (h : R.MatchWindow i s) : R.B i = s.B := by
  rw [B, h.split, h.word, h.table]
  rfl

theorem Linked.offset_eq (h : R.Linked S) (hi : i ≤ R.sched.length) :
    R.offset i = ∑ j ∈ Finset.range i, (S j).w.A.width := by
  induction i with
  | zero => simp [offset]
  | succ i ih => rw [R.offset_next hi, ih (by omega), Finset.sum_range_succ, (h.window i hi).width]

theorem Linked.length_eq (h : R.Linked S) :
    (∑ j ∈ Finset.range R.sched.length, (S j).w.A.width) = 4096 := by
  rw [← h.offset_eq le_rfl, offset, List.take_length, h.shape.sched]
  simp [sched31]

theorem Linked.not_dirtyCarry (h : R.Linked S) (hi : i < R.sched.length) :
    R.site1 i ≠ .X (R.hp.qubits.getD 0 0) := by
  intro hx
  have hf := (h.window i hi).physical.u1
  rw [hx, LowGate.ownedFoot] at hf
  have hp : 0 < R.hp.qubits.length := lt_of_lt_of_le (by decide : 0 < 16395) h.shape.hp
  have hm := List.getElem_mem hp
  have hn := (List.nodup_append.mp h.shape.nodup).2.2
  refine hn _ ?_ _ hm rfl
  have hu := List.mem_toFinset.mp (hf (Finset.mem_singleton_self _))
  simp only [List.mem_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
    Option.getD_some] at hu ⊢
  rcases hu with ((ha | hb) | hw) | hc
  · tauto
  · have := List.mem_of_mem_take hb
    tauto
  · tauto
  · tauto

#print axioms Linked.not_dirtyCarry
#print axioms Linked.length_eq
end Shor.VE2.Native.RunLayout
