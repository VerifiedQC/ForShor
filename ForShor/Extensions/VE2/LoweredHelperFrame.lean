import ForShor.Extensions.VE2.LoweredLayout
import ForShor.Extensions.W1.Window

/-! Ancilla separation in the compact window, for VE-Q1. -/
namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i q : ℕ}

def compactWires (s : Setup η) :=
  (s.w.env.data.grow 1).active.qubits ++ s.w.env.work.active.qubits ++ [s.w.flag] ++
    s.bank.qubits ++ s.w.A.qubits ++ privateWires s

private theorem outside (h : R.Shape) (hq : q ∈ R.cat.qubits ++ R.hp.qubits) :
    q ∉ R.dc ++ R.work.qubits ++ [R.flag] ++ R.bank.qubits ∧ q ∉ R.pool.qubits := by
  have hn := h.nodup
  unfold allQubits at hn
  have hp := (List.nodup_append.mp hn).2.2
  have hc := (List.nodup_append.mp (List.nodup_append.mp hn).1).2.2
  have hb := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hn).1).1).2.2
  rcases List.mem_append.mp hq with hq | hq
  · exact ⟨fun hh => hb _ hh q hq rfl, fun hh => hc q (List.mem_append_right _ hq) q hh rfl⟩
  · exact ⟨fun hh => hp q (List.mem_append_left _ (List.mem_append_left _ hh)) q hq rfl,
      fun hh => hp q (List.mem_append_right _ hh) q hq rfl⟩

theorem Linked.separation (h : R.Linked S) (hi : i < R.sched.length) :
    (R.cat.qubits ++ R.hp.qubits).Disjoint (compactWires (S i)) := by
  intro q hq hw
  have w := h.window i hi
  obtain ⟨out, pool⟩ := outside h.shape hq
  rw [compactWires, ← w.dc, ← w.work, ← w.flag, ← w.bank, ← w.addr] at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact (List.mem_append.mp hw).elim out (fun ha => pool (List.mem_of_mem_take ha))
  · exact w.separate (List.mem_append_left _ hq) hw

theorem Linked.not_own (h : R.Linked S) (hi : i < R.sched.length)
    (hq : q ∈ R.cat.qubits ++ R.hp.qubits) : ¬ (S i).w.own q := by
  intro ho
  apply h.separation hi hq
  simp only [compactWires, privateWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rcases ho with hd | hw | hs | hf
  · rw [← Gate.ExtReg.ownedQubits_grow (S i).w.env.data 1] at hd
    rcases List.mem_append.mp hd with hd | hd <;> tauto
  · rcases List.mem_append.mp hw with hw | hw <;> tauto
  · tauto
  · tauto

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- `G` can in particular be `GH`, `adj GH` or `G3` by the W1 `piece_*` lemmas. -/
theorem Linked.piece_hp (h : R.Linked S) (hi : i < R.sched.length) {c : ℕ} {G : Gate}
    (hg : (S i).w.piece c G) {φ : qs.State}
    (hφ : CleanClosure (fun b => RegEncoding.toNat R.hp b = 0) φ) :
    CleanClosure (fun b => RegEncoding.toNat R.hp b = 0) (qs.eval G φ) := by
  refine W1.Frame.cleanClosure_eval G hg.1 (fun b b' he => ?_) hφ
  have eq := W1.Frame.toNat_congr R.hp (b := b') (b' := b) fun q hq => he q
    (fun hw => h.not_own hi (List.mem_append_right _ hq) (hg.2.1 q hw).own)
  rw [eq]

#print axioms Linked.separation
#print axioms Linked.not_own
#print axioms Linked.piece_hp
end Shor.VE2.Native.RunLayout
