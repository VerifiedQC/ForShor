import ForShor.Extensions.VE2.LoweredWinSim
import ForShor.Extensions.VE2.LoweredHelperFrame
import ForShor.Extensions.VE2.LoweredRunT

/-! Static fields of Q1's `WinHyp` for the linked selected31 layout. -/
namespace Shor.VE2.Native

variable {η : ℝ}

/-- Layout, raw record slots, erase leases and literal phase sites, in `WinHyp` order. -/
structure WinStatic (R : RunLayout) (i : ℕ) (s : Setup η) (K : ℕ) (π : List Bool) : Prop where
  hA : R.A (R.sched.getD i 0) = s.w.A
  hW : R.work = s.w.env.work.active
  hflag : R.flag = s.w.flag
  hbank : R.bank = s.bank
  hB : R.B i = s.B
  hoF : R.oFlag i = K + π.length + (NProg.numMeas (R.lookupP i (R.sched.getD i 0)) +
    NProg.numMeas (NProg.adj (R.qftP R.workQ)) + NProg.numMeas (R.qftP R.dcQ) +
    NProg.numMeas (NProg.adj (R.qftP R.dcQ)) + NProg.numMeas R.u3P)
  hoE : R.oErase i = K + π.length + (NProg.numMeas (R.lookupP i (R.sched.getD i 0)) +
    NProg.numMeas (NProg.adj (R.qftP R.workQ)) + NProg.numMeas (R.qftP R.dcQ) +
    NProg.numMeas (NProg.adj (R.qftP R.dcQ)) + NProg.numMeas R.u3P + 1 + NProg.numMeas R.u4B +
    NProg.numMeas (R.qftP R.workQ))
  eA2 : 2 ≤ s.w.A.width
  eoh : (R.eOh (R.sched.getD i 0)).width = 2 ^ (s.w.A.width / 2 + 1) - 2
  eanc : (R.eAnc (R.sched.getD i 0)).width + 1 = s.w.A.width - s.w.A.width / 2
  ed1 : s.w.A.qubits.Disjoint s.bank.qubits
  ed2 : s.w.A.qubits.Disjoint (R.eOh (R.sched.getD i 0)).qubits
  ed3 : s.w.A.qubits.Disjoint (R.eAnc (R.sched.getD i 0)).qubits
  ed4 : s.bank.qubits.Disjoint (R.eOh (R.sched.getD i 0)).qubits
  ed5 : s.bank.qubits.Disjoint (R.eAnc (R.sched.getD i 0)).qubits
  ed6 : (R.eOh (R.sched.getD i 0)).qubits.Disjoint (R.eAnc (R.sched.getD i 0)).qubits
  eB : ∀ v, s.B v < 2 ^ s.bank.width
  s1 : R.site1 i = s.site1
  s2 : R.site2 i = s.site2
  s5 : R.site5 i = s.site5

namespace RunLayout

-- `When` retains all the AND-adjoint slots, in addition to the flag measurement.
private theorem u4_writes (R : RunLayout) (i : ℕ) :
    (R.u4P i).numMeas = 1 + R.u4B.numMeas := by
  rw [u4P, u4MeasN_eq, NProg.numMeas_append, u4B]
  simp only [NProg.when, NProg.numMeas, List.map_map, Function.comp_def, NOp.numMeas]
  rfl

-- Both widths use 16,382 one-hot wires; the remaining lease is 13 or 12 wires.
private theorem erase_widths {R : RunLayout} (h : R.Shape) {i : ℕ} (hi : i < R.sched.length) :
    let c := R.sched.getD i 0
    2 ≤ c ∧ (R.eOh c).width = 2 ^ (c / 2 + 1) - 2 ∧
      (R.eAnc c).width + 1 = c - c / 2 := by
  have hc : R.sched.getD i 0 = 27 ∨ R.sched.getD i 0 = 26 := by
    rw [h.sched] at hi ⊢
    exact sched31_mem i hi
  have hp := h.hp
  simp only [eOh, eAnc, width_take, width_drop]
  rcases hc with hc | hc <;> rw [hc] <;> norm_num <;> omega

-- The bound holds on all natural addresses, including those outside the register.
private theorem junk_fits (s : Setup η) (v : ℕ) : s.B v < 2 ^ s.bank.width := by
  rw [s.bank_width]
  unfold Setup.B bankJunk QROAM.qroamJunk
  exact QROAM.sf_digit_lt s.Wd _ _ (fun _ _ => s.w.Tj_ASize _)

/-- All static fields, using the native record prefix length at this window. -/
theorem Linked.winStatic {R : RunLayout} {S : ℕ → Setup η} {i K : ℕ} {π : List Bool}
    (h : R.Linked S) (hi : i < R.sched.length) (hstart : K + π.length = R.rawStart i) :
    WinStatic R i (S i) K π := by
  have w := h.window i hi
  obtain ⟨h2, hoh, hanc⟩ := erase_widths h.shape hi
  have sep : ((S i).w.A.qubits ++ (S i).bank.qubits).Disjoint R.hp.qubits := by
    intro q hq hp
    apply h.separation hi (List.mem_append_right _ hp)
    simp only [compactWires, List.mem_append]
    exact Or.inl ((List.mem_append.mp hq).elim Or.inr (fun hb => Or.inl (Or.inr hb)))
  have ha := (List.disjoint_append_left.mp sep).1
  have hb := (List.disjoint_append_left.mp sep).2
  refine {
    hA := w.addr, hW := w.work, hflag := w.flag, hbank := w.bank, hB := w.junk
    hoF := by rw [hstart]; exact h.slots.flag i hi
    hoE := by
      rw [h.slots.erase i hi, rawErase, hstart, beforeErase, u4_writes,
        ← Nat.add_assoc (R.beforeFlag i) 1, beforeFlag]
    eA2 := by rw [← w.width]; exact h2
    eoh := by rw [← w.width]; exact hoh
    eanc := by rw [← w.width]; exact hanc
    ed1 := (S i).bank_A.symm
    ed2 := fun _ hq ht => ha hq (List.mem_of_mem_take ht)
    ed3 := fun _ hq ht => ha hq (List.mem_of_mem_drop (List.mem_of_mem_take ht))
    ed4 := fun _ hq ht => hb hq (List.mem_of_mem_take ht)
    ed5 := fun _ hq ht => hb hq (List.mem_of_mem_drop (List.mem_of_mem_take ht))
    ed6 := fun _ hq ht => List.disjoint_take_drop R.hp.nodup le_rfl hq (List.mem_of_mem_take ht)
    eB := junk_fits (S i)
    s1 := w.site1, s2 := w.site2, s5 := w.site5 }

#print axioms Linked.winStatic
end RunLayout
end Shor.VE2.Native
