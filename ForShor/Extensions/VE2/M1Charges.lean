import ForShor.Extensions.VE2.M1Execution
import ForShor.Extensions.VE2.IFLookupCosts

/-! Reconcile the actual low-first list with the charged schedule. These are
static IF-convention charges, not a cost computed from a realized short log. -/
namespace Shor.VE2.Native.M1
open W1.Lookup TreePeak

variable {R : RunLayout} {η : ℝ} {S : ℕ → Setup η} {i : ℕ}

/-- Every leased wire was already touched by `selectN`; all new swaps use
only a low control, bank wires and the first member of that same lease. -/
theorem lowLookup_Q (h : R.Linked S) (hi : i < R.sched.length) :
    let c := R.sched.getD i 0
    (lowLookup R i c).helpers R.iface = (R.lookupP i c).helpers R.iface := by
  let c := R.sched.getD i 0
  let anc := R.hp.take (c - R.k - 1)
  have hc : c = 27 ∨ c = 26 := by
    unfold c
    rw [h.shape.sched] at hi ⊢
    exact sched31_mem i hi
  have hh : (R.Ahi c).width = anc.width + 1 := by
    have hp := h.shape.hp
    simp only [RunLayout.Ahi, RunLayout.A, anc, RunLayout.width_take, RunLayout.width_drop,
      h.shape.pool, h.shape.k]
    omega
  have ha : 1 ≤ anc.width := by
    have hp := h.shape.hp
    rw [show anc = R.hp.take (c - R.k - 1) from rfl, RunLayout.width_take, h.shape.k]
    omega
  have hb : R.bank.width = 2 ^ (R.Alo c).width * R.W := by
    have w := h.window i hi
    rw [w.bank, w.lo, w.word, (S i).bank_width]
  let X := ((R.Ahi c).qubits ++ (R.Alo c).qubits ++ R.bank.qubits).toFinset
  have sub : X ⊆ R.iface := by
    intro q hq
    simp only [X, List.mem_toFinset, List.mem_append] at hq
    rcases hq with (hx | hx) | hx
    · exact R.A_iface c (List.mem_of_mem_drop hx)
    · exact R.A_iface c (List.mem_of_mem_take hx)
    · exact R.bank_iface hx
  exact IFLookup.lookup_helpers (R.Ahi c) (R.Alo c) R.bank anc R.W (R.T i) hb hh ha
    R.iface sub (RunLayout.hp_take_disj h.shape _)

theorem lowLookup_T (h : R.Linked S) (hi : i < R.sched.length) :
    let c := R.sched.getD i 0
    (lowLookup R i c).tcost = (R.lookupP i c).tcost := by
  let c := R.sched.getD i 0
  have w := h.window i hi
  have lo : (R.Alo c).width = 7 := by rw [w.lo, ← w.split, h.shape.k]
  have hb : R.bank.width = 2 ^ (R.Alo c).width * R.W := by rw [lo, h.shape.bank, RunLayout.W, h.shape.n]
  exact IFLookup.lookup_T (R.Ahi c) (R.Alo c) R.bank (R.hp.take (c - R.k - 1)) R.W (R.T i) hb

theorem lowErase_charges (h : R.Linked S) (hi : i < R.sched.length) :
    let c := R.sched.getD i 0
    (lowErase R i c).tcost = (R.eraseP i c).tcost ∧
      (lowErase R i c).helpers R.iface = (R.eraseP i c).helpers R.iface := by
  let c := R.sched.getD i 0
  have st := h.winStatic (K := R.rawStart i) (π := []) hi rfl
  have hc : 2 ≤ (R.A c).width := by rw [st.hA]; exact st.eA2
  have ho : (R.eOh c).width = 2 ^ ((R.A c).width / 2 + 1) - 2 := by rw [st.hA]; exact st.eoh
  have ha : (R.eAnc c).width + 1 = (R.A c).width - (R.A c).width / 2 := by rw [st.hA]; exact st.eanc
  have helpers (B : ℕ → ℕ) :
      (eraseN (R.A c) R.bank (R.eOh c) (R.eAnc c) B (R.oErase i)).helpers R.iface =
        ((R.eOh c).qubits ++ (R.eAnc c).qubits).toFinset.card := by
    obtain ⟨sub, cover⟩ := support_eraseN (R.A c) R.bank (R.eOh c) (R.eAnc c) B (R.oErase i) hc ho ha
    refine helpers_eq sub cover ?_ ?_
    · intro q hq
      exact (List.mem_append.mp (List.mem_toFinset.mp hq)).elim (R.A_iface c) R.bank_iface
    · rw [Finset.disjoint_left]
      intro q hq hI
      have hp : q ∈ R.hp.qubits := (List.mem_append.mp (List.mem_toFinset.mp hq)).elim
        List.mem_of_mem_take (fun ht => List.mem_of_mem_drop (List.mem_of_mem_take ht))
      exact RunLayout.hp_disj h.shape (List.mem_toFinset.mp (R.iface_sub hI)) hp
  constructor
  · have cost := fun B => tcost_eraseN (R.A c) R.bank (R.eOh c) (R.eAnc c) B (R.oErase i) hc ha.ge
    exact (cost (lowBank R i)).trans (cost (R.B i)).symm
  · exact (helpers _).trans (helpers _).symm

/-- Only the two replacement helper counts affect the window peak. The T
comparison uses the emitted list itself, including the same feedback words. -/
theorem window_charges (h : R.Linked S) (hi : i < R.sched.length) :
    (lowWindow R i).bodyT = (R.window i).bodyT ∧
    (lowWindow R i).summary = (R.window i).summary ∧
    (lowWindow R i).comps.map NComp.summ = (R.window i).comps.map NComp.summ := by
  have lt := lowLookup_T h hi
  have lookupSpace := lowLookup_Q h hi
  obtain ⟨et, eq⟩ := lowErase_charges h hi
  simp only [lowWindow, RunLayout.window, RunLayout.comps, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, NWindow.bodyT,
    NWindow.summary, NWindow.items, NWindow.compItems, List.map_cons, List.map_nil,
    NComp.summ, NComp.ins, NComp.hlp, NComp.tcost, lt, et, lookupSpace, eq, and_self]

theorem roots (h : R.Linked S) :
    (lowRun R).summary = summary runDag runRoot ∧
    (lowRun R).summary = some ⟨6237, 6237, 887083⟩ ∧
    some (lowRun R).tcount = TCount.tcount TCount.tDag TCount.tRunRoot ∧
    R.dataX.tcost + (lowRun R).tcount = 7949344108 := by
  have each := fun i (hi : i < R.sched.length) => window_charges h hi
  have t : (lowRun R).tcount = R.run.tcount := by
    let price := fun w : NWindow => w.bodyT + w.readout.tcost
    have e : (List.range R.sched.length).map (price ∘ lowWindow R) =
        (List.range R.sched.length).map (price ∘ R.window) := by
      refine List.map_congr_left fun i hi => ?_
      exact congrArg (· + (R.window i).readout.tcost) (each i (List.mem_range.mp hi)).1
    unfold price at e
    simp only [lowRun, RunLayout.run, NRun.tcount, List.map_map, e]
  have q : (lowRun R).summary = R.run.summary := by
    have e : (List.range R.sched.length).map (NWindow.summary ∘ lowWindow R) =
        (List.range R.sched.length).map (NWindow.summary ∘ R.window) :=
      List.map_congr_left fun i hi => (each i (List.mem_range.mp hi)).2.1
    simp only [lowRun, RunLayout.run, NRun.summary, List.map_map, e, NRun.items, List.length_map]
  rw [q, t]
  exact ⟨(runRealises R h.shape).2, runPeak R h.shape, (runT R h.shape).1,
    (RunLayout.initializer_cost h.shape).2.2.2⟩

end Shor.VE2.Native.M1
