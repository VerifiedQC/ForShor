import ForShor.Extensions.VE2.Windowed.SlotDefs
import ForShor.Extensions.VE2.Windowed.SpliceCost
import ForShor.Extensions.VE2.LoweredRunT

open Shor Shor.W1

namespace Shor.VE2.Native.Installed

theorem segtree_cost_congr (f g : ℕ → ℕ → NProg)
    (h : ∀ l c, (f l c).tcost = (g l c).tcost)
    (ctl : ℕ) (sel anc : List ℕ) (l : ℕ) :
    (segtree f ctl sel anc l).tcost = (segtree g ctl sel anc l).tcost := by
  induction sel generalizing ctl anc l with
  | nil => simp only [segtree, h]
  | cons sq sel ih =>
    cases anc with
    | nil => simp only [segtree]
    | cons a anc => simp only [segtree, NProg.tcost_append, ih]

theorem unary_cost_congr (f g : ℕ → ℕ → NProg)
    (h : ∀ l c, (f l c).tcost = (g l c).tcost) (sel anc : List ℕ) :
    (unaryIter f sel anc).tcost = (unaryIter g sel anc).tcost := by
  cases sel with
  | nil => simp only [unaryIter, h]
  | cons s sel =>
    simp only [unaryIter, NProg.tcost_append, segtree_cost_congr f g h]

variable (P : Installed) (R : RunLayout)

theorem erase_cost_retime (i c : ℕ) :
    ((P.retime R).eraseP i c).tcost = (R.eraseP i c).tcost := by
  have independent (A bank oh anc : Reg) (B : ℕ → ℕ) (o o' : ℕ) :
      (eraseN A bank oh anc B o).tcost = (eraseN A bank oh anc B o').tcost := by
    have leaves := unary_cost_congr (eraseLeaf oh (A.width / 2) o bank.width B)
      (eraseLeaf oh (A.width / 2) o' bank.width B)
      (by intro l ctl; rw [tcost_eraseLeaf, tcost_eraseLeaf]) (hiBits A) anc.qubits
    simp only [eraseN, NProg.tcost_append, leaves]
  unfold RunLayout.eraseP
  exact independent _ _ _ _ _ ((P.retime R).oErase i) (R.oErase i)

theorem flag_cost_retime (i : ℕ) :
    ((P.retime R).u4P i).tcost = (R.u4P i).tcost := by
  simp only [RunLayout.u4P, u4MeasN, NProg.tcost_append, NProg.tcost_when] <;> rfl

theorem window_cost_retime (i : ℕ) :
    ((P.retime R).window i).bodyT + ((P.retime R).window i).readout.tcost =
      (R.window i).bodyT + (R.window i).readout.tcost := by
  simp only [RunLayout.window, NWindow.bodyT, RunLayout.comps, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, NComp.tcost, flag_cost_retime,
    erase_cost_retime, tcost_readoutP] <;> rfl

theorem layout_cost_retime :
    (P.retime R).run.tcount = R.run.tcount := by
  have costs : (fun i => ((P.retime R).window i).bodyT +
      ((P.retime R).window i).readout.tcost) =
      (fun i => (R.window i).bodyT + (R.window i).readout.tcost) :=
    funext (P.window_cost_retime R)
  simp only [NRun.tcount, RunLayout.run, List.map_map, Function.comp_def]
  rw [costs] <;> rfl

theorem retimed_run_tcount :
    (P.run (P.retime R)).tcount + R.sched.length * removedT =
      R.run.tcount + ((List.range R.sched.length).map P.insertedT).sum := by
  have h := P.run_tcount (P.retime R)
  rw [P.layout_cost_retime R] at h
  exact h

#print axioms retimed_run_tcount
#print axioms window_cost_retime

end Shor.VE2.Native.Installed
