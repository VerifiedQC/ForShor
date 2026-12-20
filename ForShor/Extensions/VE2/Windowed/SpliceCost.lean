import ForShor.Extensions.VE2.Windowed.SpliceDefs

namespace Shor.VE2.Native.Installed

variable (P : Installed) (R : RunLayout)

theorem comps_exact (i c : ℕ) :
    P.comps R i c =
      [.native (R.lookupP i c) R.iface,
       .native (P.u1 i) R.iface,
       .native (NProg.adj (R.qftP R.workQ)) R.iface,
       .native (R.qftP R.dcQ) R.iface,
       .native (P.u2 i) R.iface,
       .native (NProg.adj (R.qftP R.dcQ)) R.iface,
       .native R.u3P R.iface,
       .native (R.u4P i) R.iface,
       .native (R.qftP R.workQ) R.iface,
       .native (P.u5 i) R.iface,
       .native (R.eraseP i c) R.iface] := by
  rfl

theorem run_window (i : ℕ) (hi : i < R.sched.length) :
    (P.run R).windows[i]? = some (P.window R i) := by
  simp only [run, List.getElem?_map]
  have h : i < (List.range R.sched.length).length := by simpa using hi
  rw [List.getElem?_eq_getElem h, List.getElem_range]
  rfl

theorem window_bodyT (i : ℕ) :
    (P.window R i).bodyT + removedT =
      (R.window i).bodyT + P.insertedT i := by
  simp only [window, NWindow.bodyT, comps_exact, RunLayout.window, RunLayout.comps,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, NComp.tcost,
    removedT, insertedT]
  ac_rfl

theorem windows_sum (indices : List ℕ) :
    (indices.map (fun i => (P.window R i).bodyT + (P.window R i).readout.tcost)).sum +
        indices.length * removedT =
      (indices.map (fun i => (R.window i).bodyT + (R.window i).readout.tcost)).sum +
        (indices.map P.insertedT).sum := by
  induction indices with
  | nil => simp
  | cons i indices ih =>
    have readout : (P.window R i).readout = (R.window i).readout := rfl
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, readout]
    have head := congrArg (fun t => t + (R.window i).readout.tcost) (P.window_bodyT R i)
    have total := congrArg₂ (fun a b : ℕ => a + b) head ih
    refine Eq.trans ?_ (Eq.trans total ?_) <;> ac_rfl

theorem run_tcount :
    (P.run R).tcount + R.sched.length * removedT =
      R.run.tcount + ((List.range R.sched.length).map P.insertedT).sum := by
  have h := P.windows_sum R (List.range R.sched.length)
  rw [List.length_range] at h
  have total := congrArg (fun t => R.prepP.tcost + t + (NProg.adj R.prepP).tcost) h
  simp only [NRun.tcount, run, RunLayout.run, List.map_map, Function.comp_def]
  refine Eq.trans ?_ (Eq.trans total ?_) <;> ac_rfl

#print axioms comps_exact
#print axioms run_window
#print axioms window_bodyT
#print axioms windows_sum
#print axioms run_tcount

end Shor.VE2.Native.Installed
