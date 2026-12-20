import ForShor.Extensions.VE2.Windowed.SharedGuards
import ForShor.Extensions.VE2.Windowed.FeedbackPositions
import ForShor.Extensions.VE2.Windowed.SpliceCost

namespace Shor.VE2.Native.Installed
open Shor W1 Participant.Tape

variable (P : Installed) (R : RunLayout) (i : ℕ)

theorem sharedClocks (fit : EraseFits R) (slots : R.Slots) (hi : i < R.sched.length) :
    let a := P.componentMask R i 7
    let b := P.componentMask R i 10
    (a.length = (P.retime R).oFlag i ∧ nMain a = R.oFlag i) ∧
    (b.length = (P.retime R).oErase i ∧ nMain b = R.oErase i) := by
  have hLookup : (P.retime R).lookupP i ((P.retime R).sched.getD i 0) =
      R.lookupP i (R.sched.getD i 0) := by
    simp only [RunLayout.lookupP, RunLayout.Ahi, RunLayout.Alo, RunLayout.A, RunLayout.W, retime]
  have hQftWork : (P.retime R).qftP (P.retime R).workQ = R.qftP R.workQ := by
    simp only [RunLayout.qftP, RunLayout.workQ, retime]
  have hQftDc : (P.retime R).qftP (P.retime R).dcQ = R.qftP R.dcQ := by
    simp only [RunLayout.qftP, RunLayout.dcQ, RunLayout.dc, retime]
  have hU3 : (P.retime R).u3P = R.u3P := by
    simp only [RunLayout.u3P, RunLayout.dc, retime]
  have hU4B : (P.retime R).u4B = R.u4B := by
    simp only [RunLayout.u4B, RunLayout.dc, RunLayout.wc, retime]
  have count : ((P.retime R).u4P i).numMeas = (R.u4P i).numMeas := by
    rw [Participant.Tape.u4_count, Participant.Tape.u4_count, hU4B]
  have hcomps : (P.window (P.retime R) i).comps =
      [.native (R.lookupP i (R.sched.getD i 0)) (P.retime R).iface,
       .native (P.u1 i) (P.retime R).iface,
       .native (NProg.adj (R.qftP R.workQ)) (P.retime R).iface,
       .native (R.qftP R.dcQ) (P.retime R).iface,
       .native (P.u2 i) (P.retime R).iface,
       .native (NProg.adj (R.qftP R.dcQ)) (P.retime R).iface,
       .native R.u3P (P.retime R).iface,
       .native ((P.retime R).u4P i) (P.retime R).iface,
       .native (R.qftP R.workQ) (P.retime R).iface,
       .native (P.u5 i) (P.retime R).iface,
       .native ((P.retime R).eraseP i ((P.retime R).sched.getD i 0)) (P.retime R).iface] := by
    have h := P.comps_exact (P.retime R) i ((P.retime R).sched.getD i 0)
    rw [hLookup, hQftWork, hQftDc, hU3] at h
    exact h
  have stepPub (j k : ℕ) (hk : j + 1 = k) (p : NProg)
      (hc : (P.window (P.retime R) i).comps[j]? = some (.native p (P.retime R).iface))
      (hb : (j == 1 || j == 4 || j == 9) = false) :
      (P.componentMask R i k).length = (P.componentMask R i j).length + p.numMeas ∧
      nMain (P.componentMask R i k) = nMain (P.componentMask R i j) + p.numMeas := by
    rw [← hk, componentMask_succ hc, hb, List.length_append, List.length_replicate,
      nMain_append, nMain_replicate_false]
    exact ⟨rfl, rfl⟩
  have stepPriv (j k : ℕ) (hk : j + 1 = k) (p : NProg)
      (hc : (P.window (P.retime R) i).comps[j]? = some (.native p (P.retime R).iface))
      (hb : (j == 1 || j == 4 || j == 9) = true) :
      (P.componentMask R i k).length = (P.componentMask R i j).length + p.numMeas ∧
      nMain (P.componentMask R i k) = nMain (P.componentMask R i j) := by
    rw [← hk, componentMask_succ hc, hb, List.length_append, List.length_replicate,
      nMain_append, nMain_replicate_true, Nat.add_zero]
    exact ⟨rfl, rfl⟩
  have s0 := stepPub 0 1 rfl (R.lookupP i (R.sched.getD i 0)) (by rw [hcomps]; rfl) rfl
  have s1 := stepPriv 1 2 rfl (P.u1 i) (by rw [hcomps]; rfl) rfl
  have s2 := stepPub 2 3 rfl (NProg.adj (R.qftP R.workQ)) (by rw [hcomps]; rfl) rfl
  have s3 := stepPub 3 4 rfl (R.qftP R.dcQ) (by rw [hcomps]; rfl) rfl
  have s4 := stepPriv 4 5 rfl (P.u2 i) (by rw [hcomps]; rfl) rfl
  have s5 := stepPub 5 6 rfl (NProg.adj (R.qftP R.dcQ)) (by rw [hcomps]; rfl) rfl
  have s6 := stepPub 6 7 rfl R.u3P (by rw [hcomps]; rfl) rfl
  have s7 := stepPub 7 8 rfl ((P.retime R).u4P i) (by rw [hcomps]; rfl) rfl
  have s8 := stepPub 8 9 rfl (R.qftP R.workQ) (by rw [hcomps]; rfl) rfl
  have s9 := stepPriv 9 10 rfl (P.u5 i) (by rw [hcomps]; rfl) rfl
  have h0 : P.componentMask R i 0 = P.spliceMask R i := by
    rw [show P.componentMask R i 0 = P.prefixMask R i by simp [componentMask]]
    exact P.feedback_prefix fit hi.le
  obtain ⟨main, len⟩ := P.splice_counts R fit hi.le
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [s6.1, s5.1, s4.1, s3.1, s2.1, s1.1, s0.1, h0, len,
      flag_index, slots.flag i hi, RunLayout.rawFlag, RunLayout.beforeFlag, beforeFlag]
    omega
  · rw [s6.2, s5.2, s4.2, s3.2, s2.2, s1.2, s0.2, h0, main,
      slots.flag i hi, RunLayout.rawFlag, RunLayout.beforeFlag]
    omega
  · rw [s9.1, s8.1, s7.1, count, s6.1, s5.1, s4.1, s3.1, s2.1, s1.1, s0.1, h0, len,
      erase_index, slots.erase i hi, RunLayout.rawErase, RunLayout.beforeErase,
      RunLayout.beforeFlag, privateWidth, beforeFlag]
    omega
  · rw [s9.2, s8.2, s7.2, count, s6.2, s5.2, s4.2, s3.2, s2.2, s1.2, s0.2, h0, main,
      slots.erase i hi, RunLayout.rawErase, RunLayout.beforeErase, RunLayout.beforeFlag]
    omega

#print axioms sharedClocks

theorem exactShared (fit : EraseFits R) (slots : R.Slots) (hi : i < R.sched.length) :
    P.ExactShared R i := by
  intro j p q a b hp hq h
  have hj : j < 11 := (List.getElem?_eq_some_iff.mp hq).choose
  obtain ⟨⟨fl, fm⟩, ⟨el, em⟩⟩ := P.sharedClocks R i fit slots hi
  unfold ExactComponentSim at h
  change SharedRun (P.componentMask R i j) (P.exactRawAt R i j) (exactRefAt R i j) p q
  have diagonal {π : List Bool} {Ψ Φ : MState Model.qs} {u : NProg}
      (s : NormalizedSim π Ψ Φ) (hu : u.Pure) : SharedRun π Ψ Φ u u :=
    sameProgram (fun o ho => Or.inl (hu o ho)) s
  interval_cases j <;>
    simp [window, comps_exact, RunLayout.window, RunLayout.comps] at hq hp <;>
    obtain ⟨rfl, rfl⟩ := hq <;> obtain ⟨rfl, rfl⟩ := hp
  · exact diagonal h (pure_lookupN _ _ _ _ _ _)
  · exact diagonal h (pure_qftN _ _ _ _).2
  · exact diagonal h (pure_qftN _ _ _ _).1
  · exact diagonal h (pure_qftN _ _ _ _).2
  · exact diagonal h (pure_u3N _ _ _ _ _)
  · exact P.sharedU4 R i fl fm h
  · exact diagonal h (pure_qftN _ _ _ _).1
  · exact P.sharedErase R i (R.sched.getD i 0) el em h

#print axioms exactShared

end Shor.VE2.Native.Installed
