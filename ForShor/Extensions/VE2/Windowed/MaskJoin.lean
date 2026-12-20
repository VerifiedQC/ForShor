import ForShor.Extensions.VE2.Windowed.MaskDefs
import ForShor.Extensions.VE2.Windowed.RunDefs
import ForShor.Extensions.VE2.PulseIO

namespace Shor.VE2.Native.Installed

open Participant.Tape

theorem replay_width (P : Installed) (R : RunLayout) (i : ℕ) :
    let w := P.window (P.retime R) i
    (RunLayout.writes (Words.replay w.readout)).length = w.readout.numMeas ∧
      w.readout.numMeas = R.sched.getD i 0 := by
  constructor
  · rw [Forward.Pulse.replay_writes, RunLayout.progWrites]
  · exact readout_count (P.retime R) (R.sched.getD i 0) (R.offset i)

set_option maxHeartbeats 2000000 in
theorem window_mask (P : Installed) (R : RunLayout) (h : EraseFits R)
    {i : ℕ} (hi : i < R.sched.length) (a : List Bool) :
    let w := P.window (P.retime R) i
    a ++ ((w.comps.zipIdx.flatMap fun (component, j) =>
      match component with
      | .native p _ => List.replicate p.numMeas (j == 1 || j == 4 || j == 9)
      | .site _ _ _ _ => []) ++ List.replicate w.readout.numMeas false) =
      P.readMask R i (R.sched.getD i 0) a := by
  let S := P.retime R
  let c := S.sched.getD i 0
  change a ++ ((List.replicate (S.lookupP i c).numMeas false ++
      (List.replicate (P.u1 i).numMeas true ++
      (List.replicate (S.qftP S.workQ).adj.numMeas false ++
      (List.replicate (S.qftP S.dcQ).numMeas false ++
      (List.replicate (P.u2 i).numMeas true ++
      (List.replicate (S.qftP S.dcQ).adj.numMeas false ++
      (List.replicate S.u3P.numMeas false ++
      (List.replicate (S.u4P i).numMeas false ++
      (List.replicate (S.qftP S.workQ).numMeas false ++
      (List.replicate (P.u5 i).numMeas true ++
      (List.replicate (S.eraseP i c).numMeas false ++ []))))))))))) ++
      List.replicate (S.readoutP c (S.offset i)).numMeas false) = P.readMask R i c a
  have he : (S.eraseP i c).numMeas = S.bank.width + eraseAndSlots (S.A c).width :=
    erase_count (R := S) (i := i) h hi
  simp only [u4_count S i, he, readout_count S c (S.offset i), List.append_nil,
    List.replicate_add, readMask, beforeEraseMask, beforeU4Mask, List.append_assoc] <;> rfl

theorem privateMask_eq_spliceMask (P : Installed) (R : RunLayout) (h : EraseFits R) :
    P.privateMask R = P.spliceMask R R.sched.length := by
  unfold privateMask
  generalize hm : R.sched.length = m
  have bound : m ≤ R.sched.length := hm.ge
  clear hm
  induction m with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      ih (Nat.le_of_succ_le bound), spliceMask]
    exact window_mask P R h (i := i) bound (P.spliceMask R i)

#print axioms replay_width
#print axioms window_mask
#print axioms privateMask_eq_spliceMask

end Shor.VE2.Native.Installed
