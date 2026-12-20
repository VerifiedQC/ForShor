import ForShor.Extensions.VE2.Windowed.SlotTransport
import ForShor.Extensions.VE2.ParticipantTape

namespace Shor.VE2.Native.Installed

variable (P : Installed) (R : RunLayout)

/-- Extend a preceding mask through component 6. Old auxiliary writes survive. -/
def beforeU4Mask (i : ℕ) (a : List Bool) :=
  a ++ List.replicate (R.lookupP i (R.sched.getD i 0)).numMeas false ++
    List.replicate (P.u1 i).numMeas true ++
    List.replicate (R.qftP R.workQ).adj.numMeas false ++
    List.replicate (R.qftP R.dcQ).numMeas false ++
    List.replicate (P.u2 i).numMeas true ++
    List.replicate (R.qftP R.dcQ).adj.numMeas false ++
    List.replicate R.u3P.numMeas false

def beforeEraseMask (i : ℕ) (a : List Bool) :=
  P.beforeU4Mask R i a ++ [false] ++ List.replicate R.u4B.numMeas false ++
    List.replicate (R.qftP R.workQ).numMeas false ++
    List.replicate (P.u5 i).numMeas true

/-- After the bank, its recovery writes and j readout bits. -/
def readMask (i j : ℕ) (a : List Bool) :=
  P.beforeEraseMask R i a ++ List.replicate R.bank.width false ++
    List.replicate (eraseAndSlots (R.A (R.sched.getD i 0)).width) false ++
    List.replicate j false

def spliceMask : ℕ → List Bool
  | 0 => []
  | i + 1 => P.readMask R i (R.sched.getD i 0) (spliceMask i)

end Shor.VE2.Native.Installed
