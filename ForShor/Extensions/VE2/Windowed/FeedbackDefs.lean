import ForShor.Extensions.VE2.Windowed.ExactPrefixDefs
import ForShor.Extensions.VE2.Windowed.History
import ForShor.Extensions.VE2.Windowed.MaskJoin
import ForShor.Extensions.VE2.Windowed.MaskRead

namespace Shor.VE2.Native.Installed

variable (P : Installed) (R : RunLayout) (i : ℕ)

def feedbackBase := P.readMask R i 0 (P.spliceMask R i)

def feedbackMask (j : ℕ) := P.feedbackBase R i ++ List.replicate j false

def feedbackOps (j : ℕ) : NProg :=
  (List.range j).flatMap (Slots.bitOps R (R.sched.getD i 0) (R.offset i))

end Shor.VE2.Native.Installed
