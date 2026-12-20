import ForShor.Extensions.VE2.Windowed.RunDefs

namespace Shor.VE2.Native.Installed

/-- Exact preparation followed by the installed body, including its retimed feedback. -/
def exactEntry (P : Installed) (R : RunLayout) : MLowGateX :=
  .seq R.run.prep.toX (P.run (P.retime R)).pulseBody

end Shor.VE2.Native.Installed
