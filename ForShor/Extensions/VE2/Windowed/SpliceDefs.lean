import ForShor.Extensions.VE2.LoweredWindow

namespace Shor.VE2.Native

/-- Native bodies by window index. No price or allocation annotations. -/
structure Installed where
  u1 : ℕ → NProg
  u2 : ℕ → NProg
  u5 : ℕ → NProg

namespace Installed

variable (P : Installed) (R : RunLayout)

/-- Replace the three zero-based positions in the original component list. -/
def comps (i c : ℕ) : List NComp :=
  let cs := (R.comps i c).set 1 (.native (P.u1 i) R.iface)
  let cs := cs.set 4 (.native (P.u2 i) R.iface)
  cs.set 9 (.native (P.u5 i) R.iface)

/-- Structural splice only. Private measurements can invalidate the inherited
flag, erase and readout positions; these are not validated or relocated here. -/
def window (i : ℕ) : NWindow :=
  { R.window i with comps := P.comps R i (R.sched.getD i 0) }

def run : NRun :=
  { R.run with windows := (List.range R.sched.length).map (P.window R) }

def insertedT (i : ℕ) : ℕ :=
  (P.u1 i).tcost + (P.u2 i).tcost + (P.u5 i).tcost

/-- Comparison term only; never used to build or price a native component. -/
def removedT : ℕ := RunLayout.siteT1 + RunLayout.siteT2 + RunLayout.siteT5

end Installed
end Shor.VE2.Native
