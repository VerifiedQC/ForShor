import ForShor.Extensions.VE2.Windowed.SpliceDefs

namespace Shor.VE2.Native.Installed

variable (P : Installed) (R : RunLayout)

def beforeFlag (i : ℕ) : ℕ :=
  (P.u1 i).numMeas + (P.u2 i).numMeas

def privateWidth (i : ℕ) : ℕ :=
  P.beforeFlag i + (P.u5 i).numMeas

def privatePrefix : ℕ → ℕ
  | 0 => 0
  | i + 1 => privatePrefix i + P.privateWidth i

/-- Number of completed windows before bit t. Empty windows still count. -/
def completed : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w :: ws, t => if t < w then 0 else completed ws (t - w) + 1

/-- Use the original public positions and the inserted programs' structural widths. -/
def retime : RunLayout :=
  { R with
    oFlag := fun i => R.oFlag i + (P.privatePrefix i + P.beforeFlag i)
    oErase := fun i => R.oErase i + P.privatePrefix (i + 1)
    slot := fun t => R.slot t + P.privatePrefix (completed R.sched t + 1) }

/-- Insert arbitrary private chunks at any cuts before a shared suffix.
The index counts the total inserted length. -/
inductive InsertBefore : ℕ → Record → Record → Prop where
  | start : InsertBefore 0 [] []
  | step {n : ℕ} {a b : Record} (h : InsertBefore n a b) (pub extra : Record) :
      InsertBefore (n + extra.length) (a ++ pub) (b ++ pub ++ extra)

end Shor.VE2.Native.Installed
