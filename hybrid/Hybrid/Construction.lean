import Hybrid.Layout
import Hybrid.SplitTransfer
import Hybrid.QuantumSandwich

namespace Hybrid

open Shor

def streamBody (middle : Middle) (l : Layout) (M : Nat) : LowGate :=
  splitTransferWithHigh middle (-(M : ℤ)) l.lowWork l.highWork l.accum

/-- Read the helper into the flag only when the original data top bit is zero. -/
def maskedCopy (l : Layout) : LowGate :=
  .X l.top ;; .Toffoli l.top l.helper l.flag ;; .X l.top

/-- One exact computed body and its actual adjoint, separated by a masked copy. -/
def streamedComparator (middle : Middle) (l : Layout) (M : Nat) : LowGate :=
  maskedCopy l ;; computeCopyUncompute (streamBody middle l M) (maskedCopy l)

/-- Numerical compatibility of the physical split with the original modulus. -/
structure StreamAdmission (l : Layout) (N M : Nat) : Prop where
  positive : 0 < M
  odd : Odd (M : ℤ)
  split : N = M * ASize l.highWork
  fits : N < ASize l.data

end Hybrid

