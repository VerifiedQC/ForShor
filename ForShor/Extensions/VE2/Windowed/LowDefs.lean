import ForShor.Extensions.VE2.Windowed.LeaseMap
import ForShor.Extensions.VE2.FirstRow

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.PTPMultiply.Low
open D4 D4.Interpolation
noncomputable section

variable {η : ℝ}

def reserved (s : Setup η) (extra : List ℕ) := RunLayout.privateWires s ++ extra
def base (R : RunLayout) (s : Setup η) (extra : List ℕ) :=
  GeneralLeaf.Rec56.Dynamic.Lease.start R (reserved s extra)

def paid (a : ℕ) := Reg.interval a 1962
def y (a : ℕ) := GradQFT.revReg (Reg.interval a 654)
def load (a : ℕ) := Reg.interval (a + 654) 654
def carry (a : ℕ) := Reg.interval (a + 1308) 653
def flag (a : ℕ) := a + 1961
def Clean (a : ℕ) (b : Model.qs.Basis) :=
  ∀ q ∈ (paid a).qubits, RegEncoding.bit q b = false

-- false = U1; true = U5. Both low limbs start at offset zero.
def lhs (R : RunLayout) (five : Bool) := gq (if five then R.dc else R.data.qubits)
def rhs (R : RunLayout) (five : Bool) := gq (if five then R.L5 else R.L1)
def prog (R : RunLayout) (five : Bool) (a : ℕ) :=
  accumulate (load a) (y a) (carry a) (flag a) (lhs R five) (rhs R five) 301 301
def args (s : Setup η) (five : Bool) (b : Model.qs.Basis) : Receipt.Triple :=
  if five then RunLayout.read5 s b else RunLayout.read1 s b
def product (v : Receipt.Triple) := (v.1 % 2^301) * (v.2.1 % 2^301)
def rows (five : Bool) :=
  if five then Tree.rows true 3 tree5 Receipt.u5 else Tree.rows true 3 tree1 Receipt.u1

end
end Shor.VE2.Native.PTPMultiply.Low
