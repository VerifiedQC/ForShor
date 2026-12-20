import ForShor.Extensions.VE2.Windowed.RowGather
import ForShor.Extensions.VE2.FamilyLease

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
noncomputable section

def C := catStart 77 heap56
def charge := C + 31

def helperSlots : Set ℕ := {q | q < C ∨ C + 33 ≤ q ∧ q < C + 64}

variable (R : RunLayout) (extras : List ℕ)

def start : ℕ := (R.allQubits ++ extras).toFinset.sup id + 1
def paid : Reg := Reg.interval (start R extras) charge

-- Local catalyst addresses increase from the most significant port.
def place (q : ℕ) : ℕ :=
  if q < C then start R extras + q
  else if q < C + 33 then W1.Lookup.qAt R.cat (32 - (q - C))
  else start R extras + (q - 33)

def Clean (b : Model.qs.Basis) : Prop :=
  ∀ q ∈ (paid R extras).qubits, RegEncoding.bit q b = false

def controls : Wires := src (work R) (dcR R)
def targets : Wires := place R extras ∘ dst heap56
def gatherP : NProg := copies 144 (controls R) (targets R extras)

structure Active (x z : ℕ → Bool) (b : Model.qs.Basis) : Prop where
  control : ∀ j < 77, RegEncoding.bit (place R extras (xWire 77 heap56 j)) b = x j
  source : ∀ j < 77, RegEncoding.bit (place R extras (zWire 77 j)) b = z j
  clean : ∀ q, 77 ≤ q → q < heap56.next → RegEncoding.bit (place R extras q) b = false
  scratch : ∀ d < 31, RegEncoding.bit (place R extras (C + 33 + d)) b = false

end
end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
