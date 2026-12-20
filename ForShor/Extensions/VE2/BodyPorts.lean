import ForShor.Extensions.VE2.RippleChecks
import ForShor.Extensions.VE2.PhaseChecks

/- Readout and frame contracts for the original 258-port fused body. -/
open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.NativeBody

open BasisTrace Borrowed Leaf
open scoped Classical

variable {B : Type*} [RegEncoding B]

def Distinct (q : ℕ → ℕ) : Prop :=
  ∀ j < 258, ∀ k < 258, q j = q k → j = k

def Clear (q : ℕ → ℕ) (s : B) : Prop :=
  ∀ d < 30, RegEncoding.bit (q (228 + d)) s = false

structure Reads (q : ℕ → ℕ) (x : ℕ → Bool) (Y : ℕ) (s : B) : Prop where
  control : ∀ i < 77, RegEncoding.bit (q (76 - i)) s = x i
  heap : ∀ j < 117, RegEncoding.bit (q (77 + j)) s = Y.testBit (116 - j)
  extension : RegEncoding.bit (q 227) s = false
  clear : Clear q s

structure Low (q : ℕ → ℕ) (s : B) (L : ℕ) : Prop where
  bound : L < 2 ^ 30
  bits : ∀ d < 30, RegEncoding.bit (q (226 - d)) s = L.testBit d

def Frame (q : ℕ → ℕ) (s t : B) : Prop :=
  ∀ r, (∀ d < 30, r ≠ q (226 - d)) → RegEncoding.bit r t = RegEncoding.bit r s

abbrev cells (q : ℕ → ℕ) (i : ℕ) :=
  RippleLaw.port q i 0 :: RippleLaw.rest q i

def Hit (q : ℕ → ℕ) (i r : ℕ) : Prop :=
  (∃ d < 32, r = q (108 + i - d)) ∨ r = q 227 ∨ r = q (109 + i)

def Masked (q : ℕ → ℕ) (i : ℕ) (m : Bool) (s u : B) : Prop :=
  ∀ r, RegEncoding.bit r u = if Hit q i r then RegEncoding.bit r s ^^ m
    else RegEncoding.bit r s

def digit (h : RippleLaw.High) (s : B) : ℕ :=
  (RegEncoding.bit h.h30 s).toNat + 2 * (RegEncoding.bit h.h31 s).toNat +
    4 * (RegEncoding.bit h.h32 s).toNat

end Shor.VE2.Native.NativeBody
