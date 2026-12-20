import ForShor.Extensions.VE2.Windowed.MultiplyExample
import ForShor.Extensions.VE2.D4Words

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.PTPMultiply.Signed
open D4.Interpolation

def extend (w : ℕ) (a : ℕ → ℕ) (i : ℕ) := a (min i (w-1))

def program (s y c : Reg) (f w : ℕ) (a b : ℕ → ℕ) : NProg :=
  accumulate s y c f (extend w a) (extend w b) (2*w) (2*w)

def residue (n : ℕ) (v : ℤ) := (v % 2^n).toNat

variable (qs : QSemantics) [RegEncoding qs.Basis]

structure Ready (s y c : Reg) (f w : ℕ) (a b : ℕ → ℕ) (x : qs.Basis) (v : Args) : Prop where
  work : Workspace qs s y c f x
  width : y.width = 2*w
  zero : RegEncoding.toNat y x = 0
  apart : ∀ i < w, ∀ j < w, Separated s y c f (a i) (b j)
  lhs : ∀ i < w, RegEncoding.bit (a i) x = bits v.x i
  rhs : ∀ i < w, RegEncoding.bit (b i) x = bits v.y i

def Produces [LowerGateClass qs] (s y c : Reg) (f w : ℕ) (a b : ℕ → ℕ)
    (x : qs.Basis) (p : ℤ) : Prop :=
  let z := RegEncoding.writeNat y (residue (2*w) p) x
  EncodeY.Runs qs (program s y c f w a b) x z ∧
  Workspace qs s y c f z ∧
  (∀ q ∉ y.qubits, RegEncoding.bit q z = RegEncoding.bit q x) ∧
  (∀ j < 2*w, RegEncoding.bit (gq y.qubits j) z = bits p j) ∧
  Leaf.sval (2*w) (fun j => RegEncoding.bit (gq y.qubits j) z) = p

end Shor.VE2.Native.PTPMultiply.Signed
