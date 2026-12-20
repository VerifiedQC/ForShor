import ForShor.Extensions.VE2.EncodeY

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.PTPMultiply

/-- Compute the pair predicate, use it once, then return the flag clean. -/
def pair (s y c : Reg) (f a b i j : ℕ) : NProg :=
  [NOp.and a b f true true] ++
    EncodeY.step s y c f (2 ^ (i + j) % 2 ^ y.width) ++
    [NOp.andAdj a b f true true]

/-- Input maps give physical wires in local LSB order, including any prior
shift. Only the local indices contribute to the arithmetic exponent. -/
def accumulate (s y c : Reg) (f : ℕ) (left right : ℕ → ℕ) (m n : ℕ) : NProg :=
  (List.range m).flatMap fun i =>
    (List.range n).flatMap fun j => pair s y c f (left i) (right j) i j

end Shor.VE2.Native.PTPMultiply
