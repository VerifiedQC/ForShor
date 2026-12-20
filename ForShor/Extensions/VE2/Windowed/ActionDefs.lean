import ForShor.Extensions.VE2.Windowed.HeapTrace
import ForShor.Extensions.VE2.Windowed.Endpoint

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
open Borrowed Leaf NativeBody
noncomputable section

def gathered56 (R : RunLayout) (extras : List ℕ) (b : Model.qs.Basis) :=
  pullback R extras (sf_runB (gatherP R extras) b)

def localK56 (q : Model.qs.Basis) := RegEncoding.toNat (cat 77 heap56) q

def output56 (x z : ℕ → Bool) (k : ℕ) :=
  let Y := encY Leaf.rec56.τ 77 117 z
  Fused60.shiftLow30 (shiftAmount 77 117 Y x) k

def phase56 (x z : ℕ → Bool) (k : ℕ) :=
  let Y := encY Leaf.rec56.τ 77 117 z
  let L := k % 2 ^ 30
  bodyFactor 77 117 Y L x

end
end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
