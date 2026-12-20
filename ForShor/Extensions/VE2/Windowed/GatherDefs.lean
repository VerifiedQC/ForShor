import ForShor.Extensions.VE2.Windowed.Consumer
import ForShor.Extensions.VE2.InverseOps

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf.Rec56

noncomputable section

-- work and dcR map root bit significance to wires in the ordered lease.
abbrev Wires := ℕ → ℕ

def src (work dcR : Wires) (i : ℕ) : ℕ :=
  if i < 72 then work (1848 + i) else dcR (1848 + (i - 72))

def dst (H : Wired.Heap) (i : ℕ) : ℕ :=
  if i < 72 then xWire 77 H i else zWire 77 (i - 72)

def copies (n : ℕ) (c t : Wires) : NProg :=
  (List.range n).map fun i => NOp.cx (c i) (t i)

def gather (H : Wired.Heap) (work dcR : Wires) : NProg :=
  copies 144 (src work dcR) (dst H)

def operand (b : Model.qs.Basis) (root : Wires) (j : ℕ) : Bool :=
  if j < 72 then RegEncoding.bit (root (1848 + j)) b else false

structure Inputs (H : Wired.Heap) (work dcR : Wires) (b : Model.qs.Basis) : Prop where
  mono : 77 ≤ H.next
  distinct : ∀ i < 144, ∀ j < 144, src work dcR i = src work dcR j → i = j
  outside : ∀ i < 144, catStart 77 H + 64 ≤ src work dcR i
  control : ∀ j < 77, RegEncoding.bit (xWire 77 H j) b = false
  source : ∀ j < 77, RegEncoding.bit (zWire 77 j) b = false
  clean : ∀ q, 77 ≤ q → q < H.next → RegEncoding.bit q b = false
  scratch : ∀ d < 31, RegEncoding.bit (catStart 77 H + 33 + d) b = false

structure Layout (n : ℕ) (c t : Wires) (b : Model.qs.Basis) : Prop where
  uniqueTarget : ∀ i < n, ∀ j < n, t i = t j → i = j
  separate : ∀ i < n, ∀ j < n, c i ≠ t j
  zero : ∀ i < n, RegEncoding.bit (t i) b = false

def Frame (n : ℕ) (t : Wires) (b out : Model.qs.Basis) : Prop :=
  ∀ q, (∀ i < n, q ≠ t i) → RegEncoding.bit q out = RegEncoding.bit q b

structure Effect (n : ℕ) (c t : Wires) (b out : Model.qs.Basis) : Prop where
  read : ∀ i < n, RegEncoding.bit (t i) out = RegEncoding.bit (c i) b
  frame : Frame n t b out

end
end Shor.VE2.Native.GeneralLeaf.Rec56
