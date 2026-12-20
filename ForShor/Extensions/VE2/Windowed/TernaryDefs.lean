import ForShor.Extensions.VE2.Windowed.LowProduct
import ForShor.Extensions.VE2.Windowed.RecoverySites

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.Ternary
open PTPMultiply GeneralLeaf GeneralLeaf.Rec56.Dynamic.Lease Installed
open D4 D4.Interpolation Borrowed Leaf NativeBody
noncomputable section

structure Parts where
  before : ℕ → NProg
  after : ℕ → NProg
  extras : ℕ → List ℕ
  inner : ℕ → Bool → ℕ → NProg
  siblings : ℕ → Bool → NProg

variable (p : Parts) (R : RunLayout) {η : ℝ} (S : ℕ → Setup η) (i : ℕ) (f : Bool)

def addr := Low.base R (S i) (p.extras i)
def mul := Low.prog R f (addr p R S i)
def mid := p.inner i f (addr p R S i)
def block := mul p R S i f ++ mid p R S i f ++ NProg.adj (mul p R S i f)
def full := block p R S i f ++ p.siblings i f
def parts56 : Parts56 where
  before := p.before
  after := p.after
  extras := p.extras
  u1 j := full p R S j false
  u5 j := full p R S j true

variable (b : Model.qs.Basis)

def effect :=
  let v := Low.args (S i) f b
  let x := bits ((v.2.2 : ℤ) % 2^301)
  let z := bits (Low.product v : ℤ)
  let Y := encY (if f then Leaf.rec100 else Leaf.rec0).τ 654 370 z
  let k := RegEncoding.toNat R.cat b
  (bodyFactor 327 370 Y (k % 2^30) x, Fused60.shiftLow30 (shiftAmount 327 370 Y x) k)

def shifted := RegEncoding.writeNat R.cat (effect R S i f b).2 b
def target := (effect R S i f b).1 • Model.qs.ket (shifted R S i f b)
def Middle : Prop :=
  let loadY := RegEncoding.writeNat (Low.y (addr p R S i)) (Low.product (Low.args (S i) f b))
  MeasuredAction (mid p R S i f) (Model.qs.ket (loadY b))
    ((effect R S i f b).1 • Model.qs.ket (loadY (shifted R S i f b)))

def input := exactRefAt R i (if f then 9 else 1)
def site := if f then R.site5 i else R.site1 i

structure Context (r : Record) where
  n : ℕ
  a : ℕ → ℂ
  basis : ℕ → Model.qs.Basis
  pos : 0 < n
  expand : input R i f r = ∑ j ∈ Finset.range n, a j • Model.qs.ket (basis j)
  clean : ∀ j < n, Low.Clean (addr p R S i) (basis j)
  act : ∀ j < n, Middle p R S i f (basis j)
  leave : MeasuredAction (p.siblings i f)
    (∑ j ∈ Finset.range n, a j • target R S i f (basis j))
    (LowerGateClass.evalL (qs := Model.qs) (site R i f) (input R i f r))

end
end Shor.VE2.Native.Ternary
