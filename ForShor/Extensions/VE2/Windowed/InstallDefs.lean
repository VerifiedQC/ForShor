import ForShor.Extensions.VE2.Windowed.U2Context
import ForShor.Extensions.VE2.Windowed.ExactCertificate
import ForShor.Extensions.VE2.Windowed.Action56

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
open Shor.VE2.Native.Installed
open Borrowed Leaf NativeBody BasisTrace

structure Parts56 where
  u1 : ℕ → NProg
  u5 : ℕ → NProg
  before : ℕ → NProg
  after : ℕ → NProg
  extras : ℕ → List ℕ

noncomputable def Parts56.install (d : Parts56) (R : RunLayout) : Installed where
  u1 := d.u1
  u2 := fun i => d.before i ++ physical56 R (d.extras i) ++ d.after i
  u5 := d.u5

structure Context56 (d : Parts56) (R : RunLayout) {η : ℝ} (S : ℕ → Setup η)
    (i : ℕ) (r : Record) where
  n : ℕ
  a : ℕ → ℂ
  b : ℕ → Model.qs.Basis
  positive : 0 < n
  enter : MeasuredAction (d.before i) (exactRefAt R i 4 r)
    (∑ j ∈ Finset.range n, a j • Model.qs.ket (b j))
  clean : ∀ j < n, Clean R (d.extras i) (b j)
  leave : MeasuredAction (d.after i)
    (∑ j ∈ Finset.range n, a j •
      (let v := RunLayout.read2 (S i) (b j)
       let x := padded v.1
       let z := padded v.2
       let k := RegEncoding.toNat R.cat (b j)
       phase56 x z k • shiftedKet R (b j) (output56 x z k)))
    (LowerGateClass.evalL (qs := Model.qs) (R.site2 i) (exactRefAt R i 4 r))

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
