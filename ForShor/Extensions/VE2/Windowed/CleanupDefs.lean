import ForShor.Extensions.VE2.Windowed.PaidGather

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease

def onlyCat (R : RunLayout) (b u : Model.qs.Basis) : Prop :=
  ∀ q, q ∉ R.cat.qubits → RegEncoding.bit q u = RegEncoding.bit q b

structure CatBranch (R : RunLayout) (b t b' t' : Model.qs.Basis) : Prop where
  base : onlyCat R b b'
  gathered : onlyCat R t t'
  agree : ∀ q ∈ R.cat.qubits, RegEncoding.bit q t' = RegEncoding.bit q b'

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
