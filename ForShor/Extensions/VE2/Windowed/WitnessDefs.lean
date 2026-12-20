import ForShor.Extensions.VE2.Windowed.Action56
import ForShor.Extensions.VE2.M1InstalledMass

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease

def witnessBits (R : RunLayout) (seed b : Model.qs.Basis) : Prop :=
  ∀ q, RegEncoding.bit q b =
    if q = controls R 0 ∨ q = controls R 72 then true
    else if q ∈ R.cat.qubits then RegEncoding.bit q seed else false

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
