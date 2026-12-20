import ForShor.Extensions.VE2.Windowed.MapTrace
import ForShor.Extensions.VE2.Windowed.MeasuredPhysical

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease

noncomputable def pullback (R : RunLayout) (extras : List ℕ) (t : Model.qs.Basis) :
    Model.qs.Basis := fun q => RegEncoding.bit (place R extras q) t

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
