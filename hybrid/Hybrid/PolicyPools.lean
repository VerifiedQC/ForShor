import Hybrid.Retained
import Hybrid.LowererFacts

namespace Hybrid
open Shor

/-- Two fixed clean pools that serve every policy phase product of the core: `X` supplies the left
operand's workspace (`ws.xReserve`) and `Z` the right operand's (`ws.zReserve`). -/
structure PolicyPools where
  X : Reg
  Z : Reg
  disjoint : Shor.Disjoint X Z

/-- Basis states on which both pools are zero. -/
def PolicyPools.code (pl : PolicyPools) : Model.ModelBasis → Prop :=
  fun b => ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, b q = false

end Hybrid
