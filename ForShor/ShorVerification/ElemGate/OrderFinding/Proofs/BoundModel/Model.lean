import ForShor.ShorVerification.Implementation.Shor.Statement
import ForShor.ShorVerification.Implementation.QFT.Statement
import ForShor.ShorVerification.Framework.Gatecount.PolicyModel

/-!
# The bound cost model

`BoundModel.shorGateCostModelFor nm` is a `LowGate` cost model that depends on no circuit for the arithmetic
gates: an addition is charged the ripple bound `9 w + 2`, a negation the bound of the method `nm`, and a shift
what a negation is charged. Every other gate is charged as in `Shor.shorGateCostModelFor`.

The files of this folder prove that the lowered order-finding circuit has `O(n ^ (2 + ε))` gates under this
model. Inside `Shor.BoundModel` the model carries the name `shorGateCostModelFor`.
-/

universe u

namespace Shor.BoundModel
open Operations

/-- The bound cost model under a negation method. -/
def shorGateCostModelFor (nm : NegationMethod) : LowGateCostModel where
  shiftL r _ := negateGateBoundFor nm r
  shiftR r _ := negateGateBoundFor nm r
  negate r := negateGateBoundFor nm r
  addScaled dst _ _ _ := rippleAdderGateBound (ExtReg.width dst)
  zeroExtend _ _ := 0
  signExtend _ n := n
  zeroDealloc _ _ := 0
  signDealloc _ n := n
  radixReverse := radixReverseGateCount

/-- The bound cost model at the default negation method. -/
def shorGateCostModel : LowGateCostModel := shorGateCostModelFor .oneQubit


end Shor.BoundModel
