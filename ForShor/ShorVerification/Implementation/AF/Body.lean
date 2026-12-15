import ForShor.ShorVerification.Implementation.PhaseProduct.Statement
import ForShor.ShorVerification.Implementation.AF.Bits
import ForShor.ShorVerification.Implementation.AF.Node

/-!
# Ancilla-free phase products: the shaved body of a table at a node (D10)

`AF.body T φ x z` is the gate the ancilla-free lowering replaces `SignedPhaseProd φ x z` with when
the policy chooses `T` at the node: the node program `AF.nodeOps` on the operands' active qubits,
limb width `phaseLimbWidth x z T.k`, and point weights `cramerCoeffFromPtsWidth` at that width (the
same weights the growing lowering uses). `AF.cBody` is the controlled form.

`AF.shaveable T wx wz` is the dispatcher's test. It reads the operand widths and the table's rows
only, never `Reg.qubits`, so it stays kernel-decidable at 2048 qubits (B §6 R1): the limb width is
at least one and every point's row has a `±1` entry (always true for ForShor's points; checked, not
assumed). Where it fails the product keeps the naive leaf, which is quadratic but ancilla-free.
-/

namespace Shor
namespace AF

open Operations

/-- The interpolation weight of point `l` at the node's limb width (`0` past the last point). -/
def weight (T : ToomCookTable) (x z : ExtReg) (l : ℕ) : ℚ :=
  if h : l < q T.k then cramerCoeffFromPtsWidth T.k (phaseLimbWidth x z T.k) T.pts T.hpts ⟨l, h⟩
  else 0

/-- The shaved body's ops: the node program of `T` on `x`, `z`. -/
def bodyOps (T : ToomCookTable) (phi : Angle) (x z : ExtReg) : List Op :=
  nodeOps T.k T.pts (weight T x z) none phi x.active z.active (phaseLimbWidth x z T.k)

/-- The controlled shaved body's ops. -/
def cBodyOps (T : ToomCookTable) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) : List Op :=
  nodeOps T.k T.pts (weight T x z) (some ctrl) phi x.active z.active (phaseLimbWidth x z T.k)

/-- The shaved body of `SignedPhaseProd phi x z` under `T`. -/
def body (T : ToomCookTable) (phi : Angle) (x z : ExtReg) : Gate := opsGate (bodyOps T phi x z)

/-- The shaved body of `CSignedPhaseProd ctrl phi x z` under `T`. -/
def cBody (T : ToomCookTable) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) : Gate :=
  opsGate (cBodyOps T ctrl phi x z)

/-- The dispatcher's test: limb width at least one, and every point's row plans. -/
def shaveable (T : ToomCookTable) (wx wz : ℕ) : Bool :=
  decide (1 ≤ min (wx / T.k) (wz / T.k)) &&
    T.pts.all fun pt => (planRow (row T.k pt) (limbFlags T.k true)).isSome

/-- `AF.shaveable` as a proposition. -/
def Shaveable (T : ToomCookTable) (wx wz : ℕ) : Prop := shaveable T wx wz = true

instance (T : ToomCookTable) (wx wz : ℕ) : Decidable (Shaveable T wx wz) :=
  inferInstanceAs (Decidable (shaveable T wx wz = true))

end AF
end Shor
