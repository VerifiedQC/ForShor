import ForShor.ShorVerification.Framework.PrimitiveSynthesis
import ForShor.ShorVerification.Framework.PhaseLeaf
import ForShor.ShorVerification.Submission.Audit

/-!
# The PhaseTripleProduct policy's leaf rules

A PhaseTripleProduct policy may declare `submittedPhaseLeaf`, but only a `rotations` leaf: it names the rotation
method of the leaf phases of the policy's run, and prints as `submitted_phase_leaf` through the same
`PhaseLeaf.attestWith` the PhaseProduct document uses. A `uniform` or `cma` leaf is a PhaseProduct construction (a
catalytic step), so it stays refused here. The two rules are in their own module so that
[`PTPPolicyCheck.lean`](PTPPolicyCheck.lean) does not import `OptIn.lean` and its build closure stays the one it had.
They are properties of the declarations alone.
-/

namespace Shor.OptIn

/-- `R:leaf-ptp`. The leaf a PhaseTripleProduct policy may declare: the default, or a `rotations` leaf with a
synthesis method. A `uniform` or `cma` leaf is refused. -/
def ptpLeafForm (l : _root_.Shor.PhaseLeaf) : Bool := l.isDefault || l.rotationMethod?.isSome

/-- `R:leaf-twice` on a PhaseTripleProduct policy: a non-default `submittedPrimitive` and a declared leaf choose the
leaf of the run twice (the explicit default leaf is omission). -/
def ptpLeafTwice (p : _root_.Shor.PrimitiveSynthesis) (l : _root_.Shor.PhaseLeaf) : Bool :=
  p == .rossSelinger || l.isDefault

/-- No leaf declaration, or the default one, is accepted: a policy that declares no leaf is decided as before. -/
theorem ptpLeafForm_default : ptpLeafForm _root_.Shor.PhaseLeaf.defaultLeaf = true := by decide

theorem ptpLeafForm_rotations (m : _root_.Shor.RotationBackend) :
    ptpLeafForm (.rotations m) = true := by
  cases m <;> decide

theorem ptpLeafForm_uniform : ptpLeafForm .uniform = false := by decide

/-- The signed-product leaf is a PhaseProduct construction, so a PhaseTripleProduct policy cannot declare it. -/
theorem ptpLeafForm_signedProduct : ptpLeafForm .signedProduct = false := rfl

theorem ptpLeafForm_cma (c : _root_.Shor.ErrorCeiling) (k : Option Nat) (r : _root_.Shor.RotationBackend) :
    ptpLeafForm (.cma c k r) = false := rfl

theorem ptpLeafTwice_default (p : _root_.Shor.PrimitiveSynthesis) :
    ptpLeafTwice p _root_.Shor.PhaseLeaf.defaultLeaf = true := by
  simp [ptpLeafTwice, _root_.Shor.PhaseLeaf.defaultLeaf, _root_.Shor.PhaseLeaf.isDefault]

#assert_axioms _root_.Shor.OptIn.ptpLeafForm_default
#assert_axioms _root_.Shor.OptIn.ptpLeafForm_rotations
#assert_axioms _root_.Shor.OptIn.ptpLeafForm_uniform
#assert_axioms _root_.Shor.OptIn.ptpLeafForm_cma
#assert_axioms _root_.Shor.OptIn.ptpLeafForm_signedProduct
#assert_axioms _root_.Shor.OptIn.ptpLeafTwice_default

open Lean Elab Tactic in
elab "ptp_leaf_form_check" : tactic => _root_.Shor.kernelOrRefuse
  s!"{_root_.Shor.PhaseLeaf.declaration} is refused on a PhaseTripleProduct policy (Shor.OptIn.ptpLeafForm, R:leaf-ptp): only a rotations leaf is a PhaseTripleProduct option, because it names the rotation method of the leaf phases (rossSelinger, direct, fallback or mixedFallback). A uniform, cma or signedProduct leaf is a PhaseProduct construction, priced on the PhaseProduct and full order-finding boards. Declare `.rotations <method>`, or remove {_root_.Shor.PhaseLeaf.declaration}."

open Lean Elab Tactic in
elab "ptp_leaf_twice_check" : tactic => _root_.Shor.kernelOrRefuse
  s!"submittedPrimitive and {_root_.Shor.PhaseLeaf.declaration} are both set on a PhaseTripleProduct policy (Shor.OptIn.ptpLeafTwice, R:leaf-twice): each chooses the leaf of the run. Keep one of them."

end Shor.OptIn
