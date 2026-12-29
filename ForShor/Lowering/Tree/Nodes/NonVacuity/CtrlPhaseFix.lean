import ForShor.Lowering.Tree.NonVacuity
import ForShor.Lowering.Tree.Nodes.CtrlPhaseFix
import ForShor.ShorVerification.Model.Standard.LowGates

/-!
# Concrete witnesses for the controlled leaf's phase fix

Nothing here leaves a semantics or a cost environment free: the semantics is the
library's standard model `Shor.Model.qs` and the cost environment is
`ForShor.Lowering.Tree.NonVacuity.NV.E0`.

The witness is the smallest leaf that exhibits the claim: the leaf whose
control-one branch is the identity times `e^{-iπ/2}`, i.e. `Phase c (-1/2)`
itself. Its target is the identity, so `ctrl_minus_i_then_s_eq_ctrl` says the
leaf followed by `S` is the identity on every basis state, which is checked
here, and `s_adj_ne_ctrl` says the same leaf followed by `S†` is `-1` times it,
which is the negative control.

This module imports the standard model, so it is a root of its own, outside the
closure of `ForShor.Lowering.Tree`.
-/

namespace ForShor.Lowering.Tree.NonVacuityCtrlPhase

open Shor

/-- The leaf: the identity on the control-zero branch, `-i` on the control-one
branch. -/
def leaf : LowGate := sFixAdj 0

/-- The target the fix must restore: the identity. -/
def target : LowGate := LowGate.id

/-- A basis state with the control set. -/
def bOne : Model.ModelBasis := fun _ => true

/-- A basis state with the control clear. -/
def bZero : Model.ModelBasis := fun _ => false

theorem bit_bOne : RegEncoding.bit 0 bOne = true := rfl

theorem bit_bZero : RegEncoding.bit 0 bZero = false := rfl

/-- The control-zero hypothesis holds of the witness. -/
theorem nv_zero : CtrlZeroTrivial 0 leaf target Model.qs := by
  intro b hb
  refine ⟨?_, LowerGateClass.evalL_id _⟩
  show LowerGateClass.evalL (LowGate.Phase 0 (-1 / 2)) (Model.qs.ket b) = _
  rw [LowerGateClass.evalL_Phase_ket, if_neg (by simp [hb])]

/-- The control-one hypothesis holds of the witness. -/
theorem nv_one : CtrlOneMinusI 0 leaf target Model.qs := by
  intro b hb
  refine ⟨1, b, hb, ?_, ?_⟩
  · unfold target; rw [LowerGateClass.evalL_id, one_smul]
  · rw [show leaf = sFixAdj 0 from rfl, evalL_sFixAdj_ket_true 0 b hb, mul_one]

/-- **The fix works, at a ground instance**: the leaf followed by `S` is the
identity on every basis state. -/
theorem nv_fix_eq_ctrl (b : Model.ModelBasis) :
    LowerGateClass.evalL (qs := Model.qs) (leaf ;; sFix 0) (Model.qs.ket b) = Model.qs.ket b := by
  have h := ctrl_minus_i_then_s_eq_ctrl (qs := Model.qs) 0 leaf target nv_zero nv_one b
  rwa [show LowerGateClass.evalL (qs := Model.qs) target (Model.qs.ket b) = Model.qs.ket b from
    LowerGateClass.evalL_id _] at h

/-- **The negative control, at a ground instance**: `S†` does not cancel `-i`.
On a basis state with the control set, the leaf followed by `S†` is `-1` times
the target's image, so it is not the controlled target. -/
theorem nv_s_adj_ne :
    LowerGateClass.evalL (qs := Model.qs) (leaf ;; sFixAdj 0) (Model.qs.ket bOne)
      ≠ LowerGateClass.evalL (qs := Model.qs) target (Model.qs.ket bOne) := by
  refine s_adj_ne_ctrl (qs := Model.qs) 0 leaf target nv_one bOne bit_bOne ?_
  unfold target; rw [LowerGateClass.evalL_id]
  exact Model.qs.ket_ne_zero bOne

/-! ## The fix is free, at ground widths

`NV.E0` prices every rotation at zero, which is the honest price of a Clifford
phase; the peak is checked at the two ends of the release's width range and at
`n = 2048`.
-/

/-- No T under `E0`. -/
theorem nv_tExact_zero :
    NonVacuity.NV.E0.tOfToffoli
          * (toffoliCount NonVacuity.NV.E0.negation (.unitary (sFix 0)) : ℚ)
        + ((rotationAnglesM (.unitary (sFix 0))).map NonVacuity.NV.E0.tOfAngle).sum = 0 :=
  sFix_tExact_zero NonVacuity.NV.E0 0 rfl

/-- No qubit, at `n = 128`. -/
theorem nv_peak_128 :
    MLowGate.peakQubitsFor NonVacuity.NV.E0.negation
        (.seq (.unitary .id) (.unitary (sFix 0))) (Finset.range 128)
      = MLowGate.peakQubitsFor NonVacuity.NV.E0.negation (.unitary .id) (Finset.range 128) :=
  sFix_peak_eq _ 0 (.unitary .id) (Finset.range 128)
    (by show (0 : ℕ) ∈ Finset.range 128; simp)

/-- No qubit, at `n = 2048`. -/
theorem nv_peak_2048 :
    MLowGate.peakQubitsFor NonVacuity.NV.E0.negation
        (.seq (.unitary .id) (.unitary (sFix 0))) (Finset.range 2048)
      = MLowGate.peakQubitsFor NonVacuity.NV.E0.negation (.unitary .id) (Finset.range 2048) :=
  sFix_peak_eq _ 0 (.unitary .id) (Finset.range 2048)
    (by show (0 : ℕ) ∈ Finset.range 2048; simp)

/-- No qubit, at `n = 16384`. -/
theorem nv_peak_16384 :
    MLowGate.peakQubitsFor NonVacuity.NV.E0.negation
        (.seq (.unitary .id) (.unitary (sFix 0))) (Finset.range 16384)
      = MLowGate.peakQubitsFor NonVacuity.NV.E0.negation (.unitary .id) (Finset.range 16384) :=
  sFix_peak_eq _ 0 (.unitary .id) (Finset.range 16384)
    (by show (0 : ℕ) ∈ Finset.range 16384; simp)

end ForShor.Lowering.Tree.NonVacuityCtrlPhase
