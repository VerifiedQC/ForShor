import ForShor.Extensions.VE2.LoweredWindow
import ForShor.Extensions.VE2.Proofs.Grad
import ForShor.Extensions.VE2.Proofs.GradQFT

/-! The D8(f) exact reference and the limit of the D5 scalar hypothesis.
`NOp.rot` is interpreted by an exact Phase, not a synthesized matrix. -/

open Shor Shor.W1 Shor.VE2.Grad

namespace Shor.VE2.Native.Words

theorem prep_angle {w i : ℕ} (hi : i < w) :
    rotAngle (w - i) true = -(2 ^ (i + 1) : ℚ) / 2 ^ w := by
  change (-2 : ℚ) / 2 ^ (w - i) = _
  rw [show (2 : ℚ) ^ w = 2 ^ i * 2 ^ (w - i) by rw [← pow_add, Nat.add_sub_of_le hi.le], pow_succ]
  field_simp

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

private theorem coh_append (p p' : NProg) (φ : qs.State) :
    LowerGateClass.evalL (NProg.coh (p ++ p')) φ =
      LowerGateClass.evalL p'.coh (LowerGateClass.evalL p.coh φ) := by
  induction p generalizing φ with
  | nil => simp [NProg.coh, LowerGateClass.evalL_id]
  | cons o p ih => simp only [List.cons_append, NProg.coh, LowerGateClass.evalL_seq, ih]

private def prepPrefix (B : Reg) (j : ℕ) : NProg :=
  (List.range j).flatMap fun i =>
    [NOp.h (Lookup.qAt B i), NOp.rot (Lookup.qAt B i) (B.width - i) true]

private theorem eval_prefix (B : Reg) (j : ℕ) (hj : j ≤ B.width) (φ : qs.State) :
    LowerGateClass.evalL (prepPrefix B j).coh φ = LowerGateClass.evalL (sf_pre B j) φ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [sf_pre_succ, LowerGateClass.evalL_seq, ← ih (by omega)]
    unfold prepPrefix
    rw [List.range_succ, List.flatMap_append, coh_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, NProg.coh, NOp.coh,
      LowerGateClass.evalL_seq, LowerGateClass.evalL_id, prep_angle (show j < B.width from hj), sf_step]

/-- Exact native preparation agrees on *all* inputs, including its global phase. -/
theorem prep_exact (R : RunLayout) (φ : qs.State) :
    LowerGateClass.evalL R.run.prep.coh φ = LowerGateClass.evalL (prepGrad R.cat) φ :=
  eval_prefix R.cat R.cat.width le_rfl φ

theorem prep_clean (R : RunLayout) (b : qs.Basis) (hb : RegEncoding.toNat R.cat b = 0) :
    LowerGateClass.evalL R.run.prep.coh (qs.ket b) = gradState R.cat b :=
  (prep_exact R _).trans (Reference.ve_p8_prep qs R.cat b hb)

theorem prep_measured [MeasureClass qs] (R : RunLayout) (ψ : MState qs) (r : Record) :
    R.run.prep.toX.eval ψ r = LowerGateClass.evalL (prepGrad R.cat) (ψ r) := by
  rw [← prep_exact R]
  change (prepPrefix R.cat R.cat.width).toX.eval ψ r =
    LowerGateClass.evalL (prepPrefix R.cat R.cat.width).coh (ψ r)
  unfold prepPrefix
  induction List.range R.cat.width generalizing ψ with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, NProg.toX, NProg.coh,
      MLowGateX.eval, LowerGateClass.evalL_seq, ih, NOp.toX, NOp.coh]

/-- XZXZ = −I. No synthesized rotations or ancillary qubits are required. -/
def minusId (q : ℕ) : LowGate :=
  LowGate.X q ;; LowGate.Phase q 1 ;; LowGate.X q ;; LowGate.Phase q 1

theorem eval_minusId (q : ℕ) (φ : qs.State) :
    LowerGateClass.evalL (minusId q) φ = -φ := by
  refine GradQFT.sf_ext_of_ket (qs := qs) (LowerGateClass.evalL (minusId q)) (fun x => -x)
    (LowerGateClass.evalL_add _) (LowerGateClass.evalL_smul _) (fun _ _ => neg_add _ _)
    (fun _ _ => (smul_neg _ _).symm) ?_ φ
  intro b
  have eval_neg (G : LowGate) (ψ : qs.State) : LowerGateClass.evalL G (-ψ) = -LowerGateClass.evalL G ψ := by
    simpa using LowerGateClass.evalL_smul G (-1 : ℂ) ψ
  cases hb : RegEncoding.bit q b <;>
    simp [minusId, LowerGateClass.evalL_seq, evalL_X_flip, evalL_Phase_ket', Angle.toReal,
      eval_neg, flipB_flipB, hb, Complex.exp_pi_mul_I]

private theorem prep_norm (B : Reg) (φ : qs.State) :
    ‖LowerGateClass.evalL (prepGrad B) φ‖ = ‖φ‖ := by
  have frag (j : ℕ) : sf_IsoFrag (sf_pre B j) := by
    induction j with
    | zero => exact .id
    | succ j ih => rw [sf_pre_succ]; exact .seq ih (.seq (.h _) (.phase _ _))
  exact sf_norm_evalL_IsoFrag (frag B.width) φ

/-- A zero projective error and both scalar H_syn bounds (take both charges zero)
are consistent with maximal ket error, even on a clean input and for an isometry.
This is a countermodel to an implication, not a claim about IF's particular matrices. -/
theorem scalar_gap (B : Reg) (b : qs.Basis) (hb : RegEncoding.toNat B b = 0) :
    (0 : ℝ) ≤ 1.26e-8 ∧ (0 : ℝ) ≤ 8.6e-12 ∧
    ∃ L : LowGate, (∀ φ : qs.State, ‖LowerGateClass.evalL L φ‖ = ‖φ‖) ∧
      (∀ φ : qs.State, (-1 : ℂ) • LowerGateClass.evalL L φ = LowerGateClass.evalL (prepGrad B) φ) ∧
      ‖LowerGateClass.evalL L (qs.ket b) - LowerGateClass.evalL (prepGrad B) (qs.ket b)‖ = 2 ∧
      ¬ ‖LowerGateClass.evalL L (qs.ket b) - gradState B b‖ ≤ 8.6e-12 := by
  refine ⟨by norm_num, by norm_num, prepGrad B ;; minusId (Lookup.qAt B 0), ?_, ?_, ?_⟩
  · intro φ; rw [LowerGateClass.evalL_seq, eval_minusId, norm_neg, prep_norm]
  · intro φ; rw [LowerGateClass.evalL_seq, eval_minusId, neg_one_smul, neg_neg]
  · rw [LowerGateClass.evalL_seq, eval_minusId, ← Reference.ve_p8_prep qs B b hb]
    have h (x : qs.State) : -x - x = -((2 : ℂ) • x) := by rw [two_smul]; abel
    rw [h, norm_neg, norm_smul, prep_norm, ket_norm_one]
    norm_num

end Shor.VE2.Native.Words

#print axioms Shor.VE2.Native.Words.prep_exact
#print axioms Shor.VE2.Native.Words.prep_clean
#print axioms Shor.VE2.Native.Words.prep_measured
#print axioms Shor.VE2.Native.Words.scalar_gap
