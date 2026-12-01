import ForShor.ShorVerification.ElemGate.Program.Proofs.Branches

/-!
# Lemmas on probabilities

`norm_sq_measProj_qubitReg`: measuring one qubit splits the squared norm of a state between the two outcomes.
`sum_prob_seqBranches`: sequencing with branches that keep the squared norm keeps the total probability.
-/

namespace Shor

variable {qs : QSemantics} [RegEncoding qs.Basis] [ElemGateClass qs] [MeasureClass qs]

omit [ElemGateClass qs] in
/-- Measuring one qubit splits the squared norm of a state between the two outcomes. -/
theorem norm_sq_measProj_qubitReg (q : ℕ) (ψ : qs.State) :
    ‖MeasureClass.measProj (qs := qs) (qubitReg q) 0 ψ‖ ^ 2 +
      ‖MeasureClass.measProj (qs := qs) (qubitReg q) 1 ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hsum := MeasureClass.measProj_complete (qs := qs) (qubitReg q) ψ
  rw [Fin.sum_univ_eq_sum_range (fun o => MeasureClass.measProj (qs := qs) (qubitReg q) o ψ)] at hsum
  rw [show 2 ^ regSize (qubitReg q) = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have horth : inner ℂ (MeasureClass.measProj (qs := qs) (qubitReg q) 0 ψ)
      (MeasureClass.measProj (qs := qs) (qubitReg q) 1 ψ) = 0 := by
    rw [MeasureClass.measProj_selfAdjoint, MeasureClass.measProj_orthogonal _ 0 1 _ (by norm_num), inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hsum] at h
  rw [sq, sq, sq, h]

omit [RegEncoding qs.Basis] [ElemGateClass qs] [MeasureClass qs] in
/-- The probabilities of the sequenced branches add up to those of the first branches, when the branches `K` gives
from every store keep the squared norm of every state. -/
theorem sum_prob_seqBranches (L : List (Branch qs)) (K : Store → List (Branch qs))
    (hK : ∀ σ φ, ((K σ).map fun b => b.prob φ).sum = ‖φ‖ ^ 2) (ψ : qs.State) :
    ((seqBranches qs L K).map fun b => b.prob ψ).sum = (L.map fun a => a.prob ψ).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [seqBranches_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, List.map_map]
    exact congrArg (· + _) (hK a.store (a.op ψ))

end Shor
