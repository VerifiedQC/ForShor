import Hybrid.FourierTranslate

namespace Hybrid

open Shor

def computeCopyUncompute (compute copy : LowGate) : LowGate :=
  compute ;; copy ;; compute.adj

/-- Covariance on the actual reached state suffices for exact
compute-copy-uncompute, including on coherent superpositions. -/
theorem computeCopyUncompute_eval (qs : QSemantics)
    [RegEncoding qs.Basis] [LowerGateClass qs]
    (compute copy : LowGate) (input output : qs.State)
    (covariance : LowerGateClass.evalL (qs := qs) copy
      (LowerGateClass.evalL (qs := qs) compute input) =
      LowerGateClass.evalL (qs := qs) compute output) :
    LowerGateClass.evalL (qs := qs) (computeCopyUncompute compute copy) input = output := by
  rw [computeCopyUncompute, LowerGateClass.evalL_seq, LowerGateClass.evalL_seq,
    covariance, LowerGateClass.evalL_adj_apply]

theorem computeCopyUncompute_basis (qs : QSemantics)
    [RegEncoding qs.Basis] [LowerGateClass qs]
    (compute copy : LowGate) (b out : qs.Basis)
    (covariance : LowerGateClass.evalL (qs := qs) copy
      (LowerGateClass.evalL (qs := qs) compute (qs.ket b)) =
      LowerGateClass.evalL (qs := qs) compute (qs.ket out)) :
    LowerGateClass.evalL (qs := qs) (computeCopyUncompute compute copy) (qs.ket b) = qs.ket out := computeCopyUncompute_eval qs compute copy _ _ covariance

/-- The prefix copy may alter the flag before compute. An explicit commuting
square at the reached basis states determines the full output ket. -/
theorem doubleCopy_basis (qs : QSemantics)
    [RegEncoding qs.Basis] [LowerGateClass qs]
    (copy compute : LowGate) (C P : qs.Basis → qs.Basis) (b out : qs.Basis)
    (copyKet : ∀ s, LowerGateClass.evalL (qs := qs) copy (qs.ket s) = qs.ket (C s))
    (computeIn : LowerGateClass.evalL (qs := qs) compute (qs.ket (C b)) = qs.ket (P (C b)))
    (computeOut : LowerGateClass.evalL (qs := qs) compute (qs.ket out) = qs.ket (P out))
    (covariance : C (P (C b)) = P out) :
    LowerGateClass.evalL (qs := qs) (copy ;; computeCopyUncompute compute copy) (qs.ket b) =
      qs.ket out := by
  rw [LowerGateClass.evalL_seq, copyKet]
  apply computeCopyUncompute_basis qs compute copy (C b) out
  rw [computeIn, copyKet, covariance, computeOut]

#print axioms computeCopyUncompute_eval
#print axioms computeCopyUncompute_basis
#print axioms doubleCopy_basis

end Hybrid

