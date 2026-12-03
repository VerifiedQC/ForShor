import ForShor.ShorVerification.Implementation.QFT.Proofs.Lowering.PlanSemantics
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.OffersSemantics

/-!
# QFT plan semantics under per-call readiness

`QFTLoweringReady` and `evalL_lowerQFTPlan` (`PlanSemantics.lean`) with the middle phase
product's plan ready in the per-call sense (`PhaseLoweringOffersReady`), so that a QFT whose
phase products are lowered through a tree is covered. The proof is upstream's, unchanged
except for the names.
-/

namespace Shor

open Gate
open Operations

/-- `QFTLoweringReady` with the middle phase product's plan ready per call
(`PhaseLoweringOffersReady`). -/
noncomputable def QFTLoweringOffersReady
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs]
    {P : ShorLoweringPolicy} {r : Reg}
    (plan : QFTLoweringPlan P r) :
    qs.State → Prop := by
  induction plan with
  | empty r hsize => exact fun _ => True
  | singleton r hsize => exact fun _ => True
  | split r hsize ws phaseInitSize phasePlan rightPlan leftPlan readyRight readyLeft =>
      exact fun ψ =>
        Gate.PhaseProdWorkspace.CleanState qs ws ψ ∧
          readyRight ψ ∧
          let ψRight := LowerGateClass.evalL (qs := qs) (lowerQFTPlan rightPlan) ψ
          PhaseLoweringOffersReady qs phasePlan ψRight ∧
          let ψPhase := LowerGateClass.evalL (qs := qs) (lowerGateRec phasePlan) ψRight
          readyLeft ψPhase

/-- `evalL_lowerQFTPlan` under `QFTLoweringOffersReady`. -/
theorem evalL_lowerQFTPlan_offers
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    {P : ShorLoweringPolicy} (hP : P.Admissible)
    {r : Reg} (plan : QFTLoweringPlan P r) (ψ : qs.State)
    (hready : QFTLoweringOffersReady qs plan ψ) :
    LowerGateClass.evalL (qs := qs) (lowerQFTPlan plan) ψ
      =
    qs.eval (Gate.QFT (ExtReg.ofReg r)) ψ := by
  induction plan generalizing ψ with

  | empty r hsize =>
      have hQFT := QFTSemantics.eval_QFT_size0 (qs := qs) (r := ExtReg.ofReg r) (ψ := ψ) hsize

      calc
        LowerGateClass.evalL (qs := qs) (lowerQFTPlan (QFTLoweringPlan.empty r hsize)) ψ
            =
          ψ := by
            simp only [lowerQFTPlan, LowerGateClass.evalL_id]

        _ =
          qs.eval Gate.id ψ := by
            exact (qs.eval_id ψ).symm

        _ =
          qs.eval (Gate.QFT (ExtReg.ofReg r)) ψ := by
            exact hQFT.symm

  | singleton r hsize =>
      have hQFT := QFTSemantics.eval_QFT_size1 (qs := qs) (r := ExtReg.ofReg r) (ψ := ψ) hsize

      calc
        LowerGateClass.evalL (qs := qs) (lowerQFTPlan (QFTLoweringPlan.singleton r hsize)) ψ
            =
          qs.eval (Gate.H (r.lowQubit (by omega))) ψ := by
              simp only [lowerQFTPlan, LowerGateClass.evalL_H]

        _ =
          qs.eval (Gate.QFT (ExtReg.ofReg r)) ψ := by
            exact hQFT.symm

  | split r hsize ws phaseInitSize phasePlan rightPlan leftPlan ihRight ihLeft =>

      change
        Gate.PhaseProdWorkspace.CleanState qs ws ψ
          ∧
        QFTLoweringOffersReady qs rightPlan ψ
          ∧
        PhaseLoweringOffersReady qs phasePlan
          (LowerGateClass.evalL (qs := qs) (lowerQFTPlan rightPlan) ψ)
          ∧
        QFTLoweringOffersReady qs leftPlan
          (LowerGateClass.evalL (qs := qs) (lowerGateRec phasePlan)
            (LowerGateClass.evalL (qs := qs) (lowerQFTPlan rightPlan) ψ))
        at hready

      rcases hready with ⟨hclean, hreadyRight, hreadyPhase, hreadyLeft⟩

      have hRight :
          LowerGateClass.evalL (qs := qs) (lowerQFTPlan rightPlan) ψ
            =
          qs.eval (Gate.QFT (ExtReg.ofReg (rightReg r))) ψ := by
        exact ihRight ψ hreadyRight

      have hPhase :
          LowerGateClass.evalL (qs := qs) (lowerGateRec phasePlan)
              (LowerGateClass.evalL (qs := qs) (lowerQFTPlan rightPlan) ψ)
            =
          qs.eval (Gate.PhaseProdUsing (qftPhi (regSize r)) (leftReg r) (rightReg r) ws)
              (LowerGateClass.evalL (qs := qs) (lowerQFTPlan rightPlan) ψ) := by
        exact evalL_lowerGateRec_correct_offers (qs := qs) hP phasePlan _ hreadyPhase

      have hLeft :
          LowerGateClass.evalL (qs := qs) (lowerQFTPlan leftPlan)
              (LowerGateClass.evalL (qs := qs) (lowerGateRec phasePlan)
                (LowerGateClass.evalL (qs := qs) (lowerQFTPlan rightPlan) ψ))
            =
          qs.eval (Gate.QFT (ExtReg.ofReg (leftReg r)))
              (LowerGateClass.evalL (qs := qs) (lowerGateRec phasePlan)
                (LowerGateClass.evalL (qs := qs) (lowerQFTPlan rightPlan) ψ)) := by
        exact ihLeft _ hreadyLeft

      have hSplit :
          qs.eval (Gate.QFT (ExtReg.ofReg r)) ψ
            =
          qs.eval
            (Gate.QFT (ExtReg.ofReg (rightReg r)) ;;
              Gate.PhaseProdUsing (qftPhi (regSize r)) (leftReg r) (rightReg r) ws ;;
              Gate.QFT (ExtReg.ofReg (leftReg r)) ;;
              Gate.RadixReverse r (regSize r / 2))
            ψ := by
        simpa [leftQFTReg, rightQFTReg, ExtReg.width] using!
          eval_QFT_split (qs := qs) (ExtReg.ofReg r) ws ψ hclean hsize

      simp only [lowerQFTPlan, LowerGateClass.evalL_seq]

      rw [LowerGateClass.evalL_radixReverse]
      change
        qs.eval (Gate.RadixReverse r (regSize r / 2))
          (LowerGateClass.evalL (qs := qs) (lowerQFTPlan leftPlan)
            (LowerGateClass.evalL (qs := qs) (lowerGateRec phasePlan)
              (LowerGateClass.evalL (qs := qs) (lowerQFTPlan rightPlan) ψ)))
          =
        qs.eval (Gate.QFT (ExtReg.ofReg r)) ψ
      rw [hLeft]
      rw [hPhase]
      rw [hRight]

      simpa [qs.eval_seq] using hSplit.symm

end Shor
