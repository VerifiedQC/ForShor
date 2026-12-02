import Hybrid.OccurrenceSubstitution
import Hybrid.Step3
import Hybrid.StreamProof

namespace Hybrid
open Shor ArithmeticAQFT

theorem Same.refl (g : LowGate) : Same g g := fun _ => rfl

def chosenComparator (p : TransferChoices) (l : Layout) (M : Nat) : LowGate :=
  let body := p.circuit (-(M:ℤ)) l.lowWork l.highWork l.accum
  maskedCopy l ;; computeCopyUncompute body (maskedCopy l)

theorem chosenComparator_same (p : TransferChoices) (hp : p.Exact) (l : Layout)
    (M : Nat) (hM : Odd (M:ℤ)) (m : Middle) (hm : MiddleExact Model.qs (fun _ => True) m) :
    Same (chosenComparator p l M) (streamedComparator m l M) := by
  have hb := p.same_reference hp m hm (-(M:ℤ)) hM.neg l.lowWork l.highWork l.accum l.low_accum l.high_accum
  have hc := Same.refl (maskedCopy l)
  exact hc.seq (hb.seq (hc.seq hb.adj))

structure Step3Choices where
  comparisonCT : Middle
  subtractionCT : Middle
  subtractionProduct : Middle

def Step3Choices.Exact (p : Step3Choices) : Prop :=
  MiddleExact Model.qs (fun _ => True) p.comparisonCT ∧
  MiddleExact Model.qs (fun _ => True) p.subtractionCT ∧
  MiddleExact Model.qs (fun _ => True) p.subtractionProduct

def Step3Choices.circuit (p : Step3Choices) {data : Reg} {helper flag : Nat}
    (l : Step3.Layout data helper flag) (N : Nat) : LowGate :=
  Step3.comparison p.comparisonCT l N ;;
    fourierTranslate (scaledCT p.subtractionCT 1 data)
      (p.subtractionProduct (qubitReg flag) data (2 * (-(N:ℤ):ℚ) / ASize data))

theorem Step3Choices.same_reference (p : Step3Choices) (hp : p.Exact)
    (m : Middle) (hm : MiddleExact Model.qs (fun _ => True) m)
    {data : Reg} {helper flag : Nat} (l : Step3.Layout data helper flag) (N : Nat) :
    Same (p.circuit l N) (Step3.step3 m l N) := by
  have hf := ct_same p.comparisonCT m hp.1 hm 1 (by decide) (Step3.wide l)
  have hg := Same.refl (phaseGradient (Step3.wide l) (-(N:ℤ)))
  have ha := hf.seq (hg.seq hf.adj)
  have hc := Same.refl (LowGate.CNOT helper flag)
  have hi := Same.refl (LowGate.X flag)
  have cmp : Same (Step3.comparison p.comparisonCT l N) (Step3.comparison m l N) :=
    (hc.seq (ha.seq (hc.seq ha.adj))).seq hi
  have fs := ct_same p.subtractionCT m hp.2.1 hm 1 (by decide) data
  have hd : Shor.Disjoint (qubitReg flag) data := by
    intro q hq hdata
    have he : q = flag := by simpa [qubitReg,Reg.singleton] using hq
    subst q
    exact l.flagOutside hdata
  have pp := middle_same p.subtractionProduct m hp.2.2 hm (qubitReg flag) data hd
    (2 * (-(N:ℤ):ℚ) / ASize data)
  exact cmp.seq (fs.seq (pp.seq fs.adj))

#print axioms chosenComparator_same
#print axioms Step3Choices.same_reference
end Hybrid
