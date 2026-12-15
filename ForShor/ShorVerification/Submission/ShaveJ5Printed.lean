import ForShor.ShorVerification.Submission.ShaveJ5Tree
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Numerals

/-!
# The semiclassical J5 qubit count at the printed circuit (8,799)

`j5SemiclassicalPeak2048` / `j5TreeSemiclassicalPeak2048` hold for any registers meeting their premises. These are the
counts of the printed circuits `j5Semiclassical P inst m2048` / `j5TreeSemiclassical P t inst m2048`, from the base
set of the reference layout (the recycled control, data, work, scratch, flag): every premise discharged at that layout
(`Reference.referenceSemiclassicalLayout`, the reference widths at 2048).

The layout is the upstream `Reference.allocateReferenceLayout`: its padding reserves are allocated but never live, and the
figure counts live qubits.
-/

namespace Shor

open QubitCount
open _root_.Shor.Reference

namespace PhaseProductLowerer
namespace ReferenceAF

/-- **8,796 + step3Peak** (8,799 at the one-qubit negation): the printed semiclassical J5 circuit at every 2048-bit
modulus. -/
theorem j5Semiclassical_peak2048 (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) :
    (j5Semiclassical P inst m2048).peakQubitsFor (ofPolicyShaved P).policy.negation
        (_root_.Shor.orderFindingBaseSetSC (Reference.referenceControl (ofPolicyShaved P) inst m2048)
          (Reference.allocateReferenceLayout (ofPolicyShaved P) inst m2048).data
          (Reference.allocateReferenceLayout (ofPolicyShaved P) inst m2048).work
          (Reference.allocateReferenceLayout (ofPolicyShaved P) inst m2048).scratch
          (Reference.allocateReferenceLayout (ofPolicyShaved P) inst m2048).flag) =
      8796 + step3Peak P.negation 4398 := by
  obtain ⟨hd, hw, hs, hx⟩ := reference_widths_2048 hN
  have hm : 0 < regSize (Reference.allocateReferenceLayout (ofPolicyShaved P) inst m2048).x.active := by
    rw [Reference.allocateReferenceLayout_x_width]; unfold Reference.referenceXWidth at hx; omega
  exact j5SemiclassicalPeak2048 P hP inst.a inst.N _ _ _ _ _ _ _ _
    (mapUnitary_wsOK (ofPolicyShaved P) _ (fun g hg => AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 g hg) _
      (Reference.referenceSemiclassicalWorkspaceOK (ofPolicyShaved P) inst m2048 _))
    (Reference.referenceSemiclassicalLayout (ofPolicyShaved P) inst m2048)
    ((Reference.allocateReferenceLayout_data_width _ inst _).trans hd)
    ((Reference.allocateReferenceLayout_work_width _ inst _).trans hw)
    ((Reference.allocateReferenceLayout_scratch_width _ inst _).trans hs) hm

/-- The tree form (`ofTreeShaved P t`). -/
theorem j5TreeSemiclassical_peak2048 (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    (j5TreeSemiclassical P t inst m2048).peakQubitsFor (ofTreeShaved P t).policy.negation
        (_root_.Shor.orderFindingBaseSetSC (Reference.referenceControl (ofTreeShaved P t) inst m2048)
          (Reference.allocateReferenceLayout (ofTreeShaved P t) inst m2048).data
          (Reference.allocateReferenceLayout (ofTreeShaved P t) inst m2048).work
          (Reference.allocateReferenceLayout (ofTreeShaved P t) inst m2048).scratch
          (Reference.allocateReferenceLayout (ofTreeShaved P t) inst m2048).flag) =
      8796 + step3Peak P.negation 4398 := by
  obtain ⟨hd, hw, hs, hx⟩ := reference_widths_2048 hN
  have hm : 0 < regSize (Reference.allocateReferenceLayout (ofTreeShaved P t) inst m2048).x.active := by
    rw [Reference.allocateReferenceLayout_x_width]; unfold Reference.referenceXWidth at hx; omega
  exact j5TreeSemiclassicalPeak2048 P t hP inst.a inst.N _ _ _ _ _ _ _ _
    (mapUnitary_wsOK (ofTreeShaved P t) _ (fun g hg => AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 g hg) _
      (Reference.referenceSemiclassicalWorkspaceOK (ofTreeShaved P t) inst m2048 _))
    (Reference.referenceSemiclassicalLayout (ofTreeShaved P t) inst m2048)
    ((Reference.allocateReferenceLayout_data_width _ inst _).trans hd)
    ((Reference.allocateReferenceLayout_work_width _ inst _).trans hw)
    ((Reference.allocateReferenceLayout_scratch_width _ inst _).trans hs) hm

end ReferenceAF
end PhaseProductLowerer
end Shor
