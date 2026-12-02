import Hybrid.Step3
import Hybrid.SplitTransfer
import ForShor.ShorVerification.Framework.Gatecount.ResourceModel

namespace Hybrid
open Shor

/-- All occurrences of a supplied middle resolver use only operand identities. -/
def MiddleFootprint (middle : Middle) : Prop :=
  ∀ x z θ, (middle x z θ).usedQubits ⊆ x.qubits.toFinset ∪ z.qubits.toFinset

theorem lowGate_adj_support (g : LowGate) : g.adj.usedQubits = g.usedQubits := rfl

theorem lowGate_seq_support (g h : LowGate) :
    (g ;; h).usedQubits = g.usedQubits ∪ h.usedQubits := rfl

theorem scaledCT_support (middle : Middle) (hm : MiddleFootprint middle)
    (a : ℤ) (r : Reg) : (scaledCT middle a r).usedQubits ⊆ r.qubits.toFinset := by
  rw [scaledCT]
  split
  · simp [LowGate.usedQubits]
  split
  · simp only [LowGate.usedQubits, Finset.singleton_subset_iff, List.mem_toFinset]
    exact List.get_mem _ _
  next hn0 hn1 =>
    simp only [LowGate.usedQubits, Finset.union_subset_iff]
    have hl : (leftReg r).qubits.toFinset ⊆ r.qubits.toFinset := by
      intro q hq
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hq))
    have hr : (rightReg r).qubits.toFinset ⊆ r.qubits.toFinset := by
      intro q hq
      exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hq))
    refine ⟨(scaledCT_support middle hm a (rightReg r)).trans hr, ?_,
      (scaledCT_support middle hm a (leftReg r)).trans hl, Finset.Subset.rfl⟩
    exact (hm _ _ _).trans (Finset.union_subset hl hr)
termination_by regSize r
decreasing_by
  · rw [regSize_rightReg]
    apply Nat.sub_lt (by omega)
    exact Nat.div_pos (by omega) (by decide)
  · rw [regSize_leftReg]
    exact Nat.div_lt_self (by omega) (by decide)

theorem scaledCT_adj_support (middle : Middle) (hm : MiddleFootprint middle)
    (a : ℤ) (r : Reg) : (scaledCT middle a r).adj.usedQubits ⊆ r.qubits.toFinset :=
  scaledCT_support middle hm a r

theorem fourierMul_support (middle : Middle) (hm : MiddleFootprint middle)
    (a : ℤ) (r : Reg) : (fourierMul middle a r).usedQubits ⊆ r.qubits.toFinset := by
  simp only [fourierMul, LowGate.usedQubits, Finset.union_subset_iff]
  exact ⟨scaledCT_support middle hm a r, scaledCT_support middle hm 1 r⟩

theorem splitTransferWithHigh_support (middle : Middle) (hm : MiddleFootprint middle)
    (a : ℤ) (x high z : Reg) :
    (splitTransferWithHigh middle a x high z).usedQubits ⊆
      x.qubits.toFinset ∪ high.qubits.toFinset ∪ z.qubits.toFinset := by
  have hx : x.qubits.toFinset ⊆ x.qubits.toFinset ∪ high.qubits.toFinset ∪ z.qubits.toFinset := by intro q h; simp [h]
  have hh : high.qubits.toFinset ⊆ x.qubits.toFinset ∪ high.qubits.toFinset ∪ z.qubits.toFinset := by intro q h; simp [h]
  have hz : z.qubits.toFinset ⊆ x.qubits.toFinset ∪ high.qubits.toFinset ∪ z.qubits.toFinset := by intro q h; simp [h]
  have hxz (θ) : (middle x z θ).usedQubits ⊆ x.qubits.toFinset ∪ high.qubits.toFinset ∪ z.qubits.toFinset :=
    (hm x z θ).trans (Finset.union_subset hx hz)
  have hhz (θ) : (middle high z θ).usedQubits ⊆ x.qubits.toFinset ∪ high.qubits.toFinset ∪ z.qubits.toFinset :=
    (hm high z θ).trans (Finset.union_subset hh hz)
  unfold splitTransferWithHigh
  split <;> simp only [splitTransfer, splitTransferRegion, splitActions, LowGate.usedQubits,
    Finset.union_subset_iff]
  · exact ⟨(scaledCT_support middle hm 1 z).trans hz, hxz _,
      (fourierMul_support middle hm a x).trans hx, hxz _,
      (scaledCT_support middle hm 1 z).trans hz⟩
  · exact ⟨(scaledCT_support middle hm 1 z).trans hz, ⟨hhz _, hxz _⟩,
      (fourierMul_support middle hm a x).trans hx, hxz _,
      (scaledCT_support middle hm 1 z).trans hz⟩

theorem gradientWires_support (w : List Nat) (rate : ℚ) :
    (gradientWires w rate).usedQubits ⊆ w.toFinset := by
  induction w generalizing rate with
  | nil => simp [gradientWires, LowGate.usedQubits]
  | cons q qs ih =>
    simp only [gradientWires, LowGate.usedQubits, List.toFinset_cons, Finset.union_subset_iff]
    exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
      (ih (2*rate)).trans (Finset.subset_insert _ _)⟩

theorem phaseGradient_support (r : Reg) (c : ℤ) :
    (phaseGradient r c).usedQubits ⊆ r.qubits.toFinset :=
  gradientWires_support _ _

theorem constantTranslation_support (middle : Middle) (hm : MiddleFootprint middle)
    (r : Reg) (c : ℤ) : (constantTranslation middle r c).usedQubits ⊆ r.qubits.toFinset := by
  simp only [constantTranslation, fourierTranslate, LowGate.usedQubits, Finset.union_subset_iff]
  exact ⟨scaledCT_support middle hm 1 r, phaseGradient_support r c,
    scaledCT_support middle hm 1 r⟩

theorem scaledTranslation_support (middle : Middle) (hm : MiddleFootprint middle)
    (a : ℤ) (source accum : Reg) :
    (scaledTranslation middle a source accum).usedQubits ⊆
      source.qubits.toFinset ∪ accum.qubits.toFinset := by
  have hz : accum.qubits.toFinset ⊆ source.qubits.toFinset ∪ accum.qubits.toFinset :=
    Finset.subset_union_right
  simp only [scaledTranslation, fourierTranslate, LowGate.usedQubits, Finset.union_subset_iff]
  exact ⟨(scaledCT_support middle hm 1 accum).trans hz, hm _ _ _,
    (scaledCT_support middle hm 1 accum).trans hz⟩

theorem step3_support (middle : Middle) (hm : MiddleFootprint middle)
    {data : Reg} {helper flag : Nat} (layout : Step3.Layout data helper flag) (N : Nat) :
    (Step3.step3 middle layout N).usedQubits ⊆
      (data.qubits ++ [helper, flag]).toFinset := by
  have hw : (Step3.wide layout).qubits.toFinset ⊆ (data.qubits ++ [helper, flag]).toFinset := by
    simp [Step3.wide, Reg.append, qubitReg, Reg.singleton, Finset.union_subset_iff]
  have hf : flag ∈ (data.qubits ++ [helper, flag]).toFinset := by simp
  have hh : helper ∈ (data.qubits ++ [helper, flag]).toFinset := by simp
  have ht : (scaledTranslation middle (-(N : ℤ)) (qubitReg flag) data).usedQubits ⊆
      (data.qubits ++ [helper, flag]).toFinset := by
    apply (scaledTranslation_support middle hm _ _ _).trans
    intro q hq
    simp only [Finset.mem_union, List.mem_toFinset, qubitReg, Reg.singleton,
      List.mem_singleton] at hq
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton]
    rcases hq with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
  simp only [Step3.step3, Step3.comparison, computeCopyUncompute, LowGate.usedQubits,
    Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.empty_subset]
  exact ⟨⟨⟨⟨hh,hf⟩, (constantTranslation_support middle hm _ _).trans hw,
    ⟨hh,hf⟩, (constantTranslation_support middle hm _ _).trans hw⟩,hf⟩,ht⟩

#print axioms scaledCT_support
#print axioms splitTransferWithHigh_support
#print axioms constantTranslation_support
#print axioms step3_support
end Hybrid

