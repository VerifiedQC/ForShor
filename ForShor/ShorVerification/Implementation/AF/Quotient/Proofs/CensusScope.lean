import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.CensusSupport
import ForShor.ShorVerification.Implementation.AF.Quotient.Circuit
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Numerals

/-!
# Where the corrected census applies (lane Q, P-Q3; the conditions of the `CensusStmt` amendment)

`CensusStmt`'s Step 3 half takes `2 ≤ work.length` (amended 2026-12-12). This module shows that every quotient circuit
ForShor prints or prices satisfies it.
* Every quotient board's W1 is `w1Ref L inst m F` (`quotientSemiclassical`, `quotientTreeSemiclassical` and their kick
  forms, i.e. all five quotient profiles on the policy and the tree boards). It runs Step 3 on the layout's
  `(data.grow 1, work, flag)`.
* That work register has `log₂ (2N) + algorithm1ExtraBitsNat m ≥ 2` qubits for **every** lowerer, instance and `m`
  (`layout_work_two`): an instance has `0 < a < N`, so `N ≥ 2`. At n = 2048 it has 2,347 (`layout_work_2048`).
* So the census holds for every printed instance (`census_step3_layout`). At 2048 it is bounded by the published
  `step3UB 2049 = 178,276` (`census_step3_2048_le`).

**The one-qubit case** (`census_one_work_qubit`) is where the original statement fails: one work qubit, six data qubits,
`N = 63` gives **78** Toffolis against the closed form's 86. No board produces it (`layout_work_ne_one`); it is never
priced.
-/

namespace Shor.AF.Quotient

open PhaseProductLowerer

/-- Every layout's work register has at least two qubits: any lowerer (policy, tree), any instance, any `m`. -/
theorem layout_work_two (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    2 ≤ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.active.qubits.length := by
  have hw := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width L inst m
  simp only [regSize, Reg.width] at hw
  rw [hw]
  have hN : 2 ≤ inst.N := by have := inst.range; omega
  have : 2 ≤ Nat.log2 (2 * inst.N) := (Nat.le_log2 (by omega)).2 (by simp only [Nat.reducePow]; omega)
  unfold _root_.Shor.Reference.referenceDataWidth
  omega

/-- No board has a one-qubit work register: the case the original `CensusStmt` gets wrong never arises. -/
theorem layout_work_ne_one (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.active.qubits.length ≠ 1 := by
  have := layout_work_two L inst m; omega

/-- At n = 2048 the work register has 2,347 qubits, for every lowerer. -/
theorem layout_work_2048 (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (hN : _root_.Shor.Is2048Bit inst.N) :
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst _root_.Shor.Reference.m2048).work.active.qubits.length = 2347 := by
  have hw := PhaseProductLowerer.Reference.allocateReferenceLayout_work_width L inst _root_.Shor.Reference.m2048
  simp only [regSize, Reg.width] at hw
  rw [hw]
  exact (QubitCount.reference_widths_2048 hN).2.1

/-- Every quotient board's W1 is Step 3 then the windowed Step 4 on the layout's `(data.grow 1, work, flag)`. -/
theorem w1Ref_eq (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m F : ℕ) :
    w1Ref L inst m F = w1Low inst.N ((PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.grow 1).active.qubits
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.active.qubits (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag F :=
  rfl

/-- **The census covers every printed instance**: Step 3's Toffoli count on any board's layout is the closed form. -/
theorem census_step3_layout (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hnd : (((PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.grow 1).active.qubits ++
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.active.qubits ++
      [(PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag]).Nodup) :
    (step3 inst.N ((PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.grow 1).active.qubits
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.active.qubits
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag).countP QOp.isTof =
      Census.step3 inst.N ((PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.grow 1).active.qubits.length :=
  censusStmt.1 _ _ _ _ hnd (layout_work_two L inst m)

/-- At n = 2048 (dataCarry 2,049 qubits) that count is at most the published `step3UB 2049 = 178,276`. -/
theorem census_step3_2048_le (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hnd : (((PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.grow 1).active.qubits ++
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.active.qubits ++
      [(PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag]).Nodup)
    (hd : ((PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.grow 1).active.qubits.length = 2049) :
    (step3 inst.N ((PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.grow 1).active.qubits
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.active.qubits
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag).countP QOp.isTof ≤ 178276 := by
  rw [census_step3_layout L inst m hnd, hd, ← numerals2048Stmt.1]
  exact (boundStmt inst.N 2049 0).1

/-- **The one-qubit case**: 78 Toffolis, not the closed form's 86 (six data qubits, `N = 63`, one work qubit). -/
theorem census_one_work_qubit :
    (step3 63 [1, 2, 3, 4, 5, 6] [7] 0).countP QOp.isTof = 78 ∧ Census.step3 63 6 = 86 := by
  decide +kernel

end Shor.AF.Quotient
