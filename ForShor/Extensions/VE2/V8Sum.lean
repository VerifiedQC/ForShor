import ForShor.Extensions.VE2.V8Body
import ForShor.Extensions.VE2.LoweredPeak
import ForShor.Extensions.VE2.LoweredRunT
import ForShor.Extensions.VE2.MiddleQFT
import ForShor.Extensions.VE2.ReadoutBudget
import ForShor.Extensions.VE2.WordCensus

/-! V8: identify the window and omission sums, then include the two intrinsic D5 charges. -/

namespace Shor.VE2.Native.RunLayout
open Words

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {inst : ShorOrderFindingInstance}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs] {b : qs.Basis}

theorem Inputs.sum_roundCharge (h : R.Inputs S inst qs b) :
    ∑ i ∈ Finset.range R.sched.length, roundCharge S i ≤
      157 * W1.RunSharp.winVal_e + phaseCharge R.run + Budget.eqftReal + Budget.eomReal := by
  have linked := h.instanceFit.linked
  have hs := linked.shape
  have rounds : R.sched.length = 157 := by rw [hs.sched, sched31_length]
  let phase := 2 * Real.pi * ((allowanceFor 1 + allowanceFor 2 + allowanceFor 5 : ℚ) : ℝ)
  let qft := 2 * Real.pi * (GradQFT.census 2106 31 + GradQFT.census 2049 31)
  have window : ∀ i ∈ Finset.range R.sched.length,
      (S i).winBudget W1.RunSharp.εe (allowanceFor 1) (allowanceFor 2) (allowanceFor 5) =
        W1.RunSharp.winVal_e + phase + qft := by
    intro i hi
    have w := linked.window i (Finset.mem_range.mp hi)
    have pad : regSize (S i).w.env.work.active = regSize (S i).w.env.data.active + 58 := by
      rw [← w.work, ← w.data, regSize, regSize, hs.work, hs.data]
    have work : (S i).workQ.length = 2106 := by
      rw [Setup.workQ, Setup.work_zExt_active, List.length_reverse, ← w.work, len_work hs]
    have dc : (S i).dcQ.length = 2049 := by
      rw [Setup.dcQ, Setup.dc_zExt_active, List.length_reverse, ← w.dc, len_dc hs]
    rw [Setup.winBudget, W1.RunSharp.winErr_e pad, work, dc, ← w.precision, hs.p]
  have phase_sum : 157 * phase = phaseCharge R.run := by
    rw [phase_assignment R hs.sched]
    exact Leaf.selected31_phase
  have qft_sum : 157 * qft = Budget.eqftReal := by
    unfold qft GradQFT.census Budget.eqftReal
    rw [Rat.cast_add, ← mul_assoc, ← mul_assoc, mul_comm (157 : ℝ) 2]
  apply le_of_eq
  unfold roundCharge Run.offset
  rw [Finset.sum_add_distrib, Readout.sum_window_charge_e (Run.addr S) _ linked.length_eq,
    Finset.sum_congr rfl window, Finset.sum_const, Finset.card_range, rounds, nsmul_eq_mul,
    Nat.cast_ofNat, mul_add, mul_add, phase_sum, qft_sum]

/-- The projected lifetime ledger, with readout synthesis and the boundary pair charged once. -/
theorem Inputs.sum_roundCharge_total (h : R.Inputs S inst qs b) :
    (∑ i ∈ Finset.range R.sched.length, roundCharge S i) + (assignedReadout R.run : ℝ) +
      (assignedPair R.run : ℝ) ≤ 0.0046373 :=
  (add_le_add (add_le_add h.sum_roundCharge le_rfl) le_rfl).trans h.budget

end Shor.VE2.Native.RunLayout
