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

noncomputable def qftPer : ℝ :=
  2 * Real.pi * (GradQFT.census 2106 31 + GradQFT.census 2049 31)

theorem qftPer_reference : 157 * qftPer = Budget.eqftReal := by
  unfold qftPer GradQFT.census Budget.eqftReal
  rw [Rat.cast_add, ← mul_assoc, ← mul_assoc, mul_comm (157 : ℝ) 2]

/-- The cutoff is indexed by the total number of bits. Only the window
arithmetic, three site allowances and QFT census scale with window count. -/
theorem PulseLink.sum_roundCharge (h : R.PulseLink S) :
    ∑ i ∈ Finset.range R.sched.length, roundCharge S i ≤
      R.sched.length * W1.RunSharp.winVal_e + phaseCharge R.run +
        R.sched.length * qftPer + Budget.eomReal := by
  have window : ∀ i ∈ Finset.range R.sched.length,
      (S i).winBudget W1.RunSharp.εe (allowanceFor 1) (allowanceFor 2) (allowanceFor 5) =
        W1.RunSharp.winVal_e + phasePer + qftPer := by
    intro i hi
    have w := h.link.window i (Finset.mem_range.mp hi)
    have pad : regSize (S i).w.env.work.active = regSize (S i).w.env.data.active + 58 := by
      rw [← w.work, ← w.data, regSize, regSize, show R.work.width = 2106 from h.fixed.work,
        show R.data.width = 2048 from h.fixed.data]
    have work : (S i).workQ.length = 2106 := by
      rw [Setup.workQ, Setup.work_zExt_active, List.length_reverse, ← w.work]
      exact h.fixed.work
    have dc : (S i).dcQ.length = 2049 := by
      rw [Setup.dcQ, Setup.dc_zExt_active, List.length_reverse, ← w.dc]
      exact len_dc (R := {R with sched := sched31}) h.geometry
    rw [Setup.winBudget, W1.RunSharp.winErr_e pad, work, dc, ← w.precision,
      show R.p = 31 from h.fixed.p, qftPer, phasePer, allowanceFor, allowanceFor, allowanceFor]
  apply le_of_eq
  unfold roundCharge Run.offset
  rw [Finset.sum_add_distrib, Readout.sum_window_charge_e (Run.addr S) _ (h.link.length_eq h.fit.1),
    Finset.sum_congr rfl window, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_add, mul_add, phase_assignment_count]

theorem Inputs.sum_roundCharge (h : R.Inputs S inst qs b) :
    ∑ i ∈ Finset.range R.sched.length, roundCharge S i ≤
      157 * W1.RunSharp.winVal_e + phaseCharge R.run + Budget.eqftReal + Budget.eomReal := by
  have rounds : R.sched.length = 157 := by rw [h.instanceFit.linked.shape.sched, sched31_length]
  simpa only [rounds, Nat.cast_ofNat, qftPer_reference] using h.comparison.route.sum_roundCharge

/-- The projected lifetime ledger, with readout synthesis and the boundary pair charged once. -/
theorem Inputs.sum_roundCharge_total (h : R.Inputs S inst qs b) :
    (∑ i ∈ Finset.range R.sched.length, roundCharge S i) + (assignedReadout R.run : ℝ) +
      (assignedPair R.run : ℝ) ≤ 0.0046373 :=
  (add_le_add (add_le_add h.sum_roundCharge le_rfl) le_rfl).trans h.budget

end Shor.VE2.Native.RunLayout
