/-
Handoff (lane ve, uncommitted): V9 on the compact exact-gradient interface. The weighted success of the compact
exact program's logical law is at least the success of W1's IDEAL semiclassical law, minus
`Σ roundCharge + assignedReadout`, and so minus at most `0.0046373 − assignedPair`.
- The ideal side is the exact ideal law (VE-readout `idealRunX_scLaw_e`), not W1's degraded approximate bound, so
  no window error is subtracted twice.
- The ideal success value enters as the premise `hIdeal` (the W1 ideal-law component; see the docstring).
- The numeric total is the premise `htot` (VE-V8sum `Inputs.sum_roundCharge_total`, verification pending).
Intended path: ForShor/Extensions/VE2/V9Compact.lean.
-/
import ForShor.Extensions.VE2.V8Body
import ForShor.Extensions.VE2.IdealReadoutLaw
import ForShor.Extensions.VE2.ReadoutProjection

open Shor Shor.W1 Shor.W1.F0 Shor.VE2 Shor.VE2.Native.Words Compose

namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {inst : ShorOrderFindingInstance}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs] {b : qs.Basis}

/-- **V9 (compact exact interface).** For any acceptance weight `w` with values in `[0, 1]` (for instance W1's
continued-fraction hit weight), if W1's ideal semiclassical law achieves `target`, then so does the compact exact
program's logical output, minus `0.0046373 − assignedPair`. -/
theorem Inputs.success_compact (h : R.Inputs S inst qs b)
    (step : ∀ i < R.sched.length, (S i).WinStepClaim qs)
    (htot : (∑ i ∈ Finset.range R.sched.length, roundCharge S i) + (assignedReadout R.run : ℝ) +
      (assignedPair R.run : ℝ) ≤ 0.0046373)
    (w : ℕ → ℝ) (hw : ∀ o < 2 ^ 4096, 0 ≤ w o ∧ w o ≤ 1) {target : ℝ}
    (hIdeal : target ≤ weightedSuccess (2 ^ 4096) w (W1.scLaw qs (Run.addr S) (Run.idealG S) 157 b)) :
    target - (0.0046373 - (assignedPair R.run : ℝ)) ≤
      weightedSuccess (2 ^ 4096) w
        (Run.logicalLaw S 157 ((R.compactExactPulses S).eval (MState.init (qs.ket b)))) := by
  have hM : R.sched.length = 157 := by simp [h.instanceFit.linked.shape.sched, sched31]
  obtain ⟨hoff, hv, hlaw⟩ := Run.idealRunX_scLaw_e h.instanceFit.linked h.initial
  have hu := h.compact_exact_mass
  have htv := h.compact_exact_tv step
  rw [hM] at htv htot
  have hs := Run.logical_success_le S (M := 157) (congrArg (fun m : ℕ => (2 : ℕ) ^ m) hoff) w
    hw hu hv
  rw [hlaw] at hs
  have hab := abs_le.mp hs
  linarith [hab.1, hab.2]

end Shor.VE2.Native.RunLayout

/-- info: 'Shor.VE2.Native.RunLayout.Inputs.success_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.RunLayout.Inputs.success_compact
