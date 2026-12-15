import ForShor.Extensions.VE2.LayoutSelected
import ForShor.Extensions.VE2.LoweredPeak
import ForShor.Extensions.VE2.LoweredRunT
import ForShor.Extensions.VE2.LoweredInputs

/-! One selected31 layout and input for the D4 reference and both IF walks.
The Q/T totals are D4-annotated: `.site` uses IF source-tree receipts, not
gate costs of the exponential rational-phase reference oracle. The equalities
are at the run roots, not a per-occurrence identification of the two DAGs.
The error ledger below is not a native execution or success theorem. -/
namespace Shor.VE2.Native.LayoutNV
open RunLayout Shor.Reference W1.RunENV

/-- Both IF source DAG roots and the two walk results on the exact `R.run`
    whose three sites match the selected plans in every prepared window. -/
theorem selected31_d4_source_receipts :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout) (b : Model.qs.Basis)
      (f : R.ForInstance S fixture),
      R.Prepared S Model.qs b ∧ R.sched.length = 157 ∧
      (∀ (i : ℕ) (hi : i < R.sched.length), SelectedSyntax Model.qs f.linked i hi ∧
        R.PhaseInputs S Model.qs i ∧ R.site1 i ≠ .id ∧ R.RoundReady S Model.qs b i) ∧
      R.run.summary = some ⟨6237, 6237, 887083⟩ ∧
      R.run.summary = TreePeak.summary TreePeak.runDag TreePeak.runRoot ∧
      some R.run.tcount = TCount.tcount TCount.tDag TCount.tRunRoot ∧
      R.run.tcount = 7949344108 := by
  obtain ⟨S, R, b, f, init, len, windows⟩ := selected31
  have shape := f.linked.shape
  exact ⟨S, R, b, f, init, len, windows, runPeak R shape, (runRealises R shape).2, runT R shape⟩

/-- D5 supplies just the missing word certificate. The same `R`, `S` and `b`
    retain the D4 source receipts and give the assigned intrinsic budget. -/
theorem selected31_d4_source_receipts_budget (H_syn : Words.WordAccuracy Model.qs) :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout) (b : Model.qs.Basis)
      (h : R.Inputs S fixture Model.qs b),
      R.sched.length = 157 ∧
      (∀ (i : ℕ) (hi : i < R.sched.length), SelectedSyntax Model.qs h.instanceFit.linked i hi ∧
        R.PhaseInputs S Model.qs i ∧ R.site1 i ≠ .id ∧ R.RoundReady S Model.qs b i) ∧
      R.run.summary = some ⟨6237, 6237, 887083⟩ ∧
      R.run.summary = TreePeak.summary TreePeak.runDag TreePeak.runRoot ∧
      some R.run.tcount = TCount.tcount TCount.tDag TCount.tRunRoot ∧
      R.run.tcount = 7949344108 ∧
      157 * W1.RunSharp.winVal_e + Words.phaseCharge R.run + Budget.eqftReal + Budget.eomReal +
        (assignedReadout R.run : ℝ) + (assignedPair R.run : ℝ) ≤ 0.0046373 := by
  obtain ⟨S, R, b, f, init, len, windows, peak, qroot, troot, cost⟩ := selected31_d4_source_receipts
  have h : R.Inputs S fixture Model.qs b := ⟨f, init, fun i hi => (windows i hi).2.1, H_syn⟩
  exact ⟨S, R, b, h, len, windows, peak, qroot, troot, cost, h.budget⟩

#print axioms selected31_d4_source_receipts
#print axioms selected31_d4_source_receipts_budget
end Shor.VE2.Native.LayoutNV
