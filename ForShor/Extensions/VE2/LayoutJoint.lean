import ForShor.Extensions.VE2.LayoutSelected
import ForShor.Extensions.VE2.LoweredPeak
import ForShor.Extensions.VE2.LoweredRunT
import ForShor.Extensions.VE2.LoweredInputs
import ForShor.Extensions.VE2.D4Joint

/-! D4 data link on the same witness. `Joint` checks the ordered paths,
    signed encoders, full ledger records and source references. The three
    tags come from the scheduled `R.comps`, not the oracle's gate cost. -/
namespace Shor.VE2.Native.LayoutNV
open RunLayout Shor.Reference W1.RunENV D4.Receipt D4.Interpolation TreePeak TCount

theorem selected31_d4_ordered_receipts :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout) (b : Model.qs.Basis)
      (f : R.ForInstance S fixture),
      R.Prepared S Model.qs b ∧ R.SharedScratch S ∧ R.sched.length = 157 ∧
      ([book1, book2, book5].flatMap fun book => book.entries.map fun e => e.2.index) = List.range 155 ∧
      (∀ (i : ℕ) (hi : i < R.sched.length),
        let a := f.linked.selectedArithmetic hi Model.qs
        SelectedSyntax Model.qs f.linked i hi ∧ R.PhaseInputs S Model.qs i ∧
        R.site1 i ≠ .id ∧ R.RoundReady S Model.qs b i ∧
        Joint book1 u1 tree1 a.u1.rows 1 u1Root tu1Root siteS1 siteT1 ∧
        Joint book2 u2 tree2 a.u2.rows 2 u2Root tu2Root siteS2 siteT2 ∧
        Joint book5 u5 tree5 a.u5.rows 5 u5Root tu5Root siteS5 siteT5 ∧
        sites R i (R.sched.getD i 0) = [tag (S i).site1 book1, tag (S i).site2 book2, tag (S i).site5 book5]) ∧
      R.run.summary = some ⟨6237, 6237, 887083⟩ ∧
      R.run.summary = TreePeak.summary runDag runRoot ∧
      some R.run.tcount = TCount.tcount tDag tRunRoot ∧ R.run.tcount = 7949344108 ∧
      (Words.WordAccuracy Model.qs → R.Inputs S fixture Model.qs b) := by
  obtain ⟨S, R, b, f, init, shared, len, windows⟩ := selected31_shared
  have hs := f.linked.shape
  obtain ⟨troot, cost⟩ := runT R hs
  refine ⟨S, R, b, f, init, shared, len, ?_, ?_, runPeak R hs, (runRealises R hs).2, troot, cost,
    fun syn => ⟨f, init, fun i hi => (windows i hi).2.1, syn⟩⟩
  · rw [ordered_indices, show Leaf.selected31Records.length = 155 by decide +kernel]
  intro i hi
  obtain ⟨eqs, phases, nonid, ready⟩ := windows i hi
  obtain ⟨j1, j2, j5, tags⟩ := D4.Receipt.selected f.linked hi Model.qs
  exact ⟨eqs, phases, nonid, ready, j1, j2, j5, tags _⟩

#print axioms selected31_d4_ordered_receipts
end Shor.VE2.Native.LayoutNV
