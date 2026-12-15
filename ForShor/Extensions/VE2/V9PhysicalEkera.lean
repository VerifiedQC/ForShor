/-
Handoff (lane ve, uncommitted; draft, no kernel receipt yet): the separate Ekerå corollary on IF's serialized
physical run.

It uses the same subject (`M1.physicalRun R`, `M1.shortDecoder R`), run, M1 composition and charges as
V9Physical. The named premise `EkeraThm3` appears only here; `0.9927` is not claimed without it.
-/
import ForShor.Extensions.VE2.V9Physical
import ForShor.Extensions.VE2.V9SourceEkera

open Shor Shor.W1 Shor.W1.F0 Shor.VE2 Shor.VE2.Native.Words Compose

namespace Shor.VE2.Native.LayoutNV

open Shor.VE2.Native.RunLayout Shor.Reference W1.RunENV D4.Receipt D4.Interpolation TreePeak TCount

set_option maxRecDepth 100000 in
/-- **Ekerå order recovery on IF's serialized physical run (conditional on `EkeraThm3`).** -/
theorem selected31_physical_ekera_order_recovery (post : ℕ → ℕ → ℕ → ℝ → ℕ → ℕ)
    (H_Thm3 : EkeraThm3 (ord fixture.a fixture.N fixture.coprime) post)
    (H_syn : Words.WordAccuracy Model.qs) :
    fixture.a = 51 ∧ fixture.N = ifN ∧
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout)
      (f : R.ForInstance S fixture),
      R.Prepared S Model.qs (R.dataOne Model.qs) ∧ R.SharedScratch S ∧ R.sched.length = 157 ∧
      ([book1, book2, book5].flatMap fun book => book.entries.map fun e => e.2.index) = List.range 155 ∧
      (∀ (i : ℕ) (hi : i < R.sched.length),
        let a := f.linked.selectedArithmetic hi Model.qs
        ProviderMatch R (S i) i ∧ SelectedSyntax Model.qs f.linked i hi ∧
        R.PhaseInputs S Model.qs i ∧
        R.site1 i ≠ .id ∧ R.RoundReady S Model.qs (R.dataOne Model.qs) i ∧
        Joint book1 u1 tree1 a.u1.rows 1 u1Root tu1Root siteS1 siteT1 ∧
        Joint book2 u2 tree2 a.u2.rows 2 u2Root tu2Root siteS2 siteT2 ∧
        Joint book5 u5 tree5 a.u5.rows 5 u5Root tu5Root siteS5 siteT5 ∧
        sites R i (R.sched.getD i 0) = [tag (S i).site1 book1, tag (S i).site2 book2, tag (S i).site5 book5]) ∧
      (descriptor 156 = (7337, 26, 0) ∧ (S 156).w.k 0 = 51 ∧ (S 156).w.K 1 = 51 ∧
        R.T 156 1 % 2 ^ 2048 = 50) ∧
      R.run.summary = some ⟨6237, 6237, 887083⟩ ∧ R.run.tcount = 7949344108 ∧
      R.Inputs S fixture Model.qs (R.dataOne Model.qs) ∧
      (R.externalPorts.card = 6204 ∧ R.cat.width = 33 ∧ R.ports.card = 6237 ∧
        R.externalSummary = some ⟨6204, 6237, 887083⟩ ∧ R.dataX.tcost + R.run.tcount = 7949344108) ∧
      flipB (qs := Model.qs) (W1.Lookup.qAt R.data 0) (R.dataOne Model.qs) = RegEncoding.zero ∧
      (R.sourcePulses.eval (MState.init (Model.qs.ket (RegEncoding.zero : Model.qs.Basis)))) = (R.nativePulses.eval (MState.init (Model.qs.ket (R.dataOne Model.qs)))) ∧
      (∀ o, lawSel (Run.logicalOutcome S 157 ∘ proj 0 (Slots.pattern 157)) (R.sourcePulses.eval (MState.init (Model.qs.ket (RegEncoding.zero : Model.qs.Basis)))) o =
        lawSel (Run.logicalOutcome S 157 ∘ proj 0 (Slots.pattern 157)) (R.nativePulses.eval (MState.init (Model.qs.ket (R.dataOne Model.qs)))) o) ∧
      (M1.lowRun R).summary = some ⟨6237, 6237, 887083⟩ ∧ R.dataX.tcost + (M1.lowRun R).tcount = 7949344108 ∧
      HasSum (recordProb (M1.physicalRun R Model.qs)) 1 ∧
      (∀ y, Cat.push (M1.shortDecoder R) (recordProb (M1.physicalRun R Model.qs)) y = Cat.push (proj 0 (Slots.pattern 157)) (recordProb (R.sourcePulses.eval (MState.init (Model.qs.ket (RegEncoding.zero : Model.qs.Basis))))) y) ∧
      lawSel (Run.logicalOutcome S 157 ∘ M1.shortDecoder R) (M1.physicalRun R Model.qs) =
        lawSel (Run.logicalOutcome S 157 ∘ proj 0 (Slots.pattern 157)) (R.sourcePulses.eval (MState.init (Model.qs.ket (RegEncoding.zero : Model.qs.Basis)))) ∧
      0.9927 ≤ weightedSuccess (2 ^ 4096) (ekeraWeight post)
        (lawSel (Run.logicalOutcome S 157 ∘ M1.shortDecoder R) (M1.physicalRun R Model.qs)) := by
  obtain ⟨hb, hN, S, R, f, init', shared, len, ord, win', last, peak, troot, h', cost, hflip, hsrc, hlaw,
    rate⟩ := selected31_source_ekera_order_recovery post H_Thm3 H_syn
  -- M1 lookup/erase cut and guarded-flag readiness, from IF's low-first lookup prefix (VE-lookup-IF).
  have pair := fun i (hi : i < R.sched.length) =>
    IFLookup.at_erase h'.instanceFit.linked h'.phases h'.initial i hi
  have cuts : ∀ i < R.sched.length, M1.AtErase R S Model.qs (R.dataOne Model.qs) i := fun i hi => (pair i hi).1
  have guards : ∀ i < R.sched.length,
      M1.Ready R.u4B (R.oFlag i) (M1.flagExit R i (M1.incoming R (R.dataOne Model.qs) i)) := fun i hi => (pair i hi).2
  -- Charges of the executed low-first program (VE-WinFinal M1).
  obtain ⟨_, _, _, _, _, _, _, _, lowPeak, _, lowT⟩ := M1.paired_zero_of_cuts f init' h'.phases shared cuts guards
  -- Serialized physical run: unit mass before grouping, then the compact and logical law (VE-guard-padding).
  obtain ⟨mass, grouped⟩ := M1.physical_law h' cuts
  have eqv := M1.physical_logical h' cuts
  refine ⟨hb, hN, S, R, f, init', shared, len, ord, win', last, peak, troot, h', cost, hflip, hsrc, hlaw,
    lowPeak, lowT, mass, fun y => by rw [grouped y, hsrc], by rw [eqv, hsrc], ?_⟩
  rw [eqv, ← hsrc]
  exact rate

end Shor.VE2.Native.LayoutNV

/-- info: 'Shor.VE2.Native.LayoutNV.selected31_physical_ekera_order_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Shor.VE2.Native.LayoutNV.selected31_physical_ekera_order_recovery
