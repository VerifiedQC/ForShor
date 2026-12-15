/-
Handoff (lane ve, uncommitted; NOT an active build input): the CF headline on IF's **literal source input** (M1 init).

The run is the very same `S`, `R`, `f` as `selected31_base51`, now with the canonical basis
`b' := R.dataOne Model.qs`:
- `h' := (inputsOf H_syn).canonical` and `init' := init.canonical f.linked` (VE-cat NativeInitializer);
- the one `b`-dependent receipt field, `RoundReady`, is re-established by `f.linked.round_ready init' hi`;
- `ProviderMatch`, the D4 phase sites, `Joint`/`sites` and the ordered links are unchanged.

`flipB_flipB` gives `flipB (qAt R.data 0) b' = RegEncoding.zero`. By `source_zero`, IF's source program
`R.sourcePulses` (catalyst prep, X on the data LSB, windows, terminal inverse, catalyst retained), started from the
literal all-zero basis, has exactly the native state at `b'`. Hence the full sampled 4096-bit logical law, the
compact-record TV and every weighted success coincide. No assumption is made about unused spectators.

**Preparation is counted once.** The TV is `native_tv` (catalyst `assignedPair` once). `Inputs.source_transfer`
(`prepError`) is not added.

**Counts** (`external_ports`, `initializer_cost`; VE-cat INITIALIZER.md, alias `externalPorts`):
- 6204 external ports + 33 catalyst wires = 6237;
- `externalSummary = (6204, 6237, 887083)`;
- X adds 0 T, for 7,949,344,108 in total.

These are IF-convention counts. The other M1 items (lookup junk/parity, guarded padding) and D4 implementation
pricing are not settled here. Premise: D5 `WordAccuracy`. No Ekerå import.
-/
import ForShor.Extensions.VE2.V9HeadlineWin
import ForShor.Extensions.VE2.NativeInitializer

open Shor Shor.W1 Shor.W1.F0 Shor.VE2 Shor.VE2.Native.Words Compose

namespace Shor.VE2.Native.LayoutNV

open Shor.VE2.Native.RunLayout Shor.Reference W1.RunENV D4.Receipt D4.Interpolation TreePeak TCount

set_option maxRecDepth 100000 in
/-- **V9 CF headline on IF's literal all-zero source input.** -/
theorem selected31_source_order_recovery (H_syn : Words.WordAccuracy Model.qs) :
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
      (∃ T : ℕ → ℕ, ContinuedFractionSearchComplete T) ∧
      (∑' y, |Cat.push (proj 0 (Slots.pattern 157)) (recordProb (R.sourcePulses.eval (MState.init (Model.qs.ket (RegEncoding.zero : Model.qs.Basis))))) y - recordProb ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (Model.qs.ket (R.dataOne Model.qs)))) y|) / 2 ≤ 0.0046373 ∧
      ∀ T : ℕ → ℕ, ContinuedFractionSearchComplete T →
        0.0086 ≤ weightedSuccess (2 ^ 4096) (cfWeight fixture T)
          (lawSel (Run.logicalOutcome S 157 ∘ proj 0 (Slots.pattern 157)) (R.sourcePulses.eval (MState.init (Model.qs.ket (RegEncoding.zero : Model.qs.Basis))))) := by
  obtain ⟨S, R, b, f, _, init, shared, len, ord, win, last, peak, _, _, troot, inputsOf⟩ := selected31_base51
  have h' := (inputsOf H_syn).canonical
  have init' := init.canonical f.linked
  have hs := f.linked.shape
  have hE := nativeEraseBlock_proof Model.qs
  have phases : ∀ i < R.sched.length, R.PhaseInputs S Model.qs i := fun i hi => (win i hi).2.2.1
  have hw := PulseWindows.of_shared h'.instanceFit.linked shared (windowFamily S R f.linked phases)
  have fiber := h'.pulse_fiber hE hw
  have hsrc := source_zero (qs := Model.qs) hs
  obtain ⟨hports, hcat, _, _, hcard⟩ := external_ports hs
  obtain ⟨_, _, hsum, hT⟩ := initializer_cost hs
  have win' : ∀ (i : ℕ) (hi : i < R.sched.length),
      let a := f.linked.selectedArithmetic hi Model.qs
      ProviderMatch R (S i) i ∧ SelectedSyntax Model.qs f.linked i hi ∧
      R.PhaseInputs S Model.qs i ∧
      R.site1 i ≠ .id ∧ R.RoundReady S Model.qs (R.dataOne Model.qs) i ∧
      Joint book1 u1 tree1 a.u1.rows 1 u1Root tu1Root siteS1 siteT1 ∧
      Joint book2 u2 tree2 a.u2.rows 2 u2Root tu2Root siteS2 siteT2 ∧
      Joint book5 u5 tree5 a.u5.rows 5 u5Root tu5Root siteS5 siteT5 ∧
      sites R i (R.sched.getD i 0) = [tag (S i).site1 book1, tag (S i).site2 book2, tag (S i).site5 book5] := by
    intro i hi
    have w := win i hi
    dsimp only at w ⊢
    exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, f.linked.round_ready init' hi, w.2.2.2.2.2⟩
  have hflip : flipB (qs := Model.qs) (W1.Lookup.qAt R.data 0) (R.dataOne Model.qs) = RegEncoding.zero := by
    rw [dataOne, flipB_flipB]
  refine ⟨fixture_base, fixture_modulus, S, R, f, init', shared, len, ord, win', last, peak, troot, h',
    ⟨hports, hcat, hcard, hsum, hT⟩, hflip, hsrc, fun o => by rw [hsrc], W1.RunNV.exists_cf, ?_, ?_⟩
  · rw [hsrc]; exact h'.native_tv _ fiber
  · intro T hT'
    rw [hsrc]
    exact h'.native_success_rate _ fiber T hT'

end Shor.VE2.Native.LayoutNV

/-- info: 'Shor.VE2.Native.LayoutNV.selected31_source_order_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.LayoutNV.selected31_source_order_recovery
