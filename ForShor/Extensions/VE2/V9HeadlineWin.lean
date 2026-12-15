/-
Handoff (lane ve, uncommitted): the final V9 headline. It resolves the window-family binder with VE-WinFinal's
`RunLayout.Linked.winHyp_selected`, so the CF result has the single labelled premise `WordAccuracy Model.qs` (D5).
No Ekerå module is imported. The separate Ekerå corollary is in `V9HeadlineWinEkera.lean`.
The result is one-shot CF order recovery, not a factoring probability: `OF_post T`, with verifier `51^d mod N = 1`,
returns `ord 51 N`.

The fixture is IF's admitted instance: `fixture.a = 51` (`ADMISSION.json`) and `fixture.N = ifN`
(`PUBLIC_RSA_INSTANCE.json`). Both are restated literally in the conclusion, and `cfWeight_fixture` unfolds the
event at the literal base. Scope: D5 `WordAccuracy` is the only premise. D4 phase sites are
priced as a source model: physical site pricing is not identified, and the Q/T receipts are IF-convention charges.
-/
import ForShor.Extensions.VE2.V9Headline
import ForShor.Extensions.VE2.LoweredWinSelected

open Shor Shor.W1 Shor.W1.F0 Shor.VE2 Shor.VE2.Native.Words Compose

namespace Shor.VE2.Native.LayoutNV

open Shor.VE2.Native.RunLayout Shor.Reference W1.RunENV D4.Receipt D4.Interpolation TreePeak TCount

/-- VE-WinFinal's constructor, at the reference precision and `Model.qs`. -/
theorem windowFamily : WindowFamily := fun _ _ hl ph => hl.winHyp_selected ph

/-- The CF event at the admitted base, literally: success means `OF_post T` (verifier `51^d mod ifN = 1`) returns
`ord 51 ifN`. -/
theorem cfWeight_fixture (T : ℕ → ℕ) :
    cfWeight fixture T = hitWeight (fun o => OF_post (T := T) (fun d => decide ((51 ^ d) % ifN = 1)) o (2 ^ 4096))
      (ord 51 ifN fixture.coprime) := rfl

/- The V9Guards source guards are in scope here, through V9Headline. If the import is removed, or if the sources
are base-2 or newest-first, these fail. -/
example : fixture.a = 51 ∧ fixture.N = ifN := guard_base
example := @guard_lastPower
example := @Words.rotations_ifOrder
example := @Words.pulseBit_oldestFirst
example := @RunLayout.readoutP_ifOrder
example : Words.ifOrder 3 = [(0, 4), (1, 3), (2, 2)] := Words.ifOrder_3

set_option maxRecDepth 100000 in
/-- **V9 headline (CF order recovery, D5 only).** This is `selected31_order_recovery_of` with
`family := windowFamily`, on the same run (`selected31_base51`), receipts and conclusions. These include the
per-window `ProviderMatch`, whose `provider_table` gives the exact full-address A1/A5 entries, and the final provider
7337 with multiplier 51 and A1(1) = 50. -/
theorem selected31_order_recovery (H_syn : Words.WordAccuracy Model.qs) :
    fixture.a = 51 ∧ fixture.N = ifN ∧
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout) (b : Model.qs.Basis)
      (f : R.ForInstance S fixture),
      R.Prepared S Model.qs b ∧ R.SharedScratch S ∧ R.sched.length = 157 ∧
      ([book1, book2, book5].flatMap fun book => book.entries.map fun e => e.2.index) = List.range 155 ∧
      (∀ (i : ℕ) (hi : i < R.sched.length),
        let a := f.linked.selectedArithmetic hi Model.qs
        ProviderMatch R (S i) i ∧ SelectedSyntax Model.qs f.linked i hi ∧
        R.PhaseInputs S Model.qs i ∧
        R.site1 i ≠ .id ∧ R.RoundReady S Model.qs b i ∧
        Joint book1 u1 tree1 a.u1.rows 1 u1Root tu1Root siteS1 siteT1 ∧
        Joint book2 u2 tree2 a.u2.rows 2 u2Root tu2Root siteS2 siteT2 ∧
        Joint book5 u5 tree5 a.u5.rows 5 u5Root tu5Root siteS5 siteT5 ∧
        sites R i (R.sched.getD i 0) = [tag (S i).site1 book1, tag (S i).site2 book2, tag (S i).site5 book5]) ∧
      (descriptor 156 = (7337, 26, 0) ∧ (S 156).w.k 0 = 51 ∧ (S 156).w.K 1 = 51 ∧
        R.T 156 1 % 2 ^ 2048 = 50) ∧
      R.run.summary = some ⟨6237, 6237, 887083⟩ ∧ R.run.tcount = 7949344108 ∧
      R.Inputs S fixture Model.qs b ∧ (∃ T : ℕ → ℕ, ContinuedFractionSearchComplete T) ∧
      (∑' y, |Cat.push (proj 0 (Slots.pattern 157))
          (recordProb (R.nativePulses.eval (MState.init (Model.qs.ket b)))) y -
        recordProb ((Run.idealRunX S R.sched.length R.cat).eval (MState.init (Model.qs.ket b))) y|) / 2 ≤
          0.0046373 ∧
      ∀ T : ℕ → ℕ, ContinuedFractionSearchComplete T →
        0.0086 ≤ R.succNative S b (proj 0 (Slots.pattern 157)) (cfWeight fixture T) :=
  ⟨fixture_base, fixture_modulus, selected31_order_recovery_of windowFamily H_syn⟩

end Shor.VE2.Native.LayoutNV

/-- info: 'Shor.VE2.Native.LayoutNV.selected31_order_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.LayoutNV.selected31_order_recovery

/-- info: 'Shor.VE2.Native.LayoutNV.cfWeight_fixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.LayoutNV.cfWeight_fixture
