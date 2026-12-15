import ForShor.Extensions.VE2.LayoutProvider
import ForShor.Extensions.VE2.LayoutJoint

/-! C1 selected31 witness. D4 charges are IF source annotations, not an
    implementation price for the reference oracle. This result concerns
    providers and layout; it makes no claim about feedback pulse order. -/
namespace Shor.VE2.Native.LayoutNV
open RunLayout Shor.Reference W1.RunENV D4.Receipt D4.Interpolation TreePeak TCount

/-- The descriptor at index i, the actual selected bit powers, the modular
    multiplier and both halves of every legal table address. -/
structure ProviderMatch {η : ℝ} (R : RunLayout) (s : Setup η) (i : ℕ) : Prop where
  index : i < providerRows.length
  dimensions : (descriptor i).2 = (s.w.A.width, providerOffset i)
  powers : ∀ j < s.w.A.width, s.w.k j = 51 ^ (2 ^ ((descriptor i).2.2 + j)) % ifN
  table : ∀ v < 2 ^ (descriptor i).2.1,
    let k := providerK 51 ifN (descriptor i).2.2 v
    s.w.K v = k ∧ ∃ inv < ifN, (k * inv) % ifN = 1 ∧
      (∀ u < ifN, (k * u) % ifN = 1 → u = inv) ∧
      R.T i v % 2 ^ 2048 = k - 1 ∧ R.T i v / 2 ^ 2048 = (1 + ifN - inv) % ifN ∧
      ifPack 2048 (R.T i v) = ((k - 1) <<< 2048) ||| ((1 + ifN - inv) % ifN)

theorem provider_match {η : ℝ} {S : ℕ → Setup η} {R : RunLayout} {i : ℕ}
    (f : R.ForInstance S fixture) (hi : i < R.sched.length) : ProviderMatch R (S i) i := by
  obtain ⟨index, dims⟩ := provider_index f hi
  refine ⟨index, dims, ?_, provider_table f hi⟩
  intro j hj
  rw [f.powers i hi j (by rwa [(f.linked.window i hi).width]), dims,
    RunLayout.offset, f.linked.shape.sched]
  rfl

/-- One existential for the corrected base, shared scratch, the ordered D4
    books, the selected providers and both annotated walks. -/
theorem selected31_base51 :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout) (b : Model.qs.Basis)
      (f : R.ForInstance S fixture),
      fixture.a = 51 ∧ R.Prepared S Model.qs b ∧ R.SharedScratch S ∧ R.sched.length = 157 ∧
      ([book1, book2, book5].flatMap fun book => book.entries.map fun e => e.2.index) = List.range 155 ∧
      (∀ (i : ℕ) (hi : i < R.sched.length),
        let a := f.linked.selectedArithmetic hi Model.qs
        ProviderMatch R (S i) i ∧ SelectedSyntax Model.qs f.linked i hi ∧
        R.PhaseInputs S Model.qs i ∧ R.site1 i ≠ .id ∧ R.RoundReady S Model.qs b i ∧
        Joint book1 u1 tree1 a.u1.rows 1 u1Root tu1Root siteS1 siteT1 ∧
        Joint book2 u2 tree2 a.u2.rows 2 u2Root tu2Root siteS2 siteT2 ∧
        Joint book5 u5 tree5 a.u5.rows 5 u5Root tu5Root siteS5 siteT5 ∧
        sites R i (R.sched.getD i 0) = [tag (S i).site1 book1, tag (S i).site2 book2, tag (S i).site5 book5]) ∧
      (descriptor 156 = (7337, 26, 0) ∧ (S 156).w.k 0 = 51 ∧ (S 156).w.K 1 = 51 ∧
        R.T 156 1 % 2 ^ 2048 = 50) ∧
      R.run.summary = some ⟨6237, 6237, 887083⟩ ∧
      R.run.summary = TreePeak.summary runDag runRoot ∧
      some R.run.tcount = TCount.tcount tDag tRunRoot ∧ R.run.tcount = 7949344108 ∧
      (Words.WordAccuracy Model.qs → R.Inputs S fixture Model.qs b) := by
  obtain ⟨S, R, b, f, init, shared, len, indices, windows, roots⟩ := selected31_d4_ordered_receipts
  exact ⟨S, R, b, f, fixture_base, init, shared, len, indices,
    fun _ hi => ⟨provider_match f hi, windows _ hi⟩, final_multiplier f, roots⟩

#print axioms provider_match
#print axioms selected31_base51
end Shor.VE2.Native.LayoutNV
