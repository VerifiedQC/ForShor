import ForShor.Extensions.VE2.ParticipantD4ShortFirst

/-
# Independent meter checks for the priced D4 interface

The retired `PriceRegenerationObligation` had a syntactic clause about
`sitePriceOf R` on the *source* `comps`.  Because `sitePriceOf_comps` fixed
those entries to `siteS1/siteS2/siteS5` and `siteT1/siteT2/siteT5`, that clause
forced the source tariff.  The historical obstruction is preserved below as a
statement about the retired clause only; it is **not** a theorem about the
current obligation.

The current interface reads `sitePriceOfWith R (gateSitePrice price R)` on
`compsPriced`, so the syntactic clause is automatic and no longer forces source
prices.  This file supplies independent consumer checks for:

* source specialization (`compsPriced`/`windowPriced`/`runPriced` recover the
  source model, including `7,950,409,068`);
* price sensitivity (the run T changes exactly with the per-window site T sum;
  summary-only changes do not move T);
* action/cleanup independence (`toX`, `prep`, `unprep`, window `pre`/`post` are
  unchanged);
* negative controls (`T+1`, stale source annotation, identity body);
* the genuine D4 expansion obligation, stated as an obligation only.

No `price`, no `Ok`, and no `D4ExpansionObligation` witness is supplied.  In
particular, `Ok := fun _ _ => True` is used only in non-forcing/body-blindness
controls and is explicitly not an expansion certificate.
-/

namespace Shor.VE2.Native.LayoutNV

open Shor
open Shor.VE2.Native
open Shor.VE2.TreePeak
open Shor.VE2.TCount
open RunLayout

/-! ## The source `comps` still carry the fixed annotation

This is the source-model fact behind the retired obstruction.  It is proved
here from `compsPriced_source` and `sitePriceOfWith_eq`, so the meter does not
depend on the removed baseline `sitePriceOf_comps`. -/

theorem source_sitePriceOf (R : RunLayout) (i c : ℕ) :
    sitePriceOf R i c =
      [(R.site1 i, siteS1, siteT1),
       (R.site2 i, siteS2, siteT2),
       (R.site5 i, siteS5, siteT5)] := by
  have h := sitePriceOfWith_eq R (fun _ => sourceSitePrice) i c
  unfold sitePriceOfWith at h
  rw [compsPriced_source] at h
  simpa only [sitePriceOf, sourceSitePrice] using h

/-! ## Retired clause: the historical fixed-tariff obstruction

These statements preserve the old meter result in its correct scope.  The
clause below is the *retired* second clause of the old obligation.  It is
unsatisfiable by any price that differs from the source tariff.  The current
`PriceRegenerationObligation` no longer contains this clause. -/

/-- The retired syntactic price clause on the source `comps`. -/
def RetiredSitePriceClause (R : RunLayout) (price : LowGate → Summary × ℕ)
    (i : ℕ) : Prop :=
  sitePriceOf R i (R.sched.getD i 0) =
    [(R.site1 i, (price (R.site1 i)).1, (price (R.site1 i)).2),
     (R.site2 i, (price (R.site2 i)).1, (price (R.site2 i)).2),
     (R.site5 i, (price (R.site5 i)).1, (price (R.site5 i)).2)]

/-- The stale source-tariff values on the three executed site roles. -/
def SourcePriced (R : RunLayout) (price : LowGate → Summary × ℕ) : Prop :=
  ∀ i, i < R.sched.length →
    price (R.site1 i) = (siteS1, siteT1) ∧
    price (R.site2 i) = (siteS2, siteT2) ∧
    price (R.site5 i) = (siteS5, siteT5)

/-- A price that differs from the source tariff on at least one executed site. -/
def MutatedAt (R : RunLayout) (price : LowGate → Summary × ℕ) : Prop :=
  ∃ i : ℕ, i < R.sched.length ∧
    (price (R.site1 i) ≠ (siteS1, siteT1) ∨
     price (R.site2 i) ≠ (siteS2, siteT2) ∨
     price (R.site5 i) ≠ (siteS5, siteT5))

/-- Historical obstruction: the retired clause forces the source tariff. -/
theorem retiredClause_forces_sourcePrice {R : RunLayout}
    {price : LowGate → Summary × ℕ} {i : ℕ}
    (h : RetiredSitePriceClause R price i) :
    price (R.site1 i) = (siteS1, siteT1) ∧
    price (R.site2 i) = (siteS2, siteT2) ∧
    price (R.site5 i) = (siteS5, siteT5) := by
  unfold RetiredSitePriceClause at h
  rw [source_sitePriceOf] at h
  injection h with e1 e23
  injection e23 with e2 e3
  injection e3 with e5 e0
  have p1 : price (R.site1 i) = (siteS1, siteT1) := by
    injection e1 with hg1 ep1
    injection ep1 with es1 et1
    exact Prod.ext es1.symm et1.symm
  have p2 : price (R.site2 i) = (siteS2, siteT2) := by
    injection e2 with hg2 ep2
    injection ep2 with es2 et2
    exact Prod.ext es2.symm et2.symm
  have p5 : price (R.site5 i) = (siteS5, siteT5) := by
    injection e5 with hg5 ep5
    injection ep5 with es5 et5
    exact Prod.ext es5.symm et5.symm
  exact ⟨p1, p2, p5⟩

theorem sourcePriced_of_retiredClause {R : RunLayout}
    {price : LowGate → Summary × ℕ}
    (h : ∀ i, i < R.sched.length → RetiredSitePriceClause R price i) :
    SourcePriced R price :=
  fun i hi => retiredClause_forces_sourcePrice (h i hi)

/-- Historical obstruction: no mutated price satisfies the retired clause. -/
theorem no_retiredClause_of_mutated {R : RunLayout}
    {price : LowGate → Summary × ℕ} (h : MutatedAt R price) :
    ¬ ∀ i, i < R.sched.length → RetiredSitePriceClause R price i := by
  intro ho
  obtain ⟨i, hi, hne⟩ := h
  have hs := retiredClause_forces_sourcePrice (ho i hi)
  rcases hne with h1 | h2 | h5
  · exact h1 hs.1
  · exact h2 hs.2.1
  · exact h5 hs.2.2

/-- The old `SourcePriced` is the new `StaleSourcePrice`. -/
theorem sourcePriced_iff_stale (R : RunLayout)
    (price : LowGate → Summary × ℕ) :
    SourcePriced R price ↔ StaleSourcePrice R price :=
  Iff.rfl

/-! ## Source specialization of the priced interface -/

theorem meter_source_specialization (R : RunLayout) (i c : ℕ) :
    compsPriced R (fun _ => sourceSitePrice) i c = R.comps i c ∧
    windowPriced R (fun _ => sourceSitePrice) i = R.window i ∧
    runPriced R (fun _ => sourceSitePrice) = R.run :=
  ⟨compsPriced_source R i c, windowPriced_source R i, runPriced_source R⟩

/-- The priced site entries specialize to the source-comps entries. -/
theorem meter_sitePriceOfWith_source (R : RunLayout) (i c : ℕ) :
    sitePriceOfWith R (fun _ => sourceSitePrice) i c = sitePriceOf R i c := by
  rw [source_sitePriceOf]
  simpa only [sourceSitePrice] using
    (sitePriceOfWith_eq R (fun _ => sourceSitePrice) i c)

/-- Source specialization recovers the original run T. -/
theorem meter_runPriced_source_tcount (R : RunLayout) :
    (runPriced R (fun _ => sourceSitePrice)).tcount = R.run.tcount := by
  rw [runPriced_source]

set_option maxRecDepth 100000 in
/-- Source specialization recovers the fixed 25-first total. -/
theorem meter_source_shortFirst_total (R : RunLayout) (hw : R.FixedHardware)
    (hs : R.sched = shortFirst) :
    (runPriced R (fun _ => sourceSitePrice)).tcount = 7950409068 := by
  rw [runPriced_source,
    RunLayout.schedule_tcount R hw (by rw [hs]; exact shortFirst_fits), hs]
  decide +kernel

/-! ## Price sensitivity

The run T depends on the site prices only through the per-window T fields.
Consequently summary-only edits do not move T, while any change in the total
site T does. -/

theorem meter_tcount_eq_of_siteT_eq (R : RunLayout) (π π' : ℕ → SitePrice)
    (h : ∀ i, (π i).t1 = (π' i).t1 ∧
              (π i).t2 = (π' i).t2 ∧
              (π i).t5 = (π' i).t5) :
    (runPriced R π).tcount = (runPriced R π').tcount := by
  have h1 := runPriced_tcount_add R π
  have h2 := runPriced_tcount_add R π'
  have hsum :
      ((List.range R.sched.length).map
        (fun i => (π i).t1 + (π i).t2 + (π i).t5)).sum =
      ((List.range R.sched.length).map
        (fun i => (π' i).t1 + (π' i).t2 + (π' i).t5)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    have h' := h i
    omega
  omega

/-- Summary-only price edits leave the run T unchanged. -/
theorem meter_tcount_summary_blind (R : RunLayout) (π : ℕ → SitePrice)
    (s1 s2 s5 : Summary) :
    (runPriced R
      (fun i => { (π i) with s1 := s1, s2 := s2, s5 := s5 })).tcount =
      (runPriced R π).tcount := by
  apply meter_tcount_eq_of_siteT_eq
  intro i
  exact ⟨rfl, rfl, rfl⟩

/-- Any change in the per-window site T sum changes the run T. -/
theorem meter_tcount_ne_of_siteT_sum_ne (R : RunLayout) (π π' : ℕ → SitePrice)
    (h : ((List.range R.sched.length).map
          (fun i => (π i).t1 + (π i).t2 + (π i).t5)).sum ≠
         ((List.range R.sched.length).map
          (fun i => (π' i).t1 + (π' i).t2 + (π' i).t5)).sum) :
    (runPriced R π).tcount ≠ (runPriced R π').tcount :=
  runPriced_tcount_ne_of_sum_ne R π π' h

/-- A one-T U2 mutation of the source tariff. -/
def bumpedU2SourcePrice : SitePrice :=
  { sourceSitePrice with t2 := siteT2 + 1 }

set_option maxRecDepth 100000 in
/-- Concrete price-sensitivity control on the 25-first schedule. -/
theorem meter_source_ne_bumpedU2 (R : RunLayout) (_hw : R.FixedHardware)
    (hs : R.sched = shortFirst) :
    (runPriced R (fun _ => sourceSitePrice)).tcount ≠
      (runPriced R (fun _ => bumpedU2SourcePrice)).tcount := by
  apply runPriced_tcount_ne_of_sum_ne
  rw [hs, shortFirst_length]
  decide +kernel

/-! ## Action and cleanup independence -/

theorem meter_window_action_independent (R : RunLayout) (π : ℕ → SitePrice)
    (i : ℕ) :
    (windowPriced R π i).toX = (R.window i).toX ∧
    (windowPriced R π i).pre = (R.window i).pre ∧
    (windowPriced R π i).post = (R.window i).post ∧
    (windowPriced R π i).readout = (R.window i).readout :=
  ⟨windowPriced_toX R π i, rfl, rfl, rfl⟩

theorem meter_run_action_cleanup_independent (R : RunLayout)
    (π : ℕ → SitePrice) :
    (runPriced R π).toX = R.run.toX ∧
    (runPriced R π).prep = R.run.prep ∧
    (runPriced R π).unprep = R.run.unprep :=
  ⟨runPriced_toX R π, rfl, rfl⟩

/-- The priced run has the original catalyst preparation and cleanup T. -/
theorem meter_cleanup_tcost_independent (R : RunLayout)
    (π : ℕ → SitePrice) :
    (runPriced R π).prep.tcost = R.run.prep.tcost ∧
    (runPriced R π).unprep.tcost = R.run.unprep.tcost :=
  ⟨rfl, rfl⟩

/-! ## Negative control: `T+1` -/

/-- Generic `T+1` control at any executed site role.  A body-sensitive
certificate (`OkUnique`) cannot accept both a price and its one-T mutation. -/
theorem meter_obligation_TPlusOne_fails_at {R : RunLayout}
    {price : LowGate → Summary × ℕ} {Ok : LowGate → Summary × ℕ → Prop}
    (hu : OkUnique Ok) (h : PriceRegenerationObligation R price Ok)
    (g : LowGate) (i : ℕ) (hi : i < R.sched.length)
    (hg : g = R.site1 i ∨ g = R.site2 i ∨ g = R.site5 i) :
    ¬ PriceRegenerationObligation R (plusOneGate g price) Ok := by
  intro hm
  have h₁ : plusOneGate g price g = ((price g).1, (price g).2 + 1) := by
    classical
    simp [plusOneGate]
  have ho : Ok g (price g) := by
    rcases hg with h' | h' | h'
    · rw [h']
      exact (h.1 i hi).1
    · rw [h']
      exact (h.1 i hi).2.1
    · rw [h']
      exact (h.1 i hi).2.2
  have hm' : Ok g (plusOneGate g price g) := by
    rcases hg with h' | h' | h'
    · subst h'
      exact (hm.1 i hi).1
    · subst h'
      exact (hm.1 i hi).2.1
    · subst h'
      exact (hm.1 i hi).2.2
  rw [h₁] at hm'
  have heq := hu _ _ _ _ ho hm'
  omega

/-- `T+1` at the U1 site.  This is the new-interface form of the old control:
it tests the independent `Ok`, not a fixed source annotation. -/
theorem T_plus_one_fails {R : RunLayout}
    {price : LowGate → Summary × ℕ} {Ok : LowGate → Summary × ℕ → Prop}
    (hu : OkUnique Ok) (h : PriceRegenerationObligation R price Ok)
    (i : ℕ) (hi : i < R.sched.length) :
    ¬ PriceRegenerationObligation R (plusOneGate (R.site1 i) price) Ok :=
  meter_obligation_TPlusOne_fails_at hu h (R.site1 i) i hi (Or.inl rfl)

theorem meter_shortFirst_TPlusOne_fails {R : RunLayout}
    {price : LowGate → Summary × ℕ} {Ok : LowGate → Summary × ℕ → Prop}
    (hu : OkUnique Ok) (h : ShortFirstPriceRegeneration R price Ok)
    (i : ℕ) (hi : i < R.sched.length) :
    ¬ ShortFirstPriceRegeneration R (plusOneGate (R.site1 i) price) Ok := by
  intro hm
  exact T_plus_one_fails hu h.2.2.1 i hi hm.2.2.1

/-! ## Negative control: stale source annotation -/

/-- A stale annotation is not self-certifying: the obligation still requires
the independent `Ok` certificate at the source tuples. -/
theorem meter_stale_requires_Ok {R : RunLayout}
    {price : LowGate → Summary × ℕ} {Ok : LowGate → Summary × ℕ → Prop}
    (h : PriceRegenerationObligation R price Ok)
    (hs : StaleSourcePrice R price) (i : ℕ) (hi : i < R.sched.length) :
    Ok (R.site1 i) (siteS1, siteT1) ∧
    Ok (R.site2 i) (siteS2, siteT2) ∧
    Ok (R.site5 i) (siteS5, siteT5) :=
  stale_annotation_requires_Ok h hs i hi

/-- The new interface does not force the stale source tariff.  The witness uses
`Ok := fun _ _ => True` only to prove non-forcing; it is not an expansion
certificate. -/
theorem meter_mutated_allowed_trivial_Ok (R : RunLayout)
    (hw : R.FixedHardware) (hs : R.sched = shortFirst) :
    ∃ price : LowGate → Summary × ℕ,
      MutatedAt R price ∧
      PriceRegenerationObligation R price (fun _ _ => True) := by
  let price : LowGate → Summary × ℕ := fun _ => (siteS1, siteT1 + 1)
  have hlen : 0 < R.sched.length := by
    rw [hs, shortFirst_length]
    decide
  have fits : FitsWindows R.sched := by
    rw [hs]
    exact shortFirst_fits
  refine ⟨price, ⟨0, hlen, Or.inl ?_⟩, obligation_of_true R hw fits price⟩
  show (siteS1, siteT1 + 1) ≠ (siteS1, siteT1)
  intro h
  have ht := congrArg Prod.snd h
  dsimp at ht
  omega

/-- `ShortFirstPriceRegeneration` is not source-forced either.  Again, the
trivial `Ok` is a non-forcing control, not a D4 expansion. -/
theorem meter_regeneration_not_source_forced (R : RunLayout)
    (hw : R.FixedHardware) (hs : R.sched = shortFirst) :
    ∃ price : LowGate → Summary × ℕ,
      ¬ StaleSourcePrice R price ∧
      ShortFirstPriceRegeneration R price (fun _ _ => True) :=
  shortFirstRegeneration_not_source_forced R hw hs

/-! ## Negative control: identity body -/

/-- Historical/source side: on the source `comps`, the fixed annotation
survives an identity-body mutation.  This is the old body-blind charge. -/
theorem identity_annotation_survives (R : RunLayout) (i c : ℕ) :
    sitePriceOf (withIdSites R) i c =
      [(.id, siteS1, siteT1), (.id, siteS2, siteT2), (.id, siteS5, siteT5)] := by
  simpa [withIdSites] using source_sitePriceOf (withIdSites R) i c

/-- Priced side: the new component list reports the supplied price for the
identity bodies, not the source annotation. -/
theorem meter_identity_priced_reads_supplied (R : RunLayout)
    (π : ℕ → SitePrice) (i c : ℕ) :
    sitePriceOfWith (withIdSites R) π i c =
      [(.id, (π i).s1, (π i).t1),
       (.id, (π i).s2, (π i).t2),
       (.id, (π i).s5, (π i).t5)] :=
  sitePriceOfWith_id R π i c

/-- In particular, a bumped supplied price is read on identity bodies.  The
syntactic clause is therefore body-blind; it cannot reject identity. -/
theorem meter_identity_priced_not_source (R : RunLayout) (i c : ℕ) :
    sitePriceOfWith (withIdSites R) (fun _ => bumpedSourcePrice) i c =
      [(.id, siteS1, siteT1 + 1),
       (.id, siteS2, siteT2),
       (.id, siteS5, siteT5)] := by
  simpa [bumpedSourcePrice, sourceSitePrice] using
    (sitePriceOfWith_id R (fun _ => bumpedSourcePrice) i c)

/-- `FixedHardware` does not look at the three site fields. -/
theorem fixedHardware_withIdSites {R : RunLayout} (hw : R.FixedHardware) :
    (withIdSites R).FixedHardware := by
  unfold FixedHardware
  exact ⟨hw.n, hw.m, hw.k, hw.g, hw.p, hw.N, hw.data, hw.work, hw.bank, hw.cat,
    hw.pool, hw.hp, hw.sched, hw.nodup⟩

/-- Body-blindness control: with a trivial `Ok`, even identity bodies satisfy
the priced-run/syntactic clauses.  Thus only a genuine `Ok` can reject the
identity body; this theorem is not an identity-price certificate. -/
theorem meter_identity_obligation_trivial (R : RunLayout)
    (hw : R.FixedHardware) (fits : FitsWindows R.sched)
    (price : LowGate → Summary × ℕ) :
    PriceRegenerationObligation (withIdSites R) price (fun _ _ => True) := by
  apply obligation_of_true (withIdSites R) (fixedHardware_withIdSites hw)
  simpa [withIdSites] using fits

/-- Semantic identity control: a linked layout with U1 `.id` cannot satisfy
`PhaseInputs`.  This is independent of the price interface. -/
theorem identity_site_rejected {η : ℝ} {qs : QSemantics}
    [RegEncoding qs.Basis] [LowerGateClass qs]
    [GateSemanticsFacts qs] [MeasureClass qs]
    {R : RunLayout} {S : ℕ → Setup η} {ws : List ℕ} {i : ℕ}
    (hw : R.FixedHardware) (h : R.LinkedOn S ws) (hi : i < R.sched.length)
    (hid : R.site1 i = .id) : ¬ R.PhaseInputs S qs i :=
  RunLayout.reject_identity_on hw h hi hid

/-! ## The genuine D4 expansion obligation (statement only)

`Expanded g (s,t)` must mean: `(s,t)` is the allocation summary and
IF-convention T count of an independently checked expansion of the actual
LowGate body `g`.  The baseline has no such expansion for the installed D4
reference gates, so this module supplies neither `Expanded` nor a witness.

The Lean conditions below are the minimum shape of a genuine meter: a
body-sensitive unique T, rejection of the source tariff for identity bodies,
and a price satisfying the priced-run obligation with `Expanded` as `Ok`.
Non-circularity—`Expanded` must come from a real expansion, not from source
annotations or `True`—is an external requirement on its definition. -/

def D4ExpansionObligation (R : RunLayout) (Expanded : LowGate → Summary × ℕ → Prop) :
    Prop :=
  OkUnique Expanded ∧
  (∀ s : Summary,
    ¬ Expanded .id (s, siteT1) ∧
    ¬ Expanded .id (s, siteT2) ∧
    ¬ Expanded .id (s, siteT5)) ∧
  ∃ price : LowGate → Summary × ℕ, PriceRegenerationObligation R price Expanded

/-- A genuine expansion certificate would yield the 25-first regeneration
package.  This is conditional; no certificate is asserted. -/
theorem shortFirstRegeneration_of_D4Expansion {R : RunLayout}
    {Expanded : LowGate → Summary × ℕ → Prop}
    (hw : R.FixedHardware) (hs : R.sched = shortFirst)
    (h : D4ExpansionObligation R Expanded) :
    ∃ price : LowGate → Summary × ℕ,
      ShortFirstPriceRegeneration R price Expanded := by
  unfold D4ExpansionObligation at h
  obtain ⟨_, _, price, hob⟩ := h
  exact ⟨price, shortFirstPriceRegeneration_of_obligation R hw hs price Expanded hob⟩

/-- The trivial `Ok` is not a genuine expansion certificate. -/
theorem not_D4ExpansionObligation_true (R : RunLayout) :
    ¬ D4ExpansionObligation R (fun _ _ => True) := by
  intro h
  unfold D4ExpansionObligation at h
  exact (h.2.1 siteS1).1 trivial

/-! ## Exact native-term accounting

These definitions isolate the native terms without assigning any price to a
U1/U2/U5 body. -/

/-- `pricedWindowT` with zero site T is exactly the native window price. -/
theorem pricedWindowT_zero (c : ℕ) (s1 s2 s5 : Summary) :
    pricedWindowT c ⟨s1, s2, s5, 0, 0, 0⟩ = nativeWindowPrice c := by
  rw [pricedWindowT_eq_native]
  simp

/-- Catalyst pair plus 4096-bit readout, then the 25-first native windows. -/
theorem shortFirst_native_base :
    12127284 + nativeWindowPrice 25 + 15 * nativeWindowPrice 27 +
      141 * nativeWindowPrice 26 = 1764725248 := by
  rw [nativeWindowPrice_25, nativeWindowPrice_27, nativeWindowPrice_26]

/-! ## Exact fixed-tariff arithmetic (negative-control values only)

These identities isolate the source terms.  They do not assign any price to a
U1/U2/U5 body and must not be read as an expanded-price claim. -/

theorem source_siteT : siteT1 + siteT2 + siteT5 = 39399260 := by
  decide +kernel

theorem shortFirst_fixed_site_total :
    157 * (siteT1 + siteT2 + siteT5) = 6185683820 := by
  decide +kernel

theorem shortFirst_nonsite_base :
    7950409068 - 157 * (siteT1 + siteT2 + siteT5) = 1764725248 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem shortFirst_fixed_total : scheduleT shortFirst = 7950409068 := by
  decide +kernel

theorem shortFirst_fixed_decomposition :
    scheduleT shortFirst =
      1764725248 + 157 * (siteT1 + siteT2 + siteT5) := by
  calc
    scheduleT shortFirst = 7950409068 := shortFirst_fixed_total
    _ = 1764725248 + 157 * (siteT1 + siteT2 + siteT5) := by decide +kernel

set_option maxRecDepth 100000 in
/-- The priced schedule formula specialized to the source tariff. -/
theorem meter_pricedScheduleT_source :
    pricedScheduleT shortFirst (fun _ => sourceSitePrice) = 7950409068 := by
  rw [pricedScheduleT_shortFirst]
  have hconst :
      ((List.range 157).map fun _ =>
        (sourceSitePrice.t1 + sourceSitePrice.t2 + sourceSitePrice.t5)).sum =
        157 * (siteT1 + siteT2 + siteT5) := by
    decide +kernel
  rw [hconst]
  decide +kernel

end Shor.VE2.Native.LayoutNV