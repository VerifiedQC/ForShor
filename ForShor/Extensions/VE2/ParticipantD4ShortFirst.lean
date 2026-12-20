import ForShor.Extensions.VE2.ParticipantInstall
import ForShor.Extensions.VE2.LayoutWitness

/-! # Concrete D4 application: the 25-first changed schedule

The schedule is `25 :: 15×27 ++ 141×26` (157 windows, 4096 bits).  Starting
from the structural `LinkedOn + FixedHardware` witness, we install the D4
reference sites and prove that the *installed* layout has real, non-identity
U1/U2/U5 gates, `PhaseInputs`, `LocalSites`, the U4 witness, validity and the
original capacity.  No physical recovery or price claim is made here. -/

namespace Shor.VE2.Native.LayoutNV

open Shor
open Shor.VE2.Native
open Shor.VE2.TreePeak
open Shor.VE2.TCount
open RunLayout Shor.Reference W1.RunENV
open D4

/-- 25-first: one 25-bit window, then 15 of width 27 and 141 of width 26. -/
def shortFirst : List ℕ := 25 :: (List.replicate 15 27 ++ List.replicate 141 26)

set_option maxRecDepth 100000 in
theorem shortFirst_fits : FitsWindows shortFirst := by
  unfold FitsWindows shortFirst
  decide +kernel

set_option maxRecDepth 100000 in
theorem shortFirst_length : shortFirst.length = 157 := by
  decide +kernel

/-- Selected D4 arithmetic on a `LinkedOn + FixedHardware` witness.  Only the
fixture modulus and the two active widths are needed; the address width is
irrelevant to the U1/U2/U5 operand reads. -/
noncomputable def selectedRowsOn {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {ws : List ℕ}
    (h : R.LinkedOn S ws) (hw : R.FixedHardware) : R.ArithmeticAt S Model.qs :=
  fun i hi => selectedArithmetic (S i) Model.qs
    ((h.window i hi).modulus.symm.trans (show R.N = ifN from hw.N))
    (by
      have hd : R.data.width = 2048 := hw.data
      rw [← (h.window i hi).data]
      exact hd)
    (by
      have hw' : R.work.width = 2106 := hw.work
      rw [← (h.window i hi).work]
      exact hw')

/-- The installed 25-first witness.  The environment and private-wire
statements are the `MatchWindow` facts on the installed layout; the generic
preservation facts are `InstallFacts` in `ParticipantInstall`. -/
theorem shortFirst_real_sites :
    ∃ (S₀ : ℕ → Setup (referencePrecision ℓe))
      (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout) (b : Model.qs.Basis)
      (_f : R.ForInstanceOn S shortFirst fixture),
      (∃ (R₀ : RunLayout), R₀.FixedHardware ∧ R₀.ForInstanceOn S₀ shortFirst fixture) ∧
      R.FixedHardware ∧ R.sched = shortFirst ∧
      R.Prepared S Model.qs b ∧ R.SharedScratch S ∧
      27 ≤ (S 0).w.anc.width ∧
      (∀ q ∉ R.data.qubits, RegEncoding.bit q b = false) ∧
      (∀ i, (S i).w = (S₀ i).w) ∧
      (∀ i, (S i).w.env = (S₀ i).w.env) ∧
      (∀ i, privateWires (S i) = privateWires (S₀ i)) ∧
      (∀ i (_hi : i < R.sched.length),
        R.LocalSites i ∧ R.PhaseInputs S Model.qs i ∧ R.site1 i ≠ .id ∧
        Nonempty (S i).U4Inst ∧ (S i).Valid Model.qs b) ∧
      (∀ i (_hi : i < R.sched.length),
        (S i).w.env.N = R.N ∧ (S i).w.env.data.active = R.data ∧
        (S i).w.env.work.active = R.work ∧
        (R.cat.qubits ++ R.hp.qubits ++ R.pool.qubits).Disjoint (privateWires (S i))) ∧
      (∀ i < shortFirst.length, R.T i = Participant.table shortFirst i) := by
  obtain ⟨S₀, R₀, b, fixed₀, f₀, prep₀, shared₀, cap₀, off₀, tables₀⟩ :=
    structural_on shortFirst shortFirst_fits
  let a : R₀.ArithmeticAt S₀ Model.qs := selectedRowsOn f₀.linked fixed₀
  let T : ℕ → Setup (referencePrecision ℓe) := referenceSetupOn f₀.linked fixed₀ a
  let R : RunLayout := R₀.withSites T
  have facts : InstallFacts f₀.linked fixed₀ a := installFacts _ _ _
  have fin : R.ForInstanceOn T shortFirst fixture := f₀.install_reference fixed₀ a
  have hfixed : R.FixedHardware := fixed₀.withSites T
  have prep : R.Prepared T Model.qs b := prep₀.install_reference_on f₀.linked fixed₀ a
  have shared : R.SharedScratch T := shared₀.install_reference_on f₀.linked fixed₀ a
  have phases : ∀ i (hi : i < R.sched.length), R.PhaseInputs T Model.qs i := by
    intro i hi
    exact f₀.linked.reference_phasesOn fixed₀ a i hi
  have cap : 27 ≤ (T 0).w.anc.width := capacity_install f₀.linked fixed₀ a cap₀
  refine ⟨S₀, T, R, b, fin, ⟨R₀, fixed₀, f₀⟩, hfixed, fin.linked.sched,
    prep, shared, cap, off₀, facts.w, facts.env, facts.privateWires, ?_, ?_, ?_⟩
  · intro i hi
    have w := fin.linked.window i hi
    have ph := phases i hi
    have nonid : R.site1 i ≠ .id :=
      LinkedOn.site1_ne_id hfixed fin.linked hi ph
    exact ⟨w.physical, ph, nonid, w.signed, prep.valid i hi⟩
  · intro i hi
    have w := fin.linked.window i hi
    exact ⟨w.modulus.symm, w.data.symm, w.work.symm, w.separate⟩
  · intro i hi
    exact tables₀ i hi

/-! ## Price regeneration

The installed layout's source `comps` still carry the fixed IF annotations
`siteS1/siteS2/siteS5` and `siteT1/siteT2/siteT5`.  Those are source-tree
charges, not an independently expanded price of the installed D4 reference
circuits.  The definitions below make the price a parameter of a *new*
component list, window and run, so a genuine expansion can be accepted without
being forced back to the source tariff.  The original `comps`, `window`, `run`
and their source-price theorems are untouched. -/

/-- The site entries of a window's component list, in execution order. -/
def sitePriceOf (R : RunLayout) (i c : ℕ) : List (LowGate × Summary × ℕ) :=
  (R.comps i c).filterMap fun comp =>
    match comp with
    | .site g _ s t => some (g, s, t)
    | _ => none

/-- A per-window U1/U2/U5 price: allocation summaries and IF-convention T. -/
structure SitePrice where
  s1 : Summary
  s2 : Summary
  s5 : Summary
  t1 : ℕ
  t2 : ℕ
  t5 : ℕ

/-- The fixed source tariff as a `SitePrice`. -/
def sourceSitePrice : SitePrice :=
  ⟨siteS1, siteS2, siteS5, siteT1, siteT2, siteT5⟩

/-- The price of the three sites of window `i` induced by a gate-price
function.  This is the only place where the independently supplied price
enters the priced run. -/
def gateSitePrice (price : LowGate → Summary × ℕ) (R : RunLayout) (i : ℕ) : SitePrice :=
  { s1 := (price (R.site1 i)).1
    s2 := (price (R.site2 i)).1
    s5 := (price (R.site5 i)).1
    t1 := (price (R.site1 i)).2
    t2 := (price (R.site2 i)).2
    t5 := (price (R.site5 i)).2 }

/-- The components of window `i` with independently supplied site prices.
Native components, site bodies and site input footprints are unchanged. -/
def compsPriced (R : RunLayout) (π : ℕ → SitePrice) (i c : ℕ) : List NComp :=
  [.native (R.lookupP i c) R.iface,
    .site (R.site1 i) (R.data.qubits ++ R.L1 ++ R.work.qubits ++ R.cat.qubits).toFinset
      (π i).s1 (π i).t1,
    .native (NProg.adj (R.qftP R.workQ)) R.iface,
    .native (R.qftP R.dcQ) R.iface,
    .site (R.site2 i) (R.work.qubits ++ R.dc ++ R.cat.qubits).toFinset
      (π i).s2 (π i).t2,
    .native (NProg.adj (R.qftP R.dcQ)) R.iface,
    .native R.u3P R.iface,
    .native (R.u4P i) R.iface,
    .native (R.qftP R.workQ) R.iface,
    .site (R.site5 i) (R.dc ++ R.L5 ++ R.work.qubits ++ R.cat.qubits).toFinset
      (π i).s5 (π i).t5,
    .native (R.eraseP i c) R.iface]

/-- The site entries of the *priced* component list. -/
def sitePriceOfWith (R : RunLayout) (π : ℕ → SitePrice) (i c : ℕ) :
    List (LowGate × Summary × ℕ) :=
  (compsPriced R π i c).filterMap fun comp =>
    match comp with
    | .site g _ s t => some (g, s, t)
    | _ => none

/-- Window `i` with independently supplied site prices.  `pre`, `post`,
readout, live set and bank are the original ones. -/
def windowPriced (R : RunLayout) (π : ℕ → SitePrice) (i : ℕ) : NWindow :=
  { R.window i with comps := compsPriced R π i (R.sched.getD i 0) }

/-- The run with independently supplied site prices.  Catalyst preparation,
cleanup, live set and pool are the original ones. -/
def runPriced (R : RunLayout) (π : ℕ → SitePrice) : NRun :=
  { R.run with windows := (List.range R.sched.length).map (windowPriced R π) }

/-- Window T with independently supplied U1/U2/U5 prices.  All native terms
are exactly those of `winTF`; only the three site charges vary. -/
def pricedWindowT (c : ℕ) (p : SitePrice) : ℕ :=
  TCount.lookupT 2048 7 c + p.t1 + TCount.qftT 2106 31 + TCount.qftT 2049 31 + p.t2 +
    TCount.qftT 2049 31 + TCount.u3T 2048 + TCount.u4NativeT + TCount.qftT 2106 31 +
    p.t5 + TCount.eraseT c

/-- Run T with independently supplied per-window site prices.  Catalyst
preparation and cleanup are the fixed `3917` each; readout is the fixed
`12119450` because it depends only on the 4096-bit total. -/
def pricedScheduleT (ws : List ℕ) (π : ℕ → SitePrice) : ℕ :=
  3917 + (((List.range ws.length).map fun i =>
    pricedWindowT (ws.getD i 0) (π i)).sum + 12119450) + 3917

/-- The non-site part of `pricedWindowT`. -/
def nativeWindowPrice (c : ℕ) : ℕ :=
  TCount.lookupT 2048 7 c + TCount.qftT 2106 31 + TCount.qftT 2049 31 +
    TCount.qftT 2049 31 + TCount.u3T 2048 + TCount.u4NativeT +
    TCount.qftT 2106 31 + TCount.eraseT c

theorem pricedWindowT_eq_native (c : ℕ) (p : SitePrice) :
    pricedWindowT c p = nativeWindowPrice c + (p.t1 + p.t2 + p.t5) := by
  simp [pricedWindowT, nativeWindowPrice, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem nativeWindowPrice_25 : nativeWindowPrice 25 = 9901372 := by
  decide +kernel

theorem nativeWindowPrice_27 : nativeWindowPrice 27 = 13096252 := by
  decide +kernel

theorem nativeWindowPrice_26 : nativeWindowPrice 26 = 10966332 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem shortFirst_native_sum :
    ((List.range 157).map fun i => nativeWindowPrice (shortFirst.getD i 0)).sum =
      1752597964 := by
  rw [show (List.range 157) = List.range shortFirst.length by rw [shortFirst_length],
    map_range_getD]
  decide +kernel

theorem pricedScheduleT_shortFirst (π : ℕ → SitePrice) :
    pricedScheduleT shortFirst π =
      1764725248 + ((List.range 157).map fun i =>
        (π i).t1 + (π i).t2 + (π i).t5).sum := by
  unfold pricedScheduleT
  rw [shortFirst_length]
  simp_rw [pricedWindowT_eq_native]
  rw [List.sum_map_add, shortFirst_native_sum]
  omega

/-! ### Source specialization -/

theorem compsPriced_source (R : RunLayout) (i c : ℕ) :
    compsPriced R (fun _ => sourceSitePrice) i c = R.comps i c := by
  simp [compsPriced, RunLayout.comps, sourceSitePrice]

theorem windowPriced_source (R : RunLayout) (i : ℕ) :
    windowPriced R (fun _ => sourceSitePrice) i = R.window i := by
  simp [windowPriced, compsPriced_source, RunLayout.window]

theorem runPriced_source (R : RunLayout) :
    runPriced R (fun _ => sourceSitePrice) = R.run := by
  simp [runPriced, windowPriced_source, RunLayout.run]

theorem runPriced_source_tcount (R : RunLayout) (hw : R.FixedHardware)
    (fits : FitsWindows R.sched) :
    (runPriced R (fun _ => sourceSitePrice)).tcount = scheduleT R.sched := by
  rw [runPriced_source]
  exact RunLayout.schedule_tcount R hw fits

set_option maxRecDepth 100000 in
theorem runPriced_source_shortFirst (R : RunLayout) (hw : R.FixedHardware)
    (hs : R.sched = shortFirst) :
    (runPriced R (fun _ => sourceSitePrice)).tcount = 7950409068 := by
  have fits : FitsWindows R.sched := by rw [hs]; exact shortFirst_fits
  rw [runPriced_source_tcount R hw fits, hs]
  decide +kernel

/-! ### Action and cleanup are price-independent -/

theorem compsPriced_toX (R : RunLayout) (π : ℕ → SitePrice) (i c : ℕ) :
    (compsPriced R π i c).map NComp.toX = (R.comps i c).map NComp.toX := by
  simp [compsPriced, RunLayout.comps, NComp.toX]

theorem windowPriced_toX (R : RunLayout) (π : ℕ → SitePrice) (i : ℕ) :
    (windowPriced R π i).toX = (R.window i).toX := by
  simp [windowPriced, NWindow.toX, NWindow.bodyX, compsPriced, RunLayout.comps,
    RunLayout.window, NComp.toX]

theorem runPriced_toX (R : RunLayout) (π : ℕ → SitePrice) :
    (runPriced R π).toX = R.run.toX := by
  simp [runPriced, NRun.toX, RunLayout.run, Function.comp_def, windowPriced_toX]

/-! ### T-count formulas -/

theorem windowPriced_bodyT_add (R : RunLayout) (π : ℕ → SitePrice) (i : ℕ) :
    (windowPriced R π i).bodyT + (siteT1 + siteT2 + siteT5) =
      (R.window i).bodyT + ((π i).t1 + (π i).t2 + (π i).t5) := by
  simp only [windowPriced, NWindow.bodyT, RunLayout.window, compsPriced,
    RunLayout.comps, NComp.tcost, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  ring

theorem windowPriced_bodyT (R : RunLayout) (hw : R.FixedHardware)
    (π : ℕ → SitePrice) (i : ℕ)
    (hc : 8 ≤ R.sched.getD i 0) (hmax : R.sched.getD i 0 ≤ 27) :
    (windowPriced R π i).bodyT = pricedWindowT (R.sched.getD i 0) (π i) := by
  have hsrc := RunLayout.window_bodyT_for_width (R := R) hw i hc hmax
  have hadd := windowPriced_bodyT_add R π i
  have harith : pricedWindowT (R.sched.getD i 0) (π i) + (siteT1 + siteT2 + siteT5) =
      winTF (R.sched.getD i 0) + ((π i).t1 + (π i).t2 + (π i).t5) := by
    simp [pricedWindowT, winTF, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  omega

theorem runPriced_tcount_of_fits (R : RunLayout) (hw : R.FixedHardware)
    (π : ℕ → SitePrice) (fits : FitsWindows R.sched) :
    (runPriced R π).tcount = pricedScheduleT R.sched π := by
  have hcat : R.cat.width = 33 := hw.cat
  have cost : ∀ i ∈ List.range R.sched.length,
      ((fun w : NWindow => w.bodyT + w.readout.tcost) ∘ (windowPriced R π)) i =
        pricedWindowT (R.sched.getD i 0) (π i) +
          rdTF (R.sched.getD i 0) ((R.sched.take i).sum) := by
    intro i hi
    have mem : R.sched.getD i 0 ∈ R.sched := by
      rw [List.getD_eq_getElem _ _ (List.mem_range.mp hi)]
      exact List.getElem_mem _
    obtain ⟨lo, high⟩ := fits.2 _ mem
    rw [Function.comp_apply, windowPriced_bodyT R hw π i (by omega) high]
    simp only [windowPriced, RunLayout.window, tcost_readoutP, RunLayout.offset]
  unfold runPriced NRun.tcount RunLayout.run
  dsimp only
  rw [(tcost_prepP R).1, (tcost_prepP R).2, hcat, List.map_map, List.map_congr_left cost,
    List.sum_map_add, readout_schedule _ fits.1, prep_total, TCount.sf_cat]
  simp [pricedScheduleT, Nat.add_comm]

theorem runPriced_tcount_add (R : RunLayout) (π : ℕ → SitePrice) :
    (runPriced R π).tcount +
        ((List.range R.sched.length).map (fun _ => siteT1 + siteT2 + siteT5)).sum =
      R.run.tcount +
        ((List.range R.sched.length).map (fun i => (π i).t1 + (π i).t2 + (π i).t5)).sum := by
  have hpoint : ∀ i ∈ List.range R.sched.length,
      ((windowPriced R π i).bodyT + (windowPriced R π i).readout.tcost) +
          (siteT1 + siteT2 + siteT5) =
        ((R.window i).bodyT + (R.window i).readout.tcost) +
          ((π i).t1 + (π i).t2 + (π i).t5) := by
    intro i _
    have h := windowPriced_bodyT_add R π i
    have hr : (windowPriced R π i).readout = (R.window i).readout := rfl
    rw [hr]
    omega
  have hsum :
      ((List.range R.sched.length).map fun i =>
        ((windowPriced R π i).bodyT + (windowPriced R π i).readout.tcost) +
          (siteT1 + siteT2 + siteT5)).sum =
      ((List.range R.sched.length).map fun i =>
        ((R.window i).bodyT + (R.window i).readout.tcost) +
          ((π i).t1 + (π i).t2 + (π i).t5)).sum := by
    apply congrArg List.sum
    exact List.map_congr_left hpoint
  unfold runPriced NRun.tcount RunLayout.run
  simp only [List.map_map, Function.comp_def, List.sum_map_add] at hsum ⊢
  omega

theorem runPriced_tcount_ne_of_sum_ne (R : RunLayout) (π π' : ℕ → SitePrice)
    (h : ((List.range R.sched.length).map
          (fun i => (π i).t1 + (π i).t2 + (π i).t5)).sum ≠
         ((List.range R.sched.length).map
          (fun i => (π' i).t1 + (π' i).t2 + (π' i).t5)).sum) :
    (runPriced R π).tcount ≠ (runPriced R π').tcount := by
  intro heq
  have h1 := runPriced_tcount_add R π
  have h2 := runPriced_tcount_add R π'
  rw [heq] at h1
  have hsum : ((List.range R.sched.length).map
      (fun i => (π i).t1 + (π i).t2 + (π i).t5)).sum =
      ((List.range R.sched.length).map
      (fun i => (π' i).t1 + (π' i).t2 + (π' i).t5)).sum := by
    omega
  exact h hsum

/-- A one-T U1 price mutation. -/
def bumpedSourcePrice : SitePrice := { sourceSitePrice with t1 := siteT1 + 1 }

set_option maxRecDepth 100000 in
theorem runPriced_bumped_tcount (R : RunLayout) (hw : R.FixedHardware)
    (hs : R.sched = shortFirst) :
    (runPriced R (fun _ => bumpedSourcePrice)).tcount = 7950409225 := by
  have fits : FitsWindows R.sched := by rw [hs]; exact shortFirst_fits
  rw [runPriced_tcount_of_fits R hw _ fits, hs, pricedScheduleT_shortFirst]
  decide +kernel

theorem runPriced_source_ne_bumped (R : RunLayout) (hw : R.FixedHardware)
    (hs : R.sched = shortFirst) :
    (runPriced R (fun _ => sourceSitePrice)).tcount ≠
      (runPriced R (fun _ => bumpedSourcePrice)).tcount := by
  rw [runPriced_source_shortFirst R hw hs, runPriced_bumped_tcount R hw hs]
  decide

/-! ### The regeneration interface -/

/-- `Ok g (s,t)` means: `s` and `t` are the independently expanded allocation
summary and IF-convention T count of the actual low gate `g`.  This predicate
is an input to the obligation; the baseline has no such expansion theorem for
the D4 reference circuits. -/
def PriceRegenerationObligation (R : RunLayout)
    (price : LowGate → Summary × ℕ) (Ok : LowGate → Summary × ℕ → Prop) : Prop :=
  (∀ i (_hi : i < R.sched.length),
    Ok (R.site1 i) (price (R.site1 i)) ∧
    Ok (R.site2 i) (price (R.site2 i)) ∧
    Ok (R.site5 i) (price (R.site5 i))) ∧
  (∀ i (_hi : i < R.sched.length),
    sitePriceOfWith R (gateSitePrice price R) i (R.sched.getD i 0) =
      [(R.site1 i, (price (R.site1 i)).1, (price (R.site1 i)).2),
       (R.site2 i, (price (R.site2 i)).1, (price (R.site2 i)).2),
       (R.site5 i, (price (R.site5 i)).1, (price (R.site5 i)).2)]) ∧
  (runPriced R (gateSitePrice price R)).tcount =
    pricedScheduleT R.sched (gateSitePrice price R)

theorem sitePriceOfWith_eq (R : RunLayout) (π : ℕ → SitePrice) (i c : ℕ) :
    sitePriceOfWith R π i c =
      [(R.site1 i, (π i).s1, (π i).t1),
       (R.site2 i, (π i).s2, (π i).t2),
       (R.site5 i, (π i).s5, (π i).t5)] := by
  simp [sitePriceOfWith, compsPriced]

/-- With the priced component list, the syntactic price clause is automatic;
only the independent `Ok` certificate is substantive. -/
theorem priceRegenerationObligation_iff (R : RunLayout) (hw : R.FixedHardware)
    (fits : FitsWindows R.sched) (price : LowGate → Summary × ℕ)
    (Ok : LowGate → Summary × ℕ → Prop) :
    PriceRegenerationObligation R price Ok ↔
      ∀ i (_hi : i < R.sched.length),
        Ok (R.site1 i) (price (R.site1 i)) ∧
        Ok (R.site2 i) (price (R.site2 i)) ∧
        Ok (R.site5 i) (price (R.site5 i)) := by
  constructor
  · intro h
    exact h.1
  · intro hok
    refine ⟨hok, ?_, ?_⟩
    · intro i _
      simpa [gateSitePrice] using
        sitePriceOfWith_eq R (gateSitePrice price R) i (R.sched.getD i 0)
    · exact runPriced_tcount_of_fits R hw _ fits

theorem obligation_of_true (R : RunLayout) (hw : R.FixedHardware)
    (fits : FitsWindows R.sched) (price : LowGate → Summary × ℕ) :
    PriceRegenerationObligation R price (fun _ _ => True) :=
  (priceRegenerationObligation_iff R hw fits price (fun _ _ => True)).2
    (by intro i _; exact ⟨trivial, trivial, trivial⟩)

/-- The exact numerical form of the 25-first obligation, now on the repriced
run rather than the source run. -/
def ShortFirstPriceRegeneration (R : RunLayout)
    (price : LowGate → Summary × ℕ) (Ok : LowGate → Summary × ℕ → Prop) : Prop :=
  R.FixedHardware ∧ R.sched = shortFirst ∧ PriceRegenerationObligation R price Ok ∧
  (runPriced R (gateSitePrice price R)).tcount + 157 * (siteT1 + siteT2 + siteT5) =
    7950409068 + ((List.range 157).map fun i =>
      (price (R.site1 i)).2 + (price (R.site2 i)).2 + (price (R.site5 i)).2).sum

theorem shortFirstPriceRegeneration_of_obligation (R : RunLayout)
    (hw : R.FixedHardware) (hs : R.sched = shortFirst)
    (price : LowGate → Summary × ℕ) (Ok : LowGate → Summary × ℕ → Prop)
    (h : PriceRegenerationObligation R price Ok) :
    ShortFirstPriceRegeneration R price Ok := by
  refine ⟨hw, hs, h, ?_⟩
  have ht := h.2.2
  rw [hs] at ht
  rw [ht, pricedScheduleT_shortFirst]
  have hsource : siteT1 + siteT2 + siteT5 = 39399260 := by decide +kernel
  have htotal : 157 * (siteT1 + siteT2 + siteT5) = 6185683820 := by decide +kernel
  simp only [gateSitePrice]
  omega

/-! ### Negative controls -/

/-- A price predicate is unique when a body has at most one certified T. -/
def OkUnique (Ok : LowGate → Summary × ℕ → Prop) : Prop :=
  ∀ g s t t', Ok g (s, t) → Ok g (s, t') → t = t'

/-- Add one T at the selected gate. -/
noncomputable def plusOneGate (g₀ : LowGate) (price : LowGate → Summary × ℕ) :
    LowGate → Summary × ℕ := by
  classical
  exact fun g => if g = g₀ then ((price g).1, (price g).2 + 1) else price g

/-- `T+1`: a body-sensitive price certificate cannot accept both a price and
its one-T mutation. -/
theorem obligation_TPlusOne_fails {R : RunLayout}
    {price : LowGate → Summary × ℕ} {Ok : LowGate → Summary × ℕ → Prop}
    (hu : OkUnique Ok) (h : PriceRegenerationObligation R price Ok)
    (i : ℕ) (hi : i < R.sched.length) :
    ¬ PriceRegenerationObligation R (plusOneGate (R.site1 i) price) Ok := by
  intro hm
  have h₁ : plusOneGate (R.site1 i) price (R.site1 i) =
      ((price (R.site1 i)).1, (price (R.site1 i)).2 + 1) := by
    classical
    simp [plusOneGate]
  have ho := (h.1 i hi).1
  have hm' := (hm.1 i hi).1
  rw [h₁] at hm'
  have heq : (price (R.site1 i)).2 = (price (R.site1 i)).2 + 1 :=
    hu (R.site1 i) (price (R.site1 i)).1 (price (R.site1 i)).2
      ((price (R.site1 i)).2 + 1) ho hm'
  omega

theorem shortFirst_TPlusOne_fails {R : RunLayout}
    {price : LowGate → Summary × ℕ} {Ok : LowGate → Summary × ℕ → Prop}
    (hu : OkUnique Ok) (h : ShortFirstPriceRegeneration R price Ok)
    (i : ℕ) (hi : i < R.sched.length) :
    ¬ ShortFirstPriceRegeneration R (plusOneGate (R.site1 i) price) Ok := by
  intro hm
  exact obligation_TPlusOne_fails hu h.2.2.1 i hi hm.2.2.1

/-- Replace all three site bodies by the identity. -/
def withIdSites (R : RunLayout) : RunLayout :=
  { R with
    site1 := fun _ => .id
    site2 := fun _ => .id
    site5 := fun _ => .id }

/-- Identity-body price control: the priced component list reports the
supplied price for the identity bodies; it does not inherit the source
annotation from the original `comps`. -/
theorem sitePriceOfWith_id (R : RunLayout) (π : ℕ → SitePrice) (i c : ℕ) :
    sitePriceOfWith (withIdSites R) π i c =
      [(.id, (π i).s1, (π i).t1),
       (.id, (π i).s2, (π i).t2),
       (.id, (π i).s5, (π i).t5)] := by
  simp [sitePriceOfWith, compsPriced, withIdSites]

/-- The stale source annotation on all three executed sites. -/
def StaleSourcePrice (R : RunLayout) (price : LowGate → Summary × ℕ) : Prop :=
  ∀ i, i < R.sched.length →
    price (R.site1 i) = (siteS1, siteT1) ∧
    price (R.site2 i) = (siteS2, siteT2) ∧
    price (R.site5 i) = (siteS5, siteT5)

/-- Stale annotations are not self-certifying: the obligation still requires
the independent `Ok` certificate. -/
theorem stale_annotation_requires_Ok {R : RunLayout}
    {price : LowGate → Summary × ℕ} {Ok : LowGate → Summary × ℕ → Prop}
    (h : PriceRegenerationObligation R price Ok)
    (hs : StaleSourcePrice R price) (i : ℕ) (hi : i < R.sched.length) :
    Ok (R.site1 i) (siteS1, siteT1) ∧
    Ok (R.site2 i) (siteS2, siteT2) ∧
    Ok (R.site5 i) (siteS5, siteT5) := by
  have h' := h.1 i hi
  rw [(hs i hi).1, (hs i hi).2.1, (hs i hi).2.2] at h'
  exact h'

/-- The repaired interface does not force the source tariff: a non-stale
price can satisfy the structural/priced-run clauses with a trivial `Ok`.
This is a non-forcing control, not an expansion certificate. -/
theorem stale_annotation_not_forced (R : RunLayout) (hw : R.FixedHardware)
    (hs : R.sched = shortFirst) :
    ∃ price : LowGate → Summary × ℕ,
      ¬ StaleSourcePrice R price ∧
      PriceRegenerationObligation R price (fun _ _ => True) := by
  let price : LowGate → Summary × ℕ := fun _ => (siteS1, siteT1 + 1)
  have hlen : 0 < R.sched.length := by rw [hs, shortFirst_length]; decide
  have fits : FitsWindows R.sched := by rw [hs]; exact shortFirst_fits
  refine ⟨price, ?_, obligation_of_true R hw fits price⟩
  intro hstale
  have h0 := (hstale 0 hlen).1
  have heq := congrArg Prod.snd h0
  dsimp [price] at heq
  omega

theorem shortFirstRegeneration_not_source_forced (R : RunLayout)
    (hw : R.FixedHardware) (hs : R.sched = shortFirst) :
    ∃ price : LowGate → Summary × ℕ,
      ¬ StaleSourcePrice R price ∧
      ShortFirstPriceRegeneration R price (fun _ _ => True) := by
  obtain ⟨price, hstale, hob⟩ := stale_annotation_not_forced R hw hs
  exact ⟨price, hstale, shortFirstPriceRegeneration_of_obligation R hw hs price _ hob⟩

end Shor.VE2.Native.LayoutNV