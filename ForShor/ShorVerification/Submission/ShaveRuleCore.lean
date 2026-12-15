import ForShor.ShorVerification.Framework.OverflowMode
import ForShor.ShorVerification.Framework.PrimitiveSynthesis
import ForShor.ShorVerification.Framework.FullRunDesign
import ForShor.ShorVerification.Framework.PhaseLeaf
import ForShor.ShorVerification.Framework.ComparatorChoice
import ForShor.ShorVerification.Framework.AqftDriver
import ForShor.ShorVerification.Submission.Audit

/-!
# The overflow mode's declaration rules (`submittedOverflow := .shave`), without the board

The rules of `ShaveRule.lean` that read declarations only, split out so that a board without
`BoardCheck` in its closure (the PhaseTripleProduct check) can use them. `ShaveRule.lean` imports this module and
adds the PhaseProduct board clause. Every rule holds at `.grow` (`*_default`, `*_of_legacy`).

| Rule | Refusal | Class |
|---|---|---|
| `shaveSelectiveKick` | `R:shave-selective-kick` | refused by name |
| `shavePrimitive` | `R:shave-primitive` | PP, tree, full boards: every primitive (`catalyticB2` → AF-B2u, `adaptiveB3` → AF-B3; lane K) |
| `shavePrimitivePTP` | `R:shave-primitive` | the PhaseTripleProduct board: Ross–Selinger and `catalyticB2` (the kick-form PTP, COMPAT #10p); `adaptiveB3` refused by name (expected T, as `.grow`) |
| `shaveLeaf` | `R:shave-leaf` | the offered leaf forms: `rotations`, `uniform` (AF-B2u), `cma` (AF-B2r), `signedProduct` (#101, its clean qubits counted in Q, derived) |
| `shaveCmaRest` | `R:shave-cma-rest` | the owner's switch for a `cma` leaf's `rest` (`cmaRestAccepted`; accepted, 2026-12-11) |
| `shaveFullRun` | `R:shave-full-run` | beside `.shave`: the reference multiplier with synthesis methods, Ross–Selinger or catalytic QFT families, and catalytic or method steps (`shaveDesign`); or one of the five quotient-stream profiles (`shaveQuotient`) |
| `shaveQftBand` | `R:shave-qft-band` | deferred: an approximate Ross–Selinger family is the banded AF QFT on the J5 run, policy or tree (data, work, scratch; the exponent under the coherent readout); beside the HRS-PP-hybrid the work family, semiclassical, on its two free work CT slots (G20b) |
| `shaveHybridOption` | `R:shave-hybrid-option` | every `a = −M` route (COMPAT #24, at `.grow`'s bar: a route is a declaration, `ScaledCatalyticRoute.attest`; the kick lowering builds route A's scaled CT and the document marks a B route declaration-only, `KickDoc.attestRoute`), any cuts, either Step 3 |
| `shaveAqft` | `R:shave-aqft` | the hybrid only (its roles are its cuts); no board uses it alone since build 20 |
| `shaveAqftJ5` | `R:shave-aqft` | the policy board: the hybrid, and J5 with every role choice (`j5AqftCoreR`; P-AF21, P-AF21p, `j5AqftR_peakA`, `j5AqftR_runPeak2048`); the tree board (build 20): the hybrid, and J5 with the driver through the tree (`j5AqftTreeCoreR`, derived) |
| `shaveTreeHybridKick` | `R:shave-tree-hybrid-kick` | **retired at build 19** (#27k certified: K2's `AF.tree_hybrid_coherent_kick` / `tree_hybrid_measured_kick`, `AF/Proofs/KickTreeHyb`; no check states it and the printer no longer refuses); until then refused by name: the tree's HRS-PP-hybrid with a kick form (`catalyticB2`, a `uniform` / `cma` leaf, a catalytic QFT family or phase-product step); no tree-hybrid kick circuit is certified yet |
-/

namespace Shor.ShaveRule

/-- `R:shave-selective-kick`. No `selectiveKick` phase step beside `.shave`. -/
def shaveSelectiveKick (m : _root_.Shor.OverflowMode) (d : _root_.Shor.FullRunDesign) : Bool :=
  m == .grow ||
    !([d.step1, d.step2, d.step4, d.step5].any _root_.Shor.PhaseBackend.isSelectiveKick)

/-- `R:shave-primitive` on the PhaseProduct, tree and full boards. Every primitive is available beside `.shave`:
`catalyticB2` is AF-B2u and `adaptiveB3` is AF-B3, the AF circuit in kick form (`AF.KickLower`, `AF.KickForm.formOf`).
`.grow`'s own rules still decide them (`exclusive`, `comparatorExclusive`, `catalyticStepPrimitive`, `leafTwice`), so
beside `.shave` they are accepted exactly where `.grow` accepts them. Kept as a rule (always `true`) so the menu and
the checks keep one name per declaration. -/
def shavePrimitive (_m : _root_.Shor.OverflowMode) (_p : _root_.Shor.PrimitiveSynthesis) : Bool := true

/-- `R:shave-primitive` on the PhaseTripleProduct board: Ross–Selinger, and `catalyticB2`, the ancilla-free PTP in kick
form (lane B, COMPAT #10p: `PTP.AF.PTPKick.circuitK`, the leaf's grids as `leafK`, the controlled slices in the `and`
form on a fresh transient; AF-B2u, `Q = 3n + 1 + |cat| + |car|`, `PTPKick.ptpKick`). `adaptiveB3` is refused by name:
its T is an expected count (a repeat-until-success atlas), which the PhaseTripleProduct board does not score, as at
`.grow` (the submissions intake takes `.catalyticB2` only on the PhaseTripleProduct route). -/
def shavePrimitivePTP (m : _root_.Shor.OverflowMode) (p : _root_.Shor.PrimitiveSynthesis) : Bool :=
  m == .grow || p == .rossSelinger || p == .catalyticB2

/-- `R:shave-leaf`. Beside `.shave` the offered leaf forms are `rotations` (the default, or a synthesis method),
`uniform` (AF-B2u: every AF phase site a site kick) and `cma` (AF-B2r: `maxLeafBits` is the batching threshold, every
AF phase site kicked) and upstream's `signedProduct` (#101). The signed-product leaf, as at `.grow`, is a label: the
printed AF circuit keeps the board's leaves, and its `PhaseLeaf.shellQubitCharge` clean qubits are counted in Q
("plus 2w + 1 clean qubits (signedProduct leaf)", `AFSym.LeafCharge`; derived). The rule admits the offered forms
rather than listing the refused ones, so a new leaf form is refused until it is wired. On the PTP board a `uniform`,
`cma` or `signedProduct` leaf is refused at `.grow` already (`R:leaf-ptp`). -/
def shaveLeaf (m : _root_.Shor.OverflowMode) (l : _root_.Shor.PhaseLeaf) : Bool :=
  m == .grow || l.isDefault || l.rotationMethod?.isSome || l.isUniform || l.isCma || l.isSignedProduct

/-- **The owner's switch for a `cma` leaf's `rest`** (construction record O-5; owner, 2026-12-11: accept). In AF-B2r
every AF phase site is kicked, so `rest` names nothing and is printed `"unused (every AF phase site is kicked)"`.
Setting this to `false` refuses `rest ≠ rossSelinger` beside `.shave` (`R:shave-cma-rest`). -/
def cmaRestAccepted : Bool := true

/-- `R:shave-cma-rest`. -/
def shaveCmaRest (m : _root_.Shor.OverflowMode) (l : _root_.Shor.PhaseLeaf) : Bool :=
  m == .grow || cmaRestAccepted ||
    match l with
    | .cma _ _ r => r == .rossSelinger
    | _ => true

/-! Every rule holds at the default mode: nothing that was accepted before is refused. -/

theorem shaveSelectiveKick_default (d : _root_.Shor.FullRunDesign) : shaveSelectiveKick .grow d = true := rfl
theorem shavePrimitive_default (p : _root_.Shor.PrimitiveSynthesis) : shavePrimitive .grow p = true := rfl
theorem shaveLeaf_default (l : _root_.Shor.PhaseLeaf) : shaveLeaf .grow l = true := rfl

theorem shaveSelectiveKick_of_legacy {m : _root_.Shor.OverflowMode} (h : m = .grow)
    (d : _root_.Shor.FullRunDesign) : shaveSelectiveKick m d = true := by
  subst h; rfl

theorem shavePrimitive_of_legacy {m : _root_.Shor.OverflowMode} (h : m = .grow)
    (p : _root_.Shor.PrimitiveSynthesis) : shavePrimitive m p = true := by
  subst h; rfl

theorem shaveLeaf_of_legacy {m : _root_.Shor.OverflowMode} (h : m = .grow) (l : _root_.Shor.PhaseLeaf) :
    shaveLeaf m l = true := by
  subst h; rfl

/-! And at `.shave` they refuse exactly the named declarations. -/

theorem shavePrimitivePTP_default (p : _root_.Shor.PrimitiveSynthesis) : shavePrimitivePTP .grow p = true := rfl

theorem shavePrimitivePTP_of_legacy {m : _root_.Shor.OverflowMode} (h : m = .grow)
    (p : _root_.Shor.PrimitiveSynthesis) : shavePrimitivePTP m p = true := by
  subst h; rfl

theorem shaveCmaRest_default (l : _root_.Shor.PhaseLeaf) : shaveCmaRest .grow l = true := rfl

/-- Every primitive beside `.shave` on the PhaseProduct, tree and full boards. -/
theorem shavePrimitive_shave (p : _root_.Shor.PrimitiveSynthesis) : shavePrimitive .shave p = true := rfl

/-- On the PTP board every primitive beside `.shave` but `adaptiveB3` (refused by name). -/
theorem shavePrimitivePTP_shave_iff (p : _root_.Shor.PrimitiveSynthesis) :
    shavePrimitivePTP .shave p = true ↔ p ≠ .adaptiveB3 := by
  cases p <;> decide

/-- `adaptiveB3` beside `.shave` on the PTP board: refused. -/
theorem shavePrimitivePTP_adaptiveB3 : shavePrimitivePTP .shave .adaptiveB3 = false := rfl

/-- With the switch at `true` (the owner's ruling) every `rest` is accepted. -/
theorem shaveCmaRest_accepted (m : _root_.Shor.OverflowMode) (l : _root_.Shor.PhaseLeaf) :
    shaveCmaRest m l = true := by
  simp [shaveCmaRest, cmaRestAccepted]

/-- Upstream #101: the signed-product leaf beside `.shave` (its clean qubits counted in Q). -/
theorem shaveLeaf_signedProduct : shaveLeaf .shave .signedProduct = true := rfl

theorem shaveLeaf_shave_default : shaveLeaf .shave _root_.Shor.PhaseLeaf.defaultLeaf = true := rfl

/-- Every `rotations` leaf is admitted beside `.shave`. -/
theorem shaveLeaf_rotations (b : _root_.Shor.RotationBackend) : shaveLeaf .shave (.rotations b) = true := by
  cases b <;> rfl

/-- Every leaf form of this base is admitted beside `.shave` (the kick forms included). -/
theorem shaveLeaf_shave_all (m : _root_.Shor.OverflowMode) (b : _root_.Shor.RotationBackend)
    (c : _root_.Shor.ErrorCeiling) (k : Option Nat) (r : _root_.Shor.RotationBackend) :
    shaveLeaf m (.rotations b) = true ∧ shaveLeaf m .uniform = true ∧ shaveLeaf m (.cma c k r) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cases m <;> (try cases b) <;> rfl

end Shor.ShaveRule

#assert_axioms _root_.Shor.ShaveRule.shaveSelectiveKick_default
#assert_axioms _root_.Shor.ShaveRule.shavePrimitive_default
#assert_axioms _root_.Shor.ShaveRule.shaveLeaf_default
#assert_axioms _root_.Shor.ShaveRule.shaveLeaf_signedProduct
#assert_axioms _root_.Shor.ShaveRule.shaveSelectiveKick_of_legacy
#assert_axioms _root_.Shor.ShaveRule.shavePrimitive_of_legacy
#assert_axioms _root_.Shor.ShaveRule.shaveLeaf_of_legacy
#assert_axioms _root_.Shor.ShaveRule.shavePrimitive_shave
#assert_axioms _root_.Shor.ShaveRule.shavePrimitivePTP_shave_iff
#assert_axioms _root_.Shor.ShaveRule.shavePrimitivePTP_adaptiveB3
#assert_axioms _root_.Shor.ShaveRule.shavePrimitivePTP_default
#assert_axioms _root_.Shor.ShaveRule.shavePrimitivePTP_of_legacy
#assert_axioms _root_.Shor.ShaveRule.shaveCmaRest_default
#assert_axioms _root_.Shor.ShaveRule.shaveCmaRest_accepted
#assert_axioms _root_.Shor.ShaveRule.shaveLeaf_rotations
#assert_axioms _root_.Shor.ShaveRule.shaveLeaf_shave_all

namespace Shor.ShaveRule

/-- A QFT family beside `.shave`: unset, Ross–Selinger (exact; an approximate target is printed as the banded AF QFT,
`AFSym.bandFullDoc` / `Hybrid.QftBand.ShaveQftBandStmt`, where `shaveQftBand` admits it), or catalytic (its twiddle
products in kick form, AF-B2r on the run's one gradient; `AF.KickLower.familyForm`; the `comparator` family
included). Every backend of this base. -/
def shaveFamily : Option _root_.Shor.QftChoice → Bool
  | none => true
  | some c => c.backend == .rossSelinger || c.backend == .catalytic

/-- A phase-product step beside `.shave`: unset, a synthesis method (`synthesisAdmissible`), or catalytic (its
products in kick form, AF-B2r at its `maxLeafBits`; `AF.KickLower.stepForm`). `selectiveKick` stays refused
(`shaveSelectiveKick`, owner ruling). -/
def shaveStep (b : Option _root_.Shor.PhaseBackend) : Bool :=
  _root_.Shor.PhaseBackend.synthesisAdmissible b || _root_.Shor.PhaseBackend.isCatalytic b

/-- The full-run designs beside `.shave`: the reference multiplier, every QFT family `shaveFamily`, every set step
`shaveStep` (a synthesis method or catalytic; not a selective kick), and any synthesis methods (the global
`synthesis`, the families' rotations). Synthesis methods and targets change how the circuit's rotations are priced;
catalytic families and steps put their products in kick form (`AF.KickLower.KScopes.ofDecl`). -/
def shaveDesign (d : _root_.Shor.FullRunDesign) : Bool :=
  d.multiplier == .reference && shaveFamily d.data && shaveFamily d.work && shaveFamily d.scratch &&
    shaveFamily d.exponent && shaveFamily d.comparator &&
    shaveStep d.step1 && shaveStep d.step2 && shaveStep d.step4 && shaveStep d.step5

/-- The quotient-stream profiles beside `.shave` (COMPAT #12, lane Q): the five profiles of `FullRunDesign`. Their
multiplier is the ancilla-free quotient-stream multiplier W1: J5's Steps 1, 2 and 5, with Steps 3 and 4 the
dirty-borrowed quotient stream `AF.Quotient.step3` / `step4` and no scratch register (`AF.Quotient.quotientSemiclassical`,
J5's circuit with Steps 3-4 replaced). Each profile is printed:
* `quotient-exact`: `AFSym.Quotient.quotientDoc` (`treeQuotientDoc` on a tree);
* the catalytic data and work families (`quotient-catalytic`, `quotient-step2-fallback`, the work family of the other
  two) are in kick form: `shave_kick_full_board` on the quotient board (`KickDoc.fullBoardScopes`, lowerer
  `AF.Quotient.quotientSemiclassicalK`), over the same `shave_ir`;
* the banded data family (`quotient-banded-data-catalytic-work`, `quotient-fallback-data-catalytic-work`) is A4's banded
  AF QFT on the quotient round (`AFSym.Quotient.quotientBandDoc` / `treeQuotientBandDoc`);
* fallback rotations (`dataRotations`, `step2`) are a synthesis method, priced on the same circuit.
A quotient-stream design that is none of the five is refused. The readout and comparator rules (`semiclassicalOnly`,
`comparatorMultiplier`) apply unchanged. -/
def shaveQuotient (d : _root_.Shor.FullRunDesign) : Bool :=
  d == _root_.Shor.FullRunDesign.quotientExact || d == _root_.Shor.FullRunDesign.quotientCatalytic ||
    d == _root_.Shor.FullRunDesign.quotientBandedDataCatalyticWork ||
    d == _root_.Shor.FullRunDesign.quotientFallbackDataCatalyticWork ||
    d == _root_.Shor.FullRunDesign.quotientStep2Fallback

/-- `R:shave-full-run`. Beside `.shave`, a full-run design is available when its ancilla-free circuit is printed: the
reference one or its kick form (`shaveDesign`: synthesis methods, Ross–Selinger QFT families, an approximate one as
the banded AF QFT where `shaveQftBand` admits it, catalytic QFT families and catalytic steps), or one of the five
quotient-stream profiles (`shaveQuotient`). Any other quotient-stream design and the split-compare multiplier have
no ancilla-free construction in this version. -/
def shaveFullRun (m : _root_.Shor.OverflowMode) (d : _root_.Shor.FullRunDesign) : Bool :=
  m == .grow || shaveDesign d || shaveQuotient d

/-- The approximate Ross–Selinger families of a design, by family name, with their declared ceilings. -/
def approxFamilies (d : _root_.Shor.FullRunDesign) : List (String × _root_.Shor.ErrorCeiling) :=
  [("data", d.data), ("work", d.work), ("scratch", d.scratch), ("exponent", d.exponent),
    ("comparator", d.comparator)].filterMap fun e =>
    match e.2 with
    | some ⟨.rossSelinger, .approximate c⟩ => some (e.1, c)
    | _ => none

/-- A banded family the PhaseProduct board's J5 run prints. The run has no comparator transform, and the semiclassical
readout measures the exponent register. -/
def j5BandFamily (semiclassical : Bool) (f : String) : Bool :=
  f == "data" || f == "work" || f == "scratch" || (f == "exponent" && !semiclassical)

/-- `R:shave-qft-band`. Beside `.shave`, an approximate Ross–Selinger family is printed as the banded AF QFT. On the
J5 run, through the policy's or the tree's lowerer, that is the data, work and scratch families, and the exponent
family under the coherent readout (`j5BandFamily`). Beside the HRS-PP-hybrid, the work family on the semiclassical
readout (`hybridBandFamily`): the AF band on the hybrid's two work CT slots, the cut run at `t1 = t5 = truncated c`
(D1tree `WorkBand`, `Shor.AF.SF17h.work_printed_eq`); a declared work cut or work driver role beside it stays refused
(`R:approx-ct-not-stacked`, `R:aqft-not-stacked`). Every other hybrid band is refused (the price must be the printed
circuit). -/
def hybridBandFamily (semiclassical : Bool) (f : String) : Bool := f == "work" && semiclassical

def shaveQftBand (m : _root_.Shor.OverflowMode) (hybrid semiclassical : Bool) (d : _root_.Shor.FullRunDesign) : Bool :=
  m == .grow || (approxFamilies d).all fun e =>
    if hybrid then hybridBandFamily semiclassical e.1 else j5BandFamily semiclassical e.1

/-- `R:shave-hybrid-option`. Beside `.shave`, the hybrid is available with the in-place `a = −M` route
(`Hybrid.AFProvider.afProvider`), with any approximate CT cuts (`Hybrid.AFCut.afCutProvider`;
`HRSHybrid/ShaveCut.lean`, certificates `Proofs/ShaveCut.lean`) and either Step 3: the borrowed-helper one
(`SiteProvider.coreFor`) or the flag-carry one (`SiteProvider.coreForFlag`; `HRSHybrid/ShaveFlag.lean`), and with
every `a = −M` route (COMPAT #24). At `.grow` the routes B-Y, B-ext and B-pp are declarations only
(`ScaledCatalyticRoute`: no circuit, the consumer prices them), and `.grow`'s own `OptIn.scaledRouteOn` keeps deciding
where a route may be declared; beside `.shave` the same holds: the kick lowering (`afMeasuredHybridK` /
`afCoherentHybridK`) builds route A's scaled CT, and the document marks a B route declaration-only
(`AF.KickDoc.attestRoute`). -/
def shaveHybridOption (m : _root_.Shor.OverflowMode) (_ct : Option _root_.Shor.HybridApproxCT)
    (_route : _root_.Shor.ScaledCatalyticRoute) (s3 : _root_.Shor.HybridStep3) : Bool :=
  m == .grow || s3 == .borrowedHelper || s3 == .flagCarry

/-- `R:shave-aqft`. Beside `.shave`, the approximate-QFT driver is available with the HRS-PP-hybrid comparator, where
its `work` / `dataCarry` roles are realised as the hybrid's cuts (`AqftDriver.mergeInto`; the AF cut hybrid,
`HRSHybrid/ShaveCut.lean`; `scratch` is refused by `R:aqft-hybrid-scratch`, as at `.grow`). With the scratch
comparator (the J5 full board) it is not available in this version (package P-AF21). -/
def shaveAqft (m : _root_.Shor.OverflowMode) (c : _root_.Shor.ComparatorChoice) (a : Option _root_.Shor.AqftDriver) :
    Bool :=
  m == .grow || a.isNone || c == .hrsPPHybrid

/-- `R:shave-aqft` on the policy board. Beside the hybrid as `shaveAqft`. Beside the scratch comparator (the J5 full
board), the driver is the repaired J5 driver core `Hybrid.J5Aqft.j5AqftCoreR`. It is certified (P-AF21: error,
measured, coherent; P-AF21p: the peak, `j5AqftR_peak`) and printed (`AFSym.Driver.driverFullDoc`, the `aqft_driver`
record), with every role choice, as at `.grow`. `arithmeticCT` is printed as the banded AF QFT (forshor_aqft's
`tableCT` through `ofPolicyShaved`); the peak for every choice is `j5AqftR_peakA`. The tree board takes it too (owner
ruling M1 group 2, build 20): the tree's driver core `Hybrid.J5Aqft.j5AqftTreeCoreR` is printed and derived (the
certified core is the policy lowerer's). -/
def shaveAqftJ5 (m : _root_.Shor.OverflowMode) (c : _root_.Shor.ComparatorChoice) (a : Option _root_.Shor.AqftDriver) :
    Bool :=
  shaveAqft m c a || c == .scratch

/-- A catalytic QFT family. -/
def catalyticFamily : Option _root_.Shor.QftChoice → Bool
  | some ⟨.catalytic, _⟩ => true
  | _ => false

/-- The declarations select a kick form on the full run: `catalyticB2`, a `uniform` or `cma` leaf, a catalytic
phase-product step, or a catalytic QFT family (`AF.KickLower.KScopes.ofDecl`; `adaptiveB3` leaves the full run plain).
-/
def kickDeclared (p : _root_.Shor.PrimitiveSynthesis) (l : _root_.Shor.PhaseLeaf) (d : _root_.Shor.FullRunDesign) :
    Bool :=
  p == .catalyticB2 || l.isUniform || l.isCma || d.anyCatalyticStep ||
    [d.data, d.work, d.scratch, d.exponent, d.comparator].any catalyticFamily

/-- `R:shave-tree-hybrid-kick` (#27k). **Retired at build 19**: K2's twins (`AF/Proofs/KickTreeHyb`) certify the tree
hybrid's kick forms, so no check states this rule and the printer prints the documents; the definition, its text and its
cells stay as the record of what build 18 refused. Until build 18, refused by name. Beside `.shave`, the tree's HRS-PP-hybrid takes no kick form:
the kick-form hybrid circuit and its statements are the policy lowerer's (`IR.HRSHybrid.ShaveKick.afMeasuredHybridK` /
`afCoherentHybridK`, lane K's P-AF16h), and no tree-hybrid kick statement exists, so a printed tree-hybrid kick document
would cite the plain hybrid's certificate. `.grow` offers the combination; it waits for lane K's tree-hybrid kick
statements and proofs. The plain tree hybrid, the tree's kick forms without the hybrid, and `adaptiveB3` (its full run
stays plain) are not refused. The check is `TreePolicySubmission.shave_tree_hybrid_kick`; the printer refuses the same
declarations (rc 3). -/
def shaveTreeHybridKick (m : _root_.Shor.OverflowMode) (c : _root_.Shor.ComparatorChoice)
    (p : _root_.Shor.PrimitiveSynthesis) (l : _root_.Shor.PhaseLeaf) (d : _root_.Shor.FullRunDesign) : Bool :=
  m == .grow || c != .hrsPPHybrid || !kickDeclared p l d

/-- The refusal's text (subs prints the same, `policy_source.SHAVE_TREE_HYBRID_KICK_REFUSAL`). -/
def treeHybridKickRefusal : String :=
  "submittedOverflow := .shave together with submittedComparator := .hrsPPHybrid and a kick form (submittedPrimitive := .catalyticB2, a uniform or cma submittedPhaseLeaf, or a catalytic QFT family or phase-product step) is not available on a tree in this version (R:shave-tree-hybrid-kick, Shor.ShaveRule.shaveTreeHybridKick): no tree-hybrid kick circuit is certified yet. Remove the kick form, or remove submittedComparator."

theorem shaveTreeHybridKick_plain (l : _root_.Shor.PhaseLeaf) (hu : l.isUniform = false) (hc : l.isCma = false) :
    shaveTreeHybridKick .shave .hrsPPHybrid .rossSelinger l {} = true := by
  unfold shaveTreeHybridKick kickDeclared
  rw [hu, hc]
  rfl

theorem shaveTreeHybridKick_grow (c : _root_.Shor.ComparatorChoice) (p : _root_.Shor.PrimitiveSynthesis)
    (l : _root_.Shor.PhaseLeaf) (d : _root_.Shor.FullRunDesign) : shaveTreeHybridKick .grow c p l d = true := rfl

theorem shaveAqftJ5_of_shaveAqft {m : _root_.Shor.OverflowMode} {c : _root_.Shor.ComparatorChoice}
    {a : Option _root_.Shor.AqftDriver} (h : shaveAqft m c a = true) : shaveAqftJ5 m c a = true := by
  simp [shaveAqftJ5, h]

theorem shaveAqftJ5_default (c : _root_.Shor.ComparatorChoice) (a : Option _root_.Shor.AqftDriver) :
    shaveAqftJ5 .grow c a = true := shaveAqftJ5_of_shaveAqft rfl

/-- Beside J5 every driver passes (as at `.grow`). -/
theorem shaveAqftJ5_scratch (a : Option _root_.Shor.AqftDriver) : shaveAqftJ5 .shave .scratch a = true := by
  unfold shaveAqftJ5; cases shaveAqft .shave .scratch a <;> rfl

theorem shaveFullRun_default (d : _root_.Shor.FullRunDesign) : shaveFullRun .grow d = true := rfl
theorem shaveHybridOption_default (ct : Option _root_.Shor.HybridApproxCT)
    (route : _root_.Shor.ScaledCatalyticRoute) (s3 : _root_.Shor.HybridStep3) :
    shaveHybridOption .grow ct route s3 = true := rfl
theorem shaveAqft_default (c : _root_.Shor.ComparatorChoice) (a : Option _root_.Shor.AqftDriver) :
    shaveAqft .grow c a = true := rfl
theorem shaveQftBand_default (hybrid semiclassical : Bool) (d : _root_.Shor.FullRunDesign) :
    shaveQftBand .grow hybrid semiclassical d = true := rfl

theorem shaveFullRun_of_legacy {m : _root_.Shor.OverflowMode} (h : m = .grow)
    (d : _root_.Shor.FullRunDesign) : shaveFullRun m d = true := by
  subst h; rfl
theorem shaveHybridOption_of_legacy {m : _root_.Shor.OverflowMode} (h : m = .grow)
    (ct : Option _root_.Shor.HybridApproxCT) (route : _root_.Shor.ScaledCatalyticRoute)
    (s3 : _root_.Shor.HybridStep3) : shaveHybridOption m ct route s3 = true := by
  subst h; rfl
theorem shaveAqft_of_legacy {m : _root_.Shor.OverflowMode} (h : m = .grow) (c : _root_.Shor.ComparatorChoice)
    (a : Option _root_.Shor.AqftDriver) : shaveAqft m c a = true := by
  subst h; rfl

/-- At `.shave` the flag-carry Step 3 passes (the AF provider's `coreForFlag`). -/
theorem shaveHybridOption_flagCarry : shaveHybridOption .shave none .inPlaceMultiply .flagCarry = true := rfl

/-- At `.shave` every route passes, either Step 3, any cuts (COMPAT #24; `.grow`'s `scaledRouteOn` still applies). -/
theorem shaveHybridOption_shave (ct : Option _root_.Shor.HybridApproxCT) (route : _root_.Shor.ScaledCatalyticRoute)
    (s3 : _root_.Shor.HybridStep3) : shaveHybridOption .shave ct route s3 = true := by
  cases s3 <;> rfl

/-- At `.shave` every approximate-CT declaration passes with the in-place route, either Step 3. -/
theorem shaveHybridOption_cuts (ct : Option _root_.Shor.HybridApproxCT) (s3 : _root_.Shor.HybridStep3) :
    shaveHybridOption .shave ct .inPlaceMultiply s3 = true := by
  cases s3 <;> rfl

/-- At `.shave` every driver passes beside the hybrid. -/
theorem shaveAqft_hybrid (a : Option _root_.Shor.AqftDriver) : shaveAqft .shave .hrsPPHybrid a = true := by
  cases a <;> rfl

/-- At `.shave` the defaults of the three options pass. -/
theorem shave_defaults_pass :
    shaveFullRun .shave _root_.Shor.FullRunDesign.reference = true ∧
      shaveHybridOption .shave none .inPlaceMultiply .borrowedHelper = true ∧ shaveAqft .shave .scratch none = true ∧
      (∀ hybrid semiclassical, shaveQftBand .shave hybrid semiclassical _root_.Shor.FullRunDesign.reference = true) :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

/-- The reference design is one of them (the others are cells: `MenuPilotTests`). -/
theorem shaveDesign_reference : shaveDesign _root_.Shor.FullRunDesign.reference = true := rfl

/-- Beside `.shave` the quotient-stream topology is the five profiles (any other quotient-stream design and the split
designs are refused). -/
theorem shaveQuotient_profiles :
    shaveFullRun .shave _root_.Shor.FullRunDesign.quotientExact = true ∧
    shaveFullRun .shave _root_.Shor.FullRunDesign.quotientCatalytic = true ∧
    shaveFullRun .shave _root_.Shor.FullRunDesign.quotientBandedDataCatalyticWork = true ∧
    shaveFullRun .shave _root_.Shor.FullRunDesign.quotientFallbackDataCatalyticWork = true ∧
    shaveFullRun .shave _root_.Shor.FullRunDesign.quotientStep2Fallback = true ∧
    shaveFullRun .shave { _root_.Shor.FullRunDesign.quotientExact with step1 := some .fallback } = false ∧
    shaveFullRun .shave { multiplier := .quotientStream } = false ∧
    shaveFullRun .shave _root_.Shor.FullRunDesign.splitStep4Kicks = false := by decide

end Shor.ShaveRule

#assert_axioms _root_.Shor.ShaveRule.shaveDesign_reference
#assert_axioms _root_.Shor.ShaveRule.shaveFullRun_default
#assert_axioms _root_.Shor.ShaveRule.shaveQuotient_profiles
#assert_axioms _root_.Shor.ShaveRule.shaveHybridOption_default
#assert_axioms _root_.Shor.ShaveRule.shaveAqft_default
#assert_axioms _root_.Shor.ShaveRule.shaveQftBand_default
#assert_axioms _root_.Shor.ShaveRule.shaveFullRun_of_legacy
#assert_axioms _root_.Shor.ShaveRule.shaveHybridOption_of_legacy
#assert_axioms _root_.Shor.ShaveRule.shaveHybridOption_flagCarry
#assert_axioms _root_.Shor.ShaveRule.shaveHybridOption_cuts
#assert_axioms _root_.Shor.ShaveRule.shaveHybridOption_shave
#assert_axioms _root_.Shor.ShaveRule.shaveAqft_hybrid
#assert_axioms _root_.Shor.ShaveRule.shaveAqft_of_legacy
#assert_axioms _root_.Shor.ShaveRule.shaveAqftJ5_of_shaveAqft
#assert_axioms _root_.Shor.ShaveRule.shaveAqftJ5_default
#assert_axioms _root_.Shor.ShaveRule.shaveAqftJ5_scratch
#assert_axioms _root_.Shor.ShaveRule.shaveTreeHybridKick_plain
#assert_axioms _root_.Shor.ShaveRule.shaveTreeHybridKick_grow

open Lean Elab Tactic in
elab "shave_selective_kick_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedOverflow := .shave is refused together with a selectiveKick phase step (R:shave-selective-kick, Shor.ShaveRule.shaveSelectiveKick): selectiveKick rebuilds the phase product's arithmetic shell, which the ancilla-free lowering replaces. Remove selectiveKick from submittedFullRunDesign, or remove submittedOverflow."

open Lean Elab Tactic in
elab "shave_primitive_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedOverflow := .shave together with this submittedPrimitive is not available (R:shave-primitive, Shor.ShaveRule.shavePrimitive). Remove one of the two declarations."

open Lean Elab Tactic in
elab "shave_primitive_ptp_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedOverflow := .shave together with submittedPrimitive := .adaptiveB3 is not accepted on the PhaseTripleProduct board (R:shave-primitive, Shor.ShaveRule.shavePrimitivePTP): its T is an expected count (a repeat-until-success atlas), which the board does not score, as at .grow. Use .catalyticB2 (the kick-form PTP, deterministic T), or remove one of the two declarations."

open Lean Elab Tactic in
elab "shave_cma_rest_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedOverflow := .shave together with a cma submittedPhaseLeaf whose rest is not rossSelinger is not available (R:shave-cma-rest, Shor.ShaveRule.shaveCmaRest): in the ancilla-free kick form every phase site is kicked, so rest names nothing. Drop rest, or remove submittedOverflow."

open Lean Elab Tactic in
elab "shave_leaf_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedOverflow := .shave together with this submittedPhaseLeaf is not available in this version (R:shave-leaf, Shor.ShaveRule.shaveLeaf): beside .shave a leaf is rotations, uniform, cma or signedProduct. Use one of those, or remove submittedOverflow."

open Lean Elab Tactic in
elab "shave_full_run_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedOverflow := .shave together with this submittedFullRunDesign is not available in this version (R:shave-full-run, Shor.ShaveRule.shaveFullRun): beside .shave a design may choose synthesis methods (the global synthesis, the families' rotations, the steps' fallback, direct or mixedFallback), Ross-Selinger QFT families (an approximate one where R:shave-qft-band admits it), catalytic QFT families and catalytic steps on the reference multiplier, or be one of the five quotient-stream profiles (Shor.FullRunDesign.quotientExact, quotientCatalytic, quotientBandedDataCatalyticWork, quotientFallbackDataCatalyticWork, quotientStep2Fallback: the W1 multiplier, printed as the quotient-stream document); any other quotient-stream design and a split-compare multiplier are not available. Remove one of the two declarations."

open Lean Elab Tactic in
elab "shave_qft_band_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedOverflow := .shave together with this approximate Ross-Selinger QFT family is not available in this version (R:shave-qft-band, Shor.ShaveRule.shaveQftBand): beside .shave an approximate family is printed as the banded ancilla-free QFT on the J5 run (policy or tree), for the data, work and scratch families and, under the coherent readout, the exponent family. The J5 run has no comparator transform, the semiclassical readout measures the exponent register, and beside the HRS-PP-hybrid only the work family is printed, on the semiclassical readout (the band on its two free work CT slots). Use target := .exact on that family, or remove submittedOverflow."

open Lean Elab Tactic in
elab "shave_hybrid_option_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedOverflow := .shave together with this HRS-PP-hybrid option is not available in this version (R:shave-hybrid-option, Shor.ShaveRule.shaveHybridOption). Remove the hybrid option, or remove submittedOverflow."

open Lean Elab Tactic in
elab "shave_aqft_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedOverflow := .shave together with submittedAqftDriver is available with submittedComparator := .hrsPPHybrid only in this version (R:shave-aqft, Shor.ShaveRule.shaveAqft). Use the hybrid, or remove one of the two declarations."

open Lean Elab Tactic in
elab "shave_tree_hybrid_kick_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedOverflow := .shave together with submittedComparator := .hrsPPHybrid and a kick form (submittedPrimitive := .catalyticB2, a uniform or cma submittedPhaseLeaf, or a catalytic QFT family or phase-product step) is not available on a tree in this version (R:shave-tree-hybrid-kick, Shor.ShaveRule.shaveTreeHybridKick): no tree-hybrid kick circuit is certified yet. Remove the kick form, or remove submittedComparator."

open Lean Elab Tactic in
elab "shave_aqft_j5_check" : tactic => _root_.Shor.kernelOrRefuse
  "submittedOverflow := .shave together with submittedAqftDriver is available beside submittedComparator := .hrsPPHybrid or the scratch comparator in this version (R:shave-aqft, Shor.ShaveRule.shaveAqftJ5). Remove one of the two declarations."
