import ForShor.ShorVerification.Submission.PolicyMainHybrid
import ForShor.ShorVerification.Submission.TreePolicyMainHybrid
import ForShor.ShorVerification.Submission.PTPPolicyMainShared
import ForShor.ShorVerification.Submission.MenuRules
import ForShor.ShorVerification.Submission.Policies.AfPp2048
import ForShor.ShorVerification.Submission.Policies.RefPp2048
import ForShor.ShorVerification.Submission.Policies.NonDyadicPtp
import ForShor.ShorVerification.Submission.Policies.AfPtp2048
import ForShor.ShorVerification.Submission.Policies.RefPtp2048

/-!
# `forshor_shave_menu_pilot`: the offered menu's cells without a build per cell (test only)

The shipped executables print the design their template was compiled with: every `resolved*` value is a `by_elab`
constant of the template. This executable runs **the same programs** the shipped executables run
(`policyMainFull` / `policyMainWith`, `treePolicyMainFull` / `treePolicyMainWith`, `ptpMainWith`) at the values a
menu cell's template would resolve to (`build_scope/menu/OFFERED_MENU.md` cells and addenda; the 44 "needs build"
cells of `PILOT_RESULTS.md` and the runnable ones). Before running a cell it evaluates the cell's build-time rules
(`MenuRules.lean`, generated from the three check files): if one is `false`, `lake build` of that template would fail,
and the cell prints a refusal record instead (exit 1).

```
lake build forshor_shave_menu_pilot
lake exe forshor_shave_menu_pilot --list
lake exe forshor_shave_menu_pilot PP-3
```

For an accepted cell stdout, stderr and the exit status are the program's, byte for byte what the shipped executable
built from that template prints (`scripts/menu_pilot_identity.sh` compares the shipped executables with the pilot at
the shipped template's cells). It is not a shipped target (no submission CI builds it), proves nothing, and the
published documents come from the shipped executables.

Not cells here: PP-15 (sliced add, a submissions-side declaration with no Lean value: the same values as PP-3),
PP-22 (a crafted table with a ±1-free row: no shipped point has one), T-mixed (not offered).
-/

namespace Shor.MenuPilot

open _root_.Shor

inductive Board where
  | pp (c : PolicyCell) (core : Bool)
  | tree (c : TreeCell) (core : Bool)
  | ptp (c : PTPCell)
  /-- A template refused while it is resolved (`refuseOptional`, before any rule): the declaration and the reason. -/
  | resolution (decl reason : String)

structure Cell where
  id : String
  board : Board
  args : List String := []
  note : String := ""

private def ceil25e5 : ErrorCeiling := ⟨25, 5, by decide, by decide, by decide⟩

/-- A policy whose 2048 root is a leaf (its one threshold is above 2048): PP-21's template. -/
def leafRootPolicy : ShorPolicySubmission where
  bands := [(4096, PolicySubmission.Policies.AfPp2048.t0)]
  sorted := by simp

def sh : PolicyCell := { overflow := .shave }

/-- PP-21: `.shave` with `leafRootPolicy`. -/
def leafRootCell : PolicyCell :=
  { overflow := .shave, policy := leafRootPolicy, policyExact := { leafRootPolicy with widthRule := .exact } }
def tsh : TreeCell := { overflow := .shave }

/-- `.shave` with a full-run design (semiclassical readout unless given). -/
def shD (d : FullRunDesign) (r : SubmissionReadout := .semiclassical) : PolicyCell :=
  { overflow := .shave, fullRun := d, readout := r }

def tshD (d : FullRunDesign) (r : SubmissionReadout := .semiclassical) : TreeCell :=
  { overflow := .shave, fullRun := d, readout := r }
def psh : PTPCell := { overflow := .shave }
/-- Window #3's published configurations (`release/run_window3.sh` W8): the full board on the policy `p`, J5 or the hybrid,
either readout, the Ross–Selinger or the mixed-fallback leaf, exactly as the shipped executables print them. -/
def w3Cell (p : ShorPolicySubmission) (hybrid measured mf : Bool) : PolicyCell :=
  { overflow := .shave
    comparator := if hybrid then .hrsPPHybrid else .scratch
    readout := if measured then .semiclassical else .coherent
    leaf := if mf then .rotations .mixedFallback else PhaseLeaf.defaultLeaf
    policy := p
    policyExact := p }

/-- Window #3's tree configurations: the shipped tree template, J5 or the hybrid, either readout, RS or MF. -/
def w3Tree (hybrid measured mf : Bool) : TreeCell :=
  { overflow := .shave
    comparator := if hybrid then .hrsPPHybrid else .scratch
    readout := if measured then .semiclassical else .coherent
    leaf := if mf then .rotations .mixedFallback else PhaseLeaf.defaultLeaf }

/-- A `.shave` cell under the signed-product leaf (#101) on the policy `p`. -/
def spCell (p : ShorPolicySubmission) (hybrid measured : Bool) : PolicyCell :=
  { overflow := .shave
    leaf := .signedProduct
    comparator := if hybrid then .hrsPPHybrid else .scratch
    readout := if measured then .semiclassical else .coherent
    policy := p
    policyExact := p }

def bal : List String := ["--balanced"]
def sub : List String := ["--balanced", "--readout", "submitted"]

private def rsBand : QftChoice := ⟨.rossSelinger, .approximate ceil25e5⟩

/-- F-13: the data, work and scratch families banded. -/
def bandThree : FullRunDesign := { data := some rsBand, work := some rsBand, scratch := some rsBand }

/-- F-12: a banded data family beside the HRS-PP-hybrid. -/
def bandHybrid : PolicyCell :=
  { shD { data := some ⟨.rossSelinger, .approximate ceil25e5⟩ } .coherent with comparator := .hrsPPHybrid }

/-- Lane B (B1-B2): the flag-carry Step 3 with cuts on every kind of slot, measured readout. -/
def pp17cCell : PolicyCell :=
  { sh with
    comparator := .hrsPPHybrid, step3 := .flagCarry, readout := .semiclassical,
    approxCT := some { t2 := some (.leadingBit 8), wide := some 8, low := some 8 } }

/-- Lane B (#18 x kick forms): the measured readout, a uniform leaf, two driver roles. -/
def pp19kmCell : PolicyCell :=
  { sh with
    readout := .semiclassical, leaf := .uniform, aqft := some { work := .directCT 40, scratch := .arithmeticCT 40 } }

/-- Lane B (#18 x A4): the driver on `work`, the scratch family banded (a full-run design: the measured readout). -/
def pp19bCell : PolicyCell :=
  { sh with
    readout := .semiclassical,
    aqft := some { work := .directCT 40 }, fullRun := { scratch := some rsBand } }

/-- Lane B (#18 x A4): a uniform leaf, the driver on `scratch`, the work family banded. -/
def pp19bkCell : PolicyCell :=
  { sh with
    readout := .semiclassical,
    leaf := .uniform, aqft := some { scratch := .directCT 40 }, fullRun := { work := some rsBand } }

/-- Lane B (#18 x A4): the band on the family the driver approximates (`R:aqft-stacked`). -/
def pp19bsCell : PolicyCell :=
  { sh with
    readout := .semiclassical,
    aqft := some { work := .directCT 40 }, fullRun := { work := some rsBand } }

/-- Lane B (M1 group 3, build 20): the driver beside a synthesis-only design (direct; mixed fallback). -/
def pp20jdCell : PolicyCell :=
  { shD { synthesis := some .direct } with aqft := some { dataCarry := .arithmeticCT 45 } }

def pp20jfCell : PolicyCell :=
  { shD { synthesis := some .mixedFallback } with aqft := some { dataCarry := .arithmeticCT 45 } }

/-- Lane B (M1 group 2, build 20): the tree's J5 with the driver: coherent; mixed fallback; a banded family; a kick
leaf; the band stacked on the driver's family (`R:aqft-stacked`). -/
def t20jCell : TreeCell := { tsh with aqft := some { dataCarry := .arithmeticCT 45 } }

def t20jmCell : TreeCell :=
  { tshD { synthesis := some .mixedFallback } with aqft := some { work := .directCT 45 } }

def t20jbCell : TreeCell :=
  { tshD { scratch := some rsBand } with aqft := some { work := .directCT 40 } }

def t20jkCell : TreeCell :=
  { tsh with leaf := .uniform, readout := .semiclassical, aqft := some { scratch := .directCT 40 } }

def t20jsCell : TreeCell :=
  { tshD { work := some rsBand } with aqft := some { work := .directCT 40 } }

/-- The cells. -/
def cells : List Cell := [
  -- PhaseProduct board (PolicyTemplate): `forshor_policy_submission`, and `_core`
  { id := "PP-1a", board := .pp {} false }, { id := "PP-1a-core", board := .pp {} true },
  { id := "PP-1b", board := .pp {} false, args := bal }, { id := "PP-1b-core", board := .pp {} true, args := bal },
  { id := "PP-1c", board := .pp {} false, args := sub }, { id := "PP-1c-core", board := .pp {} true, args := sub },
  { id := "PP-2", board := .pp { overflow := .grow } false, args := bal },
  { id := "PP-3", board := .pp sh false, args := bal }, { id := "PP-3-core", board := .pp sh true, args := bal },
  { id := "PP-4", board := .pp { sh with primitive := .catalyticB2 } false, args := bal },
  { id := "PP-5", board := .pp { sh with primitive := .adaptiveB3 } false, args := bal },
  { id := "PP-6", board := .pp { sh with leaf := .uniform } false, args := bal },
  { id := "PP-7", board := .pp { sh with leaf := .cma ceil25e5 } false, args := bal },
  { id := "PP-8", board := .pp { sh with leaf := .rotations .fallback } false, args := bal },
  { id := "PP-9", board := .pp { sh with leaf := .rotations .mixedFallback } false, args := bal },
  { id := "PP-10", board := .pp { sh with fullRun := .splitStep4Kicks } false, args := bal },
  { id := "PP-11", board := .pp { sh with fullRun := .splitStep2FallbackStep4Kicks } false, args := bal },
  { id := "PP-12", board := .pp { sh with fullRun := .quotientExact } false, args := bal },
  { id := "PP-13", board := .pp { sh with fullRun := .quotientCatalytic } false, args := bal },
  { id := "PP-14", board := .pp { sh with
      policy := { PolicySubmission.policy with negation := .scratch },
      policyExact := { PolicySubmission.policyExact with negation := .scratch } } false, args := bal },
  { id := "PP-16", board := .pp { sh with comparator := .hrsPPHybrid } false, args := bal },
  { id := "PP-16-core", board := .pp { sh with comparator := .hrsPPHybrid } true, args := bal },
  { id := "PP-16m", board := .pp { sh with comparator := .hrsPPHybrid, readout := .semiclassical } false, args := bal },
  { id := "PP-16-mf", board := .pp { sh with comparator := .hrsPPHybrid, leaf := .rotations .mixedFallback } false,
    args := bal },
  { id := "PP-17", board := .pp { sh with comparator := .hrsPPHybrid, approxCT := some { t1 := some (.truncated 8) } }
      false, args := bal },
  { id := "PP-17f", board := .pp { sh with comparator := .hrsPPHybrid, step3 := .flagCarry } false, args := bal },
  { id := "PP-17c", board := .pp pp17cCell false, args := bal },
  { id := "PP-18", board := .pp { sh with comparator := .hrsPPHybrid, route := .leafY } false, args := bal },
  { id := "PP-19h", board := .pp { sh with comparator := .hrsPPHybrid, aqft := some { work := .classic 8 } } false,
    args := bal },
  { id := "PP-19", board := .pp { sh with aqft := some { work := .classic 8 } } false, args := bal },
  -- lane B (#18): J5 + driver, the repaired core (P-AF21, P-AF21p): an affordable driver prints, arithmeticCT too
  { id := "PP-19j", board := .pp { sh with aqft := some { work := .directCT 40, dataCarry := .directCT 40, scratch := .directCT 40 } }
      false, args := bal },
  { id := "PP-19jm", board := .pp { sh with readout := .semiclassical, aqft := some { scratch := .directCT 40 } } false,
      args := bal },
  { id := "PP-19a", board := .pp { sh with aqft := some { work := .arithmeticCT 40 } } false, args := bal },
  { id := "PP-19as", board := .pp { sh with aqft := some { scratch := .arithmeticCT 40 } } false, args := bal },
  -- lane B (#18 x kick forms, build 19): the driver beside a kick leaf or primitive, printed in kick form
  { id := "PP-19ku", board := .pp { sh with leaf := .uniform, aqft := some { scratch := .directCT 40 } } false, args := bal },
  { id := "PP-19kc", board := .pp { sh with primitive := .catalyticB2, aqft := some { work := .directCT 40 } } false,
      args := bal },
  { id := "PP-19km", board := .pp pp19kmCell false, args := bal },
  -- lane B (#18 x A4, build 19): the driver beside a banded family it leaves exact (scratch / work), and with a kick leaf
  { id := "PP-19b", board := .pp pp19bCell false, args := bal },
  { id := "PP-19bk", board := .pp pp19bkCell false, args := bal },
  { id := "PP-19bs", board := .pp pp19bsCell false, args := bal },
  -- lane B (M1, build 20): the driver beside a synthesis-only design, and the tree's J5 with the driver
  { id := "PP-20jd", board := .pp pp20jdCell false, args := sub },
  { id := "PP-20jf", board := .pp pp20jfCell false, args := sub },
  { id := "T-20j", board := .tree t20jCell false, args := ["2048"] },
  { id := "T-20jm", board := .tree t20jmCell false, args := ["2048"] },
  { id := "T-20jb", board := .tree t20jbCell false, args := ["2048"] },
  { id := "T-20jk", board := .tree t20jkCell false, args := ["2048"] },
  { id := "T-20js", board := .tree t20jsCell false, args := ["2048"] },
  { id := "PP-28", board := .pp { sh with comparator := .hrsPPHybrid, step3 := .flagCarry } false, args := bal },
  { id := "PP-29", board := .pp { sh with comparator := .hrsPPHybrid, aqft := some { work := .classic 8 } } false,
    args := bal },
  { id := "PP-20", board := .pp { sh with readout := .semiclassical } false, args := bal },
  { id := "PP-21", board := .pp leafRootCell false, args := bal },
  -- group A (COMPAT_GAPS A2-A4): leaf methods as themselves; synthesis-only designs; Ross–Selinger QFT families
  { id := "PP-27", board := .pp { sh with leaf := .rotations .direct } false, args := bal },
  -- upstream #101 beside `.shave`: the signed-product leaf, its clean qubits counted in Q (`AFSym.LeafCharge`)
  { id := "PP-30", board := .pp { sh with leaf := .signedProduct } false, args := bal },
  { id := "PP-30h", board := .pp { sh with leaf := .signedProduct, comparator := .hrsPPHybrid } false, args := bal },
  { id := "PP-30m", board := .pp { sh with leaf := .signedProduct, readout := .semiclassical } false, args := bal },
  { id := "PP-30hm", board := .pp { sh with leaf := .signedProduct, comparator := .hrsPPHybrid, readout := .semiclassical } false,
    args := bal },
  -- #101 on the two 2048 policies the pricer prices (AfPp2048, RefPp2048), J5 and hybrid, both readouts
  { id := "PP-30a", board := .pp (spCell PolicySubmission.Policies.AfPp2048.policy false false) false, args := bal },
  { id := "PP-30am", board := .pp (spCell PolicySubmission.Policies.AfPp2048.policy false true) false, args := bal },
  { id := "PP-30ah", board := .pp (spCell PolicySubmission.Policies.AfPp2048.policy true false) false, args := bal },
  { id := "PP-30ahm", board := .pp (spCell PolicySubmission.Policies.AfPp2048.policy true true) false, args := bal },
  { id := "PP-30r", board := .pp (spCell PolicySubmission.Policies.RefPp2048.policy false false) false, args := bal },
  { id := "PP-30rm", board := .pp (spCell PolicySubmission.Policies.RefPp2048.policy false true) false, args := bal },
  { id := "PP-30rh", board := .pp (spCell PolicySubmission.Policies.RefPp2048.policy true false) false, args := bal },
  { id := "PP-30rhm", board := .pp (spCell PolicySubmission.Policies.RefPp2048.policy true true) false, args := bal },
  { id := "F-4", board := .pp (shD { synthesis := some .fallback }) false, args := sub },
  { id := "F-5", board := .pp (shD { data := some ⟨.rossSelinger, .approximate ceil25e5⟩ }) false, args := sub },
  { id := "F-6", board := .pp { shD { synthesis := some .mixedFallback } .coherent with comparator := .hrsPPHybrid } false,
    args := sub },
  { id := "F-7", board := .pp (shD { step2 := some .direct, workRotations := some .fallback }) false, args := sub },
  { id := "F-8", board := .pp (shD { data := some ⟨.catalytic, .exact⟩ }) false, args := sub,
    note := "a catalytic family: kick form" },
  -- A4 under `.shave`: approximate Ross–Selinger families print the banded AF QFT (`R:shave-qft-band`)
  { id := "F-9", board := .pp (shD { exponent := some ⟨.rossSelinger, .approximate ceil25e5⟩ } .coherent) false, args := sub },
  { id := "F-10", board := .pp (shD { exponent := some ⟨.rossSelinger, .approximate ceil25e5⟩ }) false, args := sub,
    note := "the semiclassical readout has no exponent transform: R:shave-qft-band" },
  { id := "F-11", board := .pp (shD { comparator := some ⟨.rossSelinger, .approximate ceil25e5⟩ } .coherent) false,
    args := sub, note := "the J5 run has no comparator transform: R:shave-qft-band" },
  { id := "F-12", board := .pp bandHybrid false, args := sub, note := "the hybrid's banded transforms" },
  { id := "F-13", board := .pp (shD bandThree) false, args := sub },
  -- lane K (COMPAT A6: #8-#11, #16, #17): the kick forms beside `.shave`
  { id := "K-1", board := .pp { sh with leaf := .cma ceil25e5 (some 13) .fallback } false, args := bal,
    note := "cma with maxLeafBits and rest: AF-B2r, rest unused (owner ruling O-5)" },
  { id := "K-2", board := .pp (shD { step1 := some (.catalytic ceil25e5 (some 13)) }) false, args := sub,
    note := "a catalytic Step 1 (COMPAT #17)" },
  { id := "K-3", board := .pp { shD { comparator := some ⟨.catalytic, .exact⟩ } with comparator := .hrsPPHybrid } false,
    args := sub, note := "a catalytic comparator family beside the hybrid (COMPAT #16, Bpy B8)" },
  { id := "K-4", board := .pp { shD { step4 := some (.catalytic ceil25e5 none) } with comparator := .hrsPPHybrid } false,
    args := sub, note := "a catalytic Step 4 beside the hybrid (R:cmp-catalytic-step is discharged at .grow)" },
  { id := "K-5", board := .pp { sh with primitive := .adaptiveB3, fullRun := { synthesis := some .fallback } } false,
    args := sub, note := "adaptiveB3 beside a global synthesis method (R:primitive-global-synthesis is discharged at .grow)" },
  { id := "K-6", board := .tree { tsh with leaf := .cma ceil25e5 } false, args := ["2048"] },
  { id := "K-7", board := .pp { sh with leaf := .uniform, readout := .semiclassical } false, args := sub },
  { id := "PP-23", board := .pp { fullRun := .splitStep4Kicks, readout := .semiclassical } false, args := sub },
  { id := "PP-24", board := .pp { primitive := .catalyticB2 } false, args := bal },
  -- full board (the same template, the readout and comparator)
  { id := "F-1", board := .pp sh false, args := sub },
  { id := "F-2", board := .pp { sh with readout := .semiclassical } false, args := sub },
  { id := "F-3", board := .pp { sh with comparator := .hrsPPHybrid } false, args := sub },
  -- tree board (TreePolicyTemplate): `forshor_tree_policy_submission`, and `_core`
  { id := "T-1", board := .tree {} false, args := ["2048"] }, { id := "T-1-core", board := .tree {} true, args := ["2048"] },
  { id := "T-2", board := .tree { overflow := .grow } false, args := ["2048"] },
  { id := "T-3", board := .tree tsh false, args := ["2048"] }, { id := "T-3-core", board := .tree tsh true, args := ["2048"] },
  { id := "T-4", board := .tree { tsh with primitive := .catalyticB2 } false, args := ["2048"] },
  { id := "T-5", board := .tree { tsh with fullRun := .splitStep4Kicks } false, args := ["2048"] },
  { id := "T-6", board := .tree { tsh with leaf := .uniform } false, args := ["2048"] },
  { id := "T-7", board := .tree { tsh with readout := .semiclassical } false, args := ["2048"] },
  { id := "T-8", board := .tree { tsh with leaf := .rotations .mixedFallback } false, args := ["2048"] },
  { id := "T-9", board := .tree { tsh with comparator := .hrsPPHybrid } false, args := ["2048"] },
  { id := "T-9-core", board := .tree { tsh with comparator := .hrsPPHybrid } true, args := ["2048"] },
  { id := "T-9m", board := .tree { tsh with comparator := .hrsPPHybrid, readout := .semiclassical } false,
    args := ["2048"] },
  { id := "T-11", board := .tree (tshD { synthesis := some .direct }) false, args := ["2048"] },
  { id := "T-12", board := .tree { tsh with leaf := .rotations .fallback } false, args := ["2048"] },
  { id := "T-15", board := .tree { tsh with comparator := .hrsPPHybrid, step3 := .flagCarry } false, args := ["2048"] },
  { id := "T-16", board := .tree { tsh with leaf := .signedProduct } false, args := ["2048"] },
  { id := "T-16m", board := .tree { tsh with leaf := .signedProduct, readout := .semiclassical } false, args := ["2048"] },
  { id := "T-16h", board := .tree { tsh with leaf := .signedProduct, comparator := .hrsPPHybrid } false, args := ["2048"] },
  -- #27k: the tree's hybrid with a kick form (R:shave-tree-hybrid-kick until build 18; certified since build 19, K2's
  -- AF.tree_hybrid_*_kick); adaptiveB3 leaves it plain
  { id := "T-17u", board := .tree { tsh with comparator := .hrsPPHybrid, leaf := .uniform } false, args := ["2048"] },
  { id := "T-17c", board := .tree { tsh with comparator := .hrsPPHybrid, leaf := .cma ceil25e5 } false, args := ["2048"] },
  { id := "T-17b", board := .tree { tsh with comparator := .hrsPPHybrid, primitive := .catalyticB2 } false, args := ["2048"] },
  { id := "T-17s", board := .tree { tshD { step1 := some (.catalytic ceil25e5 (some 13)) } with comparator := .hrsPPHybrid } false,
    args := ["2048"] },
  { id := "T-17f", board := .tree { tshD { comparator := some ⟨.catalytic, .exact⟩ } with comparator := .hrsPPHybrid } false,
    args := ["2048"] },
  { id := "T-17a", board := .tree { tsh with comparator := .hrsPPHybrid, primitive := .adaptiveB3 } false, args := ["2048"] },
  { id := "T-16hm", board := .tree { tsh with leaf := .signedProduct, comparator := .hrsPPHybrid, readout := .semiclassical } false,
    args := ["2048"] },
  { id := "T-13", board := .tree (tshD { data := some ⟨.rossSelinger, .approximate ceil25e5⟩ }) false, args := ["2048"] },
  { id := "T-14", board := .tree (tshD { comparator := some ⟨.rossSelinger, .approximate ceil25e5⟩ } .coherent) false,
    args := ["2048"], note := "the J5 run has no comparator transform: R:shave-qft-band" },
  -- PhaseTripleProduct board (PTPPolicyTemplate): `forshor_ptp_policy_submission`
  { id := "PTP-1", board := .ptp {} }, { id := "PTP-2", board := .ptp { overflow := .grow } },
  { id := "PTP-3", board := .ptp psh },
  { id := "PTP-4", board := .ptp { psh with primitive := .catalyticB2 } },
  { id := "PTP-5", board := .ptp { psh with primitive := .adaptiveB3 } },
  { id := "PTP-6", board := .ptp { psh with leaf := .uniform } },
  { id := "PTP-7", board := .ptp { psh with leaf := .cma ceil25e5 } },
  { id := "PTP-8", board := .ptp { psh with leaf := .rotations .fallback } },
  { id := "PTP-9", board := .ptp { leaf := .uniform } },
  { id := "PTP-10", board := .resolution "PTPPolicySubmission.submittedFullRunDesign"
      "a PhaseTripleProduct policy has no full-run design (Shor.refuseOptional in PTPPolicyCheck.lean)" },
  { id := "PTP-11", board := .ptp { psh with leaf := .rotations .mixedFallback } },
  { id := "PTP-13", board := .ptp { psh with leaf := .rotations .direct } },
  -- upstream #101 on the PhaseTripleProduct board: refused at `.grow` and beside `.shave` alike (R:leaf-ptp)
  { id := "PTP-14", board := .ptp { overflow := .grow, leaf := .signedProduct } },
  { id := "PTP-14s", board := .ptp { psh with leaf := .signedProduct } },
  -- upstream #99 (COMPAT #36): a PTP policy on a non-dyadic point (`3`), `.shave` and `.grow`
  { id := "PTP-15", board := .ptp { psh with policy := PolicySubmission.Policies.NonDyadicPtp.policy } },
  { id := "PTP-15g", board := .ptp { overflow := .grow, policy := PolicySubmission.Policies.NonDyadicPtp.policy } },
  -- the kick-form PTP printer (`kickJsonPTP`) on the small non-dyadic table: PTP-4's path at a fraction of its memory
  { id := "PTP-15k", board := .ptp { psh with policy := PolicySubmission.Policies.NonDyadicPtp.policy, primitive := .catalyticB2 } },
  -- window #3 (release/run_window3.sh W8): the published configurations, printed as the shipped executables print them
  { id := "W3-full-AfPp2048-j5-coherent", board := .pp (w3Cell PolicySubmission.Policies.AfPp2048.policy false false false) false, args := bal },
  { id := "W3-full-AfPp2048-j5-coherent-mf", board := .pp (w3Cell PolicySubmission.Policies.AfPp2048.policy false false true) false, args := bal },
  { id := "W3-full-AfPp2048-j5-semiclassical", board := .pp (w3Cell PolicySubmission.Policies.AfPp2048.policy false true false) false, args := bal },
  { id := "W3-full-AfPp2048-j5-semiclassical-mf", board := .pp (w3Cell PolicySubmission.Policies.AfPp2048.policy false true true) false, args := bal },
  { id := "W3-full-AfPp2048-hybrid-coherent", board := .pp (w3Cell PolicySubmission.Policies.AfPp2048.policy true false false) false, args := bal },
  { id := "W3-full-AfPp2048-hybrid-coherent-mf", board := .pp (w3Cell PolicySubmission.Policies.AfPp2048.policy true false true) false, args := bal },
  { id := "W3-full-AfPp2048-hybrid-semiclassical", board := .pp (w3Cell PolicySubmission.Policies.AfPp2048.policy true true false) false, args := bal },
  { id := "W3-full-AfPp2048-hybrid-semiclassical-mf", board := .pp (w3Cell PolicySubmission.Policies.AfPp2048.policy true true true) false, args := bal },
  { id := "W3-full-RefPp2048-j5-coherent", board := .pp (w3Cell PolicySubmission.Policies.RefPp2048.policy false false false) false, args := bal },
  { id := "W3-full-RefPp2048-j5-semiclassical", board := .pp (w3Cell PolicySubmission.Policies.RefPp2048.policy false true false) false, args := bal },
  { id := "W3-full-RefPp2048-hybrid-coherent", board := .pp (w3Cell PolicySubmission.Policies.RefPp2048.policy true false false) false, args := bal },
  { id := "W3-full-RefPp2048-hybrid-semiclassical", board := .pp (w3Cell PolicySubmission.Policies.RefPp2048.policy true true false) false, args := bal },
  { id := "W3-ptp-AfPtp2048-n2048", board := .ptp { psh with policy := PolicySubmission.Policies.AfPtp2048.policy } },
  { id := "W3-ptp-AfPtp2048-n2048-mf", board := .ptp { psh with
      policy := PolicySubmission.Policies.AfPtp2048.policy, leaf := .rotations .mixedFallback } },
  { id := "W3-ptp-RefPtp2048-n2048", board := .ptp { psh with policy := PolicySubmission.Policies.RefPtp2048.policy } },
  { id := "W3-tree-template-j5-coherent", board := .tree (w3Tree false false false) false, args := ["2048"] },
  { id := "W3-tree-template-j5-coherent-mf", board := .tree (w3Tree false false true) false, args := ["2048"] },
  { id := "W3-tree-template-j5-semiclassical", board := .tree (w3Tree false true false) false, args := ["2048"] },
  { id := "W3-tree-template-j5-semiclassical-mf", board := .tree (w3Tree false true true) false, args := ["2048"] },
  { id := "W3-tree-template-hybrid-coherent", board := .tree (w3Tree true false false) false, args := ["2048"] },
  { id := "W3-tree-template-hybrid-coherent-mf", board := .tree (w3Tree true false true) false, args := ["2048"] },
  { id := "W3-tree-template-hybrid-semiclassical", board := .tree (w3Tree true true false) false, args := ["2048"] },
  { id := "W3-tree-template-hybrid-semiclassical-mf", board := .tree (w3Tree true true true) false, args := ["2048"] }]

/-- The rules a cell's template is checked against, and which of them fail. -/
def failing : Board → List (String × String)
  | .pp c _ => (policyRules c).filterMap fun (n, m, v) => if v then none else some (n, m)
  | .tree c _ => (treeRules c).filterMap fun (n, m, v) => if v then none else some (n, m)
  | .ptp c => (ptpRules c).filterMap fun (n, m, v) => if v then none else some (n, m)
  | .resolution d r => [(d, r)]

def boardName : Board → String
  | .pp _ core => if core then "forshor_policy_submission_core" else "forshor_policy_submission"
  | .tree _ core => if core then "forshor_tree_policy_submission_core" else "forshor_tree_policy_submission"
  | .ptp _ => "forshor_ptp_policy_submission"
  | .resolution _ _ => "(resolution)"

open Lean (Json) in
def refusalJson (id : String) (fs : List (String × String)) : Json :=
  Json.mkObj [("schema", Json.str "forshor.menu-pilot-refusal/v1"), ("cell", Json.str id), ("stage", Json.str "build"),
    ("refused", Json.arr (fs.map fun (n, m) => Json.mkObj [("theorem", Json.str n), ("message", Json.str m)]).toArray)]

/-- Run a cell: its rules, then (if they hold) the program of its executable with its arguments. -/
unsafe def run (cell : Cell) (extra : List String) : IO UInt32 := do
  let fs := failing cell.board
  unless fs.isEmpty do
    IO.println (refusalJson cell.id fs).compress
    return 1
  match cell.board with
  | .pp c core => if core then policyMainWith c none (cell.args ++ extra) else policyMainFull c (cell.args ++ extra)
  | .tree c core =>
      if core then treePolicyMainWith c none (cell.args ++ extra) else treePolicyMainFull c (cell.args ++ extra)
  | .ptp c => ptpMainWith c
  | .resolution _ _ => return 1

end Shor.MenuPilot

open Shor.MenuPilot in
unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["--list"] =>
      for c in cells do
        IO.println s!"{c.id}\t{boardName c.board}\t{" ".intercalate c.args}\t{if (failing c.board).isEmpty then "build-accept" else "build-refuse"}"
      return 0
  | id :: extra =>
      match cells.find? (·.id == id) with
      | some c => run c extra
      | none =>
          IO.eprintln s!"forshor_shave_menu_pilot: unknown cell {id} (--list lists them)"
          return 2
  | [] =>
      IO.eprintln "usage: forshor_shave_menu_pilot <cell> [args] | --list"
      return 2
