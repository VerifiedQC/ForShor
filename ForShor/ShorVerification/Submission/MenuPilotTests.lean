import ForShor.ShorVerification.Submission.ShaveMenuPilot
import ForShor.Emit.Tests.Common

/-!
# `forshor_shave_menu_pilot`: agreement cells

* At the shipped templates every generated rule is `true` (the checks prove each one), and the pilot's PTP
  certificate switch is `PTPPolicySubmission.certificateName`.
* The shipped cells (`PP-1*`, `T-1*`, `PTP-1`) run the shipped values (`PolicyCell.shipped`, …), so the pilot prints
  what the shipped executables print (byte-compared after a build by `scripts/menu_pilot_identity.sh`).
* Each refusal cell fails the rules `OFFERED_MENU.md` predicts (its class), and each accept cell fails none.
-/

namespace Shor.MenuPilot.Tests

open Shor.MenuPilot
open Shor

#guard (policyRules PolicyCell.shipped).all (·.2.2)
#guard (treeRules TreeCell.shipped).all (·.2.2)
#guard (ptpRules PTPCell.shipped).all (·.2.2)
#guard PTPCell.shipped.certificateName == PTPPolicySubmission.certificateName

def fails (id : String) : List String :=
  match cells.find? (·.id == id) with
  | some c => (failing c.board).map (·.1)
  | none => ["(no such cell)"]

#guard ["PP-1a", "PP-1b", "PP-1c", "PP-2", "PP-3", "PP-8", "PP-9", "PP-14", "PP-16", "PP-16m", "PP-16-mf", "PP-20", "PP-24",
  "F-1", "F-2", "F-3", "T-1", "T-2", "T-3", "T-7", "T-8", "T-9", "T-9m", "PTP-1", "PTP-2", "PTP-3", "PTP-8", "PTP-11"].all
  fun id => fails id == []
-- D: R:shave-primitive / R:shave-leaf / R:shave-full-run / R:shave-hybrid-option / R:shave-aqft; N: selective kick
-- lane K (K2): the kick forms are accepted beside `.shave` (PP-4 catalyticB2, PP-5 adaptiveB3, PP-6 uniform, PP-7 cma)
#guard fails "PP-4" == [] && fails "PP-5" == [] && fails "PP-6" == [] && fails "PP-7" == []
#guard (fails "PP-10").contains "shave_selective_kick" && (fails "PP-10").contains "shave_full_run"
#guard (fails "PP-11").contains "shave_selective_kick" && (fails "PP-11").contains "shave_full_run"
-- All five W1 profiles are admitted by R:shave-full-run.
#guard !(fails "PP-12").contains "shave_full_run" && !(fails "PP-13").contains "shave_full_run"

namespace QuotientAdmission

private def cma (k : Option Nat) (rest : RotationBackend := .rossSelinger) : PhaseLeaf :=
  .cma ⟨25, 5, by decide, by decide, by decide⟩ k rest

-- Compare the complete ordered refusals on both boards, not just the topology predicate.
private def both (c : PolicyCell) (expected : List String) : Bool :=
  let t : TreeCell :=
    { overflow := c.overflow, readout := c.readout, fullRun := c.fullRun,
      leaf := c.leaf, primitive := c.primitive, comparator := c.comparator, aqft := c.aqft }
  [policyRules c, treeRules t].all fun rules =>
    ((rules.filter fun r => !r.2.2).map Prod.fst) == expected

private def profiles : List FullRunDesign :=
  [.quotientExact, .quotientCatalytic, .quotientBandedDataCatalyticWork,
   .quotientFallbackDataCatalyticWork, .quotientStep2Fallback]

#guard profiles.all fun d => [OverflowMode.grow, .shave].all fun m =>
  let c : PolicyCell := { overflow := m, readout := .semiclassical, fullRun := d }
  let blocked := if m == .grow then ["leaf_attestable"] else []
  both c [] && both { c with leaf := .uniform } [] && both { c with primitive := .catalyticB2 } [] &&
    ([cma none, cma (some 1), cma (some 13) .fallback, cma (some 8192) .mixedFallback].all fun l =>
      both { c with leaf := l } blocked) &&
    both { c with leaf := cma (some 0) } ["leaf_max_leaf_bits", "leaf_attestable"] &&
    both { c with leaf := cma none .direct } ("leaf_rest" :: blocked) &&
    both { c with leaf := .rotations .direct } ["leaf_attestable"] &&
    both { c with leaf := .signedProduct } ["signed_product_design"]

#guard profiles.all fun d =>
  let c : PolicyCell := { overflow := .shave, readout := .semiclassical, fullRun := d, leaf := cma none }
  both { c with readout := .coherent } ["leaf_declared_semiclassical"] &&
    both { c with primitive := .catalyticB2 } ["leaf_twice"] &&
    both { c with primitive := .adaptiveB3, leaf := .defaultLeaf } [] &&
    both { c with aqft := some { scratch := .classic 8 } } ["aqft_multiplier"]

#guard [OverflowMode.grow, .shave].all fun m =>
  let c : PolicyCell := { overflow := m, readout := .semiclassical, leaf := cma none }
  let extra := if m == .grow then [] else ["shave_full_run"]
  let q := FullRunDesign.quotientExact
  let selective := if m == .grow then [] else ["shave_selective_kick", "shave_full_run"]
  both c [] && both { c with leaf := cma (some 0) } ["leaf_max_leaf_bits"] &&
    both { c with fullRun := q, comparator := .hrsPPHybrid } (["comparator_multiplier"] ++
      (if m == .grow then ["leaf_attestable"] else [])) &&
    ([({ multiplier := .quotientStream } : FullRunDesign), { q with step1 := some .rossSelinger },
      { q with step2 := some .fallback }, { q with step4 := (cma none).stepBackend? },
      { q with step5 := some .direct }, { q with work := none }].all fun d =>
        both { c with fullRun := d } (["fullRun_attestable", "leaf_attestable"] ++ extra)) &&
    both { c with fullRun := { q with step2 := some .selectiveKick } }
      (["fullRun_attestable", "leaf_attestable"] ++ selective) &&
    ([FullRunDesign.splitStep4Kicks, .splitStep2FallbackStep4Kicks].all fun d =>
      both { c with fullRun := d } ("leaf_attestable" :: selective))

end QuotientAdmission

-- lane B (B1-B3): cuts, the flag-carry Step 3 and the driver beside the hybrid are accepted; the routes and the driver
-- beside the scratch comparator stay refused
#guard fails "PP-17" == [] && fails "PP-17f" == [] && fails "PP-17c" == [] && fails "PP-19h" == []
-- R:shave-hybrid (the cut ledger at δ = 1e-2, `cutLedgerFits`): the rules pass, the executables refuse before printing
-- (rc 3) the cells whose cuts' ledger is over the pool, as the consumer refuses them at pricing
def ledgerRefused (id : String) : Bool :=
  match cells.find? (·.id == id) with
  | some { board := .pp c _, .. } => c.overflow == .shave && c.comparator == .hrsPPHybrid &&
      (_root_.Shor.IR.HRSHybrid.Shave.cutRefusal? c.approxCT c.aqft (c.step3 == .flagCarry)).isSome
  | some { board := .tree c _, .. } => c.overflow == .shave && c.comparator == .hrsPPHybrid &&
      (_root_.Shor.IR.HRSHybrid.Shave.cutRefusal? c.approxCT c.aqft (c.step3 == .flagCarry)).isSome
  | _ => false
#guard ["PP-17", "PP-17c", "PP-19h", "PP-29"].all ledgerRefused
#guard !(["PP-16", "PP-16m", "PP-17f", "PP-28", "T-15"].any ledgerRefused)
-- an affordable cut prints (OFFERED_MENU addendum 6, PP-19h′: the driver's work role as directCT 40)
#guard (_root_.Shor.IR.HRSHybrid.Shave.cutRefusal? none (some { work := .directCT 40 }) false).isNone
-- COMPAT #24: PP-18 (the hybrid with route B-Y) passes `shave_hybrid_option` now; `.grow`'s `scaledRouteOn` admits a
-- route beside the hybrid, so no rule fails (the consumer refuses a B route without a catalytic comparator family, as at
-- `.grow`)
#guard fails "PP-18" == []
#guard ["PP-28", "PP-29", "T-15"].all fun id => fails id == []
-- lane B (#18): J5 + driver passes the rules with every role choice (as at .grow); its printer refuses PP-19's ledger
-- (`work := classic 8`, R:aqft-budget) and prints PP-19j / PP-19jm / PP-19a (arithmeticCT: the banded AF QFT)
#guard fails "PP-19" == [] && fails "PP-19j" == [] && fails "PP-19jm" == [] && fails "PP-19a" == [] && fails "PP-19as" == []
def driverRefused (id : String) : Bool :=
  match cells.find? (·.id == id) with
  | some { board := .pp c _, .. } => (_root_.Shor.AqftDriver.canon c.aqft).any fun a =>
      (_root_.Shor.AFSym.Driver.recordJson (c.readout == .semiclassical) a).toOption.isNone
  | _ => false
#guard driverRefused "PP-19" && !driverRefused "PP-19j" && !driverRefused "PP-19jm" && !driverRefused "PP-19a" && !driverRefused "PP-19as"
-- lane B (#18 x kick forms): the rules pass, the printer prints in kick form, the kick_ir is the driver's and the
-- certificate is derived
def driverDoc? (id : String) : Option Lean.Json :=
  match cells.find? (·.id == id) with
  | some { board := .pp c _, .. } => (shaveDriverDoc c).toOption
  | _ => none
#guard ["PP-19ku", "PP-19kc", "PP-19km"].all fun id => fails id == [] && (driverDoc? id).any fun d =>
  (d.getObjValD "certificate").compress == "\"derived\"" &&
    (((d.getObjValD "shave_kick_full_board").getObjValD "kick_ir").getObjValD "driver").compress != "null"
#guard (driverDoc? "PP-19j").any fun d => (d.getObjValD "certificate").compress == "\"Hybrid.J5Aqft.j5AqftR_coherent\""
-- lane B (#18 x A4): a banded family beside the driver prints (derived, with its qft_band record); on a family the
-- driver approximates it is R:aqft-stacked
#guard ["PP-19b", "PP-19bk"].all fun id => fails id == [] && (driverDoc? id).any fun d =>
  (d.getObjValD "certificate").compress == "\"derived\"" && (d.getObjValD "qft_band").compress != "null"
#guard (fails "PP-19bs").contains "aqft_not_stacked"
-- lane B (owner ruling m1, build 20): the plain J5 + driver label is the named upper bound
def bStr (j : Lean.Json) : String := (j.getStr?).toOption.getD ""
def bLab (d : Lean.Json) : Lean.Json := d.getObjValD "qubit_label"
#guard [("PP-19j", "12893", "12,893 at register_width 4,095"), ("PP-19jm", "8799", "8,799 ("),
    ("PP-19a", "12893", "12,893 at register_width 4,095"), ("PP-19as", "12893", "12,893 at register_width 4,095"),
    ("PP-20jd", "8799", "8,799 (")].all fun (id, q, t) => fails id == [] &&
  (driverDoc? id).any fun d =>
    bStr ((bLab d).getObjValD "theorem") == "Hybrid.J5Aqft.j5AqftR_runPeak2048_oneQubit" &&
    (bStr ((bLab d).getObjValD "lean_qubits_status")).startsWith s!"Lean-certified upper bound: Q ≤ {t}" &&
    (bStr ((bLab d).getObjValD "qubits_status")).startsWith s!"Lean-certified upper bound: Q ≤ {t}" &&
    ((bLab d).getObjValD "lean_qubits").compress == q && ((bLab d).getObjValD "qubits").compress == q &&
    !(((bLab d).getObjValD "lean_qubits_status").compress.splitOn "attain").length > 1
-- M1 group 3: direct synthesis adds no qubit; a measured synthesis keeps qubits derived
#guard (driverDoc? "PP-20jd").any fun d => (bStr ((bLab d).getObjValD "qubits_status")).endsWith "(direct synthesis adds no qubit)" &&
  (d.getObjValD "certificate").compress == "\"Hybrid.J5Aqft.j5AqftR_measured\""
#guard fails "PP-20jf" == [] && (driverDoc? "PP-20jf").any fun d =>
  bStr ((bLab d).getObjValD "theorem") == "Hybrid.J5Aqft.j5AqftR_runPeak2048_oneQubit" &&
    (bStr ((bLab d).getObjValD "qubits_status")).startsWith "derived" && ((bLab d).getObjValD "lean_qubits").compress == "8799" &&
    (d.getObjValD "certificate").compress == "\"Hybrid.J5Aqft.j5AqftR_measured\""
-- the kick and band variants stay derived (no upper-bound qubits_status)
#guard ["PP-19ku", "PP-19b"].all fun id => (driverDoc? id).any fun d =>
  !(bStr ((bLab d).getObjValD "qubits_status")).startsWith "Lean-certified upper bound"
-- M1 group 2: the tree's J5 with the driver prints, derived, with J5's tree figure and the aqft_driver record
def bTreeDriverDoc? (id : String) : Option Lean.Json :=
  match cells.find? (·.id == id) with
  | some { board := .tree c _, .. } => (treeShaveDriverDoc c).toOption
  | _ => none
def bFb (d : Lean.Json) : Lean.Json := d.getObjValD "full_board"
#guard [("T-20j", "12893"), ("T-20jm", "8799"), ("T-20jb", "8799")].all fun (id, q) =>
  fails id == [] && (bTreeDriverDoc? id).any fun d =>
    bStr ((bFb d).getObjValD "certificate") == "derived" &&
    (bStr (((bFb d).getObjValD "qubit_label").getObjValD "lean_qubits_status")).startsWith "derived" &&
    -- B2 (subs §4): `qubits_status` derived beside `theorem: none (derived)`
    (bStr (((bFb d).getObjValD "qubit_label").getObjValD "qubits_status")).startsWith "derived" &&
    (bStr (((bFb d).getObjValD "qubit_label").getObjValD "theorem")) == "none (derived)" &&
    (((bFb d).getObjValD "qubit_label").getObjValD "lean_qubits").compress == q &&
    -- the record names the tree board's certificate, not the policy core's
    bStr ((d.getObjValD "aqft_driver").getObjValD "certificate") == "derived"
-- T-20jk (driver + kick, D4tree's TreeMenu.Eligible): the measured error estimate names lanes D1tree / D2tree / D4tree's
-- theorem; on its configuration (`t20jkCovered`) the label names D4tree's exact peak `t20jk_covered_peak` at G's W = 48,
-- Q = 8792 + 2 * 48 = 8,888, with the tree J5 theorem kept as `theorem_plain`
example : t20jkCell.policy = TreePolicySubmission.policy := rfl
#guard t20jkCovered t20jkCell

-- The bands-only tree is not the shipped node tree. Its one-qubit policy is eligible;
-- changing only negation to scratch must disable the citation.
private def otherTreeCell (method : Shor.NegationMethod) : TreeCell :=
  { t20jkCell with policy := .ofPolicy { TreePolicySubmission.bands with negation := method } }

example (method : Shor.NegationMethod) : (otherTreeCell method).policy ≠ TreePolicySubmission.policy := by
  intro he
  have ht := congrArg Shor.ShorTreeSubmission.tree he
  cases ht

example : t20jkCovered (otherTreeCell .oneQubit) = true := rfl
example : t20jkCovered (otherTreeCell .scratch) = false := rfl
example : t20jkPeakAllowed (otherTreeCell .scratch) true 48 8888 (some 8888) = false := rfl
example : t20jkPeakAllowed t20jkCell true 48 8888 (some 8889) = false := rfl
example : t20jkPeakAllowed t20jkCell true 48 8889 (some 8889) = false := rfl

#guard fails "T-20jk" == [] && (bTreeDriverDoc? "T-20jk").any fun d =>
    bStr ((bFb d).getObjValD "certificate") == "Hybrid.J5Aqft.KickCert.j5AqftTreeK_measured" &&
    bStr ((d.getObjValD "aqft_driver").getObjValD "certificate") == "Hybrid.J5Aqft.KickCert.j5AqftTreeK_measured" &&
    ((d.getObjValD "shave_kick_full_board").getObjValD "W").compress == "48" &&
    (((bFb d).getObjValD "qubit_label").getObjValD "lean_qubits").compress == "8888" &&
    (((bFb d).getObjValD "qubit_label").getObjValD "qubits").compress == "8888" &&
    (bStr (((bFb d).getObjValD "qubit_label").getObjValD "theorem")) == "Hybrid.J5Aqft.KickCert.TreeMenu.t20jk_covered_peak" &&
    (bStr (((bFb d).getObjValD "qubit_label").getObjValD "theorem_plain")) != "none (derived)" &&
    (bStr (((bFb d).getObjValD "qubit_label").getObjValD "theorem_plain")) != "" &&
    (bStr (((bFb d).getObjValD "qubit_label").getObjValD "lean_qubits_status")).startsWith
      "Lean-certified: Q = 8888 = 8792 + 2W at Lean's W = 48" &&
    (bStr (((bFb d).getObjValD "qubit_label").getObjValD "qubits_status")).startsWith "Lean-certified: Q = 8888" &&
    (bStr (((d.getObjValD "shave_kick_full_board").getObjValD "qubits").getObjValD "status")).startsWith
      "Lean-certified: Q = 8888" &&
    !((bStr (((bFb d).getObjValD "qubit_label").getObjValD "lean_qubits_status")).splitOn "tree's J5 figure").length > 1
-- negative controls: off T-20jk's configuration the kick label is G's mixed figure, derived, `theorem_plain` kept
def bKick? (c : TreeCell) : Option Lean.Json := (treeShaveDriverDoc c).toOption
#guard [otherTreeCell .scratch, { t20jkCell with aqft := some { scratch := .directCT 41 } }, { t20jkCell with aqft := some { work := .directCT 40 } },
    { t20jkCell with primitive := .catalyticB2, leaf := .rotations }].all fun c =>
  !t20jkCovered c && (bKick? c).any fun d =>
    (bStr (((bFb d).getObjValD "qubit_label").getObjValD "theorem")) == "none (derived)" &&
    (bStr (((bFb d).getObjValD "qubit_label").getObjValD "theorem_plain")) != "none (derived)" &&
    (bStr (((bFb d).getObjValD "qubit_label").getObjValD "lean_qubits_status")).startsWith
      "derived (not Lean-certified): the peak is computed from the kick census" &&
    (bStr (((bFb d).getObjValD "qubit_label").getObjValD "qubits_status")).startsWith "derived" &&
    (bStr (((d.getObjValD "shave_kick_full_board").getObjValD "qubits").getObjValD "status")).startsWith "derived"
-- audit entry20 #4: the nested `aqft_driver` record is the tree's (circuit, certificate, peak status), with no policy
-- driver name in its circuit, certificate or peak fields, and agrees with the full board's certificate and label
def bPolicyName (x : String) : Bool :=
  ["Hybrid.J5Aqft.j5AqftCoreR ", "Hybrid.J5Aqft.j5AqftR_measured", "Hybrid.J5Aqft.j5AqftR_coherent",
    "Hybrid.J5Aqft.j5AqftR_peakA :"].any fun n => x.startsWith n
#guard [("T-20j", "Hybrid.J5Aqft.j5AqftTreeCoreR "), ("T-20jm", "Hybrid.J5Aqft.j5AqftTreeCoreR "),
    ("T-20jb", "Hybrid.J5Aqft.j5AqftTreeCoreRB "), ("T-20jk", "Hybrid.J5Aqft.j5AqftTreeCoreRK ")].all fun (id, core) =>
  (bTreeDriverDoc? id).any fun d =>
    let r := d.getObjValD "aqft_driver"
    (bStr (r.getObjValD "circuit")).startsWith core &&
    bStr (r.getObjValD "certificate") == bStr ((bFb d).getObjValD "certificate") &&
    bStr (r.getObjValD "certificate_status") == bStr ((bFb d).getObjValD "certificate_status") &&
    bStr (r.getObjValD "peak_certificate") ==
      bStr (((bFb d).getObjValD "qubit_label").getObjValD "lean_qubits_status") &&
    !(["circuit", "certificate", "certificate_status", "peak_certificate"].any fun k => bPolicyName (bStr (r.getObjValD k)))
#guard (bTreeDriverDoc? "T-20jb").any fun d => (d.getObjValD "qft_band").compress != "null"
#guard (bTreeDriverDoc? "T-20jk").any fun d =>
  (bStr ((d.getObjValD "shave_kick_full_board").getObjValD "lowerer")).startsWith "Hybrid.J5Aqft.j5AqftTreeCoreRK" &&
  bStr (((d.getObjValD "shave_kick_full_board").getObjValD "kick_ir").getObjValD "representation") == "symbolic"
#guard (fails "T-20js").contains "aqft_not_stacked"
-- B: the board clause
#guard (fails "PP-21").contains "shave_board"
-- tree
#guard fails "T-4" == [] && fails "T-6" == []
#guard (fails "T-5").contains "shave_selective_kick" && (fails "T-5").contains "shave_full_run"
-- PTP: P (R:leaf-ptp) and D
-- lane B (B-PTP): catalyticB2 is the kick-form PTP; adaptiveB3 is refused by name (expected T, as at .grow)
#guard fails "PTP-4" == [] && fails "PTP-5" == ["shave_primitive"]
#guard (fails "PTP-6").contains "leaf_ptp" && !(fails "PTP-6").contains "shave_leaf"
#guard (fails "PTP-7").contains "leaf_ptp" && !(fails "PTP-7").contains "shave_leaf"
#guard fails "PTP-9" == ["leaf_ptp"]
-- upstream #101: the signed-product leaf is refused on the PTP board at `.grow` too (R:leaf-ptp), so `.shave` refuses it
#guard fails "PTP-14" == ["leaf_ptp"] && fails "PTP-14s" == ["leaf_ptp"]
#guard !_root_.Shor.OptIn.ptpLeafForm .signedProduct
-- upstream #99 (COMPAT #36): the non-dyadic PTP policy passes every rule, at `.shave` and `.grow`
#guard fails "PTP-15" == [] && fails "PTP-15g" == [] && fails "PTP-15k" == []
-- window #3's published configurations pass every rule
#guard (cells.filter (·.id.startsWith "W3-")).length == 23 && (cells.filter (·.id.startsWith "W3-")).all fun c => fails c.id == []
-- the three tree MF cells (ledger published_MF_has_print): each cell's own leaf is the literal mixed fallback, beside its
-- RS twin with the default leaf (no global MF substitution)
#guard [("W3-tree-template-j5-coherent-mf", "W3-tree-template-j5-coherent", SubmissionReadout.coherent, ComparatorChoice.scratch),
    ("W3-tree-template-hybrid-semiclassical-mf", "W3-tree-template-hybrid-semiclassical", .semiclassical, .hrsPPHybrid),
    ("W3-tree-template-hybrid-coherent-mf", "W3-tree-template-hybrid-coherent", .coherent, .hrsPPHybrid)].all
  fun (id, rs, r, cmp) =>
  (match cells.find? (·.id == id) with
    | some { board := .tree c _, .. } => c.leaf == .rotations .mixedFallback && c.readout == r && c.comparator == cmp &&
        c.overflow == .shave
    | _ => false) &&
  (match cells.find? (·.id == rs) with
    | some { board := .tree c _, .. } => c.leaf == PhaseLeaf.defaultLeaf && c.readout == r && c.comparator == cmp
    | _ => false)
#guard match cells.find? (·.id == "W3-ptp-AfPtp2048-n2048-mf") with
  | some { board := .ptp c, .. } => c.policy == PolicySubmission.Policies.AfPtp2048.policy &&
      c.leaf == .rotations .mixedFallback && c.overflow == .shave && c.primitive == .rossSelinger
  | _ => false
#guard fails "PTP-10" == ["PTPPolicySubmission.submittedFullRunDesign"]
/-! ## Group A (COMPAT_GAPS A2-A4) -/

-- A3/A4: synthesis-only designs and Ross–Selinger families build beside .shave (catalytic families: lane K below)
-- upstream #101: the signed-product leaf beside `.shave` (R:shave-leaf admits it)
#guard ["PP-30", "PP-30h", "T-16"].all fun id => fails id == []
-- #27k, lifted at build 19: the tree's hybrid with each kick form passes every rule (R:shave-tree-hybrid-kick is retired)
#guard ["T-17u", "T-17c", "T-17b"].all fun id => fails id == []
#guard ["T-17u", "T-17c", "T-17b", "T-17s", "T-17f", "T-17a", "T-4", "T-6", "K-6", "T-9", "T-9m", "T-15", "T-16h"].all fun id =>
  !(fails id).contains "shave_tree_hybrid_kick"
#guard ["PP-27", "F-4", "F-5", "F-6", "F-7", "T-11", "T-12", "PTP-13"].all fun id => fails id == []
-- A4: banded families on the J5 run (policy or tree) build; the comparator, the semiclassical exponent and the hybrid do not
#guard ["F-9", "F-13", "T-13"].all fun id => fails id == []
#guard ["F-10", "F-11", "F-12", "T-14"].all fun id => (fails id).contains "shave_qft_band"
-- lane K: catalytic families and steps, cma rest, the tree; and the two refusals .grow makes too
#guard ["F-8", "K-1", "K-2", "K-3", "K-6", "K-7"].all fun id => fails id == []
#guard !(fails "K-4").contains "comparator_catalytic_step" && !(fails "K-4").contains "shave_full_run"
#guard !(fails "K-5").contains "primitive_global_synthesis" && !(fails "K-5").contains "fullRun_primitive_exclusive"
  && !(fails "K-5").contains "shave_primitive"
#guard Shor.ShaveRule.shaveDesign { synthesis := some .fallback } && Shor.ShaveRule.shaveDesign { step5 := some .mixedFallback } &&
  Shor.ShaveRule.shaveDesign { exponent := some ⟨.rossSelinger, .exact⟩, comparatorRotations := some .direct }
#guard !Shor.ShaveRule.shaveDesign Shor.FullRunDesign.quotientExact && !Shor.ShaveRule.shaveDesign Shor.FullRunDesign.splitStep4Kicks &&
  Shor.ShaveRule.shaveDesign { work := some ⟨.catalytic, .exact⟩ } &&
  Shor.ShaveRule.shaveDesign { step1 := some (.catalytic ⟨25, 5, by decide, by decide, by decide⟩) }

-- A2: the document names the leaf method and the design; the figures are for that method
open Lean in
def docOf (c : PolicyCell) : Json :=
  c.attestShave (AFSym.fullBoardDocumentJson Emit.Tests.smallPolicy [(6, 6)] [(6, 6)] (c.comparator == .hrsPPHybrid)
    (c.readout == .semiclassical) (AFSym.synthesisOf c.leaf c.fullRun) none (AFSym.scopedMeasured c.fullRun)
    (some (AFSym.leafMethod c.leaf)))

open Lean in
def labelOf (c : PolicyCell) (k : String) : Option Json :=
  match (docOf c).getObjVal? "qubit_label" with
  | .ok l => (l.getObjVal? k).toOption
  | .error _ => none

#guard ((docOf { sh with leaf := .rotations .fallback }).getObjVal? "submitted_phase_leaf").isOk
#guard labelOf { sh with leaf := .rotations .fallback } "synthesis" == some (Lean.Json.str "fallback")
#guard labelOf { sh with leaf := .rotations .direct } "synthesis" == some (Lean.Json.str "direct")
#guard labelOf { sh with comparator := .hrsPPHybrid, readout := .semiclassical, leaf := .rotations .fallback } "qubits" ==
  some (Lean.toJson (4400 : ℕ))
#guard labelOf { sh with comparator := .hrsPPHybrid, readout := .semiclassical, leaf := .rotations .direct } "qubits" ==
  some (Lean.toJson (4399 : ℕ))
#guard labelOf { sh with comparator := .hrsPPHybrid, fullRun := { synthesis := some .mixedFallback } } "qubits" ==
  some (Lean.toJson (8496 : ℕ))
#guard labelOf { sh with comparator := .hrsPPHybrid, readout := .semiclassical, fullRun := { step4 := some .fallback } }
  "qubits" == some (Lean.toJson (4400 : ℕ))
#guard labelOf { sh with readout := .semiclassical, fullRun := { synthesis := some .fallback } } "qubits" ==
  some (Lean.toJson (8799 : ℕ))
#guard ((docOf { sh with readout := .semiclassical, fullRun := { synthesis := some .fallback } }).getObjVal?
  "submitted_full_run").isOk
-- the default .shave document gains only `submitted_readout`
#guard ((docOf sh).getObjVal? "submitted_phase_leaf").isOk == false && ((docOf sh).getObjVal? "submitted_full_run").isOk == false &&
  ((docOf sh).getObjValAs? String "submitted_readout").toOption == some "coherent"

/-! ## The tree `.shave` document's `board_tables` (submissions A5: the palette's evidence) -/

open Lean in
def bt (j : Json) : Option Json := (j.getObjVal? "board_tables").toOption

#guard [TreeCell.shipped, tsh, { tsh with readout := .semiclassical }, { tsh with leaf := .rotations .fallback }].all fun c =>
  bt (treeShaveDoc c) == bt (boardTables c.policy) && (bt (treeShaveDoc c)).isSome
#guard [tsh, { tsh with readout := .semiclassical }].all fun c =>
  bt (treeShaveHybridDoc { c with comparator := .hrsPPHybrid }) == bt (boardTables c.policy)
-- the four fields the publish path reads (`point_rule.tree_kernel_block`), naming the theorem and its statement
#guard match bt (treeShaveDoc tsh) with
  | some (.obj kvs) => kvs.toList.map (·.1) == ["checks", "point_rule", "statement", "theorem"] &&
      ((bt (treeShaveDoc tsh)).bind fun b => (b.getObjValAs? String "theorem").toOption) ==
        some "TreePolicySubmission.board_tables"
  | _ => false

/-! ## The PhaseProduct board's label reads the leaf only (M6f finding) -/

#guard ((docOf (shD { synthesis := some .fallback })).getObjVal? "pp_qubit_label").toOption ==
  ((docOf sh).getObjVal? "pp_qubit_label").toOption
#guard ((docOf (shD { synthesis := some .fallback })).getObjVal? "pp_qubit_label").toOption ==
  some (AFSym.productLabel false .rossSelinger)
#guard ((docOf { sh with leaf := .rotations .fallback }).getObjVal? "pp_qubit_label").toOption ==
  some (AFSym.productLabel false .fallback)
#guard ((treeShaveDoc (tshD { synthesis := some .fallback })).getObjVal? "pp_qubit_label").toOption ==
  some (AFSym.productLabel true .rossSelinger)

-- lane K: the kick blocks (`KickDoc.attestKick`): only beside a kick-form declaration
#guard ((docOf { sh with leaf := .uniform }).getObjVal? "shave_kick").isOk &&
  ((docOf { sh with leaf := .uniform }).getObjVal? "shave_kick_full_board").isOk
#guard ((docOf sh).getObjVal? "shave_kick").isOk == false && ((docOf sh).getObjVal? "shave_kick_full_board").isOk == false
#guard ((docOf (shD { step1 := some (.catalytic ⟨25, 5, by decide, by decide, by decide⟩ (some 13)) })).getObjVal?
  "shave_kick").isOk == false &&
  ((docOf (shD { step1 := some (.catalytic ⟨25, 5, by decide, by decide, by decide⟩ (some 13)) })).getObjVal?
  "shave_kick_full_board").isOk
-- the J5 full board's kick_ir: symbolic with declared thresholds, omitted with an automatic one
open Lean in
def fbIr (c : PolicyCell) : Option String :=
  ((docOf c).getObjVal? "shave_kick_full_board").toOption.bind fun j =>
    (j.getObjVal? "kick_ir").toOption.bind fun k => (k.getObjValAs? String "representation").toOption
#guard fbIr (shD { step1 := some (.catalytic ⟨25, 5, by decide, by decide, by decide⟩ (some 13)) }) == some "symbolic"
#guard fbIr (shD { step1 := some (.catalytic ⟨25, 5, by decide, by decide, by decide⟩ none) }) == some "omitted"
-- AF-B3 kicks the PP board and the full run (`KScopes.ofDecl_b3_full`)
#guard ((docOf { sh with primitive := .adaptiveB3 }).getObjVal? "shave_kick").isOk &&
  ((docOf { sh with primitive := .adaptiveB3 }).getObjVal? "shave_kick_full_board").isOk
-- its scope map: the work family's printed form is AF-B3
#guard (((docOf { sh with primitive := .adaptiveB3 }).getObjValD "shave_kick_full_board").getObjValD "forms"
    |>.getObjValAs? String _root_.Shor.AF.KickLower.KScope.qftWork.label).toOption == some "b3"

-- the ids are distinct
#guard (cells.map (·.id)).eraseDups.length == cells.length

/-! ## Certificate coverage (CERT_COVERAGE.md): a printed document names `certified: <theorem>` covering exactly its
configuration, or `derived`; never the plain circuit's theorem for a kick-form or banded circuit -/

def jstr (j : Lean.Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
def jsub (j : Lean.Json) (k : String) : Lean.Json := j.getObjValD k
def stub : Lean.Json := Lean.Json.mkObj [("certificate", .str "plain"), ("certificate_status", .str "proved (plain)"),
  ("pp_certificate", .str "plain product"),
  ("qubit_label", Lean.Json.mkObj [("theorem", .str "plain peak"), ("lean_qubits_status", .str "Lean-certified (plain)")])]
def pcell (r : SubmissionReadout) (l : PhaseLeaf) (cmp : ComparatorChoice := .scratch) (s3 : HybridStep3 := .borrowedHelper) :
    PolicyCell := { overflow := .shave, readout := r, leaf := l, comparator := cmp, step3 := s3 }

-- J5 in kick form: K5's theorems, both readouts; the kicked product's prod_approx; the label: K2's peak theorems
-- (a uniform leaf kicks every scope AF-B2u, which the peak statements cover; build 20)
#guard [(SubmissionReadout.coherent, "Shor.AF.j5_coherent_kick", "Shor.AF.j5_coherent_kick_peak"),
    (.semiclassical, "Shor.AF.j5_semiclassical_kick", "Shor.AF.j5_semiclassical_kick_peak")].all
  fun (r, thm, pk) => let j := (pcell r .uniform).attestShave stub
    jstr j "certificate" == thm && (jstr j "certificate_status").startsWith s!"certified: {thm} :" &&
    jstr (jsub j "qubit_label") "theorem" == pk && jstr (jsub j "qubit_label") "theorem_plain" == "plain peak" &&
    (jstr (jsub (jsub j "shave_kick") "certificate") "status").startsWith "certified: Shor.AF.prod_approx" &&
    (jstr j "pp_certificate").startsWith "certified: Shor.AF.prod_approx"
-- the hybrid in kick form: K5's hybrid theorems on the plain hybrid; with the flag-carry Step 3 the flag run's (K20b,
-- printed by lane G's cut board at its own lowerer, G20b)
#guard [(SubmissionReadout.coherent, "Shor.AF.hybrid_coherent_kick", "Shor.AF.flag_coherent_kick"),
    (.semiclassical, "Shor.AF.hybrid_measured_kick", "Shor.AF.flag_measured_kick")].all
  fun (r, thm, fthm) => jstr ((pcell r .uniform .hrsPPHybrid).attestShave stub) "certificate" == thm &&
    jstr ((pcell r .uniform .hrsPPHybrid .flagCarry).attestShave stub) "certificate" == fthm
-- with no kick form the plain certificate stays
#guard jstr ((pcell .coherent PhaseLeaf.defaultLeaf).attestShave stub) "certificate" == "plain" &&
  jstr ((pcell .semiclassical PhaseLeaf.defaultLeaf .hrsPPHybrid).attestShave stub) "certificate" == "plain"
-- the printed J5 document under a uniform leaf
#guard jstr ((pcell .coherent .uniform).shaveJ5Doc PolicySubmission.policy) "certificate" == "Shor.AF.j5_coherent_kick"
-- the tree's J5 in kick form: K2's twins (full_board); its kick peak: lane Q's tree twins (build 20)
#guard [(SubmissionReadout.coherent, "Shor.AF.j5_tree_coherent_kick", "Shor.AF.j5_tree_coherent_kick_peak"),
    (.semiclassical, "Shor.AF.j5_tree_semiclassical_kick", "Shor.AF.j5_tree_semiclassical_kick_peak")].all
  fun (r, thm, pk) =>
  let j := treeShaveDoc { overflow := .shave, readout := r, leaf := .uniform }
  jstr (jsub j "full_board") "certificate" == thm && jstr (jsub (jsub j "full_board") "qubit_label") "theorem" == pk
-- the tree's plain J5 keeps its certificate
#guard jstr (jsub (treeShaveDoc { overflow := .shave, readout := .semiclassical }) "full_board") "certificate" ==
  "Shor.PhaseProductLowerer.ReferenceAF.j5Tree_semiclassical_correct"
-- banded: derived (top level, and a tree's full_board)
#guard jstr (_root_.Shor.AF.KickDoc.attestBand stub) "certificate" == "derived" &&
  jstr (jsub (_root_.Shor.AF.KickDoc.attestBand (Lean.Json.mkObj [("full_board", stub)])) "full_board") "certificate" == "derived"
#guard match shaveBandDoc (shD { data := some ⟨.rossSelinger, .approximate ⟨25, 5, by decide, by decide, by decide⟩⟩ }) with
  | .ok j => jstr j "certificate" == "derived" && (jstr j "certificate_status").startsWith "derived (not Lean-certified)"
  | .error _ => false
-- the quotient boards: certified by P-Q4
#guard (_root_.Shor.AFSym.certificateFor false true true).1 == "Shor.AF.Quotient.quotientSemiclassicalCorrect"

end Shor.MenuPilot.Tests
