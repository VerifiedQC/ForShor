import ForShor.Emit.Reflect.AFKickBoardDoc
import ForShor.ShorVerification.Submission.PolicyMainShared
import ForShor.ShorVerification.Submission.TreePolicyMainShared
import ForShor.Emit.Reflect.AFQuotientKick
import ForShor.ShorVerification.Submission.ShaveKickCert
import ForShor.Extensions.HRSHybrid.Block
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardTreeLabel
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2Cells
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2TreeCells
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardHybLabel
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickPeakLabel
import ForShor.Extensions.HRSHybrid.ShaveQftBand
import ForShor.ShorVerification.Implementation.AF.Proofs.KickCutCertFinal
import ForShor.ShorVerification.Implementation.AF.Proofs.KickTreeCutFinal
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybridWorkBand

/-!
# The kick-form full board's printed figure (lane G; PREAUDIT_DL18 B2, M3)

* `KickBoardQ`'s constants are the statements' and the layout's: the catalyst and carries are `KickCert.catW` /
  `carW`, the right-hand sides are the peak statements', the window rule at every scope kicked is that right-hand
  side, the widths are the reference layout's at n = 2048, the hybrid's rows are `Hybrid.hybridRows`' closed form, and
  the transforms' nodes are lane Q's `qftNodes`;
* `KickBoardQ.peakTheorem` names only theorems of exactly `∀ P, stmt P` (`∀ P t, stmt P t` on the tree), each beside
  an existing bridge (`peakBridge`) and, coherent, the theorem for the wider exponent register (`peakAbove`);
* at 2048 the printed label states the kick-form board's Q, with the unkicked figure beside `theorem_plain`: K-7, PP-6
  and T-6 certified (PP-6 and T-6 at the benchmark instance only), K-3 derived;
* the catalyst and carries are `KickBoards.runLayout`'s (`layoutCat_eq`, `layoutCar_eq`): an AF-B2r run with no
  register kick holds `W − 2` carries (b2r-carries A / C: 8,892 / 12,984, covered);
* negative controls: one kicked scope (K-2, F-8), mixed forms, a choice printed with `W − 3` AF-B2r carries, the scratch negation,
  W outside 4..64, a Q off the right-hand side, the policy hybrid boards and AF-B3 are never certified (the tree's plain
  hybrid is, Q20b v2);
* a banded label says derived in `qubits_status` too.

The 2048 figures of every audited cell are in `build_scope/lanes/G/PREDICT.md`; the two here are evaluated at build
time (about ten seconds each).
-/

namespace Shor.AF.KickBoardQ.Tests

open Shor AF KickForm KickLower KickBoardQ

/-! ## The constants are the statements' -/

theorem stmtCatW_eq : stmtCatW = KickCert.catW := rfl
theorem stmtCarW_eq : stmtCarW = KickCert.carW := rfl

theorem stmtQ_j5Semi (f : Form) (W : ℕ) :
    stmtQ .j5Semi f W = 8796 + KickCert.catW f W + max 3 (2 + KickCert.carW f W) := rfl
theorem stmtQ_j5Coh (f : Form) (W : ℕ) :
    stmtQ .j5Coh f W = rounds + 8795 + KickCert.catW f W + max 3 (2 + KickCert.carW f W) := rfl
theorem stmtQ_hybMeas (f : Form) (W : ℕ) :
    stmtQ .hybMeas f W = 4399 + KickCert.catW f W + KickCert.carW f W + 1 := rfl
theorem stmtQ_hybCoh (f : Form) (W : ℕ) :
    stmtQ .hybCoh f W = rounds + 4398 + KickCert.catW f W + KickCert.carW f W + 2 := rfl

-- the tree twins' right-hand sides are the policy statements' (ShaveKickTreeCert; the Lean lane's, wave 1)
theorem stmtQ_tree (f : Form) (W : ℕ) :
    stmtQ .treeJ5Semi f W = stmtQ .j5Semi f W ∧ stmtQ .treeJ5Coh f W = stmtQ .j5Coh f W ∧
      stmtQ .treeHybMeas f W = stmtQ .hybMeas f W ∧ stmtQ .treeHybCoh f W = stmtQ .hybCoh f W :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every window open (every scope kicked: a controlled kick and a kicked twiddle). -/
def allOpen : Windows := { any := true, ctrl := true, twiddle := true }

theorem maxWindow_j5 (coh : Bool) (car : ℕ) :
    maxWindow (windowList .j5 coh car allOpen) = max 3 (2 + car) := by
  cases coh <;> simp [maxWindow, windowList, allOpen] <;> omega

theorem maxWindow_hybMeas (car : ℕ) : maxWindow (windowList .hybrid false car allOpen) = car + 1 := by
  simp [maxWindow, windowList, allOpen]; omega

theorem maxWindow_hybCoh (car : ℕ) : maxWindow (windowList .hybrid true car allOpen) = car + 2 := by
  simp [maxWindow, windowList, allOpen]; omega

/-- At every scope kicked in one form, the window rule is the statements' right-hand side (AF-B2r with register
kicks: `W − 2` carries). -/
theorem boardQ_allOpen (c : Circuit) (coh : Bool) (f : Form) (W : ℕ) :
    boardQ c coh (stmtCatW f W) (stmtCarW f W) allOpen = stmtQ (BoardPeak.of c coh false) f W := by
  cases c <;> cases coh <;> unfold boardQ
  · rw [maxWindow_j5]; rfl
  · rw [maxWindow_j5]; rfl
  · rw [maxWindow_hybMeas]
    show 4399 + stmtCatW f W + (stmtCarW f W + 1) = 4399 + stmtCatW f W + stmtCarW f W + 1
    omega
  · rw [maxWindow_hybCoh]
    show rounds + 4398 + stmtCatW f W + (stmtCarW f W + 2) = rounds + 4398 + stmtCatW f W + stmtCarW f W + 2
    omega

/-- The printer's catalyst and carries are the circuit's layout (`KickBoards.runLayout`, every J5 and hybrid kick
run's), for every scope map, `W` and base. -/
theorem layoutCat_eq (σ : KScopes) (p : KParams) (base : ℕ) (tH : Option ℕ) :
    (KickBoards.runLayout σ p base tH).cat.width = layoutCat σ p.W := by
  unfold KickBoards.runLayout layoutCat KLayout.above
  exact regSize_interval _ _

theorem layoutCar_eq (σ : KScopes) (p : KParams) (base : ℕ) (tH : Option ℕ) :
    (KickBoards.runLayout σ p base tH).car.width = layoutCar σ p.W := by
  unfold KickBoards.runLayout layoutCar KLayout.above
  exact regSize_interval _ _

/-- The window rule's figure at the published gradients (`PREDICT.md`): 12,980 (AF-B2u, b = 47), 12,984 (AF-B2r,
W = 47), 8,888 (AF-B2u, b = 48), 4,496 (AF-B2r, W = 49, the measured hybrid's statement). -/
example : stmtQ .j5Coh .b2u 47 = 12980 := rfl
example : stmtQ .j5Coh (.b2r 0) 47 = 12984 := rfl
example : stmtQ .j5Semi .b2u 48 = 8888 := rfl

/-! ## The widths are the reference layout's at n = 2048 -/

#guard match IR.HRSHybrid.mkInstance 2 IR.HRSHybrid.oddModulus2048 with
  | .ok inst => Reference.referenceDataWidth inst == dataW &&
      Reference.referenceWorkWidth inst Reference.m2048 == workW &&
      Reference.referenceScratchWidth inst Reference.m2048 == scratchW && Reference.referenceXWidth inst == rounds
  | .error _ => false

/-! ## The hybrid's rows are `Hybrid.hybridRows` (odd `N`: valuation 0) -/

/-- The scope, product flag and control of a hybrid slot (`afProviderK`'s classifier; `shave_kick_scoped`'s table). -/
def slotScope : Hybrid.Slot → KScope × Bool × Bool
  | .load => (.step1, true, true) | .subtract => (.step2, true, false) | .unload => (.step5, true, true)
  | .site3 => (.hybridSite, true, false)
  | .site4Low | .site4High => (.step4, true, false)
  | .qft1 | .qft5 => (.qftWork, false, false) | .qft2 => (.qftData, false, false)
  | .cmpWide | .cmpCarry | .cmpAccum | .cmpLowM | .cmpLow => (.qftComparator, false, false)

#guard Hybrid.tabulate ((Hybrid.callSlots false).map fun s =>
    ((slotScope s).1, (slotScope s).2.1, (slotScope s).2.2, Hybrid.slotWidths dataW workW 0 s)) ==
  (hybridRows.map fun r => ((r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1), r.2.2.2.2.2)).foldl
    (fun (acc : List ((KScope × Bool × Bool × ℕ × ℕ) × ℕ)) e =>
      if acc.any (·.1 == e.1) then acc.map fun x => if x.1 == e.1 then (x.1, x.2 + e.2) else x else acc ++ [e]) []

/-! ## The transforms' nodes are lane Q's -/

#guard [dataW + 1, workW, scratchW, rounds].all fun w =>
  (splitNodes w).map (fun e => ((e.1.1 + 1, e.1.2 + 1), e.2)) == AF.Quotient.Kick.qftNodes w

/-! ## `peakTheorem` names only theorems of exactly the statement, beside an existing bridge -/

open Lean Meta in
run_meta do
  let env ← getEnv
  for b in [BoardPeak.j5Semi, .j5Coh, .hybMeas, .hybCoh, .treeJ5Semi, .treeJ5Coh, .treeHybMeas, .treeHybCoh] do
    match peakTheorem b with
    | none => pure ()
    | some n =>
      let some (.thmInfo ti) := env.find? n.toName | throwError "peakTheorem {repr b}: {n} is not a theorem"
      let some si := env.find? b.stmt.toName | throwError "peakTheorem {repr b}: no statement {b.stmt}"
      let want ← forallTelescope si.type fun xs _ => mkForallFVars xs (mkAppN (mkConst si.name) xs)
      unless ← isDefEq ti.type want do throwError "peakTheorem {repr b}: {n} does not state ∀ …, {b.stmt} …"
    for n in [peakBridge b, peakAbove b].filterMap id do
      let some (.thmInfo _) := env.find? n.toName | throwError "peakBridge / peakAbove {repr b}: {n} is not a theorem"

-- the theorems named, with their bridges (a type error here is a renamed or changed statement)
example : ∀ P, KickCert.J5SemiclassicalKickPeak2048Stmt P := AF.j5_semiclassical_kick_peak
example : ∀ P, KickCert.J5CoherentKickPeak2048Stmt P := AF.j5_coherent_kick_peak
example : ∀ P t, KickCert.J5TreeSemiclassicalKickPeak2048Stmt P t := AF.j5_tree_semiclassical_kick_peak
example : ∀ P t, KickCert.J5TreeCoherentKickPeak2048Stmt P t := AF.j5_tree_coherent_kick_peak
example : ∀ P t, KickCert.TreeHybridMeasuredKickPeak2048Stmt P t := AF.tree_hybrid_measured_kick_peak
example : ∀ P t, KickCert.TreeHybridCoherentKickPeak2048Stmt P t := AF.tree_hybrid_coherent_kick_peak
example : ∀ P, KickCert.HybridMeasuredKickPeak2048Stmt P := AF.hybrid_measured_kick_peak
example : ∀ P, KickCert.HybridCoherentKickPeak2048Stmt P := AF.hybrid_coherent_kick_peak
-- the #17h cut and flag-carry statements at every record and Step 3 (`∀ P (t) a flag`: checked by type here)
example : ∀ P a flag, KickCert.CutHybridMeasuredKickPeak2048StmtL P .bands (PhaseProductLowerer.ofPolicyShaved P) a flag :=
  AF.cut_measured_kick_peak
example : ∀ P a flag, KickCert.CutHybridCoherentKickPeak2048StmtL P .bands (PhaseProductLowerer.ofPolicyShaved P) a flag :=
  AF.cut_coherent_kick_peak
example : ∀ P, KickCert.FlagHybridMeasuredKickPeak2048StmtL P .bands (PhaseProductLowerer.ofPolicyShaved P) :=
  AF.flag_measured_kick_peak
example : ∀ P, KickCert.FlagHybridCoherentKickPeak2048StmtL P .bands (PhaseProductLowerer.ofPolicyShaved P) :=
  AF.flag_coherent_kick_peak
example : ∀ P t a flag, KickCert.CutHybridMeasuredKickPeak2048StmtL P t (PhaseProductLowerer.ofTreeShaved P t) a flag :=
  AF.tree_cut_measured_kick_peak
example : ∀ P t a flag, KickCert.CutHybridCoherentKickPeak2048StmtL P t (PhaseProductLowerer.ofTreeShaved P t) a flag :=
  AF.tree_cut_coherent_kick_peak
example : ∀ P t, KickCert.FlagHybridMeasuredKickPeak2048StmtL P t (PhaseProductLowerer.ofTreeShaved P t) :=
  AF.tree_flag_measured_kick_peak
example : ∀ P t, KickCert.FlagHybridCoherentKickPeak2048StmtL P t (PhaseProductLowerer.ofTreeShaved P t) :=
  AF.tree_flag_coherent_kick_peak
-- every name the printer prints exists: cut / flag peaks and bridges, the partial cells, the comparator-only bound,
-- the cut certificates, D4's mixed peaks and bridges
open Lean in
run_meta do
  let env ← getEnv
  let names := ([BoardPeak.cutMeas, .cutCoh, .flagMeas, .flagCoh, .treeCutMeas, .treeCutCoh, .treeFlagMeas,
      .treeFlagCoh].flatMap fun b => [peakTheorem b, peakBridge b, peakAbove b].filterMap id) ++
    hybCells.map (·.thm) ++
    ["Shor.AF.SF17p.hybrid_measured_mixed", "Shor.AF.SF17p.tree_hybrid_measured_mixed",
     "Shor.AF.KickBoardQ.hybPartial_printed", "Shor.AF.KickBoardQ.treeHybPartial_printed",
     "Shor.AF.SF17h.cut_comparator_peak_le", "Shor.AF.SF17h.tree_cut_comparator_peak_le",
     "Shor.AF.KickBoardQ.cutCmp_printed", "Shor.AF.KickBoardQ.treeCutCmp_printed",
     "Shor.AF.cut_measured_kick", "Shor.AF.cut_coherent_kick", "Shor.AF.flag_measured_kick",
     "Shor.AF.flag_coherent_kick", "Shor.AF.tree_cut_measured_kick", "Shor.AF.tree_cut_coherent_kick",
     "Shor.AF.tree_flag_measured_kick", "Shor.AF.tree_flag_coherent_kick", "Shor.AF.SF17h.merged_cut_kick_eq",
     "Shor.AF.SF17h.work_printed_eq", "Shor.AF.SF17h.work_provider_eq", "Shor.AF.SF17h.work_ledger",
     "Shor.AF.SF17h.work_charge",
     "Hybrid.J5Aqft.j5AqftK_coherent_peak2048", "Hybrid.J5Aqft.j5AqftK_semiclassical_peak2048",
     "Hybrid.J5Aqft.j5AqftK_workBand_peak2048", "Shor.AF.KickBoardQ.j5DriverCoh_printed",
     "Shor.AF.KickBoardQ.j5DriverSemi_printed", "Shor.AF.KickBoardQ.j5DriverWorkBand_printed"]
  for n in names do
    let some (.thmInfo _) := env.find? n.toName | throwError "{n} is not a theorem"
  -- the certificates the cut boards print are these names
  for (tree, coh, cuts) in [(false, false, true), (false, true, true), (false, false, false), (false, true, false),
      (true, false, true), (true, true, true), (true, false, false), (true, true, false)] do
    let n := (KickBoardDoc.cutCertificate tree coh cuts false).1
    let some (.thmInfo _) := env.find? n.toName | throwError "cutCertificate: {n} is not a theorem"

/-! ## The printed label at 2048 -/

def plainLabel (q : ℕ) (thm : String) : Lean.Json :=
  Lean.Json.mkObj [("qubit_label", Lean.Json.mkObj [("lean_qubits", Lean.toJson q), ("qubits", Lean.toJson q),
    ("qubits_status", .str "Lean-certified: the theorem's value"), ("theorem", .str thm)])]

def lab (j : Lean.Json) : Lean.Json := j.getObjValD "qubit_label"
def nat (j : Lean.Json) (k : String) : Option ℕ := (j.getObjValAs? ℕ k).toOption
def str (j : Lean.Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

/-- K-7: J5, semiclassical, `uniform` leaf: Q 8,888 (b = 48), certified by K2's peak and bridge; the plain 8,799
beside. -/
def k7 : Lean.Json :=
  KickBoardDoc.attestKick ({} : PolicyCell).policy.policy .bands "pp" "j5-semiclassical" .rossSelinger .uniform {}
    (plainLabel 8799 "Shor.PhaseProductLowerer.ReferenceAF.j5Semiclassical_peak2048")

#guard nat (lab k7) "qubits" == some 8888 && nat (lab k7) "lean_qubits" == some 8888 &&
  nat (lab k7) "qubits_strict" == some 8889 && nat (lab k7) "qubits_plain" == some 8799 &&
  str (lab k7) "theorem" == "Shor.AF.j5_semiclassical_kick_peak" &&
  str (lab k7) "theorem_plain" == "Shor.PhaseProductLowerer.ReferenceAF.j5Semiclassical_peak2048" &&
  (str (lab k7) "qubits_status").startsWith "Lean-certified: Shor.AF.j5_semiclassical_kick_peak" &&
  ((str (lab k7) "qubits_status").splitOn "Shor.AF.KickBoardQ.j5Semi_printed").length > 1 &&
  str (lab k7) "lean_qubits_status" == str (lab k7) "qubits_status"
#guard let b := k7.getObjValD "shave_kick_full_board"
  nat b "W" == some 48 && nat b "g" == some 0 && nat (b.getObjValD "qubits") "Q" == some 8888 &&
    nat (b.getObjValD "census") "sites" == some 184354635465 &&
    (str (b.getObjValD "qubits") "status").startsWith "Lean-certified"

/-- PP-6: J5, coherent, `uniform` leaf: Q 12,980 (b = 47), certified at the benchmark instance only, the + 1 above
it named. -/
def pp6 : Lean.Json :=
  KickBoardDoc.attestKick ({} : PolicyCell).policy.policy .bands "pp" "j5-coherent" .rossSelinger .uniform {}
    (plainLabel 12893 "Shor.PhaseProductLowerer.ReferenceAF.j5CoherentPeak2048")

#guard nat (lab pp6) "qubits" == some 12980 && str (lab pp6) "theorem" == "Shor.AF.j5_coherent_kick_peak" &&
  ((str (lab pp6) "qubits_status").splitOn "Shor.AF.KickBoardQ.j5Coh_printed").length > 1 &&
  ((str (lab pp6) "qubits_status").splitOn "N = 2^2047 + 1").length > 1 &&
  ((str (lab pp6) "qubits_status").splitOn "not a claim for every 2048-bit modulus").length > 1 &&
  ((str (lab pp6) "qubits_status").splitOn "Q + 1 = 12981 (Shor.AF.KickBoardQ.j5Coh_label_4096)").length > 1

/-- T-6: the tree's J5, coherent, `uniform` leaf: Q 12,980, certified by lane Q's tree peak and the tree bridge. -/
def t6 : Lean.Json :=
  KickBoardDoc.attestKick ({} : TreeCell).policy.bands.policy ({} : TreeCell).policy.tree "tree" "tree-j5-coherent"
    .rossSelinger .uniform {}
    (Lean.Json.mkObj [("full_board", plainLabel 12893 "Shor.PhaseProductLowerer.ReferenceAF.j5TreeCoherentPeak2048")])

#guard let l := lab (t6.getObjValD "full_board")
  nat l "qubits" == some 12980 && str l "theorem" == "Shor.AF.j5_tree_coherent_kick_peak" &&
    ((str l "qubits_status").splitOn "Shor.AF.KickBoardQ.j5TreeCoh_printed").length > 1 &&
    ((str l "qubits_status").splitOn "Shor.AF.KickBoardQ.j5TreeCoh_label_4096").length > 1

/-- K-3: the measured hybrid with a catalytic comparator family only: Q 4,493 (W = 48, g = 4, m* 20), derived, no
statement covers one kicked scope. -/
def k3 : Lean.Json :=
  KickBoardDoc.attestKick ({} : PolicyCell).policy.policy .bands "pp" "hybrid-semiclassical" .rossSelinger
    PhaseLeaf.defaultLeaf { comparator := some ⟨.catalytic, .exact⟩ }
    (plainLabel 4399 "Shor.IR.HRSHybrid.ShaveCert.afHybrid_measured_peak2048")

#guard nat (lab k3) "qubits" == some 4493 && str (lab k3) "theorem" == "Shor.AF.SF17p.hyb_K3_peak" &&
  (str (lab k3) "qubits_status").startsWith "Lean-certified upper bound: Q ≤ 4,493 (Shor.AF.SF17p.hyb_K3_peak)"
#guard let b := k3.getObjValD "shave_kick_full_board"
  nat b "W" == some 48 && nat b "g" == some 4 && nat b "mstar_auto" == some 20 &&
    nat (b.getObjValD "qubits") "Q" == some 4493

/-! ## Negative controls: what `covered` never certifies (synthetic choices, no 2048 census)

Each is a `FullKick` whose figures are the window rule's; `covered` must refuse it. -/

def fk (c : Circuit) (coh : Bool) (W : ℕ) (cat car : ℕ) (Q : ℕ) : FullKick :=
  { circuit := c, coherent := coh, uniformOnly := false, p := { W := W, g := 0 }, auto := 20, census := {},
    share := 0, rounding := 0, cat := cat, car := car, windows := [], Q := Q }

def allF (f : Form) : KScopes := fun _ => some f
def P0 : ShorLoweringPolicy := ({} : PolicyCell).policy.policy

-- the positive control: every scope AF-B2u, W = 47, the right-hand side: covered
#guard (covered P0 "j5-coherent" (allF .b2u) true (fk .j5 true 47 44 44 12980)).isSome
-- K-2: Step 1 alone in AF-B2r 13 (W = 44): one kicked scope, no statement
#guard (covered P0 "j5-semiclassical" (fun s => if s = .step1 then some (.b2r 13) else none) true
  (fk .j5 false 44 44 42 8882)).isNone
-- F-8: the data family alone (AF-B2r automatic, W = 45)
#guard (covered P0 "j5-semiclassical" (fun s => if s = .qftData then some (.b2r 0) else none) true
  (fk .j5 false 45 45 43 8886)).isNone
-- mixed forms: a uniform leaf beside a catalytic data family
#guard (covered P0 "j5-coherent" (fun s => if s = .qftData then some (.b2r 0) else some .b2u) true
  (fk .j5 true 47 47 45 12984)).isNone
-- AF-B2r with no register kick (`cma` at 8192, PREAUDIT b2r-carries C): the layout's carries are W − 2 = 45, and the
-- printed Q is the right-hand side 12,984, covered; a choice printed with W − 3 carries (12,983) is refused, and its
-- status says the right-hand side does not cover it
#guard layoutCar (allF (.b2r 8192)) 47 == 45 && layoutCat (allF (.b2r 8192)) 47 == 47 &&
  stmtQ .j5Coh (.b2r 8192) 47 == 12984 && 12890 + 47 + max 3 (2 + 45) == 12984
#guard (covered P0 "j5-coherent" (allF (.b2r 8192)) true (fk .j5 true 47 47 45 12984)).isSome
#guard (covered P0 "j5-coherent" (allF (.b2r 8192)) true (fk .j5 true 47 47 44 12983)).isNone
#guard ((KickBoardDoc.qStatus P0 "j5-coherent" (allF (.b2r 8192)) true (fk .j5 true 47 47 44 12983)).2.splitOn
  "right-hand side here is 12984, not the printed 12983").length > 1
-- A (the semiclassical twin): 8,892 at W = 48
#guard stmtQ .j5Semi (.b2r 8192) 48 == 8892 && 8796 + 48 + max 3 (2 + layoutCar (allF (.b2r 8192)) 48) == 8892
-- the scratch negation: the J5 statements take the one-qubit negation
#guard (covered { P0 with negation := .scratch } "j5-coherent" (allF .b2u) true (fk .j5 true 47 44 44 12980)).isNone
-- W outside 4 .. 64, at its right-hand side
#guard (covered P0 "j5-semiclassical" (allF .b2u) true (fk .j5 false 70 67 67 (stmtQ .j5Semi .b2u 70))).isNone
-- a Q other than the right-hand side
#guard (covered P0 "j5-semiclassical" (allF .b2u) true (fk .j5 false 48 45 45 8887)).isNone
-- the policy hybrid boards (K20a): covered at their right-hand side, not with a declared B route
#guard (covered P0 "hybrid-semiclassical" (allF .b2u) true (fk .hybrid false 48 45 45 4490)).isSome
#guard (covered P0 "hybrid-semiclassical" (allF .b2u) true (fk .hybrid false 48 45 45 4490) (routeA := false)).isNone
-- the tree's plain hybrid (Q20b v2): covered at its right-hand side (b2u, W = 48: 4399 + 45 + 45 + 1 = 4,490), not
-- beside cuts, a flag-carry Step 3 or a driver (plainHybrid false), nor off the right-hand side
#guard (covered P0 "tree-hybrid-semiclassical" (allF .b2u) true (fk .hybrid false 48 45 45 4490)).isSome
#guard (covered P0 "tree-hybrid-semiclassical" (allF .b2u) false (fk .hybrid false 48 45 45 4490)).isNone
#guard (covered P0 "tree-hybrid-coherent" (allF .b2u) true (fk .hybrid true 48 45 45 8584)).isNone &&
  stmtQ .treeHybCoh .b2u 48 == 8585 &&
  (covered P0 "tree-hybrid-coherent" (allF .b2u) true (fk .hybrid true 48 45 45 8585)).isSome
-- AF-B3: no peak statement covers it
#guard (covered P0 "j5-coherent" (allF .b3) true (fk .j5 true 47 0 0 12893)).isNone

/-! ## Partial and mixed scope maps (K2_20c): the printer's bounds are the theorems' -/

theorem partialLow_semi (σ : KScopes) (car : ℕ) :
    partialLow false σ car = if SF17p.k2qK σ then max 3 (2 + car) else 3 := by
  simp [partialLow, partialQK, SF17p.k2qK]

theorem partialHigh_semi (σ : KScopes) (car : ℕ) :
    partialHigh false σ car = max 3 (max (SF17p.k2qT σ car) (SF17p.k2sT σ car)) := by
  simp [partialHigh, partialQK, partialSK, SF17p.k2qT, SF17p.k2sT, SF17p.k2qK, SF17p.k2sK]

theorem partialLow_coh (σ : KScopes) (car : ℕ) :
    partialLow true σ car = if SF17p.k2qKc σ then max 3 (2 + car) else 3 := by
  simp [partialLow, partialQK, SF17p.k2qKc, SF17p.k2qK, Bool.or_assoc]

theorem partialHigh_coh (σ : KScopes) (car : ℕ) :
    partialHigh true σ car = max 3 (max (SF17p.k2qTc σ car) (SF17p.k2sT σ car)) := by
  simp [partialHigh, partialQK, partialSK, SF17p.k2qTc, SF17p.k2sT, SF17p.k2qKc, SF17p.k2qK, SF17p.k2sK, Bool.or_assoc]

-- the theorems named (a type error here is a renamed or changed statement)
example := @SF17p.j5_semiclassical_partial
example := @SF17p.j5_tree_semiclassical_partial
open Lean in
run_meta do
  for n in [partialTheorem false, partialTheorem true] do
    let some (.thmInfo _) := (← getEnv).find? n.toName | throwError "partialTheorem: {n} is not a theorem"

def σstep (f : Form) : KScopes := fun s => if s = .step1 then some f else none
def σdata : KScopes := fun s => if s = .qftData then some (.b2r 0) else none
def σmixed : KScopes := fun s => if s = .step1 then some (.b2r 13) else some .b2u

-- K-2 (Step 1 alone, AF-B2r 13, W = 44): the named upper bound 8,882, lower bound 8,843 (j5_K2_peak)
#guard partialCovered P0 "j5-semiclassical" (σstep (.b2r 13)) (fk .j5 false 44 44 42 8882) ==
  some (.upper "Shor.AF.SF17p.j5_semiclassical_partial" 8843)
-- F-8 (the data family alone, W = 45): exact 8,886 (j5_F8_peak)
#guard partialCovered P0 "j5-semiclassical" σdata (fk .j5 false 45 45 43 8886) ==
  some (.exact "Shor.AF.SF17p.j5_semiclassical_partial")
-- W3 (Step 1 alone at 4096, W = 44, the layout's 42 carries): the upper bound 8,882 (j5_W3_peak)
#guard partialCovered P0 "j5-semiclassical" (σstep (.b2r 4096)) (fk .j5 false 44 44 42 8882) ==
  some (.upper "Shor.AF.SF17p.j5_semiclassical_partial" 8843)
-- W3 printed with W − 3 carries (8,881) is inside the bounds: not certified
#guard partialCovered P0 "j5-semiclassical" (σstep (.b2r 4096)) (fk .j5 false 44 44 41 8881) == none
-- W4 (uniform + Step 1 catalytic 13, W = 48): exact 8,892 (j5_W4_peak)
#guard partialCovered P0 "j5-semiclassical" σmixed (fk .j5 false 48 48 46 8892) ==
  some (.exact "Shor.AF.SF17p.j5_semiclassical_partial")
-- W1 / W2 (cma 4096 everywhere): the constant statements at the layout's W − 2 carries, 12,984 / 8,892
#guard (covered P0 "j5-coherent" (allF (.b2r 4096)) true (fk .j5 true 47 47 45 12984)).isSome &&
  (covered P0 "j5-semiclassical" (allF (.b2r 4096)) true (fk .j5 false 48 48 46 8892)).isSome &&
  layoutCar (allF (.b2r 4096)) 47 == 45
-- the tree (K2_20d): TK2 upper bound 8,882, TF8 exact 8,886, TW3 upper bound 8,882, TW4 (W = 49) exact 8,894
#guard partialCovered P0 "tree-j5-semiclassical" (σstep (.b2r 13)) (fk .j5 false 44 44 42 8882) ==
  some (.upper "Shor.AF.SF17p.j5_tree_semiclassical_partial" 8843)
#guard partialCovered P0 "tree-j5-semiclassical" σdata (fk .j5 false 45 45 43 8886) ==
  some (.exact "Shor.AF.SF17p.j5_tree_semiclassical_partial")
#guard partialCovered P0 "tree-j5-semiclassical" (σstep (.b2r 4096)) (fk .j5 false 44 44 42 8882) ==
  some (.upper "Shor.AF.SF17p.j5_tree_semiclassical_partial" 8843)
#guard partialCovered P0 "tree-j5-semiclassical" σmixed (fk .j5 false 49 49 47 8894) ==
  some (.exact "Shor.AF.SF17p.j5_tree_semiclassical_partial")
-- no coherent partial claim: every reachable non-constant map is semiclassical
#guard partialCovered P0 "j5-coherent" σdata (fk .j5 true 45 45 43 12980) == none
-- negative controls: the scratch negation, the hybrid, a Q off the upper bound
#guard partialCovered { P0 with negation := .scratch } "j5-semiclassical" σdata (fk .j5 false 45 45 43 8886) == none
#guard partialCovered P0 "hybrid-semiclassical" σdata (fk .hybrid false 45 45 43 4489) == none
#guard partialCovered P0 "j5-semiclassical" σdata (fk .j5 false 45 45 43 8885) == none

/-! ## J5 + the AQFT driver + kick forms: the mixed census, derived (PREDICT_MIXED.md) -/

def ceil5 : ErrorCeiling := ⟨25, 5, by decide, by decide, by decide⟩

/-- PP-19km: semiclassical, `uniform`, `work := directCT 40`, `scratch := arithmeticCT 40`: W 47, Q 8,886, D4's peak. -/
def km : Lean.Json :=
  KickBoardDoc.attestKick P0 .bands "pp" "j5-semiclassical" .rossSelinger .uniform {} (plainLabel 8799 "plain")
    (aqft := some { work := .directCT 40, scratch := .arithmeticCT 40 })

#guard nat (lab km) "qubits" == some 8886 && str (lab km) "theorem" == "Hybrid.J5Aqft.j5AqftK_semiclassical_peak2048" &&
  (str (lab km) "qubits_status").startsWith "Lean-certified: Q = 8886: Hybrid.J5Aqft.j5AqftK_semiclassical_peak2048" &&
  nat (km.getObjValD "shave_kick_full_board") "W" == some 47 &&
  ((km.getObjValD "shave_kick_full_board").getObjValD "driver_scopes").compress != "null"
-- PP-19bk (the work family banded beside the driver's scratch): both dropped, both allowances claimed once; W 47,
-- Q 8,886, D4's work-band peak, the banded construction j5AqftCoreRKB
def bk : Lean.Json :=
  KickBoardDoc.attestKick P0 .bands "pp" "j5-semiclassical" .rossSelinger .uniform
    { work := some ⟨.rossSelinger, .approximate ceil5⟩ } (plainLabel 8799 "plain")
    (aqft := some { scratch := .directCT 40 })

#guard nat (lab bk) "qubits" == some 8886 && nat (bk.getObjValD "shave_kick_full_board") "W" == some 47 &&
  str (lab bk) "theorem" == "Hybrid.J5Aqft.j5AqftK_workBand_peak2048" &&
  ((str (lab bk) "qubits_status").splitOn "Hybrid.J5Aqft.j5AqftCoreRKB").length > 1
-- a kick form beside banded families without the driver: no figure stated
#guard ((lab (KickBoardDoc.attestKick P0 .bands "pp" "j5-semiclassical" .rossSelinger .uniform
    { work := some ⟨.rossSelinger, .approximate ceil5⟩ } (plainLabel 8799 "plain"))).getObjValD "qubits") ==
  Lean.Json.null

/-! ## Repeated relabels keep the plain theorem (cross19 #4) and the synthesis notes -/

def relab (thm qs : String) : Lean.Json :=
  Lean.Json.mkObj [("qubit_label", Lean.Json.mkObj [("theorem", .str thm), ("qubits_status", .str qs),
    ("lean_qubits_status", .str "Lean-certified: x")])]

/-- A band relabel, then a kick relabel, over a label naming the driver's theorem (PP-19bk's sequence). -/
def twice : Lean.Json :=
  KickBoardDoc.relabel ("derived", "d") (some "derived (not Lean-certified): kick")
    (KickBoardDoc.relabel ("derived", "d") (some "derived (not Lean-certified): band") (relab "Driver.thm" "Lean-certified: x"))

#guard str (lab twice) "theorem_plain" == "Driver.thm" && str (lab twice) "theorem" == "none (derived)" &&
  str (lab twice) "qubits_status" == "derived (not Lean-certified): kick"
-- a measured-synthesis figure keeps its own derived text; direct synthesis keeps its note
#guard str (lab (KickBoardDoc.relabel ("derived", "d") (some "derived (not Lean-certified): band")
    (relab "T" "derived (not Lean-certified): measured-synthesis figure"))) "qubits_status" ==
  "derived (not Lean-certified): measured-synthesis figure"
#guard str (lab (KickBoardDoc.relabel ("derived", "d") (some "derived (not Lean-certified): band")
    (relab "T" "Lean-certified: x (direct synthesis adds no qubit)"))) "qubits_status" ==
  "derived (not Lean-certified): band (direct synthesis adds no qubit)"

#guard fmtNat 6144 == "6,144" && fmtNat 12980 == "12,980" && fmtNat 999 == "999" && fmtNat 1000 == "1,000"

/-! ## A banded label is derived throughout (M3) -/

#guard (str (lab (KickBoardDoc.attestBand (plainLabel 8799 "x"))) "qubits_status").startsWith "derived (not Lean-certified)"
#guard (str (lab ((KickBoardDoc.attestBand (Lean.Json.mkObj [("full_board", plainLabel 8799 "x")])).getObjValD
  "full_board")) "qubits_status").startsWith "derived (not Lean-certified)"

/-! ## G20b: the hybrid's cut, flag-carry and banded runs; partial maps; the mixed driver peaks -/

-- the cut run's rows are `Hybrid.callSlots` / `callSlotsFlag` at odd `N` (the slot's lowering by `cutSlotOf`)
def cutSlotOf : Hybrid.Slot → CutSlot
  | .load => .load | .qft1 => .t1 | .qft2 => .t2 | .subtract => .subtract | .cmpWide => .wide | .cmpCarry => .carry
  | .site3 => .site3 | .cmpAccum => .accum | .site4Low | .site4High => .site4 | .cmpLowM => .lowM | .cmpLow => .low
  | .qft5 => .t5 | .unload => .unload

def tab (l : List ((CutSlot × KScope × Bool × Bool × ℕ × ℕ) × ℕ)) : List ((CutSlot × KScope × Bool × Bool × ℕ × ℕ) × ℕ) :=
  l.foldl (fun acc e => if acc.any (·.1 == e.1) then acc.map fun x => if x.1 == e.1 then (x.1, x.2 + e.2) else x
    else acc ++ [e]) []

#guard [false, true].all fun flag =>
  tab (((if flag then Hybrid.callSlotsFlag false else Hybrid.callSlots false)).map fun s =>
    ((cutSlotOf s, (slotScope s).1, (slotScope s).2.1, (slotScope s).2.2, Hybrid.slotWidths dataW workW 0 s), 1)) ==
  tab ((cutRows flag).map fun r => ((r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1), r.2.2.2.2.2.2))
-- no cut, borrowed: the cut run's sites are the plain hybrid's
#guard [false, true].all fun coh => cutRoots coh {} == hybridRoots coh

-- the work band's cut is `Hybrid.QftBand.cutFor`'s (35 at 25e-5; 34 does not fit), its bound `familyBound`'s
theorem bandBound_eq : KickBoardDoc.bandBound = Hybrid.QftBand.familyBound := rfl
theorem bandCut_eq (m : ℚ) (sites : List (ℕ × ℕ)) : KickBoardDoc.bandCut m sites = Hybrid.QftBand.cutFor m sites := rfl
theorem ceilingQ_eq : KickBoardDoc.ceilingQ = Hybrid.QftBand.ceilingQ := rfl
def wband : FullRunDesign := { comparator := some ⟨.catalytic, .exact⟩, work := some ⟨.rossSelinger, .approximate ceil5⟩ }
#guard KickBoardDoc.hybridWorkBand? wband == some (ceil5, 35) &&
  !decide (KickBoardDoc.bandBound KickBoardDoc.hybridWorkSites 34 ≤ 1 / 4000)
def dcut : HybridApproxCT := { t2 := some (.leadingBit 45) }
-- the effective record and the one charge: the declared ledger plus 1/4000, never the effective ledger plus 1/4000
#guard KickBoardDoc.hybridEffective none (some dcut) wband ==
  some { dcut with t1 := some (.truncated 35), t5 := some (.truncated 35) }
#guard KickBoardDoc.hybridLedger none (some dcut) wband false == IR.HRSHybrid.Shave.cutLedger dcut false + 1 / 4000 &&
  KickBoardDoc.hybridLedger none (some dcut) wband false !=
    IR.HRSHybrid.Shave.cutLedger { dcut with t1 := some (.truncated 35), t5 := some (.truncated 35) } false + 1 / 4000
-- an occupied work slot is not free (the rules refuse it, R:approx-ct-not-stacked; the printer fails closed)
#guard !KickBoardDoc.workSlotsFree (some { dcut with t1 := some (.truncated 45) }) &&
  !KickBoardDoc.workSlotsFree (AqftDriver.mergeInto (some { work := .arithmeticCT 45 }) (some dcut))
-- R:shave-qft-band beside the hybrid admits the work family on the semiclassical readout only
#guard ShaveRule.shaveQftBand .shave true true wband &&
  !ShaveRule.shaveQftBand .shave true false wband &&
  !ShaveRule.shaveQftBand .shave true true { wband with work := none, data := some ⟨.rossSelinger, .approximate ceil5⟩ } &&
  !ShaveRule.shaveQftBand .shave true true { wband with comparator := some ⟨.rossSelinger, .approximate ceil5⟩ }
-- a band on another family is not the hybrid's work band
#guard KickBoardDoc.hybridWorkBand? { wband with work := none, data := some ⟨.rossSelinger, .approximate ceil5⟩ } == none

-- cut runs: covered at their own statement (BoardPeak.ofKick), the plain hybrid's never cited for them
def cutK (c : Circuit) (coh cuts flag : Bool) (W cat car Q : ℕ) : FullKick :=
  { fk c coh W cat car Q with cut := some { cuts := cuts, flag := flag } }
#guard BoardPeak.ofKick (cutK .hybrid false true false 48 45 45 4490) false == .cutMeas &&
  BoardPeak.ofKick (cutK .hybrid true false true 48 45 45 8585) true == .treeFlagCoh &&
  BoardPeak.ofKick (fk .hybrid false 48 45 45 4490) false == .hybMeas
#guard covered P0 "hybrid-semiclassical" (allF .b2u) false (cutK .hybrid false true false 48 45 45 4490) ==
  some ("Shor.AF.cut_measured_kick_peak", "Shor.AF.KickCert.CutHybridMeasuredKickPeak2048StmtL")
#guard covered P0 "tree-hybrid-coherent" (allF .b2u) false (cutK .hybrid true false true 48 45 45 8585) ==
  some ("Shor.AF.tree_flag_coherent_kick_peak", "Shor.AF.KickCert.FlagHybridCoherentKickPeak2048StmtL")
-- negative: a cut run with one kicked scope, a Q off, a B route
#guard (covered P0 "hybrid-semiclassical" σK3 false (cutK .hybrid false true false 48 48 46 4493)).isNone &&
  (covered P0 "hybrid-semiclassical" (allF .b2u) false (cutK .hybrid false true false 48 45 45 4491)).isNone &&
  (covered P0 "hybrid-semiclassical" (allF .b2u) false (cutK .hybrid false true false 48 45 45 4490)
    (routeA := false)).isNone

-- the comparator-only cut run: an upper bound only, at 4399 + W + (W - 2); not on a flag-only run, another map, the
-- coherent readout, a B route, or a Q off the bound
#guard cutCmpCovered "hybrid-semiclassical" σK3 true (cutK .hybrid false true false 48 48 46 4493) ==
  some "Shor.AF.SF17h.cut_comparator_peak_le"
#guard cutCmpCovered "tree-hybrid-semiclassical" σK3 true (cutK .hybrid false true true 47 47 45 4491) ==
  some "Shor.AF.SF17h.tree_cut_comparator_peak_le"
#guard (cutCmpCovered "hybrid-semiclassical" σK3 true (cutK .hybrid false false true 48 48 46 4493)).isNone &&
  (cutCmpCovered "hybrid-semiclassical" σF8 true (cutK .hybrid false true false 48 48 46 4493)).isNone &&
  (cutCmpCovered "hybrid-coherent" σK3 true (cutK .hybrid true true false 48 48 46 4493)).isNone &&
  (cutCmpCovered "hybrid-semiclassical" σK3 false (cutK .hybrid false true false 48 48 46 4493)).isNone &&
  (cutCmpCovered "hybrid-semiclassical" σK3 true (cutK .hybrid false true false 48 48 46 4492)).isNone

-- the plain hybrid's partial maps: the cells' own theorems at their (σ, W, g), the general one elsewhere
def hk (W g cat car Q : ℕ) : FullKick := { fk .hybrid false W cat car Q with p := { W := W, g := g } }
#guard hybPartialCovered "hybrid-semiclassical" σK3 true true (hk 48 4 48 46 4493) ==
  some (.upper "Shor.AF.SF17p.hyb_K3_peak" 4447)
#guard hybPartialCovered "hybrid-semiclassical" σK2 true true (hk 44 3 44 42 4486) ==
  some (.exact "Shor.AF.SF17p.hyb_HS1_peak")
#guard hybPartialCovered "hybrid-semiclassical" σF8 true true (hk 45 4 45 43 4487) ==
  some (.upper "Shor.AF.SF17p.hyb_HD_peak" 4444)
#guard hybPartialCovered "hybrid-semiclassical" σHMx true true (hk 49 4 49 47 4496) ==
  some (.exact "Shor.AF.SF17p.hyb_HMx_peak")
#guard hybPartialCovered "tree-hybrid-semiclassical" σK2 true true (hk 44 3 44 42 4486) ==
  some (.exact "Shor.AF.SF17p.hyb_T17s_peak")
#guard hybPartialCovered "tree-hybrid-semiclassical" σK3 true true (hk 48 4 48 46 4493) ==
  some (.upper "Shor.AF.SF17p.hyb_T17f_peak" 4447)
-- another (W, g): the general theorem; never an equality where only the upper bound is the printed Q
#guard hybPartialCovered "hybrid-semiclassical" σK3 true true (hk 47 4 47 45 4491) ==
  some (.upper "Shor.AF.SF17p.hybrid_measured_mixed" 4446)
-- negative: coherent, a cut or flag run, not the plain hybrid, a B route, AF-B3, Q off the upper bound, J5
#guard (hybPartialCovered "hybrid-coherent" σK3 true true { hk 48 4 48 46 4493 with coherent := true }).isNone &&
  (hybPartialCovered "hybrid-semiclassical" σK3 true true (cutK .hybrid false true false 48 48 46 4493)).isNone &&
  (hybPartialCovered "hybrid-semiclassical" σK3 false true (hk 48 4 48 46 4493)).isNone &&
  (hybPartialCovered "hybrid-semiclassical" σK3 true false (hk 48 4 48 46 4493)).isNone &&
  (hybPartialCovered "hybrid-semiclassical" (fun s => if s = .step2 then some .b3 else σK3 s) true true
    (hk 48 4 48 46 4493)).isNone &&
  (hybPartialCovered "hybrid-semiclassical" σK3 true true (hk 48 4 48 46 4492)).isNone &&
  (hybPartialCovered "j5-semiclassical" σK3 true true { hk 48 4 48 46 4493 with circuit := .j5 }).isNone

-- D4's mixed peaks: exact coverage only
def kmA : AqftDriver := { work := .directCT 40, scratch := .arithmeticCT 40 }
#guard KickBoardDoc.mixedCovered P0 "j5-semiclassical" (allF .b2u) (some kmA) [] (fk .j5 false 47 44 44 8886) ==
  some ("Hybrid.J5Aqft.j5AqftK_semiclassical_peak2048", "Shor.AF.KickBoardQ.j5DriverSemi_printed")
#guard KickBoardDoc.mixedCovered P0 "j5-coherent" (allF .b2u) (some { scratch := .directCT 40 }) []
    (fk .j5 true 47 44 44 12980) ==
  some ("Hybrid.J5Aqft.j5AqftK_coherent_peak2048", "Shor.AF.KickBoardQ.j5DriverCoh_printed")
#guard KickBoardDoc.mixedCovered P0 "j5-semiclassical" (allF .b2u) (some { scratch := .directCT 40 }) ["work"]
    (fk .j5 false 47 44 44 8886) ==
  some ("Hybrid.J5Aqft.j5AqftK_workBand_peak2048", "Shor.AF.KickBoardQ.j5DriverWorkBand_printed")
-- negative: a swapped role (the data-carry driven, semiclassical), a work band beside a work role, a band on data or
-- scratch, a band on the coherent readout, the tree, the scratch negation, W out of range, Q off, a zero cutoff,
-- mixed forms
#guard (KickBoardDoc.mixedCovered P0 "j5-semiclassical" (allF .b2u) (some { dataCarry := .directCT 40 }) []
    (fk .j5 false 47 44 44 8886)).isNone &&
  (KickBoardDoc.mixedCovered P0 "j5-semiclassical" (allF .b2u) (some kmA) ["work"] (fk .j5 false 47 44 44 8886)).isNone &&
  (KickBoardDoc.mixedCovered P0 "j5-semiclassical" (allF .b2u) (some { scratch := .directCT 40 }) ["data"]
    (fk .j5 false 47 44 44 8886)).isNone &&
  (KickBoardDoc.mixedCovered P0 "j5-semiclassical" (allF .b2u) (some { work := .directCT 40 }) ["scratch"]
    (fk .j5 false 47 44 44 8886)).isNone &&
  (KickBoardDoc.mixedCovered P0 "j5-coherent" (allF .b2u) (some { scratch := .directCT 40 }) ["work"]
    (fk .j5 true 47 44 44 12980)).isNone &&
  (KickBoardDoc.mixedCovered P0 "tree-j5-semiclassical" (allF .b2u) (some kmA) [] (fk .j5 false 47 44 44 8886)).isNone &&
  (KickBoardDoc.mixedCovered { P0 with negation := .scratch } "j5-semiclassical" (allF .b2u) (some kmA) []
    (fk .j5 false 47 44 44 8886)).isNone &&
  (KickBoardDoc.mixedCovered P0 "j5-semiclassical" (allF .b2u) (some kmA) [] (fk .j5 false 70 67 67
    (stmtQ .j5Semi .b2u 70))).isNone &&
  (KickBoardDoc.mixedCovered P0 "j5-semiclassical" (allF .b2u) (some kmA) [] (fk .j5 false 47 44 44 8887)).isNone &&
  (KickBoardDoc.mixedCovered P0 "j5-coherent" (allF .b2u) (some { scratch := .directCT 0 }) []
    (fk .j5 true 47 44 44 12980)).isNone &&
  (KickBoardDoc.mixedCovered P0 "j5-semiclassical" (fun s => if s = .qftData then some (.b2r 0) else some .b2u)
    (some kmA) [] (fk .j5 false 47 47 45 8890)).isNone
-- the construction the label names: RKB beside a band
#guard KickBoardDoc.mixedCore true == "Hybrid.J5Aqft.j5AqftCoreRKB" && KickBoardDoc.mixedCore false == "Hybrid.J5Aqft.j5AqftCoreRK"

end Shor.AF.KickBoardQ.Tests
