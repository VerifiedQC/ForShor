import ForShor.Emit.Tests.ShaveKickTree
import ForShor.Emit.Tests.ShaveTreeShor
import ForShor.Extensions.HRSHybrid.ShaveCutTests
import ForShor.ShorVerification.Implementation.AF.Proofs.KickTreeCutFinal
import ForShor.ShorVerification.Implementation.AF.Proofs.KickTreeJ5

/-! M01-PP. Executable observations of measured structure and low-gate tokens.
The conditional correctness statements below are independent of these comparisons. -/
namespace Shor.AF.ProviderReview

open Shor.Emit.Tests Shor.AF.KickLower Shor.AF.KickBoards
open Shor.AF.KickTree.Tests (off allU p6 tK2 tLeafy)
open Shor.IR.HRSHybrid Shor.IR.HRSHybrid.ShaveKick Shor.IR.HRSHybrid.ShaveCert
open Shor.IR.HRSHybrid.ShaveCutTests (aSlots)
open Shor.PhaseProductLowerer (ofTreeShaved ofPolicyShaved)

private def sameMeasured := Shor.AF.KickTree.Tests.agreesM

def absent : ShorLoweringTree := .node 1 3 ![.leaf, .leaf, .leaf]
def unfoldedBands : ShorLoweringTree := .node 0 3 ![.bands, .bands, .bands]
def twoLevels : ShorLoweringTree := .node 0 3 ![tLeafy, tLeafy, tLeafy]
def firstOnly : KScopes := fun s => if s == .step1 then allU s else none

def probes : Bool :=
  let L := ofTreeShaved smallPolicy tLeafy
  let h := PhaseProductLowerer.Reference.allocateReferenceLayout L smallInst 0
  let j := PhaseProductLowerer.Reference.allocateReferenceLayout L smallInst 2
  let block := ExtReg.ofReg (j.work.active.take j.data.width)
  tLeafy.wellFormed smallPolicy && tK2.wellFormed smallPolicy &&
    twoLevels.wellFormed smallPolicy && unfoldedBands.wellFormed smallPolicy &&
    !(absent.wellFormed smallPolicy) && (smallPolicy.tableAt 1).isNone &&
    h.data.width == 4 && h.work.width == 8 && j.data.width == 4 && j.work.width == 9 &&
    (pick smallPolicy tLeafy h.data h.work).isSome &&
    (pick smallPolicy .leaf h.data h.work).isNone &&
    (pick smallPolicy absent h.data h.work).isNone &&
    (pick smallPolicy tLeafy block j.data).isSome &&
    (pick smallPolicy .leaf block j.data).isNone

/-- Fix the lowerer, layout, final multiplier and run. Only the dispatch tree changes.
The second comparison keeps even the root fixed and changes its continuations. -/
def liveLoad : Bool :=
  let L := ofTreeShaved smallPolicy .leaf
  let ctrl := PhaseProductLowerer.Reference.referenceControl L smallInst 0
  let ctx := refContextL L smallInst 0 smallInst.a ctrl
  let k := cutRunL L firstOnly p6 smallInst 0
  let load := fun t => (afProviderK smallPolicy t L k ctx).load
  let cutLoad := fun t => (afCutProviderK smallPolicy t L k ctx aSlots).load
  !(Reflect.lowGateAgrees (load .leaf) (load tLeafy)) &&
    !(Reflect.lowGateAgrees (load tLeafy) (load twoLevels)) &&
    Reflect.lowGateAgrees (load .leaf) (cutLoad .leaf) &&
    Reflect.lowGateAgrees (load tLeafy) (cutLoad tLeafy)

/-- Read controlled children from the library's strip stream. In particular the
1×4 remainder is split again; it is not a child handed to the tree. -/
def stripSelection : Bool :=
  let L := ofTreeShaved smallPolicy .leaf
  let j := PhaseProductLowerer.Reference.allocateReferenceLayout L smallInst 2
  let ctrl := some (PhaseProductLowerer.Reference.referenceControl L smallInst 2)
  let events := stripEv 1 ctrl (2 / 15) j.data.active j.work.active false false
  let selected := events.filterMap fun e =>
    match e with
    | .op (.cchild _ _ _ x z) =>
      let choice := pick smallPolicy tLeafy (ExtReg.ofReg x) (ExtReg.ofReg z)
      some (x.width, z.width, choice.isSome)
    | _ => none
  (j5Classifier j).site ctrl j.data.active j.work.active == some .step1 &&
    selected == [(4, 4, true), (4, 4, true), (1, 1, false), (1, 1, false),
      (1, 1, false), (1, 1, false)]

/-- Isolate the full Step-1 site and a single full square. The unit square is
the dead-selection control: a valid node falls back to exactly the leaf. -/
def j5Roots : Bool :=
  let L := ofTreeShaved smallPolicy .leaf
  let j := PhaseProductLowerer.Reference.allocateReferenceLayout L smallInst 2
  let ctrl := some (PhaseProductLowerer.Reference.referenceControl L smallInst 2)
  let k := j5TreeSemiclassicalRun smallPolicy .leaf firstOnly p6 smallInst 2
  let site := fun t => siteS smallPolicy t L k 1 .step1 ctrl (2 / 15)
  let full := fun t => site t j.data.active j.work.active
  let square := fun t => site t (j.work.active.take 4) j.data.active
  let x := j.data.active.take 1
  let z := j.work.active.drop 8
  !(Reflect.lowGateAgrees (full .leaf) (full tLeafy)) &&
    !(Reflect.lowGateAgrees (square .leaf) (square tLeafy)) &&
    !(Reflect.lowGateAgrees (square tLeafy) (square twoLevels)) &&
    x.width == 1 && z.width == 1 &&
    (pick smallPolicy tLeafy (ExtReg.ofReg x) (ExtReg.ofReg z)).isNone &&
    Reflect.lowGateAgrees (site .leaf x z) (site tLeafy x z)

#guard probes
#guard liveLoad
#guard stripSelection
#guard j5Roots

def flagSplit (dispatch lower : ShorLoweringTree) (σ : KScopes) : MLowGate :=
  afFlagMeasuredHybridLK smallPolicy dispatch (ofTreeShaved smallPolicy lower) σ p6 smallInst 0

def cutSplit (flag : Bool) (dispatch lower : ShorLoweringTree) (σ : KScopes) : MLowGate :=
  afCutMeasuredHybridLK smallPolicy dispatch (ofTreeShaved smallPolicy lower) σ p6 aSlots flag smallInst 0

def j5 (t : ShorLoweringTree) (σ : KScopes) : MLowGate :=
  j5TreeSemiclassicalK smallPolicy t σ p6 smallInst 2

/-- Retain the lowerer's upstream gate, layout, run, classifier and workspace. -/
def j5Split (dispatch lower : ShorLoweringTree) (σ : KScopes) : MLowGate :=
  let L := ofTreeShaved smallPolicy lower
  let layout := PhaseProductLowerer.Reference.allocateReferenceLayout L smallInst 2
  lowerMK smallPolicy dispatch L (j5TreeSemiclassicalRun smallPolicy lower σ p6 smallInst 2)
    1 (j5Classifier layout)
    (PhaseProductLowerer.ReferenceAF.j5TreeSemiclassicalGate smallPolicy lower smallInst 2)
    (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK L smallInst 2 _)

def j5Wiring (t : ShorLoweringTree) : Bool :=
  [off, allU, firstOnly].all fun σ => sameMeasured (j5Split t t σ) (j5 t σ)

def treeRow (board : ShorLoweringTree → KScopes → MLowGate) (σ : KScopes) : Bool :=
  let base := board .leaf σ
  !(sameMeasured base (board tLeafy σ)) && !(sameMeasured base (board tK2 σ)) &&
    sameMeasured base (board absent σ) && sameMeasured (board .bands σ) (board unfoldedBands σ)

def scopeRow (board : ShorLoweringTree → KScopes → MLowGate) (t : ShorLoweringTree) : Bool :=
  let plain := board t off
  let one := board t firstOnly
  let full := board t allU
  !(sameMeasured plain full) && !(sameMeasured plain one) && !(sameMeasured one full)

def splitRow (board : ShorLoweringTree → KScopes → MLowGate)
    (split : ShorLoweringTree → ShorLoweringTree → KScopes → MLowGate)
    (dispatch lower : ShorLoweringTree) : Bool :=
  let plain := split dispatch lower off
  let full := split dispatch lower allU
  let mixed := split dispatch lower firstOnly
  sameMeasured plain (board lower off) && !(sameMeasured plain (board dispatch off)) &&
    sameMeasured full (board dispatch allU) && !(sameMeasured full (board lower allU)) &&
    !(sameMeasured mixed (board dispatch firstOnly)) && !(sameMeasured mixed (board lower firstOnly))

def paired (board : ShorLoweringTree → KScopes → MLowGate)
    (split : ShorLoweringTree → ShorLoweringTree → KScopes → MLowGate) : Bool :=
  treeRow board off && treeRow board allU && scopeRow board .leaf && scopeRow board tLeafy &&
    splitRow board split .leaf tLeafy && splitRow board split tLeafy .leaf

def policyAliases (σ : KScopes) : Bool :=
  let L := ofPolicyShaved smallPolicy
  sameMeasured (j5 .bands σ) (j5SemiclassicalK smallPolicy σ p6 smallInst 2) &&
    sameMeasured (flagSplit .bands .bands σ) (afFlagMeasuredHybridLK smallPolicy .bands L σ p6 smallInst 0) &&
    [false, true].all fun flag =>
      sameMeasured (cutSplit flag .bands .bands σ)
        (afCutMeasuredHybridLK smallPolicy .bands L σ p6 aSlots flag smallInst 0)

#guard j5Wiring .leaf
#guard j5Wiring tLeafy
#guard paired (fun t => flagSplit t t) flagSplit
#guard paired (fun t => cutSplit false t t) (cutSplit false)
#guard paired (fun t => cutSplit true t t) (cutSplit true)
#guard paired j5 j5Split
#guard policyAliases off
#guard policyAliases allU

/-- Check the same document positively before crossing lowerers. Both directions
are required so neither endpoint can pass solely by failing to instantiate. -/
def plainRows (t other : ShorLoweringTree) : Bool :=
  let L := ofTreeShaved smallPolicy t
  let alt := ofTreeShaved smallPolicy other
  let plain := afFlagMeasuredHybridL L smallInst 0
  let doc := Shave.treeDocFlag smallPolicy t true
  sameMeasured (flagSplit t t off) plain && !(sameMeasured (flagSplit t t allU) plain) &&
    ShaveFlagTests.measuredAgrees L smallPolicy smallInst 0 doc &&
    !(ShaveFlagTests.measuredAgrees alt smallPolicy smallInst 0 doc) &&
    [false, true].all fun flag =>
      let cut := afCutMeasuredHybridL L aSlots flag smallInst 0
      let cutDoc := Shave.treeDocCut smallPolicy t aSlots flag true
      sameMeasured (cutSplit flag t t off) cut && !(sameMeasured (cutSplit flag t t allU) cut) &&
        ShaveCutTests.measuredAgrees L smallPolicy aSlots flag cutDoc &&
        !(ShaveCutTests.measuredAgrees alt smallPolicy aSlots flag cutDoc)

def plainJ5 (t other : ShorLoweringTree) : Bool :=
  match ShaveTreeShor.measuredTreeFromDoc smallPolicy t smallInst 2 with
  | .error _ => false
  | .ok g =>
    sameMeasured g (PhaseProductLowerer.ReferenceAF.j5TreeSemiclassical smallPolicy t smallInst 2) &&
      sameMeasured g (j5 t off) && !(sameMeasured g (j5 t allU)) && !(sameMeasured g (j5 other off))

#guard plainRows .leaf tLeafy
#guard plainRows tLeafy .leaf
#guard plainJ5 .leaf tLeafy
#guard plainJ5 tLeafy .leaf

/-- Matched pairs only, with all the library's hypotheses and ledger deductions. -/
theorem matchedCertificates (t : ShorLoweringTree) (flag : Bool) :
    KickCert.FlagHybridMeasuredKickCorrectStmtL smallPolicy t (ofTreeShaved smallPolicy t) ∧
    KickCert.CutHybridMeasuredKickCorrectStmtL smallPolicy t (ofTreeShaved smallPolicy t) aSlots flag ∧
    KickCert.J5TreeSemiclassicalKickCorrectStmt smallPolicy t :=
  ⟨tree_flag_measured_kick smallPolicy t, tree_cut_measured_kick smallPolicy t aSlots flag,
    j5_tree_semiclassical_kick smallPolicy t⟩

def endpointClaims (t : ShorLoweringTree) : Prop :=
  let L := ofTreeShaved smallPolicy t
  KickCert.FlagHybridMeasuredKickCorrectStmtL smallPolicy t L ∧
    KickCert.CutHybridMeasuredKickCorrectStmtL smallPolicy t L aSlots false ∧
    KickCert.CutHybridMeasuredKickCorrectStmtL smallPolicy t L aSlots true ∧
    KickCert.J5TreeSemiclassicalKickCorrectStmt smallPolicy t

theorem endpointCertificates : endpointClaims .leaf ∧ endpointClaims tLeafy := by
  have bind (t : ShorLoweringTree) : endpointClaims t := by
    obtain ⟨hflag, hcut, hj5⟩ := matchedCertificates t false
    exact ⟨hflag, hcut, (matchedCertificates t true).2.1, hj5⟩
  exact ⟨bind .leaf, bind tLeafy⟩

theorem lowererAdmissible (t : ShorLoweringTree) :
    (ofTreeShaved smallPolicy t).policy.Admissible := by
  rw [PhaseProductLowerer.ofTreeShaved_policy]
  exact smallPolicy_admissible

theorem fixtureInputs (σ : KScopes) :
    smallPolicy.Admissible ∧ KickCert.ScopesOK σ p6 ∧ smallInst.N % 2 = 1 ∧
    KickCert.KickSizeOK smallInst 0 ∧ KickCert.KickSizeOK smallInst 2 := by
  have limit : (2 : ℕ) ^ 4 ≤ 2 ^ 2 ^ 20 :=
    Nat.pow_le_pow_right (by decide) (show 4 ≤ (2 : ℕ) ^ 20 by decide)
  have hN : smallInst.N < 2 ^ 4 := by decide
  have h0 : (0 : ℕ) < 2 ^ 4 := by decide
  have h2 : (2 : ℕ) < 2 ^ 4 := by decide
  exact ⟨smallPolicy_admissible, ⟨by decide, by decide⟩, by decide,
    ⟨hN.trans_le limit, h0.trans_le limit⟩, ⟨hN.trans_le limit, h2.trans_le limit⟩⟩

end Shor.AF.ProviderReview
