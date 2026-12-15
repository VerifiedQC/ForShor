import ForShor.Emit.Tests.ShaveQuotientKick
import ForShor.ShorVerification.Submission.TreePolicyMainShared
import ForShor.ShorVerification.Submission.Policies.RefPp2048

/-!
# The kick-form quotient labels on every board: the tree form, and RefPp2048 (lane Q, build 15)

**The tree form** (`AF.Quotient.quotientTreeSemiclassicalK`: the tree's J5 kick circuit with Steps 3–4 = W1), at a small
instance through `ofTreeShaved smallPolicy tK2`:
* with every scope off it is the plain tree board; with the catalytic families kicked it is not;
* round by round it keeps the tree's J5 kick-form Steps 1, 2, 5 and carries W1 (`w1Ref`, windowed) in Steps 3–4;
* the round's peak walk is `base + W + max(2 + indexWidth w, 2 + (W − 2))` at W = 4 and W = 8 (the law `kickQ2048`
  states at 2048, `QuotientTreeSemiclassicalKickPeak2048Stmt`), and the transient's host is named by no gate.

**The printed tree document** (`TreeCell.attestKick`, the tree print path): `full_board.qubit_label` is the kick-form Q,
`full_board` names the kick circuit, its lowerer and its pending certificate (P-Q5's tree statements), and
`shave_kick_full_board` (board `tree-quotient-semiclassical`) carries W, g, m* and Q. `quotient-exact` keeps 4,412.

**The figures at 2048** (`Kick.choose`), equal to the submissions' independent port (`shave_quotient._shave_quotient_kick`,
`ShavedProvider` / `ShavedTreeProvider`) on every board: W, g, m*, the kicked-site census and Q.
-/

namespace Shor.Emit.Tests.ShaveQuotientKickBoards

open Shor AF.Quotient PhaseProductLowerer Shor.Emit.Tests Shor.Emit.Tests.ShaveQuotientCircuit
  Shor.Emit.Tests.ShaveQuotientKick

/-! ## The tree form at a small instance -/

def LT : PhaseProductLowerer := ofTreeShaved smallPolicy tK2
def RLt := PhaseProductLowerer.Reference.allocateReferenceLayout LT smallInst 2
def ctlT : ℕ := PhaseProductLowerer.Reference.referenceControl LT smallInst 2
def baseT : Finset ℕ := quotientBaseSet ctlT RLt.data RLt.work RLt.flag
def ibT : ℕ := indexWidth RLt.work.width
def layT (W : ℕ) : AF.KickLower.KLayout := (AF.KickBoards.j5Run b2r (pW W) RLt).lay
def treeK (W : ℕ) : MLowGate := quotientTreeSemiclassicalK smallPolicy tK2 b2r (pW W) smallInst 2 F

#guard agreesM (quotientTreeSemiclassicalK smallPolicy tK2 off p6 smallInst 2 F)
  (quotientTreeSemiclassical smallPolicy tK2 smallInst 2 F)
#guard !agreesM (treeK 4) (quotientTreeSemiclassical smallPolicy tK2 smallInst 2 F)
#guard let r := roundCount (AF.KickBoards.j5TreeSemiclassicalK smallPolicy tK2 b2r (pW 4) smallInst 2); r.1 > 0 && r.1 == r.2

/-- Round by round: the tree's J5 kick-form Steps 1, 2, 5 kept, W1 in Steps 3–4. -/
def treeKickRoundsAgree (W : ℕ) : Bool :=
  let w := w1Ref LT smallInst 2 F
  let j := roundsOf (AF.KickBoards.j5TreeSemiclassicalK smallPolicy tK2 b2r (pW W) smallInst 2)
  let q := roundsOf (treeK W)
  j.length == q.length && j.length > 0 && (j.zip q).all fun (a, b) =>
    match roundSplit a, b with
    | some (a1, a2, _, _, a5), .seq b1 (.seq b2 (.seq b34 b5)) =>
        Reflect.lowGateAgrees a1 b1 && Reflect.lowGateAgrees a2 b2 && Reflect.lowGateAgrees a5 b5 &&
          Reflect.lowGateAgrees (normAdj b34) (normAdj w)
    | _, _ => false

#guard treeKickRoundsAgree 4

-- the round's peak (Step 4's window 2 + ib, or the kicked twiddle's 2 + W − 2), and the transient's host unused
#guard [4, 8].all fun W =>
  let u := round1 (treeK W)
  (layT W).cat.width == W && (layT W).car.width == W - 2 &&
    u.peakQubitsFor negM (baseT ∪ regQubitSet (layT W).cat) == baseT.card + W + max (2 + ibT) (2 + (W - 2)) &&
    decide ((layT W).t ∉ LowGate.usedQubits u)

/-! ## 2048: every board -/

def RefP : ShorLoweringPolicy := PolicySubmission.Policies.RefPp2048.policy.policy

/-- `(board, P, (W, g, m*, kicked sites, Q))` for `quotient-catalytic` (data and work kicked) and
`quotient-banded-data-catalytic-work` (work kicked, the data ceiling claimed); `quotient-step2-fallback` and
`quotient-fallback-data-catalytic-work` have the same kicked scopes and claims. The submissions' independent port gives
the same on each (`lanes/Q/BOARDS_Q15.md`). The tree template's are checked on its printed document below. -/
def boards : List (String × ShorLoweringPolicy × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) :=
  [("AfPp2048", P2048, (46, 4, 19, 1247599080, 4490), (45, 4, 19, 600761070, 4488)),
   ("RefPp2048", RefP, (45, 3, 20, 1837729530, 4488), (45, 4, 19, 616354830, 4488))]

def fig (P : ShorLoweringPolicy) (t : ShorLoweringTree) (d : FullRunDesign) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (AF.Quotient.Kick.choose P t .rossSelinger .defaultLeaf d).map fun (k : AF.Quotient.Kick.QKick) =>
    (k.p.W, k.p.g, k.mstar, k.census.site, k.Q)

#guard boards.all fun (_, P, e1, e2) =>
  fig P .bands .quotientCatalytic == some e1 && fig P .bands .quotientBandedDataCatalyticWork == some e2
#guard boards.all fun (_, _, e1, e2) => kickQ2048 e1.1 == e1.2.2.2.2 && kickQ2048 e2.1 == e2.2.2.2.2
-- the scopes and claims that fix the choice are the same within each pair
#guard AF.Quotient.Kick.kickedWidths (profileScopes .quotientStep2Fallback) == AF.Quotient.Kick.kickedWidths (profileScopes .quotientCatalytic) &&
  AF.Quotient.Kick.claimedOf .quotientStep2Fallback == AF.Quotient.Kick.claimedOf .quotientCatalytic &&
  AF.Quotient.Kick.kickedWidths (profileScopes .quotientFallbackDataCatalyticWork) ==
    AF.Quotient.Kick.kickedWidths (profileScopes .quotientBandedDataCatalyticWork) &&
  AF.Quotient.Kick.claimedOf .quotientFallbackDataCatalyticWork == AF.Quotient.Kick.claimedOf .quotientBandedDataCatalyticWork

/-! ## The printed tree document -/

def cellOf (d : FullRunDesign) : TreeCell := { fullRun := d, readout := .semiclassical }

/-- The tree print path's `full_board` and kick blocks (`TreeCell.attestKick` over the quotient-stream `full_board`). -/
def treeDoc (d : FullRunDesign) : Lean.Json :=
  let c := cellOf d
  c.attestKick (Lean.Json.mkObj [("full_board", AFSym.Quotient.treeQuotientFullBoardJson c.policy
    (AFSym.synthesisOf c.leaf d) (AFSym.scopedMeasured d))])

def fb (j : Lean.Json) : Lean.Json := (j.getObjVal? "full_board").toOption.getD .null
def labelNat (j : Lean.Json) (k : String) : Option ℕ :=
  ((fb j).getObjVal? "qubit_label").toOption.bind fun l => (l.getObjValAs? ℕ k).toOption
def labelStr (j : Lean.Json) (k : String) : Option String :=
  ((fb j).getObjVal? "qubit_label").toOption.bind fun l => (l.getObjValAs? String k).toOption
def has (s pat : String) : Bool := (s.splitOn pat).length > 1

/-- The tree template's figures per profile, `(W, g, m*, kicked sites, Q)`. -/
def treeFigs : List (FullRunDesign × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(.quotientCatalytic, 46, 4, 19, 16870130550, 4490), (.quotientBandedDataCatalyticWork, 45, 4, 19, 9231391260, 4488),
   (.quotientFallbackDataCatalyticWork, 45, 4, 19, 9231391260, 4488), (.quotientStep2Fallback, 46, 4, 19, 16870130550, 4490)]

def kb (j : Lean.Json) (o k : String) : Option ℕ :=
  (j.getObjVal? "shave_kick_full_board").toOption.bind fun b =>
    (b.getObjVal? o).toOption.bind fun q => (q.getObjValAs? ℕ k).toOption

-- each document once: the label, the circuit names, the kick block's W, g, m*, census and Q, the chip text
#guard treeFigs.all fun (d, W, g, ms, S, Q) =>
  let j := treeDoc d
  let l := (labelStr j "label").getD ""
  labelNat j "qubits" == some Q && labelNat j "qubits_strict" == some (Q + 1) && kickQ2048 W == Q &&
    -- a banded family leaves the label and the certificate derived (the theorems cover the exact-QFT circuit)
    (if (ShaveRule.approxFamilies d).isEmpty then
      labelStr j "theorem" == some "Shor.AF.Quotient.quotientTreeSemiclassicalKickPeak2048" &&
      ((fb j).getObjValAs? String "certificate").toOption == some "Shor.AF.Quotient.quotientTreeSemiclassicalKickCorrect" &&
      has (((fb j).getObjValAs? String "certificate_status").toOption.getD "") "QuotientTreeSemiclassicalKickCorrectStmt"
    else
      labelStr j "theorem" == some "none (derived)" &&
      labelStr j "theorem_plain" == some "Shor.AF.Quotient.quotientTreeSemiclassicalKickPeak2048" &&
      ((fb j).getObjValAs? String "certificate").toOption == some "derived") &&
    has (((fb j).getObjValAs? String "lowerer").toOption.getD "") "quotientTreeSemiclassicalK" &&
    ((j.getObjVal? "shave_kick_full_board").toOption.bind fun b => (b.getObjValAs? String "board").toOption) ==
      some "tree-quotient-semiclassical" &&
    kb j "params" "W" == some W && kb j "params" "g" == some g && kb j "params" "mstar" == some ms &&
    ((j.getObjVal? "shave_kick_full_board").toOption.bind fun b => (b.getObjVal? "params").toOption.bind fun p =>
      (p.getObjVal? "census").toOption.bind fun c => (c.getObjValAs? ℕ "sites").toOption) == some S &&
    kb j "qubits" "Q" == some Q &&
    has l "A†, catalyst register" && !has l "clean qubit" && (has l "measured ancilla" == AFSym.scopedMeasured d)
-- quotient-exact's tree document is unchanged: 4,412, the plain lowerer, no kick block
#guard let j := treeDoc .quotientExact
  labelNat j "qubits" == some 4412 && ((fb j).getObjValAs? String "lowerer").toOption == some "Shor.PhaseProductLowerer.ofTreeShaved" &&
    !(j.getObjVal? "shave_kick_full_board").isOk

/-! ## The printed policy document names the kick circuit -/

#guard let j := qdoc .quotientCatalytic
  ((j.getObjVal? "quotient_kick").toOption.bind fun b => (b.getObjValAs? String "lowerer").toOption).map
    (has · "quotientSemiclassicalK") == some true &&
  has ((j.getObjValAs? String "certificate_status").toOption.getD "") "QuotientSemiclassicalKickCorrectStmt"
-- P-Q5 C1: the profiles kick only the data and work families, so the unbanded ones cite quotientSemiclassicalKickCorrect
-- (top level, `quotient_kick` and the kick block); a banded one is derived in all three (cross19 #3)
#guard [FullRunDesign.quotientCatalytic, .quotientStep2Fallback].all fun d =>
  ((qdoc d).getObjValAs? String "certificate").toOption == some "Shor.AF.Quotient.quotientSemiclassicalKickCorrect" &&
    (((qdoc d).getObjValAs? String "certificate_status").toOption.getD "").startsWith "certified: Shor.AF.Quotient.quotientSemiclassicalKickCorrect :" &&
    (((qdoc d).getObjVal? "quotient_kick").toOption.bind fun b => (b.getObjValAs? String "certificate").toOption) ==
      some "Shor.AF.Quotient.quotientSemiclassicalKickCorrect" &&
    ((((qdoc d).getObjVal? "shave_kick_full_board").toOption.bind fun b => (b.getObjVal? "certificate").toOption.bind
      fun c => (c.getObjValAs? String "status").toOption).getD "").startsWith "certified: Shor.AF.Quotient.quotientSemiclassicalKickCorrect :"
#guard [FullRunDesign.quotientBandedDataCatalyticWork, .quotientFallbackDataCatalyticWork].all fun d =>
  ((qdoc d).getObjValAs? String "certificate").toOption == some "derived" &&
    (((qdoc d).getObjVal? "quotient_kick").toOption.bind fun b => (b.getObjValAs? String "certificate").toOption) ==
      some "derived" &&
    ((((qdoc d).getObjVal? "shave_kick_full_board").toOption.bind fun b => (b.getObjVal? "certificate").toOption.bind
      fun c => (c.getObjValAs? String "status").toOption).getD "").startsWith "derived ("

end Shor.Emit.Tests.ShaveQuotientKickBoards
