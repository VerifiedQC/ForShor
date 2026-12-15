import ForShor.ShorVerification.Submission.MenuRules
import ForShor.ShorVerification.Submission.TreePolicyMainHybrid

/-! A measured tree counterpart of PP-19bk. Compare the complete rule lists for
the same declaration at both overflow modes, then inspect the actual printer. -/

namespace Hybrid.J5Aqft.TreeBandCells

open Shor Shor.MenuPilot Shor.AF.KickLower Shor.AFSym.Driver

private def band : QftChoice := ⟨.rossSelinger, .approximate ⟨25, 5, by decide, by decide, by decide⟩⟩

def mixedCell (mode : OverflowMode) : TreeCell :=
  { overflow := mode, readout := .semiclassical, leaf := .uniform, comparator := .scratch,
    aqft := some { scratch := .directCT 40 }, fullRun := { work := some band } }

def stacked (mode : OverflowMode) : TreeCell :=
  { mixedCell mode with aqft := some { work := .directCT 40 } }

private def failures (c : TreeCell) : List String :=
  (treeRules c).filterMap fun (name, _, ok) => if ok then none else some name

#guard [OverflowMode.grow, .shave].all fun mode => failures (mixedCell mode) == []
#guard [OverflowMode.grow, .shave].all fun mode => failures (stacked mode) == ["aqft_not_stacked"]
#guard [OverflowMode.grow, .shave].all fun mode =>
  failures { mixedCell mode with fullRun := { work := some band, data := some band } } == []
#guard [OverflowMode.grow, .shave].all fun mode =>
  failures { mixedCell mode with fullRun := { scratch := some band } } == ["aqft_not_stacked"]

private def ratMatches (j : Lean.Json) (q : ℚ) : Bool :=
  match j with
  | .str _ => j == AF.KickDoc.ratJson q
  | _ => (j.getObjValAs? Int "num").toOption == some q.num &&
    (j.getObjValAs? Nat "den").toOption == some q.den

private def printerBinds : Bool := Id.run do
  let c := mixedCell .shave
  let some a := AqftDriver.canon c.aqft | return false
  let fams := ShaveRule.approxFamilies c.fullRun
  let σ := KScopes.ofDecl false c.primitive c.leaf c.fullRun
  let .ok doc := treeShaveDriverDoc c | return false
  let .ok rows := driverRows true a | return false
  let .ok record := QftBand.bandRecordJson true fams | return false
  let full := doc.getObjValD "full_board"
  let lab := full.getObjValD "qubit_label"
  let .ok #[family] := (record.getObjValD "families").getArr? | return false
  let block := doc.getObjValD "shave_kick_full_board"
  let ir := block.getObjValD "kick_ir"
  let scopes := block.getObjValD "driver_scopes"
  let claimed := scopes.getObjValD "claimed"
  let expected := treeDriverKickIr c.policy.policy c.policy.tree "tree-j5-semiclassical" a ["work"] σ
  return (fams.map (·.1) == ["work"]) &&
    ((block.getObjValAs? String "lowerer").toOption.getD "").startsWith
      ((``Hybrid.J5Aqft.j5AqftTreeCoreRKB).toString ++ " ") &&
    (doc.getObjValD "qft_band").compress == record.compress &&
    (family.getObjValAs? Nat "cut").toOption == some 35 &&
    (family.getObjValAs? String "cut_param").toOption == some "cut_work" &&
    (ir.getObjValD "representation").compress == "\"symbolic\"" && ir.compress == expected.compress &&
    (ir.compress.splitOn "cut_work").length > 1 && (ir.compress.splitOn "kick_tree").length > 1 &&
    (scopes.getObjValD "scopes").compress == "[\"qftScratch\",\"qftWork\"]" &&
    ratMatches (claimed.getObjValD "work") (1/4000) &&
    ratMatches (claimed.getObjValD "driver") (driverLedger rows) &&
    ratMatches ((block.getObjValD "rounding").getObjValD "claimed") (driverLedger rows + 1/4000) &&
    (full.getObjValD "certificate").compress == "\"derived\"" &&
    (lab.getObjValAs? String "theorem").toOption == some "none (derived)" &&
    ((lab.getObjValAs? String "qubits_status").toOption.getD "").startsWith "derived" &&
    ((doc.getObjValD "aqft_driver").getObjValD "certificate").compress == "\"derived\""

#guard printerBinds

end Hybrid.J5Aqft.TreeBandCells
