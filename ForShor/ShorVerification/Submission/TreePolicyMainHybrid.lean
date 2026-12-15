import ForShor.Extensions.HRSHybrid.AFKickRouteDoc
import ForShor.ShorVerification.Submission.ShaveJ5AqftTreeLabelGuard
import ForShor.ShorVerification.Submission.TreePolicyMainShared
import ForShor.Extensions.HRSHybrid.Block
import ForShor.Extensions.HRSHybrid.ShaveTreeTemplates
import ForShor.Extensions.HRSHybrid.ShaveCutTemplates
import ForShor.Extensions.HRSHybrid.ShaveQftBand
import ForShor.Emit.Reflect.AFQuotientBand
import ForShor.Extensions.HRSHybrid.ShaveJ5AqftTree

/-!
# `forshor_tree_policy_submission`'s program, at any resolved values

`treePolicyMainFull c` is what `forshor_tree_policy_submission` runs (`TreePolicyMain.lean`: at `TreeCell.shipped`).
`forshor_shave_menu_pilot` runs it at a menu cell's values.
-/

open Shor

/-- The hybrid block `HRSHybrid.lowererExtension` computes at the tree's own lowerer. -/
def treeHybridExt : TreeHybridExt := fun (s : ShorTreeSubmission) approxCT step3 measured driver =>
  _root_.Shor.IR.HRSHybrid.lowererExtension approxCT step3
    (PhaseProductLowerer.ofTree s.bands.policy s.tree) measured driver

/-- The tree's `.shave` document with the AF hybrid's full board (`treeShaveDocWith`): the cut hybrid under approximate
CT cuts (the approximate-QFT driver's roles merged in, attested), the flag-carry hybrid under `.flagCarry`, else the
AF hybrid. -/
def treeShaveHybridDoc (c : TreeCell) : Lean.Json :=
  let measured := c.readout == .semiclassical
  let rm := _root_.Shor.AFSym.synthesisOf c.leaf c.fullRun
  let sc := _root_.Shor.AFSym.scopedMeasured c.fullRun
  let flag := c.step3 == .flagCarry
  let P := c.policy.policy
  let t := c.policy.tree
  -- the effective cut record: the driver's roles merged in and the work band on the two work slots (D1tree `WorkBand`)
  let effective := _root_.Shor.AF.KickBoardDoc.hybridEffective c.aqft c.approxCT c.fullRun
  let (fb, d) := if let some a := effective then
      (_root_.Shor.AqftDriver.attest c.aqft (_root_.Shor.IR.HRSHybrid.Shave.treeFullBoardJsonCut c.policy a flag measured rm sc),
        _root_.Shor.IR.HRSHybrid.Shave.treeDocCut P t a flag measured)
    else if flag then (_root_.Shor.IR.HRSHybrid.Shave.treeFullBoardJsonFlag c.policy measured rm sc,
        _root_.Shor.IR.HRSHybrid.Shave.treeDocFlag P t measured)
    else (_root_.Shor.IR.HRSHybrid.Shave.fullBoardJson c.policy measured rm sc,
        _root_.Shor.IR.HRSHybrid.Shave.treeDoc P t measured)
  let doc := c.leafCharged d <| _root_.Shor.AF.KickRouteDoc.attest P t c.primitive c.leaf c.fullRun
    c.route flag effective (treeShaveDocWith c fb)
  if (_root_.Shor.ShaveRule.approxFamilies c.fullRun).isEmpty then doc
  else doc.mergeObj (Lean.Json.mkObj [("qft_band",
    _root_.Shor.AF.KickBoardDoc.hybridBandJson c.aqft c.approxCT c.fullRun flag)])

/-- **The tree's `.shave` document with approximate Ross–Selinger families**: the J5 full board through the tree
lowerer over `AFSym.treeBandFullDoc` (`treeShaveDocWith`), and `qft_band` (`Hybrid.QftBand.bandRecordJson`). -/
def treeShaveBandDoc (c : TreeCell) : Except String Lean.Json := do
  let measured := c.readout == .semiclassical
  let fams := _root_.Shor.ShaveRule.approxFamilies c.fullRun
  if let some msg := _root_.Shor.AF.Quotient.Kick.refusal? c.policy.bands.policy c.policy.tree c.primitive c.leaf
      c.fullRun then
    throw msg
  let record ← _root_.Hybrid.QftBand.bandRecordJson measured fams
  if c.fullRun.multiplier == .quotientStream then
    let d := _root_.Shor.AFSym.Quotient.treeQuotientBandDoc c.policy.policy c.policy.tree (fams.map (·.1))
    return _root_.Shor.AF.KickBoardDoc.attestBand <| c.leafCharged d <| (treeShaveDocWith c (_root_.Shor.AFSym.Quotient.treeQuotientFullBoardJson c.policy
      (_root_.Shor.AFSym.synthesisOf c.leaf c.fullRun) (_root_.Shor.AFSym.scopedMeasured c.fullRun)
      (some d))).mergeObj (Lean.Json.mkObj [("qft_band", record)])
  let d := _root_.Shor.AFSym.treeBandFullDoc c.policy.policy c.policy.tree (fams.map (·.1))
  return _root_.Shor.AF.KickBoardDoc.attestBand <| c.leafCharged d <| (treeShaveDocWith c (_root_.Shor.AFSym.treeFullBoardJson c.policy false measured
    (_root_.Shor.AFSym.synthesisOf c.leaf c.fullRun) (_root_.Shor.AFSym.scopedMeasured c.fullRun)
    (some d))).mergeObj (Lean.Json.mkObj [("qft_band", record)])

/-- **The tree's `.shave` document of the J5 full board with the approximate-QFT driver** (owner ruling M1 group 2; lane
B, build 20). It is the J5 full board through the tree lowerer over `AFSym.Driver.treeDriverDoc` (the driver's
sites, the Step-3 release, A4's banded families on the families the driver leaves exact), plus the `aqft_driver`
record, the `qft_band` record when banded, and the kick blocks (lane K's tree J5 kick block with the driver's lowerer).
The construction is `Hybrid.J5Aqft.j5AqftTreeCoreR` (`…RB` banded, `…RK` in kick form).
The certificate is derived (`AFSym.Driver.treeCertificate`), except where D4tree's applicability test holds on the
semiclassical readout, where it is the measured error estimate `Hybrid.J5Aqft.KickCert.j5AqftTreeK_measured`
(`treeKickMeasuredCertificate`). The label is derived (the tree's J5 figure without kick forms, lane G's mixed figure
with them), except on T-20jk's configuration (`t20jkCovered`), where it names D4tree's exact peak `t20jk_covered_peak` at the
printed W. -/
def treeShaveDriverDoc (c : TreeCell) : Except String Lean.Json := do
  let some a := _root_.Shor.AqftDriver.canon c.aqft | throw "R:shave-aqft: no approximated role"
  let fams := _root_.Shor.ShaveRule.approxFamilies c.fullRun
  let banded := fams.map (·.1)
  let measured := c.readout == .semiclassical
  let record ← _root_.Shor.AFSym.Driver.recordJson measured a
  let d := _root_.Shor.AFSym.Driver.treeDriverDoc c.policy.policy c.policy.tree a banded
  let fb := (_root_.Shor.AFSym.treeFullBoardJson c.policy false measured (_root_.Shor.AFSym.synthesisOf c.leaf c.fullRun)
    (_root_.Shor.AFSym.scopedMeasured c.fullRun) (some d)).mergeObj (Lean.Json.mkObj [
      ("circuit", Lean.Json.str (s!"the tree's J5 {if measured then "semiclassical" else "coherent"} board with each multiplication's core Hybrid.J5Aqft.j5AqftTreeCoreR" ++
        (if banded.isEmpty then "" else " (banded families: j5AqftTreeCoreRB)") ++ " through ofTreeShaved"))])
  let doc := c.leafCharged d (treeShaveDocWith c fb)
  let doc := doc.mergeObj (Lean.Json.mkObj [("aqft_driver", record)])
  let doc ← if banded.isEmpty then pure doc else do
    let brec ← _root_.Hybrid.QftBand.bandRecordJson measured fams
    pure (doc.mergeObj (Lean.Json.mkObj [("qft_band", brec)]))
  -- the certificate: lanes D1tree / D2tree / D4tree's measured estimate where D4tree's applicability test holds
  -- (`TreeMenu.Eligible`: reference multiplier, no banded family, a driver passing R:aqft-parameter, one non-B3 kick
  -- form on every scope), semiclassical readout only (the coherent estimate covers the multiplier chain, not the
  -- exponent IQFT); derived otherwise
  let σ := _root_.Shor.AF.KickLower.KScopes.ofDecl false c.primitive c.leaf c.fullRun
  let sameB2 : Bool := match σ .step1 with
    | some f => f != .b3 && _root_.Shor.AF.KickLower.KScope.all.all (fun sc => σ sc == some f)
    | none => false
  let eligible := measured && banded.isEmpty && c.fullRun.multiplier == .reference &&
    _root_.Shor.OptIn.aqftParameter c.aqft && sameB2
  let cert := if eligible then _root_.Shor.AFSym.Driver.treeKickMeasuredCertificate
    else _root_.Shor.AFSym.Driver.treeCertificate
  -- the qubit label: D4tree's exact peak `t20jk_covered_peak` only on its configuration (`t20jkCovered`) at a printed W in
  -- [4, 64] with G's figure equal to 8792 + 2W; elsewhere in kick form lane G's mixed figure, derived; without kick
  -- forms the tree's J5 figure, derived
  let blkQ : Option (Nat × Nat) := match doc.getObjVal? "shave_kick_full_board" with
    | .ok blk => match blk.getObjValAs? Nat "W", (blk.getObjValD "qubits").getObjValAs? Nat "Q" with
      | .ok w, .ok q => some (w, q)
      | _, _ => none
    | .error _ => none
  let labQ := (((doc.getObjValD "full_board").getObjValD "qubit_label").getObjValAs? Nat "lean_qubits").toOption
  let peak : Option String := match blkQ with
    | some (w, q) => if t20jkPeakAllowed c eligible w q labQ then
        some (_root_.Shor.AFSym.Driver.t20jkPeakStatus w q) else none
    | none => none
  let curStatus := (((doc.getObjValD "full_board").getObjValD "qubit_label").getObjValAs? String
    "lean_qubits_status").toOption.getD _root_.Shor.AFSym.Driver.treeLabelStatus
  let labStatus := match peak, blkQ, (doc.getObjVal? "shave_kick_full_board").toOption with
    | some st, _, _ => st
    | none, some _, _ => _root_.Shor.AFSym.Driver.treeKickLabelStatus
    | none, none, some _ => curStatus
    | none, none, none => _root_.Shor.AFSym.Driver.treeLabelStatus
  -- kick forms: lane K's tree J5 kick block, with the driver's kick_ir (`treeDriverKickIr`), lowerer and certificate;
  -- its figure is lane G's mixed figure
  let doc := match doc.getObjVal? "shave_kick_full_board" with
    | .ok blk => doc.setObjVal! "shave_kick_full_board" (blk.mergeObj (Lean.Json.mkObj [
        ("kick_ir", _root_.Shor.AFSym.Driver.treeDriverKickIr c.policy.policy c.policy.tree
          ("tree-j5-" ++ c.readout.label) a banded σ),
        ("lowerer", Lean.Json.str (if banded.isEmpty then "Hybrid.J5Aqft.j5AqftTreeCoreRK (per multiplication; KickLower.lowerGateK P t (ofTreeShaved P t) with the driver's sites, never kicked)"
          else "Hybrid.J5Aqft.j5AqftTreeCoreRKB (per multiplication; KickLower.lowerGateK P t (ofTreeShaved P t) with the driver's and the banded families' sites, never kicked)")),
        ("certificate", Lean.Json.mkObj [("status", Lean.Json.str cert.2),
          ("peak", Lean.Json.str (peak.getD _root_.Shor.AFSym.Driver.kickLabelStatus))]),
        ("qubits", (blk.getObjValD "qubits").mergeObj
          (Lean.Json.mkObj [("status", Lean.Json.str (peak.getD _root_.Shor.AFSym.Driver.kickLabelStatus))]))]))
    | .error _ => doc
  -- the aqft_driver record names the tree board's circuit, certificate and peak status, not the policy core's
  let kicked := (doc.getObjVal? "shave_kick_full_board").toOption.isSome
  let doc := doc.setObjVal! "aqft_driver" (record.mergeObj (Lean.Json.mkObj [
    ("circuit", Lean.Json.str (_root_.Shor.AFSym.Driver.treeCircuitName kicked !banded.isEmpty)),
    ("certificate", Lean.Json.str cert.1), ("certificate_status", Lean.Json.str cert.2),
    ("peak_certificate", Lean.Json.str labStatus)]))
  -- lane G's relabel: certificate and label (`theorem: none (derived)`, the plain theorem kept as `theorem_plain`,
  -- `qubits_status` following the label but for a measured-synthesis text); on T-20jk's configuration the label then
  -- names `t20jk_covered_peak`
  let doc := _root_.Shor.AF.KickBoardDoc.relabel cert (some labStatus) doc
  return if peak.isSome then _root_.Shor.AF.KickBoardDoc.onFullBoard (fun o => match o.getObjVal? "qubit_label" with
      | .ok lab => o.setObjVal! "qubit_label" (lab.setObjVal! "theorem" (Lean.Json.str _root_.Shor.AFSym.Driver.t20jkPeakTheorem))
      | .error _ => o) doc
    else doc

/-- `treePolicyMain` with the hybrid, at `c`. -/
def treePolicyMainFull (c : TreeCell) (args : List String) : IO UInt32 := do
  -- the ancilla-free HRS-PP-hybrid of a tree (`.shave`, `.hrsPPHybrid`): the tree document with its record and the
  -- hybrid's `full_board` (`HRSHybrid/ShaveTreeTemplates.lean`); every other design goes to `treePolicyMain` unchanged
  if c.overflow == .shave &&
      c.comparator == .hrsPPHybrid then
    -- #27k: the tree hybrid's kick forms print (K2's `AF.tree_hybrid_*_kick`; R:shave-tree-hybrid-kick is retired)
    -- R:shave-hybrid: cuts whose ledger does not fit the pool are refused before printing (the consumer's pricing)
    if let some e := _root_.Shor.IR.HRSHybrid.Shave.cutRefusal? c.approxCT c.aqft (c.step3 == .flagCarry) then
      IO.eprintln e
      return 3
    if !(_root_.Shor.ShaveRule.approxFamilies c.fullRun).isEmpty then
      if (_root_.Shor.AF.KickBoardDoc.hybridWorkBand? c.fullRun).isNone ||
          !_root_.Shor.AF.KickBoardDoc.workSlotsFree
            (_root_.Shor.AqftDriver.mergeInto c.aqft (_root_.Shor.HybridApproxCT.canon c.approxCT)) then
        IO.eprintln "R:shave-qft-band: beside the HRS-PP-hybrid only the work family is banded, on its two free work CT slots (no declared t1 / t5 cut, no work driver role), with a cut that meets its max_error"
        return 3
      unless _root_.Shor.AF.KickBoardDoc.hybridLedger c.aqft c.approxCT c.fullRun (c.step3 == .flagCarry) <
          _root_.Shor.IR.HRSHybrid.Shave.ledgerPool do
        IO.eprintln "R:shave-hybrid: the cuts' ledger and the work band's max_error do not fit the pool 1/200 at delta 1e-2"
        return 3
    IO.println (treeShaveHybridDoc c).compress
    return 0
  -- the tree's J5 with the approximate-QFT driver (M1 group 2): derived
  if c.overflow == .shave && c.comparator != .hrsPPHybrid && (_root_.Shor.AqftDriver.canon c.aqft).isSome then
    match treeShaveDriverDoc c with
    | .error e =>
      IO.eprintln e
      return 3
    | .ok j =>
      IO.println j.compress
      return 0
  if c.overflow == .shave && c.comparator != .hrsPPHybrid && !(_root_.Shor.ShaveRule.approxFamilies c.fullRun).isEmpty then
    match treeShaveBandDoc c with
    | .error e =>
      IO.eprintln e
      return 2
    | .ok j =>
      IO.println j.compress
      return 0
  treePolicyMainWith c (some treeHybridExt) args
