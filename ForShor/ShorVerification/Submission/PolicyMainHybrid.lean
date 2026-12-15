import ForShor.Extensions.HRSHybrid.AFKickRouteDoc
import ForShor.ShorVerification.Submission.PolicyMainShared
import ForShor.Extensions.HRSHybrid.Block
import ForShor.Extensions.HRSHybrid.ShaveTemplates
import ForShor.Extensions.HRSHybrid.ShaveCutTemplates
import ForShor.Extensions.HRSHybrid.ShaveQftBand
import ForShor.Emit.Reflect.AFQuotientBand
import ForShor.Extensions.HRSHybrid.ShaveJ5AqftDoc
import ForShor.Extensions.HRSHybrid.ShaveJ5AqftKick
import ForShor.Extensions.HRSHybrid.ShaveJ5AqftBand

/-!
# `forshor_policy_submission`'s program, at any resolved values

`policyMainFull c` is what `forshor_policy_submission` runs (`PolicyMain.lean`: at `PolicyCell.shipped`): for
`.shave` with the HRS-PP-hybrid comparator the AF hybrid's document (the AF provider's templates over the symbolic
`shave_ir`); every other design `policyMainWith c` with the hybrid block. `forshor_shave_menu_pilot` runs it at a
menu cell's values.
-/

/-- The hybrid block `HRSHybrid.extension` computes, as `policyMain`'s extension. -/
def policyHybridExt : PolicyHybridExt := fun approxCT step3 s ref measured =>
  _root_.Shor.IR.HRSHybrid.extension approxCT step3 s ref measured

/-- **The `.shave` document with approximate Ross–Selinger families** (J5 run): the full-board document over
`AFSym.bandFullDoc` (each banded family's transforms `shave_qft_band_ext` at its cut parameter), the selections, and
`qft_band` (`Hybrid.QftBand.bandRecordJson`: the cuts from ApproxQFT's `ctBound`, which the core executable does not
link). -/
def shaveBandDoc (c : PolicyCell) : Except String Lean.Json := do
  let s := c.policy
  let measured := c.readout == .semiclassical
  let fams := _root_.Shor.ShaveRule.approxFamilies c.fullRun
  if let some msg := _root_.Shor.AF.Quotient.Kick.refusal? s.policy .bands c.primitive c.leaf c.fullRun then
    throw msg
  let record ← _root_.Hybrid.QftBand.bandRecordJson measured fams
  let w := _root_.Shor.Board.boardWidth
  let d := if c.fullRun.multiplier == .quotientStream
    then _root_.Shor.AFSym.Quotient.quotientBandDoc s.policy (fams.map (·.1))
    else _root_.Shor.AFSym.bandFullDoc s.policy (fams.map (·.1))
  return (_root_.Shor.AF.KickBoardDoc.attestBand <| c.leafCharged s.policy d <| c.attestShave (_root_.Shor.AFSym.fullBoardDocumentJson s.policy
    [(w, w)] [(w, w)] false measured (_root_.Shor.AFSym.synthesisOf c.leaf c.fullRun)
    (some d) (_root_.Shor.AFSym.scopedMeasured c.fullRun)
    (some (_root_.Shor.AFSym.leafMethod c.leaf)) (c.fullRun.multiplier == .quotientStream))).mergeObj
    (Lean.Json.mkObj [("qft_band", record)])

/-- **The `.shave` document of the J5 full board with the approximate-QFT driver** (COMPAT #18, lane B): the full-board
document over `AFSym.Driver.driverFullDoc` (each approximated role's sites by its choice's template, the Step-3 unit
released in front of the first Step-4 site), the selections, and the `aqft_driver` record (sites, bounds, the ledger
against the pool, refused by `R:aqft-budget`). The certificate is the repaired core's (`Hybrid.J5Aqft.j5AqftR_*`).
The qubit figure is J5's, as a Lean-certified upper bound (owner ruling m1), on its exact coverage: the plain run
(no kick form, no banded family) at the one-qubit negation, `Q ≤ 8,799` semiclassical and `Q ≤ 12,893` coherent at
register_width 4,095 (`Hybrid.J5Aqft.j5AqftR_runPeak2048_oneQubit`). Its premises are discharged at the board's
contexts for every driver the menu admits. Only the upper bound is claimed, no equality. Under a measured synthesis
(fallback, mixed fallback) `qubits` is derived, as on J5; elsewhere the label is derived. Printed beside every primitive, leaf and full-run design the rules
admit. Kick forms and banded families are derived (B19). -/
def shaveDriverDoc (c : PolicyCell) : Except String Lean.Json := do
  let some a := _root_.Shor.AqftDriver.canon c.aqft | throw "R:shave-aqft: no approximated role"
  -- beside the driver every primitive the rules admit (Ross–Selinger, catalyticB2; adaptiveB3 is R:exclusive), every
  -- leaf (rotations, uniform, cma, signedProduct) and every full-run design, approximate Ross–Selinger families on the
  -- families the driver leaves exact included (the banded AF QFT; R:aqft-stacked refuses the others)
  let fams := _root_.Shor.ShaveRule.approxFamilies c.fullRun
  let banded := fams.map (·.1)
  let s := c.policy
  let measured := c.readout == .semiclassical
  let record ← _root_.Shor.AFSym.Driver.recordJson measured a
  let w := _root_.Shor.Board.boardWidth
  let d := _root_.Shor.AFSym.Driver.driverBandDoc s.policy a banded
  let doc := c.leafCharged s.policy d <| c.attestShave (_root_.Shor.AFSym.fullBoardDocumentJson s.policy
    [(w, w)] [(w, w)] false measured (_root_.Shor.AFSym.synthesisOf c.leaf c.fullRun)
    (some d) (_root_.Shor.AFSym.scopedMeasured c.fullRun) (some (_root_.Shor.AFSym.leafMethod c.leaf)))
  let thm := if measured then "Hybrid.J5Aqft.j5AqftR_measured" else "Hybrid.J5Aqft.j5AqftR_coherent"
  let lab0 := doc.getObjValD "qubit_label"
  let rm := _root_.Shor.AFSym.synthesisOf c.leaf c.fullRun
  let measuredSyn := _root_.Shor.AFSym.measuredAncilla rm || _root_.Shor.AFSym.scopedMeasured c.fullRun
  -- the run the theorem names: no kick form, no banded family (those are derived below)
  let kicked := (_root_.Shor.AF.KickDoc.fullBoardScopes ("j5-" ++ c.readout.label)).any
    (fun sc => (_root_.Shor.AF.KickLower.KScopes.ofDecl false c.primitive c.leaf c.fullRun sc).isSome)
  let plainRun := banded.isEmpty && !kicked
  -- owner ruling m1: a ≤ theorem labels "Lean-certified upper bound: Q ≤ X" and names it, on its exact coverage only:
  -- the plain run, the one-qubit negation, X = 8,799 (semiclassical) / 12,893 (coherent, register_width 4,095)
  let oneQubit := match s.policy.negation with | .oneQubit => true | _ => false
  let X := (lab0.getObjValD "lean_qubits").compress
  let covered := plainRun && oneQubit && X == (if measured then "8799" else "12893")
  let thmQ := "Hybrid.J5Aqft.j5AqftR_runPeak2048_oneQubit"
  let bound := if measured then
      s!"Lean-certified upper bound: Q ≤ 8,799 ({thmQ}: at the one-qubit negation the semiclassical J5 + driver run Hybrid.J5Aqft.j5AqftSemiclassical on the reference layout peaks at most at 8,799; its premises are discharged at the board's contexts (workspaces, every role choice the menu admits, R:aqft-parameter); an upper bound, no equality claimed)"
    else
      s!"Lean-certified upper bound: Q ≤ 12,893 at register_width 4,095 ({thmQ}: at the one-qubit negation and a 4,095-qubit exponent register the coherent J5 + driver run Hybrid.J5Aqft.j5AqftCoherent on the AF reference layout peaks at most at 12,893; at register_width 4,096 the general bound Hybrid.J5Aqft.j5AqftR_runPeak2048_menu is 12,894; its premises are discharged at the board's contexts; an upper bound, no equality claimed)"
  let label := if covered then lab0.mergeObj (Lean.Json.mkObj ([
      ("design", Lean.Json.str s!"scratch comparator, square+strip sites, the approximate-QFT driver (Hybrid.J5Aqft.j5AqftCoreR), {if measured then "semiclassical" else "coherent"} readout"),
      ("theorem", Lean.Json.str thmQ),
      ("lean_qubits_status", Lean.Json.str bound)] ++
      -- a measured synthesis keeps J5's derived `qubits_status` (the measured ancilla); otherwise `qubits` is the bound
      (if measuredSyn then [] else [("qubits_status", Lean.Json.str (bound ++
        (if rm == .direct then " (direct synthesis adds no qubit)" else "")))])))
    else lab0.mergeObj (Lean.Json.mkObj ([
      ("design", Lean.Json.str s!"scratch comparator, square+strip sites, the approximate-QFT driver (Hybrid.J5Aqft.j5AqftCoreR), {if measured then "semiclassical" else "coherent"} readout"),
      ("lean_qubits_status", Lean.Json.str "derived (not Lean-certified): the J5 + driver bound j5AqftR_runPeak2048_oneQubit covers the plain run at the one-qubit negation only"),
      ("qubits_status", Lean.Json.str "derived (not Lean-certified): see lean_qubits_status")] ++
      -- a kick or banded run: `setFullBoardCert` below names the plain theorem as `theorem_plain`
      (if plainRun then [("theorem", Lean.Json.str "none (derived)"), ("theorem_plain", Lean.Json.str thmQ)]
        else [("theorem", Lean.Json.str thmQ)])))
  let plain := doc.mergeObj (Lean.Json.mkObj [("certificate", Lean.Json.str thm),
    ("certificate_status", Lean.Json.str s!"certified: {thm} (P-AF21, carried to the repaired core by hand; per core Hybrid.J5Aqft.j5AqftR_core_error; Model.qs)"),
    ("qubit_label", label), ("aqft_driver", record)])
  -- banded families: their record (`qft_band`), the certificate and the label derived (as every banded run)
  let plain ← if banded.isEmpty then pure plain else do
    let brec ← _root_.Hybrid.QftBand.bandRecordJson measured fams
    pure (_root_.Shor.AF.KickBoardDoc.relabel _root_.Shor.AFSym.Driver.bandCertificate
      (some _root_.Shor.AF.KickDoc.bandLabelStatus) (plain.mergeObj (Lean.Json.mkObj [("qft_band", brec)])))
  -- kick forms (lane K's scopes of the declarations): the kick block's kick_ir is the driver's (`driverBandDocK`), the
  -- certificate and the label derived (no theorem composes the driver core with the kick forms yet)
  let σ := _root_.Shor.AF.KickLower.KScopes.ofDecl false c.primitive c.leaf c.fullRun
  let fb := "j5-" ++ c.readout.label
  if (_root_.Shor.AF.KickDoc.fullBoardScopes fb).any (fun sc => (σ sc).isSome) then
    -- the kick-form figure and its status are lane G's (`KickBoardDoc.attestKick`: the mixed census, D4's peaks on
    -- their exact coverage, `KickBoardDoc.mixedStatus`); the construction is `j5AqftCoreRKB` beside a band
    let gStatus := (lab0.getObjValAs? String "lean_qubits_status").toOption.getD _root_.Shor.AFSym.Driver.kickLabelStatus
    let core := _root_.Shor.AF.KickBoardDoc.mixedCore !banded.isEmpty
    let kc := _root_.Shor.AFSym.Driver.kickCertificate measured
    let kc := (kc.1, if banded.isEmpty then kc.2 else kc.2.replace "j5AqftCoreRK per" "j5AqftCoreRKB per")
    let blk := (plain.getObjValD "shave_kick_full_board").mergeObj (Lean.Json.mkObj [
      ("kick_ir", _root_.Shor.AFSym.Driver.driverBandKickIr s.policy fb a banded σ),
      ("lowerer", Lean.Json.str s!"{core} (per multiplication; KickLower.lowerGateK with the driver's sites{if banded.isEmpty then "" else ", then the banded families' (shave_qft_band_ext)"})"),
      ("certificate", Lean.Json.mkObj [("status", Lean.Json.str kc.2), ("peak", Lean.Json.str gStatus)]),
      ("qubits", (plain.getObjValD "shave_kick_full_board" |>.getObjValD "qubits").mergeObj
        (Lean.Json.mkObj [("status", Lean.Json.str gStatus)]))])
    return _root_.Shor.AF.KickBoardDoc.keepKickLabel lab0 <| _root_.Shor.AF.KickBoardDoc.relabel kc (some gStatus)
      (plain.setObjVal! "shave_kick_full_board" blk)
  return plain

/-- `policyMain` with the hybrid, at `c`. -/
unsafe def policyMainFull (c : PolicyCell) (args : List String) : IO UInt32 := do
  -- the ancilla-free HRS-PP-hybrid (`submittedOverflow := .shave`, `.hrsPPHybrid`): its own document, the
  -- AF provider's templates (`HRSHybrid/ShaveTemplates.lean`) over the symbolic `shave_ir`; every other
  -- design goes to `policyMainWith` unchanged
  if c.overflow == .shave && c.comparator == .hrsPPHybrid then
    let s := c.policy
    let measured := c.readout == .semiclassical
    let w := _root_.Shor.Board.boardWidth
    let rm := _root_.Shor.AFSym.synthesisOf c.leaf c.fullRun
    let sc := _root_.Shor.AFSym.scopedMeasured c.fullRun
    let pp := some (_root_.Shor.AFSym.leafMethod c.leaf)
    let flag := c.step3 == .flagCarry
    let effective := _root_.Shor.AF.KickBoardDoc.hybridEffective c.aqft c.approxCT c.fullRun
    let attest := fun doc => _root_.Shor.AF.KickRouteDoc.attest s.policy .bands c.primitive c.leaf c.fullRun
      c.route flag effective (c.attestShave doc)
    let hd := _root_.Shor.IR.HRSHybrid.Shave.doc s.policy measured
    -- R:shave-hybrid: cuts whose ledger does not fit the pool are refused before printing (the consumer's pricing)
    if let some e := _root_.Shor.IR.HRSHybrid.Shave.cutRefusal? c.approxCT c.aqft flag then
      IO.eprintln e
      return 3
    -- the approximate CT cuts, with the approximate-QFT driver's `work` / `dataCarry` roles merged in as at `.grow`
    -- (`AqftDriver.mergeInto`): `Hybrid.AFCut.afCutProvider` (`HRSHybrid/ShaveCutTemplates.lean`, `Proofs/ShaveCut.lean`)
    -- the work band (R:shave-qft-band admits the work family beside the hybrid): the cut run at the effective record
    -- `t1 = t5 = truncated c` (D1tree `WorkBand`), one charge (`KickBoardDoc.hybridLedger`), its `qft_band` record
    let banded := !(_root_.Shor.ShaveRule.approxFamilies c.fullRun).isEmpty
    if banded then
      if (_root_.Shor.AF.KickBoardDoc.hybridWorkBand? c.fullRun).isNone ||
          !_root_.Shor.AF.KickBoardDoc.workSlotsFree
            (_root_.Shor.AqftDriver.mergeInto c.aqft (_root_.Shor.HybridApproxCT.canon c.approxCT)) then
        IO.eprintln "R:shave-qft-band: beside the HRS-PP-hybrid only the work family is banded, on its two free work CT slots (no declared t1 / t5 cut, no work driver role), with a cut that meets its max_error"
        return 3
      unless _root_.Shor.AF.KickBoardDoc.hybridLedger c.aqft c.approxCT c.fullRun flag < _root_.Shor.IR.HRSHybrid.Shave.ledgerPool do
        IO.eprintln "R:shave-hybrid: the cuts' ledger and the work band's max_error do not fit the pool 1/200 at delta 1e-2"
        return 3
    if let some a := effective then
      let doc := c.leafCharged s.policy (_root_.Shor.IR.HRSHybrid.Shave.docCut s.policy a flag measured) <|
        attest (_root_.Shor.IR.HRSHybrid.Shave.cutDocumentJson s.policy w a flag measured rm sc pp)
      IO.println (if banded then doc.mergeObj (Lean.Json.mkObj [("qft_band",
        _root_.Shor.AF.KickBoardDoc.hybridBandJson c.aqft c.approxCT c.fullRun flag)]) else doc).compress
      return 0
    -- the flag-carry Step 3: the AF provider's `coreForFlag` (`HRSHybrid/ShaveFlagTemplates.lean`, `Proofs/ShaveFlag.lean`)
    if flag then
      IO.println (c.leafCharged s.policy (_root_.Shor.IR.HRSHybrid.Shave.docFlag s.policy measured) <|
        attest (_root_.Shor.IR.HRSHybrid.Shave.flagDocumentJson s.policy w measured rm sc pp)).compress
      return 0
    IO.println (c.leafCharged s.policy hd <| attest (_root_.Shor.AFSym.fullBoardDocumentJson s.policy
      [(w, w)] [(w, w)] true measured (_root_.Shor.AFSym.synthesisOf c.leaf c.fullRun)
      (some hd) (_root_.Shor.AFSym.scopedMeasured c.fullRun)
      (some (_root_.Shor.AFSym.leafMethod c.leaf)))).compress
    return 0
  -- `.shave` with the approximate-QFT driver beside the scratch comparator: J5 with the driver (`shaveDriverDoc`);
  -- R:aqft-budget (the ledger) and the combinations it is not printed beside are refused before printing (rc 3)
  if c.overflow == .shave && c.comparator != .hrsPPHybrid && (_root_.Shor.AqftDriver.canon c.aqft).isSome then
    match shaveDriverDoc c with
    | .error e =>
      IO.eprintln e
      return 3
    | .ok j =>
      IO.println j.compress
      return 0
  -- `.shave` with approximate Ross–Selinger families on the J5 run: the banded document (`shaveBandDoc`)
  if c.overflow == .shave && c.comparator != .hrsPPHybrid && !(_root_.Shor.ShaveRule.approxFamilies c.fullRun).isEmpty then
    match shaveBandDoc c with
    | .error e =>
      IO.eprintln e
      return 2
    | .ok j =>
      IO.println j.compress
      return 0
  policyMainWith c (some policyHybridExt) args
