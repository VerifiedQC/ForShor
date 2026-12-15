import ForShor.ShorVerification.Submission.ShaveJ5Tree
import ForShor.Extensions.HRSHybrid.ShavePrinted
import ForShor.Extensions.HRSHybrid.ShaveMeasuredPeak
import ForShor.ShorVerification.Implementation.AF.Kick
import ForShor.ShorVerification.Implementation.AF.KickForm
import ForShor.ShorVerification.Implementation.AF.MixedTree
import ForShor.Extensions.HRSHybrid.ShaveQftBand
import ForShor.Extensions.HRSHybrid.ShaveCut

/-!
# Statement closure check: the published ancilla-free statements (HG4 lens A A-07)

`StatementClosureAF.lean` checks the round-1/2 claims against the full layout rule. The statements the `.shave`
documents and the boards publish (the J5 and AF-hybrid certificates and qubit counts, policy and tree forms, the
`Printed` forms, the reference peak statements, M7 `Mixed*`, M8 `Kick` / `KickForm`) are stated over upstream
definitions that upstream itself keeps in proofs modules (`QubitCount/Proofs/Budgets`: `Rec.qftPeakOf`;
`ModularExponentiation/Proofs/Support`: `ModMulConfig`; …), so the full rule cannot hold for them. This gate checks
the part that matters: **no lemma** (a theorem) of a proofs module (a `Proofs` path component, or a module named
`…Proofs`) is reached. Theorems are entered by type only, as in `StatementClosureAF.lean`. Definitions in proofs
modules are listed by module (upstream's layout), not failed.

Allowed theorems, by kind:
* auxiliary proofs of a definition (`…._proof_<k>`, `…._unary` termination): part of the definition;
* the closed lowerers' readiness proofs, the `ready` fields of `ofPolicyShaved` / `ofTreeShaved` and the printed
  circuits' readiness (`AF.signedPlan_ready`, `AF.cSignedPlan_ready`, `AF.treePlan_ready`, `ReferenceAF.ready_shaved`):
  proofs of `Prop`s, so by proof irrelevance the statements do not depend on which proof. `J5AgreeStmt` /
  `J5CoherentCorrectStmt` (P-AF12, promoted) name `ready_shaved`; restating them over a `Ready` hypothesis would change
  promoted statements, so they are left as they are.

Run from the project root: `lake env lean scripts/StatementClosurePublished.lean`.
-/

open Lean Meta Elab Command

def publishedRoots : List Name := [
  `Shor.PhaseProductLowerer.ReferenceAF.J5AgreeStmt, `Shor.PhaseProductLowerer.ReferenceAF.J5CoherentCorrectStmt,
  `Shor.PhaseProductLowerer.ReferenceAF.J5SemiclassicalCorrectStmt,
  `Shor.PhaseProductLowerer.ReferenceAF.J5TreeAgreeStmt, `Shor.PhaseProductLowerer.ReferenceAF.J5TreeCoherentCorrectStmt,
  `Shor.PhaseProductLowerer.ReferenceAF.J5TreeSemiclassicalCorrectStmt,
  `Shor.PhaseProductLowerer.ReferenceAF.ReferencePeakAFStmt, `Shor.PhaseProductLowerer.ReferenceAF.Reference2048PeakAFIs,
  `Shor.PhaseProductLowerer.ReferenceAF.SemiclassicalPeakAFStmt,
  `Hybrid.AFProvider.AFPeak2048Stmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFHybridMeasuredCorrectStmt, `Shor.IR.HRSHybrid.ShaveCert.AFHybridCoherentCorrectStmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFHybridCoherentPeak2048Stmt, `Shor.IR.HRSHybrid.ShaveCert.AFHybridMeasuredPeak2048Stmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFHybridCoherentCorrectPrintedStmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFHybridCoherentPeak2048PrintedStmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFTreeHybridMeasuredCorrectStmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFTreeHybridCoherentCorrectStmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFTreeHybridCoherentPeak2048Stmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFTreeHybridMeasuredPeak2048Stmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFTreeHybridCoherentCorrectPrintedStmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFTreeHybridCoherentPeak2048PrintedStmt,
  `Shor.AF.MixedPlanReadyStmt, `Shor.AF.MixedCPlanReadyStmt,
  `Shor.AF.MixedFootprintStmt, `Shor.AF.MixedWalkStmt,
  `Shor.AF.MixedOfTreeStmt, `Shor.AF.MixedOfTreeShavedStmt,
  `Shor.AF.Kick.SiteKickStmt, `Shor.AF.Kick.RegKickStmt, `Shor.AF.Kick.SiteKickAndsStmt, `Shor.AF.Kick.RegKickAndsStmt,
  `Shor.AF.KickForm.NodeKickStmt, `Shor.AF.KickForm.LeafKickStmt, `Shor.AF.KickForm.RoundingStmt,
  `Shor.AF.KickForm.FlagHostStmt,
  `Hybrid.QftBand.ShaveQftBandStmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFFlagPeak2048Stmt, `Shor.IR.HRSHybrid.ShaveCert.AFFlagHybridMeasuredCorrectStmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFFlagHybridCoherentCorrectStmt, `Shor.IR.HRSHybrid.ShaveCert.AFFlagHybridCoherentPeak2048Stmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFTreeFlagHybridMeasuredCorrectStmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFTreeFlagHybridCoherentCorrectStmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFTreeFlagHybridCoherentPeak2048Stmt,
  `Shor.IR.HRSHybrid.ShaveCert.AFCutPeak2048Stmt, `Shor.IR.HRSHybrid.ShaveCert.AFCutHybridMeasuredStmtL,
  `Shor.IR.HRSHybrid.ShaveCert.AFCutHybridCoherentStmtL, `Shor.IR.HRSHybrid.ShaveCert.AFCutHybridCoherentPeak2048StmtL]

def namedExceptions : List Name := [`Shor.PhaseProductLowerer.ReferenceAF.ready_shaved,
  `Shor.AF.signedPlan_ready, `Shor.AF.cSignedPlan_ready, `Shor.AF.treePlan_ready]

/-- An auxiliary proof the elaborator generated for a definition. -/
def isAuxProof (n : Name) : Bool :=
  n.components.any fun c => (c.toString.startsWith "_proof_") || c.toString == "_unary"

def isProofModule (m : String) : Bool :=
  (m.splitOn ".").any (fun c => c == "Proofs" || c.endsWith "Proofs")

def reachable (roots : List Name) : CoreM (Std.HashMap Name String) := do
  let env ← getEnv
  let mut seen : Std.HashMap Name String := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    match env.find? n with
    | none => continue
    | some ci =>
      let kind := match ci with
        | .defnInfo _ => "def" | .thmInfo _ => "thm" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor"
        | .recInfo _ => "rec" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
      seen := seen.insert n kind
      let mut used := ci.type.getUsedConstants
      match ci with
      | .defnInfo d => used := used ++ d.value.getUsedConstants
      | .inductInfo i => used := used ++ i.ctors.toArray
      | .ctorInfo c => used := used.push c.induct
      | _ => pure ()
      todo := todo ++ used.toList
  return seen

run_cmd do
  let env ← getEnv
  for r in publishedRoots do
    unless env.contains r do throwError "published statement {r} does not exist"
  let seen ← liftCoreM (reachable publishedRoots)
  let mut bad : Array (Name × String × String) := #[]
  let mut excused : Array Name := #[]
  let mut defsByMod : Std.HashMap String Nat := {}
  for (n, k) in seen.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := (env.header.moduleNames[idx.toNat]!).toString
    if isProofModule m then
      if k == "thm" then
        if namedExceptions.contains n then excused := excused.push n
        else if !isAuxProof n then bad := bad.push (n, k, m)
      else defsByMod := defsByMod.insert m (defsByMod.getD m 0 + 1)
  logInfo m!"published statements checked: {publishedRoots.length}; constants reached: {seen.size}"
  logInfo m!"readiness proofs reached (allowed): {excused}"
  for (m, c) in defsByMod.toList do
    logInfo m!"  definitions in a proofs module (upstream layout): {m}: {c}"
  unless bad.isEmpty do
    let lines := bad.toList.map (fun (n, k, m) => m!"  {n} ({k}) in {m}")
    throwError "published statements reach lemmas of proofs modules: {bad.size}:\n{MessageData.joinSep lines "\n"}"
  logInfo m!"published statement closure OK: no lemma of a proofs module (beyond the readiness proofs)"
