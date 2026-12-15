import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.Statement
import ForShor.ShorVerification.Implementation.Lowerer.AF
import ForShor.ShorVerification.Implementation.Lowerer.AFOptions
import ForShor.ShorVerification.Implementation.AF.Census

/-!
# Statement closure check: the ancilla-free roots

`StatementClosure.lean` with the ancilla-free claims (BUILD_SCOPE §3.1, HG7-3) as roots. The AF
statements are `Prop` definitions over definition-only modules (`Implementation/AF/*`: the op
language, the node program, the plans) and over the plan-readiness predicate the lowerer interface
is stated in (`PhaseLoweringOffersReady`, `Proofs/Spec/`); those modules are allowed here in
addition to the original allowlist. Anything else the claims reach is a violation.

The ForShor layout rule: a folder's `Statement.lean` states its claims using only `Mathlib`/core,
`Framework/` and other `Statement.lean` files; every lemma lives in `Proofs/`, and `Main.lean`
proves the claims. This script checks the rule semantically rather than by reading imports:
it computes every constant reachable from the claims (unfolding definitions, entering the types
of theorems) and fails if any of them lives in a module outside the allowlist, so a definition
that quietly depends on a `Proofs/` lemma cannot pass.

Run from the project root:

    lake env lean scripts/StatementClosureAF.lean

It exits non-zero and names the offending constants on a violation. To check another folder,
edit `claimRoots` and `statementModule`.
-/

open Lean Meta Elab Command

/-- The claims of the folder being checked. -/
def claimRoots : List Name := [
  `Shor.AF.PlanReadyStmt, `Shor.AF.CPlanReadyStmt,
  `Shor.AF.TreePlanReadyStmt, `Shor.AF.TreeCPlanReadyStmt,
  `Shor.AF.ForestPlanReadyStmt, `Shor.AF.ForestCPlanReadyStmt,
  `Shor.AF.ShavesAt,
  `Shor.AF.PlanReadyStmtWith, `Shor.AF.CPlanReadyStmtWith,
  `Shor.AF.NodeCfgDefaultStmt, `Shor.AF.BodyWithStmt, `Shor.AF.CBodyWithStmt,
  `Shor.AF.Rec.CensusStmt, `Shor.AF.Rec.CCensusStmt, `Shor.AF.Rec.CensusBelowNaive,
  `Shor.AF.BelowNaiveStmt,
  `Shor.PTP.AF.LowerCorrectStmt, `Shor.PTP.AF.QubitsStmt]

/-- Where the claims are stated. -/
def statementModule : String :=
  "ForShor.ShorVerification.Implementation.Lowerer.AF"

/-- Definition-only modules the AF claims may reach, beyond Framework/ and Statement.lean files. -/
def afAllowedPrefixes : List String :=
  ["ForShor.ShorVerification.Implementation.AF",
   "ForShor.ShorVerification.Implementation.Lowerer.AF",
   "ForShor.ShorVerification.Implementation.Lowerer.AFOptions",
   "ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Spec"]

/-- Upstream (b5f9485a8) layout definitions that the existing `PhaseLoweringOffersReady` arms
(`Proofs/Spec/OffersReadiness.lean:33-40`, `SignedStepOffersOK`) are stated in. The AF claims reach
them only because the lowerer's `ready` field is stated over that predicate; none is a lemma and
none is new. Listed by name (not by module) so that nothing else in `Proofs/Compiler/` passes
(build #1, 2026-12-10). -/
def upstreamReadinessConstants : List Name := [
  `Shor.Gate.PhaseProductLayout.ControlDisjoint,
  `Shor.Gate.PhaseProductLayout.Valid, `Shor.Gate.PhaseProductLayout.Valid.mk,
  `Shor.PhaseSplitLayout.Valid, `Shor.PhaseSplitLayout.Valid.mk,
  `Shor.LayoutState.CanGrowTo, `Shor.LayoutState.CanGrowToNeeds]

/-- Module prefixes a claim may depend on: core, Mathlib and its dependencies, and `Framework/`. -/
def allowedPrefixes : List String :=
  ["Init", "Std", "Lean", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible", "ImportGraph",
   "LeanSearchClient", "ProofWidgets", "Cli",
   "ForShor.ShorVerification.Framework"]

/-- A proofs module: a `Proofs` path component, or a last component ending in `Proofs` (`ModMulAFLProofs`). The AF
prefixes above do not admit one (HG4 lens A A-07); `PhaseProduct.Proofs.Spec` is listed by name. -/
def isProofModule (m : String) : Bool :=
  (m.splitOn ".").any (fun c => c == "Proofs" || c.endsWith "Proofs")

/-- Another folder's `Statement.lean` is allowed; nothing else under `Implementation/` is. -/
def moduleAllowed (m : String) : Bool :=
  m == statementModule ||
  afAllowedPrefixes.any (fun p => (m == p || m.startsWith (p ++ ".")) &&
    (!isProofModule m || p == "ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Spec")) ||
  allowedPrefixes.any (fun p => m == p || m.startsWith (p ++ ".")) ||
  (m.startsWith "ForShor.ShorVerification.Implementation." && m.endsWith ".Statement")

/-- Constants reachable from `roots`: a definition is unfolded (type and value), an inductive
contributes its constructors, a theorem contributes only its type. -/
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
  for r in claimRoots do
    unless env.contains r do throwError "claim {r} does not exist"
  let seen ← liftCoreM (reachable claimRoots)
  let mut byMod : Std.HashMap String (Array (Name × String)) := {}
  for (n, k) in seen.toList do
    let some idx := env.getModuleIdxFor? n | throwError "constant {n} has no module"
    let m := (env.header.moduleNames[idx.toNat]!).toString
    byMod := byMod.insert m ((byMod.getD m #[]).push (n, k))
  let mods := byMod.toList.toArray.qsort (fun a b => a.1 < b.1)
  logInfo m!"claims checked: {claimRoots.length}; constants reached: {seen.size}; modules: {mods.size}"
  let mut bad : Array (String × Name × String) := #[]
  -- Mathlib and core are summarised; every ForShor module (and any violation) is listed.
  let mut libMods : Nat := 0
  let mut libConsts : Nat := 0
  for (m, xs) in mods do
    let ok := moduleAllowed m
    let isLib := !(m.startsWith "ForShor")
    if ok && isLib then
      libMods := libMods + 1
      libConsts := libConsts + xs.size
    else
      let thms := (xs.filter (fun (_, k) => k == "thm")).size
      logInfo m!"  {if ok then "ok " else "BAD"} {m}: {xs.size} constants ({thms} theorems)"
    unless ok do
      for (n, k) in xs do
        if k != "thm" && upstreamReadinessConstants.contains n then
          logInfo m!"  allowed upstream readiness constant {n} ({k}) in {m}"
        else
          bad := bad.push (m, n, k)
  logInfo m!"  ok  Mathlib and core (Init, Std, Batteries, Mathlib, ...): {libConsts} constants in {libMods} modules"
  unless bad.isEmpty do
    let lines := bad.toList.map (fun (m, n, k) => m!"  {n} ({k}) in {m}")
    throwError "Statement closure violates the layout rule: {bad.size} constant(s) outside Framework/Statement/Mathlib:\n{MessageData.joinSep lines "\n"}"
  logInfo m!"statement closure OK: every constant the claims reach lives in Mathlib/core, Framework/, or a Statement.lean"
