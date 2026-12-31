import Lake
open Lake DSL

package «ForShor» where
  -- Settings applied to both builds and interactive editing
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩ -- pretty-prints `fun a ↦ b`
  ]
  -- add any additional package configuration options here
  -- This project's files are ordinary (non-`module`) Lean files. Mathlib is built for the
  -- module system, and without this Lake warns on every file that imports it.
  allowNonModules := true

-- Pinned. `lake-manifest.json` records the same revision, but without `@ rev`
-- a `lake update` silently jumps to Mathlib master. This rev matches
-- `lean-toolchain` (v4.36.0-rc1) and is the one `lake exe cache get` fetches.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "4dc43842a11f257ffba2a611c943a133a65cb4b2"

@[default_target]
lean_lib «ForShor» where
  -- add any library configuration options here

lean_exe forshor_emit where
  root := `ForShor.Emit.Main

lean_lib «EmitTests» where
  roots := #[`ForShor.Emit.Tests, `ForShor.Emit.MTests]

-- Building this library *is* the acceptance check for a submitted table.
-- `Submission/Template.lean` is the submitter's file: the table plus the
-- proofs of its four side conditions. `Submission/Check.lean` is the root
-- here, and is repo-owned: it audits `setup`'s axioms (so the side
-- conditions really did go through the kernel and not through
-- `native_decide`), extracts the IR, and pins that IR against the real
-- circuit at the sampled widths. A submissions repo's whole CI is
--   lake build Submission && lake exe forshor_submission > ir.json
-- see Submission/README.md.
lean_lib «Submission» where
  roots := #[`ForShor.ShorVerification.Submission.Check]

lean_exe forshor_submission where
  root := `ForShor.ShorVerification.Submission.Main

-- The same thing for a *policy* submission: a width-indexed list of tables
-- rather than one table. `Submission/PolicyTemplate.lean` is the submitter's
-- file, `Submission/PolicyCheck.lean` is the repo-owned root and is the
-- check. It audits the policy's axioms and kernel-checks C1-C4 per band plus
-- the thresholds' strict decrease, extracts the per-band IR and checks it is
-- well formed; the executable then runs the evaluation tier against the real
-- circuit at sampled widths and prints only if it passes. A policy
-- submissions repo's CI is
--   lake build PolicySubmission && lake exe forshor_policy_submission > policy.json
-- see Submission/README.md.
lean_lib «PolicySubmission» where
  roots := #[`ForShor.ShorVerification.Submission.PolicyCheck]

lean_exe forshor_policy_submission where
  root := `ForShor.ShorVerification.Submission.PolicyMain
  -- drop-in: the IR is extracted at run time (MetaM over the imported environment)
  supportInterpreter := true

-- Shared printer without the hybrid extension. The hybrid and `.shave` J5 drivers or banded QFTs
-- give a routing diagnostic (exit 2); the caller retries those with `forshor_policy_submission`.
lean_exe forshor_policy_submission_core where
  root := `ForShor.ShorVerification.Submission.PolicyMainCore
  supportInterpreter := true

-- The PhaseProduct board's exact ladder of a policy with a non-dyadic interpolation point, as a literal
-- the kernel checks equal to `Shor.Board.ladder` (`Submission/PolicyBoardLadder.lean`). The submissions
-- verifier writes that file for such a policy and builds this after `PolicySubmission`, whose
-- `board_check` already kernel-checked the tables, the threshold rule and the widths; the shipped file is
-- the shipped template's ladder.
lean_lib «PolicyBoardLadder» where
  roots := #[`ForShor.ShorVerification.Submission.PolicyBoardLadder]

-- Worked instances of the board's check on non-dyadic points (not part of PolicySubmission).
lean_lib «BoardCheckTests» where
  roots := #[`ForShor.ShorVerification.Submission.BoardCheckTests]

-- The PhaseTripleProduct counterpart of the policy submission above. `Submission/PTPPolicyTemplate.lean` is the
-- submitter's file (a `Shor.PTP.PTPPolicy`), `Submission/PTPPolicyCheck.lean` is the repo-owned root and is the
-- check (the table contract, the strict decrease of the thresholds and the exact-width threshold rule by
-- `decide +kernel`, then the axiom audit); the executable prints the policy's document only if both hold. A
-- PhaseTripleProduct submissions repo's CI is
--   lake build PTPPolicySubmission forshor_ptp_policy_submission && lake exe forshor_ptp_policy_submission > policy.json
lean_lib «PTPPolicySubmission» where
  roots := #[`ForShor.ShorVerification.Submission.PTPPolicyCheck]

lean_exe forshor_ptp_policy_submission where
  root := `ForShor.ShorVerification.Submission.PTPPolicyMain

-- The PhaseTripleProduct board's exact ladder of a policy with a non-dyadic interpolation point, as a literal the
-- kernel checks equal to `PTPPolicy.ladderX` (`Submission/PTPPolicyBoardLadder.lean`). The submissions verifier
-- writes that file for such a policy and builds this after `PTPPolicySubmission`, whose `check` and `chain_exact`
-- already kernel-checked the tables and the threshold rule; the shipped file is the shipped template's ladder.
lean_lib «PTPPolicyBoardLadder» where
  roots := #[`ForShor.ShorVerification.Submission.PTPPolicyBoardLadder]

-- The same thing for a *tree* submission: the bands of a policy plus a tree that chooses a band
-- per call (`ShorTreeSubmission`, Framework/Policy.lean). `Submission/TreePolicyTemplate.lean` is
-- the submitter's file, `Submission/TreePolicyCheck.lean` is the repo-owned root and is the check
-- (C1-C4 per band, the thresholds, `wellFormed`, the axiom audit, and the correctness and
-- order-finding certificates at the submission). `TreeQubitsFast` is built with it so that a
-- checker can prove the submission's qubit count at a board width in a module of its own. The
-- executable prints the submission as data and its Lean-model price at the widths it is given.
--   lake build TreePolicySubmission forshor_tree_policy_submission && lake exe forshor_tree_policy_submission 2048
lean_lib «TreePolicySubmission» where
  roots := #[`ForShor.ShorVerification.Submission.TreePolicyCheck,
    `ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreeQubitsFast,
    `ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreeFullQubits]

lean_exe forshor_tree_policy_submission where
  root := `ForShor.ShorVerification.Submission.TreePolicyMain

-- Same routing as `forshor_policy_submission_core`; retry with `forshor_tree_policy_submission`.
lean_exe forshor_tree_policy_submission_core where
  root := `ForShor.ShorVerification.Submission.TreePolicyMainCore

-- Windowed order-finding submission (AUDITED_DAG windowing + composable design selectors):
-- `Submission/WindowedPolicyTemplate.lean` is the submitter's file (`namespace WindowedSubmission`),
-- `Submission/WindowedPolicyCheck.lean` is the repo-owned root and acceptance check (kernel-checks
-- `FitsWindows`, `CertifiedCount` 152..158, unconditional `RecoversWithExecDecoder` discharging
-- `Words.WordAccuracy` via `WordAccuracyCert.wordAccuracy_proved`, composable design selector rules,
-- and `#assert_axioms` across all submitted terms and headline certificates). The executable prints
-- canonical `forshor.windowed-policy-submission/v1` JSON only if the build passes.
--   lake build WindowedPolicySubmission forshor_windowed_policy_submission && lake exe forshor_windowed_policy_submission > windowed.json
lean_lib «WindowedPolicySubmission» where
  roots := #[`ForShor.ShorVerification.Submission.WindowedPolicyCheck]

lean_exe forshor_windowed_policy_submission where
  root := `ForShor.ShorVerification.Submission.WindowedPolicyMain

-- Full umbrella covering all 139 verified `ForShor.Extensions.VE2.Windowed.*` modules (19 indegree-0 roots).
-- Kept out of the default `ForShor` library so Track 1 targets and cache keys stay unchanged.
lean_lib «WindowedAll» where
  roots := #[
    `ForShor.Extensions.VE2.Windowed.ArchiveControls,
    `ForShor.Extensions.VE2.Windowed.ChunkChecks,
    `ForShor.Extensions.VE2.Windowed.DecoderBinding,
    `ForShor.Extensions.VE2.Windowed.GeneralLeafContextV2,
    `ForShor.Extensions.VE2.Windowed.Gradient56,
    `ForShor.Extensions.VE2.Windowed.HistoryChecks,
    `ForShor.Extensions.VE2.Windowed.JoinChecks,
    `ForShor.Extensions.VE2.Windowed.LiveExample,
    `ForShor.Extensions.VE2.Windowed.Lookup44Bridge,
    `ForShor.Extensions.VE2.Windowed.ObserveWitness,
    `ForShor.Extensions.VE2.Windowed.OperandExample,
    `ForShor.Extensions.VE2.Windowed.ParticipantCertificate,
    `ForShor.Extensions.VE2.Windowed.SelectedProof,
    `ForShor.Extensions.VE2.Windowed.SiblingCleanReturn,
    `ForShor.Extensions.VE2.Windowed.SignedSelected,
    `ForShor.Extensions.VE2.Windowed.SiteCheck,
    `ForShor.Extensions.VE2.Windowed.VariableWindowCert,
    `ForShor.Extensions.VE2.Windowed.VisitCheck,
    `ForShor.Extensions.VE2.Windowed.Witness56]

-- Test only, not a submission target (no CI builds it): the offered `.shave` menu's cells without a build per cell.
-- `forshor_shave_menu_pilot <cell>` runs the programs the policy / tree / PTP executables run (`policyMainFull`,
-- `treePolicyMainFull`, `ptpMainWith`, and the `_core` forms) at the values the cell's template would resolve to
-- (`Submission/ShaveMenuPilot.lean`); `--list` lists the cells. `MenuPilotTests` holds its agreement cells.
lean_exe forshor_shave_menu_pilot where
  root := `ForShor.ShorVerification.Submission.ShaveMenuPilot
  supportInterpreter := true

lean_lib «MenuPilotTests» where
  roots := #[`ForShor.ShorVerification.Submission.MenuPilotTests]

-- Every ancilla-free module no other target reaches (the leaf `Proofs/` modules, the hybrid-side AF circuits, the AF
-- test cells outside EmitTests, the menu pilot's modules), as one build root for CI and the statement diff. Nothing
-- imports it, so no shipped executable or library changes (`ForShor/AFAll.lean`).
lean_lib «AFAll» where
  roots := #[`ForShor.AFAll]

-- Worked examples on the shipped tree template (siblings of different arity, `wellFormed`
-- refusals, policies as trees). Kept out of `TreePolicySubmission` for the reason `PolicyTests`
-- is kept out of `PolicySubmission`.
lean_lib «TreeTests» where
  roots := #[`ForShor.ShorVerification.Submission.TreeTests]

-- Canary for the tree route's kernel path (`Submission/TreeRouteCanary.lean`): the verifier's generated modules
-- (`TreePolicyAudit`, `TreePolicyQubits`, `TreePolicyWidths`) copied at n = 16 and 32 for the shipped tree and
-- closed by `decide +kernel`, the forced forms compared with the earlier forms of the same numbers, and an
-- interface lock on every name the generated text mentions. Imports the closure, is imported by nothing, and is in
-- no verifier target: the same reason `TreeTests` is kept out of `TreePolicySubmission`. CI builds it in a step of
-- its own; its generated block is re-derived from the submissions repository's generator by
-- `scripts/gen_tree_route_canary.py --check` at every pin move.
lean_lib «TreeRouteCanary» where
  roots := #[`ForShor.ShorVerification.Submission.TreeRouteCanary]

-- The unconditionally balanced IR (Emit/BalancedU/): the `--balanced` path of
-- forshor_policy_submission for `Shor.Balanced.balanceU`, which splits every site.
lean_exe forshor_balanced_u where
  root := `ForShor.Emit.BalancedU.Main
  supportInterpreter := true

-- Worked examples on the *shipped* policy template: `choose` at particular
-- widths, the advisory shrink check firing. Kept out of `PolicySubmission`
-- on purpose, since that library's build is the acceptance check and must
-- hold for any admissible policy, not only the shipped one.
lean_lib «PolicyTests» where
  roots := #[`ForShor.ShorVerification.Submission.PolicyTests]

-- The compiled tier of `PhaseProduct/Statement.lean` (the two `@[implemented_by]` memos behind the `@[csimp]`
-- lemmas) against its specification on the shipped template, pinned to the verifier's Python mirror. Evaluation
-- only (`#guard`, `#eval`, no theorem), imported by nothing.
lean_lib «CompiledTierCanary» where
  roots := #[`ForShor.ShorVerification.Submission.CompiledTierCanary]

-- Kernel-evaluated order-finding peaks of the sister-repository policies under the `exact` width rule.
-- Each module peaks at 9-12 GB, so they are NOT in the `ForShor` umbrella: they form an import chain (one
-- heavy evaluation at a time) and CI builds this library in a step of its own.
lean_lib «PolicyNumeralsExact» where
  roots := #[`ForShor.ShorVerification.Implementation.QubitCount.Proofs.PolicyNumeralsExact]

-- Same for the PhaseProduct board policies: the five rows whose exact-rule numerals fit a CI runner
-- (at most about 12 GB, about 3 minutes). Another chain, built in its own CI step after `PolicyNumeralsExact`; its first
-- module imports the last of that chain, so all exact evaluations are one serial order whatever is built.
lean_lib «PolicyNumeralsBoardExact» where
  roots := #[`ForShor.ShorVerification.Implementation.QubitCount.Proofs.PolicyNumeralsBoardExact]

-- The four rows that need 13-15 GB (the top 8-way policy among them): kernel-checked locally, NOT built in CI.
-- `lake build PolicyNumeralsBoardExactHeavy` on a machine with 16 GB or more of free memory (it builds the light chain first).
lean_lib «PolicyNumeralsBoardExactHeavy» where
  roots := #[`ForShor.ShorVerification.Implementation.QubitCount.Proofs.PolicyNumeralsBoardExactHeavy]

-- Kernel-evaluated semiclassical peaks (Readout/Proofs/PolicyNumeralsSC): the nine PhaseProduct board policies
-- and `ref_pp_2048` under the exact width rule, one recycled control qubit in place of the exponent register.
-- Each row is a heavy kernel evaluation (the ten take about 40-75 minutes in all, chained), so they are NOT in the
-- `ForShor` umbrella: a chain of their own, built in a CI step after the main build, where the closure
-- they share with it is already elaborated. At 3.1-6.4 GB a row they are the lightest of the three chains.
lean_lib «PolicyNumeralsSC» where
  roots := #[`ForShor.ShorVerification.Implementation.Readout.PolicyNumeralsSCTests]

-- Drop-in: exact-width worked instances and fault challenge (not part of PolicySubmission).
lean_lib «ExactWidthTests» where
  roots := #[`ForShor.ShorVerification.Submission.ExactWidthTests]

-- The kernel-evaluability rule (specification form, fuel-based kernel form, equality theorem) and small-n kernel
-- checks of `Shor.exactLeastExp` against an independent reference (`Nat.log2` is not a kernel primitive: measured,
-- so no large-literal `Nat.log2` example is kept). Never in a verifier build. Imports `PhaseProduct/Statement`,
-- is imported by nothing.
lean_lib «KernelRulesCanary» where
  roots := #[`ForShor.ShorVerification.Submission.KernelRulesCanary]

-- Merged from the balanced-split work (ForShor-split): balanced phase products for unequal
-- operands, new leaf modules only (Implementation/Reference/Balanced/). The roots are its
-- three leaves, which import the rest. `forshor_policy_submission --balanced` emits the
-- balanced IR.
lean_lib «Balanced» where
  roots := #[`ForShor.ShorVerification.Implementation.Reference.Balanced.Main,
    `ForShor.ShorVerification.Implementation.Reference.Balanced.Proofs.Fault,
    `ForShor.ShorVerification.Implementation.Reference.Balanced.Proofs.Checks]

-- The HRS-PP hybrid comparator and the approximate-QFT driver (`hybrid/`, see `hybrid/README.md`): seven libraries
-- whose module names are those of their source tree (`ApproxQFT.*`, `Hybrid.*`, `PhaseProduct.*`, `HybridCore`, ...),
-- kept by `srcDir`. None is in the `ForShor` umbrella; `Extensions/HRSHybrid` imports the modules the hybrid block
-- needs, so `forshor_policy_submission` builds only their import closure.
lean_lib «ApproxQFT» where
  srcDir := "hybrid"
  globs := #[.submodules `ApproxQFT]

lean_lib «Shared» where
  srcDir := "hybrid/shared"
  globs := #[.submodules `PhaseProduct, .one `Primitive, .one `Phased, .submodules `StreamedComparator]
  moreLeanArgs := #["-s", "131072", "-DmaxHeartbeats=3000000"]

lean_lib «Hybrid» where
  srcDir := "hybrid"
  globs := #[.submodules `Hybrid]
  moreLeanArgs := #["-s", "131072", "-DmaxHeartbeats=3000000"]

lean_lib «Integration» where
  srcDir := "hybrid/integration"
  roots := #[`HybridCore]
  moreLeanArgs := #["-s", "131072", "-DmaxHeartbeats=3000000"]

lean_lib «IntegrationAll» where
  srcDir := "hybrid/integration"
  roots := #[`ApproxCoreExport, `ApproxCoreFixture, `ApproxHybridCore, `ApproxReducedCore, `CoreExport, `CoreFixture,
    `HybridCore, `OccurrenceCore, `OldRelaxedCore, `OldRelaxedScope, `ReducedCore, `SharpApproxCoreFixture]
  moreLeanArgs := #["-s", "131072", "-DmaxHeartbeats=3000000"]

lean_lib «PeakLemma» where
  srcDir := "hybrid/integration"
  roots := #[`PeakLemma, `PeakCore, `PeakApprox, `PeakCheck]
  moreLeanArgs := #["-s", "131072", "-DmaxHeartbeats=3000000"]

lean_lib «PolicyIntegration» where
  srcDir := "hybrid/integration"
  roots := #[`PolicyCore, `PolicyReach, `PolicyHybridCore, `PolicyReduced, `PolicyEval, `PolicyReducedEval,
    `ApproxPolicyCore, `PolicyWidths, `PolicyNumerals, `PolicyQFTCore, `PolicyQFTSmoke, `PolicyPeakCore, `HybridLayout,
    `Premises2048, `LowRounds, `LowTelescope, `LowCore, `ScratchFreeFrame, `ScratchFreeConfig, `ScratchFreeFixture,
    `ApproxPolicyPeakCore, `MeasuredHybrid, `MeasuredHybridN, `StaticLayout, `StaticLayout2048, `ComparatorApproxCore, `CoherentHybrid,
    `ProviderCore, `ProviderInstances, `Provider2048, `ProviderScratchFree, `Numerals2048Shared,
    `BalancedReference2048, `ProviderCmpApprox, `BalancedWhole, `HybridCensus, `HybridCensus2048, `PreparedPools,
    `ProviderStep3Flag, `AqftDriver, `AqftReferencePeak, `AqftCoherent, `AqftScratchPeak, `AqftTableWalk,
    `AqftArithPeak, `AqftArithScratch]
  moreLeanArgs := #["-s", "131072", "-DmaxHeartbeats=3000000"]

-- Run-once design-tree lowering proof (`ForShor.Lowering.Tree`): grammar, node
-- contracts, provider registry and connector lemmas. A target of its own so it never
-- rebuilds `Submission`.
lean_lib «LoweringTree» where
  -- `NonVacuity` imports the standard model: a root of its own, outside the
  -- closure of `ForShor.Lowering.Tree`.
  roots := #[`ForShor.Lowering.Tree, `ForShor.Lowering.Tree.NonVacuity, `ForShor.Lowering.Construct.Adders, `ForShor.Lowering.Construct.AddersNonVacuity, `ForShor.Lowering.Construct.AddersProofs, `ForShor.Lowering.Construct.AddersStatements, `ForShor.Lowering.Construct.Basic, `ForShor.Lowering.Construct.DirtyToffoli, `ForShor.Lowering.Construct.DirtyToffoliNonVacuity, `ForShor.Lowering.Construct.DirtyToffoliProofs, `ForShor.Lowering.Construct.GidneyIncrement, `ForShor.Lowering.Construct.GidneyIncrementNonVacuity, `ForShor.Lowering.Construct.GidneyIncrementProofs, `ForShor.Lowering.Construct.GidneyIncrementStatements, `ForShor.Lowering.Construct.LeafForm, `ForShor.Lowering.Construct.LeafFormHwpNonVacuity, `ForShor.Lowering.Construct.LeafFormHwpProofs, `ForShor.Lowering.Construct.LeafFormKickNonVacuity, `ForShor.Lowering.Construct.LeafFormKickProofs, `ForShor.Lowering.Construct.LeafFormStatements, `ForShor.Lowering.Construct.LoadFree, `ForShor.Lowering.Construct.LoadFreeMeasured, `ForShor.Lowering.Construct.LoadFreeMeasuredStatements, `ForShor.Lowering.Construct.Lookup, `ForShor.Lowering.Construct.LookupNegControl, `ForShor.Lowering.Construct.LookupSplit, `ForShor.Lowering.Construct.LookupStatements, `ForShor.Lowering.Construct.MeasuredX, `ForShor.Lowering.Construct.Synthesis, `ForShor.Lowering.Construct.SynthesisControlNV, `ForShor.Lowering.Construct.SynthesisNonVacuity, `ForShor.Lowering.Construct.SynthesisProofs, `ForShor.Lowering.Construct.SynthesisSites, `ForShor.Lowering.Construct.SynthesisStatements, `ForShor.Lowering.Construct.TakahashiDirty, `ForShor.Lowering.Tree.B3Partition, `ForShor.Lowering.Tree.B3NonVacuity, `ForShor.Lowering.Tree.Windowed.Closed, `ForShor.Lowering.Tree.Windowed.NonVacuity, `ForShor.Lowering.Tree.Windowed.RecoveryN, `ForShor.Lowering.Tree.Windowed.RecoveryNNonVacuity, `ForShor.Lowering.Tree.Windowed.RecoverySchedule, `ForShor.Lowering.Tree.Windowed.RecoveryScheduleNonVacuity, `ForShor.Lowering.Tree.Width, `ForShor.Lowering.Tree.WidthPeak, `ForShor.Lowering.Tree.WidthNonVacuity, `ForShor.Lowering.Tree.Nodes.CtrlPhaseFix, `ForShor.Lowering.Tree.Nodes.HwpMeasured, `ForShor.Lowering.Tree.Nodes.ToffoliVariant, `ForShor.Lowering.Tree.Nodes.ToffoliSound, `ForShor.Lowering.Tree.Nodes.DirtyAdderCensus, `ForShor.Lowering.Tree.Nodes.NonVacuity.CtrlPhaseFix, `ForShor.Lowering.Tree.Nodes.NonVacuity.HwpMeasured, `ForShor.Lowering.Tree.Nodes.NonVacuity.ToffoliVariant, `ForShor.Lowering.Tree.Nodes.NonVacuity.ToffoliSound, `ForShor.Lowering.Tree.Nodes.NonVacuity.DirtyAdderCensus, `ForShor.Lowering.Tree.Nodes, `ForShor.Lowering.Tree.NonVacuity.Nodes, `ForShor.Lowering.Tree.Windowed.Catalog, `ForShor.Lowering.Tree.Windowed.Lookup, `ForShor.Lowering.Tree.Windowed.UserSite, `ForShor.Lowering.Tree.RotationDirect, `ForShor.Lowering.Tree.ModMulInPlace, `ForShor.Lowering.Tree.RectToomCook, `ForShor.Lowering.Tree.PTPHwpLeaf, `ForShor.Lowering.Tree.TapMerge, `ForShor.Lowering.Tree.NonVacuity.RectToomCook, `ForShor.Lowering.Tree.NonVacuity.PTPHwpLeaf, `ForShor.Lowering.Tree.NonVacuity.TapMerge]
