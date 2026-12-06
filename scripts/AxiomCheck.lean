import ForShor
import ForShor.ShorVerification.Submission.Audit
import ForShor.ShorVerification.Submission.CorrectSemiclassicalEmit
import ForShor.ShorVerification.Model.Standard.SemiclassicalSubmissionModel
import HybridCore
import ReducedCore
import ApproxReducedCore
import MeasuredHybrid
import CoherentHybrid
import StaticLayout2048
import BalancedWhole
import HybridCensus2048
import ProviderStep3Flag
import AqftDriver
import AqftCoherent
import AqftReferencePeak
import AqftScratchPeak
import AqftArithPeak
import AqftArithScratch
import AqftTableWalk

/-!
# The repository's own axiom guard

`#assert_axioms` (`Submission/Audit.lean`) is the command the acceptance build
points at a submission's `setup`. This file points the same command at the
repository's own headline theorems, so the README's claim that they rest only
on `propext`, `Classical.choice` and `Quot.sound` is checked by CI rather than
by hand.

Run it with `lake env lean scripts/AxiomCheck.lean`; it fails the build if any
listed theorem depends on anything else.
-/

open Shor.Audit

-- Correctness.
#assert_axioms Shor.Shor_correct
#assert_axioms Shor.Shor_end_to_end_factoring
#assert_axioms Shor.Shor_end_to_end_factoring_approx_lowered
#assert_axioms Shor.Shor_correct_approx_lowered_uniform
#assert_axioms Shor.Shor_correct_approx_lowered

-- Resource estimation.
#assert_axioms Shor.exists_shorGateCountBound
#assert_axioms Shor.shorGateCountBound_of_setup
#assert_axioms Shor.shorGateCountBoundAtShorPrecision_of_setup

-- The phase-product lowering theorems, in both spellings.
#assert_axioms Shor.lowerSignedPhaseProduct_correct
#assert_axioms Shor.lowerCSignedPhaseProduct_correct
#assert_axioms Shor.Policy.lowerSignedPhaseProduct_correct
#assert_axioms Shor.Policy.lowerCSignedPhaseProduct_correct

-- The three-register phase product (PhaseTripleProduct): every claim of its Statement.lean.
#assert_axioms Shor.PTP.ptp_lowerExact_correct
#assert_axioms Shor.PTP.ptp_ctl_lowerExact_correct
#assert_axioms Shor.PTP.ptp_pad_lowerExact_correct
#assert_axioms Shor.PTP.ptp_gateTotal_bound
#assert_axioms Shor.PTP.ptp_circuit_gateCount_bound
#assert_axioms Shor.PTP.ptp_qubits_tight
#assert_axioms Shor.PTP.ptp_qubits_tight_exact
#assert_axioms Shor.PTP.ptp_qubits_le_ptpQubits
#assert_axioms Shor.PTP.ptp_peak_qubits
#assert_axioms Shor.PTP.ptp_peak_qubits_exact
#assert_axioms Shor.PTP.ptp_peak_qubits_scan
#assert_axioms Shor.PTP.ptp_peak_le_ptpQubits_add

-- The qubit peaks, for both negation methods, and the gate-count bound priced by a policy's model.
#assert_axioms Shor.QubitCount.reference2048Peak
#assert_axioms Shor.QubitCount.reference2048Peak_scratch
#assert_axioms Shor.QubitCount.reference2048PeakBalanced
#assert_axioms Shor.QubitCount.reference2048PeakBalanced_scratch
#assert_axioms Shor.QubitCount.balancedOrderFindingPeak_2048
#assert_axioms Shor.QubitCount.balancedOrderFindingPeak_2048_scratch
#assert_axioms Shor.QubitCount.reference2048Peak_policy
#assert_axioms Shor.QubitCount.reference2048PeakBalanced_policy
#assert_axioms Shor.shorGateCountBound_resourceModel
#assert_axioms Shor.PTP.ptp_chainContractsTight_iff_reach
#assert_axioms Shor.PTP.Instances.ExactFault.gate_fault_wrong

-- The submission surface.
#assert_axioms Shor.submission_correct
#assert_axioms Shor.ShorLoweringSetup.programOK
#assert_axioms Shor.ShorPolicySubmission.policy_admissible
#assert_axioms Shor.policy_submission_correct
#assert_axioms Shor.Policy.lowerGate_correct

-- The modular-exponentiation bound the precision schedule is stated against.
#assert_axioms Shor.modExpApprox_correct
#assert_axioms Shor.modExpApprox_correct_1600

-- The semiclassical readout (one recycled control qubit in place of the exponent register): the equivalence to the
-- inverse-QFT readout, the approximate-gate bound, the ghost-free success theorem and the success-and-peak conjunctions.
#assert_axioms Shor.semiclassical_eq_iqft
#assert_axioms Shor.Readout.semiclassical_dist_le_sum_errors
#assert_axioms Shor.Readout.qubits_saving_eq_U
#assert_axioms Shor.Model.model_Shor_correct_semiclassical_ghostfree_at_shorPrecision
#assert_axioms Shor.Model.model_semiclassical_lowered_ghostfree_success_and_peak
#assert_axioms Shor.Model.model_semiclassical_lowered_balancedU_default_ghostfree_success_and_peak
#assert_axioms Shor.policy_submission_correct_semiclassical
#assert_axioms Shor.policy_submission_correct_semiclassical_balanced
#assert_axioms Shor.policy_submission_correct_semiclassical_balancedU
#assert_axioms Shor.Model.model_semiclassical_submission_nonvacuous
#assert_axioms Shor.Readout.balancedUSemiclassicalProgramAt_circuit_eq
#assert_axioms Shor.Readout.balancedUSemiclassicalProgramAt_measureCount
#assert_axioms Shor.emit_readout_is_certified

-- The HRS-PP hybrid comparator (`hybrid/`): the core's exact behaviour, error and support, the whole measured and
-- coherent circuits with it at 2048 bits, and the census and flag-carry theorems `Extensions/HRSHybrid` cites.
#assert_axioms Hybrid.largestSquareCore_eval
#assert_axioms Hybrid.hybridCore_error
#assert_axioms Hybrid.largestSquareCore_support
#assert_axioms Hybrid.largestSquareCore_reduced
#assert_axioms Hybrid.approxReducedCore_intertwines
#assert_axioms Hybrid.approxReducedCore_error
#assert_axioms Hybrid.measuredHybrid2048_success
#assert_axioms Hybrid.measuredHybrid2048_peak_standard
#assert_axioms Hybrid.approxMeasuredHybrid2048_success_standard
#assert_axioms Hybrid.measured_side_by_side_2048
#assert_axioms Hybrid.coherentHybrid2048_peak_standard
#assert_axioms Hybrid.approxCoherentHybrid2048_success_standard
#assert_axioms Hybrid.coherent_side_by_side_2048
#assert_axioms Hybrid.StaticLayout.static_side_by_side_2048
#assert_axioms Hybrid.balancedMeasured_summary_2048
#assert_axioms Hybrid.balancedCoherent_summary_2048
#assert_axioms Hybrid.cmpStackedMeasured_summary_2048
#assert_axioms Hybrid.cmpStackedCoherent_summary_2048
#assert_axioms Hybrid.siteList_rows
#assert_axioms Hybrid.census_coreFor
#assert_axioms Hybrid.census_coreSkeleton
#assert_axioms Hybrid.siteList_forShor
#assert_axioms Hybrid.census_scaledQFTLowering
#assert_axioms Hybrid.scaledCT_policy_eq_scaledQFTLowering
#assert_axioms Hybrid.cmpStackedCensus_2347
#assert_axioms Hybrid.cmpStackedCensus_2153
#assert_axioms Hybrid.classicCensus_2347
#assert_axioms Hybrid.classicCensus_2153
#assert_axioms Hybrid.Step3.step3FlagG_upstream_on_code
#assert_axioms Hybrid.Step3.step3FlagG_error
#assert_axioms Hybrid.siteListFlag_rows
#assert_axioms Hybrid.census_coreForFlag
#assert_axioms Hybrid.census_coreSkeletonFlag
#assert_axioms Hybrid.siteListFlag_forShor
#assert_axioms Hybrid.SiteProvider.coreFlag_eq_core

-- The approximate-QFT driver (`Framework/AqftDriver.lean`, `Submission/README.md`; proofs in
-- `hybrid/integration/Aqft*.lean`). Reference core: error, measured and coherent runs, and the
-- peak on every role (`aqftCore_factAll`: every choice, given forshor_aqft's `ReserveFits`).
#assert_axioms Hybrid.aqftLowSpec
#assert_axioms Hybrid.aqftLowSpec_code
#assert_axioms Hybrid.aqftLowSpec_ideal
#assert_axioms Hybrid.aqftLowSpec_err
#assert_axioms Hybrid.aqftMeasured_dist
#assert_axioms Hybrid.aqftCoherent_dist
#assert_axioms Hybrid.aqftCoherent_fact
#assert_axioms Hybrid.AqftPeak.aqftCore_fact
#assert_axioms Hybrid.AqftPeak.aqftMeasured_fact
#assert_axioms Hybrid.AqftPeak.aqftCore_factS
#assert_axioms Hybrid.AqftPeak.aqftCore_factA
#assert_axioms Hybrid.AqftPeak.aqftCore_factAll
#assert_axioms Hybrid.AqftPeak.aqftMeasured_factAll
#assert_axioms Hybrid.AqftPeak.aqftCoherent_factAll
#assert_axioms Hybrid.AqftPeak.reserveFits_arith_iff
-- The hybrid: the module judgment, its peak, and the measured and coherent seams.
#assert_axioms Hybrid.aqftHybridLowCore
#assert_axioms Hybrid.aqftHybridLowCore_err
#assert_axioms Hybrid.aqftHybridLowCore_foot
#assert_axioms Hybrid.aqftHybridCore_peak
#assert_axioms Hybrid.aqftHybridMeasured_dist
#assert_axioms Hybrid.aqftHybridMeasured_fact
#assert_axioms Hybrid.aqftHybridCoherent_dist
#assert_axioms Hybrid.aqftHybridCoherent_walk

-- Tree submissions (a table chosen per call, `ShorLoweringTree`): the lowering theorems for every
-- tree, the order-finding certificate, the live peak of one lowered phase product, and the
-- bridge from the width-keyed readiness to the per-call one.
#assert_axioms Shor.PhaseLoweringReady.offers
#assert_axioms Shor.evalL_lowerGateRec_correct_offers
#assert_axioms Shor.Tree.lowerSignedPhaseProduct_correct
#assert_axioms Shor.Tree.lowerCSignedPhaseProduct_correct
#assert_axioms Shor.tree_submission_correct
#assert_axioms Shor.forest_submission_correct
#assert_axioms Shor.Tree.signedPhaseProductPeak
#assert_axioms Shor.Tree.signedPhaseProductQubitsF
#assert_axioms Shor.PhaseProductLowerer.treeObligations
#assert_axioms Shor.Tree.cSignedPhaseProductPeak
#assert_axioms Shor.tree_submission_correct_balanced
#assert_axioms Shor.tree_submission_correct_semiclassical_balanced
-- The tree route's kernel path. The submissions verifier closes each qubit count, width code and full-board
-- peak by `decide +kernel` over the forced forms (`peakNeedF`, `widthCodeF`, `fullPeakF`, `forceTables`, `litsOfF`)
-- and states the claim about the specification through these equalities, so they carry the claim. Each ends in a
-- trailing `#print axioms` at its definition, which is an info message and cannot fail a build; these can.
#assert_axioms Shor.Tree.litsOfF_eq
#assert_axioms Shor.Tree.forceTables_eq
#assert_axioms Shor.Tree.peakNeedF_eq
#assert_axioms Shor.Tree.widthCodeF_eq
#assert_axioms Shor.Tree.orderFindingPeakUL_tree_eq
#assert_axioms Shor.QubitCount.treeReferenceBalancedPeakIs_of
-- The remaining names the verifier reads an axiom report for (`CHECK_OBLIGATIONS`); `TreePolicyCheck` asserts them
-- at the shipped submission, this asserts the generic theorems they instantiate.
#assert_axioms Shor.Tree.lowerSignedPhaseProduct_preserves_clean
#assert_axioms Shor.Tree.submission_correct
#assert_axioms Shor.Tree.lowerCSignedPhaseProduct_preserves_clean
#assert_axioms Shor.Tree.csubmission_correct
#assert_axioms Shor.Tree.stepLayout_spec
-- What a tree's `hybrid` block cites (`Extensions/HRSHybrid/Block.lean`, `TreeProofs`): the lowerer instance and
-- its facts at a tree, and the whole-circuit theorems of the balanced and stacked providers, stated for any lowerer.
#assert_axioms Shor.PhaseProductLowerer.ofTree_angleFree
#assert_axioms Shor.PhaseProductLowerer.treeFacts
#assert_axioms Shor.PhaseProductLowerer.ofTreeFacts
#assert_axioms Shor.ShorTreeSubmission.policy_admissible
#assert_axioms Hybrid.balancedMeasured2048_of
#assert_axioms Hybrid.balancedCoherent2048_of
#assert_axioms Hybrid.cmpStackedMeasured2048_of
#assert_axioms Hybrid.cmpStackedCoherent2048_of
