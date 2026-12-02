import ForShor
import ForShor.ShorVerification.Submission.Audit
import ForShor.ShorVerification.Submission.CorrectSemiclassicalEmit
import ForShor.ShorVerification.Model.Standard.SemiclassicalSubmissionModel
import ForShor.Extensions.HRSHybrid.DriverProofs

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

-- The approximate-QFT driver (`Framework/AqftDriver.lean`, `Submission/README.md`), vendored from the hybrid with
-- its proofs (`Extensions/HRSHybrid/DriverProofs.lean`). Reference core: error, measured and coherent runs, and the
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
