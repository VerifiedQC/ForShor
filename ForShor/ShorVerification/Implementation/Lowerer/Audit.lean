import ForShor.ShorVerification.Implementation.Lowerer.Statement
import ForShor.ShorVerification.Implementation.Lowerer.QFT
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Instances
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Main
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Correctness
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Main
import ForShor.ShorVerification.Implementation.Lowerer.Forest
import ForShor.ShorVerification.Implementation.Lowerer.Facts
import ForShor.ShorVerification.Implementation.Lowerer.Balanced
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Reference
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreeFullQubits
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Balanced
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Peak
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.BandBridges
import ForShor.ShorVerification.Implementation.Lowerer.Reference.BalancedFits
import ForShor.ShorVerification.Implementation.Lowerer.AngleFree
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.BalancedFitsL

/-!
# Axiom audit for the abstract-lowerer chain

Each line prints the axioms its theorem depends on. The expected output is
`propext`, `Classical.choice`, `Quot.sound` and nothing else.
-/

open Shor

-- Step 1: the interface and its two instances
#print axioms PhaseProductLowerer.ofPolicy
#print axioms PhaseProductLowerer.ofTree
#print axioms PhaseProductLowerer.lowerSignedPhaseProd_correct
#print axioms PhaseProductLowerer.lowerCSignedPhaseProd_correct

-- Step 3: the QFT
#print axioms PhaseProductLowerer.evalL_lowerQFT
#print axioms PhaseProductLowerer.lowerQFT_correct

-- Step 2: the compiler
#print axioms PhaseProductLowerer.lowerGate_correctness
#print axioms PhaseProductLowerer.lowerGate_correct
#print axioms PhaseProductLowerer.lowerGate_congr

-- Step 5: the instances
#print axioms PhaseProductLowerer.ofPolicy_gateWorkspaceOK_iff
#print axioms PhaseProductLowerer.ofPolicy_lowerGate
#print axioms PhaseProductLowerer.ofPolicy_gateWorkspaceCleanState_iff
#print axioms Tree.lowerGate_correct
#print axioms Tree.submission_lowerGate_correct
#print axioms Tree.evalL_lowerQFT

-- Step 4: the Shor layer
#print axioms PhaseProductLowerer.gateWorkspaceOK_H_reg
#print axioms PhaseProductLowerer.gateWorkspaceOK_orderFindingApprox
#print axioms PhaseProductLowerer.LoweredShorReady.workspace
#print axioms PhaseProductLowerer.lowered_orderFindingApprox_ready_and_full_clean
#print axioms PhaseProductLowerer.gateWorkspaceCleanState_orderFindingApprox
#print axioms PhaseProductLowerer.LoweredShorReady.workspace_clean
#print axioms PhaseProductLowerer.LoweredShorReady.evalL_lowerGate_circuit
#print axioms Tree.orderFinding_lowerGate_correct
#print axioms Tree.submission_orderFinding_lowerGate_correct

-- The success probability over the lowerer
#print axioms PhaseProductLowerer.orderFindingApproxLow_probability_eq
#print axioms PhaseProductLowerer.Shor_correct_approx_lowered_of_modExp_bound
#print axioms PhaseProductLowerer.Shor_correct_approx_lowered_uniform
#print axioms PhaseProductLowerer.Shor_correct_approx_lowered
#print axioms PhaseProductLowerer.Shor_end_to_end_factoring_approx_lowered

-- The reference program over the lowerer
#print axioms PhaseProductLowerer.Reference.reference_shorWorkspaceLargeEnough
#print axioms PhaseProductLowerer.Reference.reference_ready
#print axioms PhaseProductLowerer.Reference.programOf_success
#print axioms PhaseProductLowerer.Reference.referenceProgramAt_success
#print axioms PhaseProductLowerer.Reference.allocateReferenceLayout_ofPolicy

-- The forest instance: a tree per call site, keyed on the operand widths
#print axioms PhaseProductLowerer.ofForest
#print axioms PhaseProductLowerer.ofForest_const
#print axioms PhaseProductLowerer.ofForest_bands_eq_ofPolicy
#print axioms PhaseProductLowerer.ofForest_congr
#print axioms PhaseProductLowerer.ofForest_lowerSignedPhaseProd
#print axioms PhaseProductLowerer.ofForest_lowerCSignedPhaseProd
#print axioms PhaseProductLowerer.ofForest_workspaceOK_iff
#print axioms PhaseProductLowerer.ofForest_cWorkspaceOK_iff

-- What a consumer reads from a lowerer: footprint and peak facts (`Facts.lean`)
#print axioms PhaseProductLowerer.ofPolicy_footprint
#print axioms PhaseProductLowerer.Footprint.used
#print axioms PhaseProductLowerer.Footprint.cused
#print axioms PhaseProductLowerer.ofPolicy_walk
#print axioms PhaseProductLowerer.ofPolicy_cwalk
#print axioms PhaseProductLowerer.ofPolicyFacts
#print axioms PhaseProductLowerer.ofTree_walk
#print axioms PhaseProductLowerer.ofTreeFacts
#print axioms PhaseProductLowerer.treeObligations
#print axioms PhaseProductLowerer.treeFacts
#print axioms Tree.cSignedPhaseProductPeak
#print axioms PhaseProductLowerer.bands_obligations

-- The balanced split through a lowerer (`Balanced.lean`)
#print axioms PhaseProductLowerer.Balanced.balance_ok
#print axioms PhaseProductLowerer.Balanced.balance_correct
#print axioms PhaseProductLowerer.Balanced.lowerGate_balance_correctness
#print axioms PhaseProductLowerer.Balanced.balance_ofPolicy

-- The semiclassical readout through a lowerer (`Readout/`)
#print axioms PhaseProductLowerer.lowerM_eval
#print axioms PhaseProductLowerer.ofPolicy_lowerM
#print axioms PhaseProductLowerer.ofPolicy_mWorkspaceCleanState_iff
#print axioms PhaseProductLowerer.semiclassical_lowerM_eval
#print axioms PhaseProductLowerer.Reference.referenceSemiclassicalLow_success

-- The qubit walk through a lowerer (`QubitCount/Proofs/Lowerer*.lean`)
#print axioms QubitCount.qftPeak_claimL
#print axioms QubitCount.lower_walkL
#print axioms QubitCount.orderFindingPeakL
#print axioms QubitCount.referencePeakL
#print axioms QubitCount.treeReferencePeak
#print axioms QubitCount.orderFindingPeakBalancedL
#print axioms QubitCount.referencePeakBalancedL
#print axioms QubitCount.treeReferencePeakBalanced
#print axioms QubitCount.treeReferenceBalancedPeakIs_of

-- The balanced programs through a lowerer
#print axioms PhaseProductLowerer.Reference.balancedProgramAt_success
#print axioms PhaseProductLowerer.Reference.referenceSemiclassicalLowBalanced_success

-- The semiclassical peak through a lowerer (`Readout/Peak.lean`)
#print axioms PhaseProductLowerer.lowerM_eq_lowerMWith
#print axioms PhaseProductLowerer.lowerMBalanced_eq_lowerMWith
#print axioms PhaseProductLowerer.lowersAs_direct
#print axioms PhaseProductLowerer.lowersAs_balanced
#print axioms PhaseProductLowerer.round_fact
#print axioms PhaseProductLowerer.readoutRounds_fact
#print axioms PhaseProductLowerer.initY1_factSCL
#print axioms PhaseProductLowerer.circuit_fact
#print axioms PhaseProductLowerer.semiclassical_peak_eq
#print axioms PhaseProductLowerer.semiclassical_peak_eq_balanced
#print axioms PhaseProductLowerer.semiclassical_peak_eq_U
#print axioms PhaseProductLowerer.ofPolicy_semiclassical_peak_eq
#print axioms QubitCount.orderFindingPeakSCWith_eq_U

-- The band policy's budgets are the lowerer's (`QubitCount/Proofs/BandBridges.lean`)
#print axioms QubitCount.Rec.sitePeak_eq_sitePeakOf
#print axioms QubitCount.Rec.sitePeak_ofPolicy
#print axioms QubitCount.Rec.orderFindingPeakUL_ofPolicy
#print axioms QubitCount.Rec.orderFindingPeakL_ofPolicy
#print axioms QubitCount.Rec.orderFindingPeakBalancedL_ofPolicy
#print axioms QubitCount.orderFindingPeakSCWith_ofPolicy
#print axioms QubitCount.orderFindingPeakSCWith_balanced_ofPolicy
#print axioms QubitCount.Rec.orderFindingPeakUSCL_ofPolicy
#print axioms PhaseProductLowerer.ofPolicy_lowerMBalanced
#print axioms PhaseProductLowerer.ofPolicy_semiclassical_peak_eq_balanced

-- The sites whose plans fit, through a lowerer (`Reference/BalancedFits.lean`, `QubitCount/Proofs/BalancedFitsL.lean`)
#print axioms PhaseProductLowerer.Balanced.siteFits_ofPolicy_iff
#print axioms PhaseProductLowerer.Balanced.fits_ofPolicy_iff
#print axioms PhaseProductLowerer.Balanced.balanceU_eq
#print axioms PhaseProductLowerer.Balanced.balanceU_ok
#print axioms PhaseProductLowerer.Balanced.lowerGate_balanceU
#print axioms PhaseProductLowerer.Balanced.fitsB_of_planNeed
#print axioms PhaseProductLowerer.Balanced.siteFits_of_siteNeed
#print axioms PhaseProductLowerer.Balanced.fits_orderFindingApprox
#print axioms PhaseProductLowerer.Balanced.coreFits_of_reserve
#print axioms PhaseProductLowerer.Balanced.reference_fitsL
#print axioms PhaseProductLowerer.Balanced.reference_fitsL_ofPolicy
#print axioms QubitCount.siteFitsL_at
#print axioms QubitCount.coreFitsL_sites
#print axioms QubitCount.coreFitsL_of_fits_core
#print axioms QubitCount.coreFitsL_of_fits
#print axioms QubitCount.reference_coreFitsL
#print axioms QubitCount.reference_sitesL
#print axioms QubitCount.orderFindingPeakWithL_eq_U_of_sites
#print axioms QubitCount.orderFindingPeakSCWith_eq_U_of_sites

-- The shape of a lowered phase product does not depend on its angle (`AngleFree.lean`)
#print axioms AngleFree.eraseAngles_naiveSigned
#print axioms AngleFree.eraseAngles_naiveCSigned
#print axioms AngleFree.eraseAngles_policy_lowerSignedPhaseProd
#print axioms AngleFree.eraseAngles_policy_lowerCSignedPhaseProd
#print axioms AngleFree.eraseAngles_tree_signedPlanOf
#print axioms AngleFree.eraseAngles_tree_cSignedPlanOf
#print axioms PhaseProductLowerer.ofPolicy_angleFree
#print axioms PhaseProductLowerer.ofTree_angleFree
#print axioms PhaseProductLowerer.ofForest_angleFree
#print axioms PhaseProductLowerer.ofPolicy_angleFree_lowerSignedPhaseProd
