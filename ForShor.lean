-- This module serves as the root of the `ForShor` library.
-- Only the modules that are not already in another root's transitive closure
-- are listed; each line says what it roots.
import ForShor.ShorVerification.Implementation.Shor.Main                 -- correctness and gate-count theorems
import ForShor.ShorVerification.Implementation.QFT.Main
import ForShor.ShorVerification.Implementation.Compiler.Main
import ForShor.ShorVerification.Implementation.ModularExponentiation.Main
import ForShor.ShorVerification.Implementation.QubitCount.Main           -- qubit-count formula
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Main  -- three-register phase product: correctness, gate count, qubit count
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Witness.RecursionWitness  -- its non-vacuity witness
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Witness.ExactFault          -- and its width fault witness
import ForShor.ShorVerification.Framework.Policy                         -- policy submissions
import ForShor.ShorVerification.Submission.TreeCorrect                   -- tree submissions: correctness and the order-finding certificate for every tree
import ForShor.ShorVerification.Submission.TreeCorrectSemiclassical       -- tree submissions: the semiclassical-readout certificate for every tree
import ForShor.ShorVerification.Submission.TreeCorrectBalanced           -- tree submissions: the balanced certificates (the circuits the full board prices)
import ForShor.ShorVerification.Submission.ForestCorrect                 -- a tree per call site (forest): the same certificate
import ForShor.ShorVerification.Implementation.Lowerer.Audit             -- the abstract phase-product lowerer and its policy and tree instances: axiom report
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreeQubitsFast  -- tree submissions: proved live peak of the lowered phase product
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreeFullQubits  -- tree submissions: proved live peak of the balanced order-finding circuit
import ForShor.ShorVerification.Framework.Gatecount.PolicyModel          -- the model a policy is priced under (its negation method)
import ForShor.ShorVerification.Framework.CmaBound                       -- constant-multiply-accumulate phase leaf: rounding bound
import ForShor.ShorVerification.Framework.PhaseLeafQubits                -- the signed-product phase leaf: qubits, charge, T closed forms
import ForShor.ShorVerification.Implementation.QubitCount.LeafPeakGrid  -- the order-finding peak with the leaf charge, against the pricer on a grid
import ForShor.ShorVerification.Framework.Semantics.MSemanticsTests      -- measurement language MGate: syntax, record semantics, basic laws
import ForShor.ShorVerification.Implementation.Readout.Proofs.DeferredTests  -- semiclassical readout: one-round identity, deferred measurement
import ForShor.ShorVerification.Implementation.Readout.Tests  -- semiclassical readout: semiclassical_eq_iqft (equals the inverse-QFT readout)
import ForShor.ShorVerification.Implementation.Readout.Proofs.ApproxTests  -- semiclassical readout: approximate-gate bound (ℓ¹ ≤ 2 Σ (ε_j + ρ_j), i.e. TV ≤ Σ (ε_j + ρ_j))
import ForShor.ShorVerification.Implementation.Readout.ShorTests  -- semiclassical order finding with the real multiplier: success ≥ κ/(2 log(log₂ N + 1)) at shorPrecision; qubit support; global-phase-tolerant rotation errors
import ForShor.ShorVerification.Implementation.Readout.CostTests  -- semiclassical readout: exact counts (2m H, m measurements, m ffPhase, m-1 nontrivial), qubit formula without x / QFT term, saving ≥ xW - 1
import ForShor.ShorVerification.Implementation.Readout.LoweringTests  -- semiclassical readout: lowering to MLowGate (lowerM_eval), proved peak of the lowered real circuit = orderFindingQubitsSC (direct, balanced, every-site split), lowered qubits vs syntactic support
import ForShor.ShorVerification.Model.Standard.SemiclassicalLoweredModel  -- semiclassical readout: the LOWERED program (lowerM) is clean on every branch (semiclassical_clean), evaluates as the program, and succeeds with prob. >= κ/(2 log(log₂ N + 1)) at shorPrecision; model non-vacuity
import ForShor.ShorVerification.Model.Standard.SemiclassicalMainModel  -- semiclassical readout: success of the BALANCED / every-site-split lowerings (Implementation/Readout/BalancedShor.lean); success AND proved peak conjoined on one lowered circuit at the reference layout (plain, balanced, U)
import ForShor.ShorVerification.Implementation.Readout.GhostFreeTests  -- semiclassical readout WITHOUT the ghost exponent register: success = model-independent successMass, success theorems (high-level, ρ variants, lowered, balanced, U) with no x in any hypothesis
import ForShor.ShorVerification.Implementation.Readout.LocalityTests  -- semiclassical readout: semantic locality, a program (Gate/MGate without idealCtrlModMul) cannot depend on a qubit it never names; ideal (closed form), real and lowered circuits: record probabilities and success unchanged by flipping unnamed qubits; negative sanity
import ForShor.ShorVerification.Model.Standard.SemiclassicalLocalityModel  -- semiclassical readout locality at Model.qs: flipping every exponent qubit but the control leaves the real, lowered and ideal record distributions unchanged; lowered success >= κ/(2 log(log₂ N + 1)) from that nonzero ket
import ForShor.ShorVerification.Model.Standard.SemiclassicalGhostFreeModel  -- semiclassical readout without x: pure successMass_ge; success AND peak on one lowered circuit at the reference layout, no exponent register in the statement
import ForShor.ShorVerification.Implementation.Readout.LocalityReserve  -- semiclassical locality: exact support (qubits the ket laws read or write); unused reserve qubits are spectators of the real circuit
import ForShor.ShorVerification.Implementation.Readout.LocalityIdeal  -- semiclassical locality: ideal readout spectator law on span of kets with data < N (subsumes the data=1, control=0 theorem)
import ForShor.ShorVerification.Implementation.Readout.LocalityIdealTests  -- semiclassical locality on the ideal multiplier's domain: concrete checks and negative sanity
import ForShor.ShorVerification.Model.Standard.SemiclassicalLocalityIdealModel  -- Model.qs instances: unused reserves, non-degenerate ideal witnesses
import ForShor.ShorVerification.Implementation.Readout.LocalityInfinite  -- semiclassical locality: infinitely many differences outside the named qubits (block-matrix normal form)
import ForShor.ShorVerification.Implementation.Readout.LocalityInfiniteSuperpose  -- superpositions with infinite agreement
import ForShor.ShorVerification.Implementation.Readout.LocalityInfiniteTests  -- semiclassical locality for infinitely many differing qubits: concrete checks and negative sanity
import ForShor.ShorVerification.Model.Standard.SemiclassicalLocalityInfiniteModel  -- Model.qs instances: infinite patterns outside the named qubits
import ForShor.ShorVerification.Implementation.Readout.LowLocality  -- low-gate locality: lowered semiclassical circuit, adjoints, record independence
import ForShor.ShorVerification.Implementation.Readout.LowLocalityNamed  -- lowered footprint named by registers (semiclassicalQubits)
import ForShor.ShorVerification.Implementation.Readout.LowLocalityBalanced  -- balanced and U lowerings: footprint and locality; Valid derived from workspace conditions
import ForShor.ShorVerification.Implementation.Readout.LowLocalityTests  -- low-gate locality: adjoint nodes, footprints, negative sanity
import ForShor.ShorVerification.Model.Standard.SemiclassicalLowLocalityModel  -- Model.qs instances: exponent tail outside the lowered footprint; default-rule U instance without hf
import ForShor.ShorVerification.Implementation.Readout.LocalityDirty  -- lowered blocks on dirty reserves: closed forms, no-table faithfulness, proved negatives (dirty comparator unit qubit, lowered QFT pool qubit)
import ForShor.ShorVerification.Model.Standard.SemiclassicalDirtyModel  -- Model.qs instances of the dirty-reserve results
import ForShor.ShorVerification.Implementation.Readout.LocalityTight  -- exact support: refined set (one proved over-count removed), read theorems for named reserve sub-gates and whole Steps 3 and 4, toy record change
import ForShor.ShorVerification.Model.Standard.SemiclassicalLocalityTightModel  -- Model.qs instances of the refined-set and read results
import ForShor.ShorVerification.Implementation.PhaseProduct.Statement                  -- policy reserve model
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.PolicyWorkspace
import ForShor.ShorVerification.Submission.Decide                        -- submission surface
import ForShor.ShorVerification.Submission.Score
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Math.Table_Generation  -- table generator and its correctness proof
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.PolicyNumerals       -- peaks of the sister-repository policies, both negation methods (scan rule)
import ForShor.ShorVerification.Submission.Policies.All                  -- the twelve sister-repository policies as Lean
import ForShor.ShorVerification.Submission.Policies.Board.All           -- the six PhaseTripleProduct board policies
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Peak.BoardNumerals  -- and their single-product peaks, both methods
import ForShor.ShorVerification.Submission.Policies.BoardPP.All     -- the nine PhaseProduct board policies
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.PolicyNumeralsBoard  -- and their order-finding peaks (scan rule)
import ForShor.ShorVerification.Framework.OverflowMode                   -- the overflow-mode selector (`submittedOverflow`: grow | shave)
import ForShor.ShorVerification.Implementation.Lowerer.AF                -- ancilla-free (shaved) phase products: node program, plans, lowerer statements
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.Statement  -- ancilla-free phase triple product: circuit and statements
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.PrimOnly  -- live peak of primitive-only gates (moved from hybrid/integration/PeakLemma)
import ForShor.Shared.PhaseProduct.Physical.Adder                        -- bit-level Cuccaro adder facts (moved from hybrid/shared, Mathlib-only)
import ForShor.ShorVerification.Implementation.Lowerer.AFOptions          -- ancilla-free node options (U-4 tap merging, CNOT controlled taps) and their lowerer
import ForShor.ShorVerification.Implementation.AF.Census                  -- ancilla-free structural census (thm:census, lem:belowNaive statements)
import ForShor.ShorVerification.Submission.Policies.AfPp2048             -- AF-tuned PhaseProduct reference policy (kernel: C1-C4, ladders, shaves at 2048, census below naive)
import ForShor.ShorVerification.Submission.Policies.AfPtp2048            -- AF-tuned small-shift PhaseTripleProduct reference policy (kernel: PTP contract, ladder)
import ForShor.Lowering.Tree
import ForShor.Lowering.Construct.Adders
import ForShor.Lowering.Construct.AddersNonVacuity
import ForShor.Lowering.Construct.AddersProofs
import ForShor.Lowering.Construct.Basic
import ForShor.Lowering.Construct.DirtyToffoli
import ForShor.Lowering.Construct.DirtyToffoliNonVacuity
import ForShor.Lowering.Construct.DirtyToffoliProofs
import ForShor.Lowering.Construct.GidneyIncrement
import ForShor.Lowering.Construct.GidneyIncrementNonVacuity
import ForShor.Lowering.Construct.GidneyIncrementProofs
import ForShor.Lowering.Construct.LeafForm
import ForShor.Lowering.Construct.LeafFormHwpNonVacuity
import ForShor.Lowering.Construct.LeafFormHwpProofs
import ForShor.Lowering.Construct.LeafFormKickNonVacuity
import ForShor.Lowering.Construct.LeafFormKickProofs
import ForShor.Lowering.Construct.LeafFormStatements
import ForShor.Lowering.Construct.LoadFree
import ForShor.Lowering.Construct.LoadFreeMeasured
import ForShor.Lowering.Construct.Lookup
import ForShor.Lowering.Construct.LookupNegControl
import ForShor.Lowering.Construct.LookupSplit
import ForShor.Lowering.Construct.MeasuredX
import ForShor.Lowering.Construct.Synthesis
import ForShor.Lowering.Construct.SynthesisControlNV
import ForShor.Lowering.Construct.SynthesisNonVacuity
import ForShor.Lowering.Construct.SynthesisProofs
import ForShor.Lowering.Construct.SynthesisSites
import ForShor.Lowering.Construct.SynthesisStatements
import ForShor.Lowering.Construct.TakahashiDirty
import ForShor.Lowering.Tree.B3Partition
import ForShor.Lowering.Tree.B3NonVacuity
import ForShor.Lowering.Tree.Windowed.Closed
import ForShor.Lowering.Tree.Windowed.NonVacuity
import ForShor.Lowering.Tree.Windowed.RecoveryN
import ForShor.Lowering.Tree.Windowed.RecoveryNNonVacuity
import ForShor.Lowering.Tree.Windowed.RecoverySchedule
import ForShor.Lowering.Tree.Windowed.RecoveryScheduleNonVacuity
import ForShor.Lowering.Tree.Width
import ForShor.Lowering.Tree.WidthPeak
import ForShor.Lowering.Tree.WidthNonVacuity
import ForShor.Lowering.Tree.Nodes.CtrlPhaseFix
import ForShor.Lowering.Tree.Nodes.HwpMeasured
import ForShor.Lowering.Tree.Nodes.ToffoliVariant
import ForShor.Lowering.Tree.Nodes.ToffoliSound
import ForShor.Lowering.Tree.Nodes.DirtyAdderCensus
import ForShor.Lowering.Tree.Nodes.NonVacuity.CtrlPhaseFix
import ForShor.Lowering.Tree.Nodes.NonVacuity.HwpMeasured
import ForShor.Lowering.Tree.Nodes.NonVacuity.ToffoliVariant
import ForShor.Lowering.Tree.Nodes.NonVacuity.ToffoliSound
import ForShor.Lowering.Tree.Nodes.NonVacuity.DirtyAdderCensus
import ForShor.Lowering.Tree.NonVacuity.Nodes
import ForShor.Lowering.Tree.Windowed.Catalog
import ForShor.Lowering.Tree.Windowed.Lookup
import ForShor.Lowering.Tree.Windowed.UserSite
import ForShor.Lowering.Tree.RotationDirect
import ForShor.Lowering.Tree.ModMulInPlace
import ForShor.Lowering.Tree.Nodes
import ForShor.Lowering.Tree.RectToomCook
import ForShor.Lowering.Tree.PTPHwpLeaf
import ForShor.Lowering.Tree.TapMerge
import ForShor.Lowering.Tree.NonVacuity.RectToomCook
import ForShor.Lowering.Tree.NonVacuity.PTPHwpLeaf
import ForShor.Lowering.Tree.NonVacuity.TapMerge
