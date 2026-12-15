import ForShor.Emit.Tests.Core
import ForShor.Emit.Tests.Qft
import ForShor.Emit.Tests.ShorGate
import ForShor.Emit.Tests.ShorCircuit
import ForShor.Emit.Tests.Genericity
import ForShor.Emit.Tests.TopChunk
import ForShor.Emit.Tests.Shave
import ForShor.Emit.Tests.ShavePTP
import ForShor.Emit.Tests.ShavePTPCensus
import ForShor.Emit.Tests.ShavePTPSym
import ForShor.Emit.Tests.ShavePTPBound
import ForShor.Emit.Tests.ShaveSym
import ForShor.Emit.Tests.ShaveShor
import ForShor.Emit.Tests.ShaveRecords
import ForShor.Emit.Tests.ShaveTreeShor
import ForShor.Emit.Tests.ShaveQuotient
import ForShor.Emit.Tests.ShaveQuotientDoc
import ForShor.Emit.Tests.ShaveRoute
import ForShor.Emit.Tests.ShaveTreeQuotient
import ForShor.Emit.Tests.ShaveQuotientRule
import ForShor.Emit.Tests.ShaveQuotientCircuit
import ForShor.Emit.Tests.ShaveQuotientLabels
import ForShor.Emit.Tests.ShaveQuotientKick
import ForShor.Emit.Tests.ShaveQuotientKickBoards
import ForShor.Emit.Tests.ShaveQuotientKickSteps
import ForShor.Emit.Tests.ShaveSignedProduct
import ForShor.Emit.Tests.ShaveQuotientCensusScope
import ForShor.Emit.Tests.ShaveTreeHybridKick

/-!
# Emitter acceptance tests

Small-`N` sanity checks for the JSON printer. These are acceptance tests, not
part of the verified core: nothing here is imported by
`Shor.Shor_correct`/`Shor.exists_shorGateCountBound`.

The suite is split by section into modules that Lake can build in parallel (audit item I-07);
this file is the `lean_lib EmitTests` root and imports them all. Declarations keep their names (`Shor.Emit.Tests.*`).

| module | sections |
|---|---|
| `Tests/Common.lean` | `smallLowering`, `smallPolicy`, `smallInst`, `k3Lowering`, `r2_6g_ops`, `r2_6g_pol`, `r2_6g_layout` (shared), and the imports |
| `Tests/Core.lean` | header checks 1-15, `PpBody`, `NaiveLeaf`, `PhaseProduct`, `NaiveCLeaf`, `CPhaseProduct` |
| `Tests/Qft.lean` | `Qft`, `TableOracle` |
| `Tests/ShorGate.lean` | `ShorGate` |
| `Tests/ShorCircuit.lean` | `ShorCircuit`, `StackSafeComparison` |
| `Tests/Genericity.lean` | `Genericity` |
| `Tests/TopChunk.lean` | `TopChunkReserve` |
| `Tests/ShaveShor.lean` | `ShaveShor`: the whole AF order-finding circuit (`shave_shor`) against `ReferenceAF.circuitOf` |
| `Tests/ShaveSym.lean` | `ShaveSym`: the symbolic `shave_ir` (bands, `shave_qft`, trees) against `AF.signedPlan`, `lowerQFT`, `AF.treeSignedPlan` and the census |
| `Tests/ShavePTP.lean` | `ShavePTP`: `shave_ptp_ir` against the weight-parametric `PTP.AF.lowerW`; the PTP board's AF clause |
| `Tests/ShaveTreeShor.lean` | `ShaveTreeShor`: the tree's full board (`treeFullDoc`, `shave_shor` / `shave_readout_round`) against the J5 tree circuits through `ofTreeShaved` |
| `Tests/ShaveRecords.lean` | `ShaveRecords`: the `.shave` documents' `bands` key and the tree record (`raw`) against the lowerers' bands and `TreeDoc.raw` |
| `Tests/Shave.lean` | `Shave`: `shave_ir` against `AF.signedPlan` and the census; the external-borrow canary |
-/
