import ForShor.Emit.Tests.Core
import ForShor.Emit.Tests.Qft
import ForShor.Emit.Tests.ShorGate
import ForShor.Emit.Tests.ShorCircuit
import ForShor.Emit.Tests.Genericity
import ForShor.Emit.Tests.TopChunk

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
-/
