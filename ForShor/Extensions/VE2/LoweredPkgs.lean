/-
Provenance (VE-2 Q1, lane VE-Q1, D8; by hand). The five approved native component packages, together.
-/
import ForShor.Extensions.VE2.LoweredWinInterior
import ForShor.Extensions.VE2.NativeLookup
import ForShor.Extensions.VE2.NativeU3
import ForShor.Extensions.VE2.NativeErase
import ForShor.Extensions.VE2.NativeQFT
import ForShor.Extensions.VE2.NativeU4

/-! # All five native component statements, from the approved proofs (no package hypotheses) -/

namespace Shor.VE2.Native

theorem packages (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    [MeasureClass qs] :
    NativeLookupKet qs ∧ NativeU3Ket qs ∧ NativeEraseBlock qs ∧ NativeQFTGrad qs ∧ NativeU4Spec qs :=
  ⟨sf_C3 qs, sf_NativeU3Ket qs, nativeEraseBlock_proof qs, nativeQFTGrad_proof qs, sf_NativeU4Spec qs⟩

end Shor.VE2.Native
