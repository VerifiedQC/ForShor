/-
Provenance (VE-2, V0 window decomposition (d): approximation layer statements; by hand). Used by the assembly of
`Setup.WinCoherentClaim` from VE-P21 (Step4Swap), VE-P22 (QroamConj), VE-P23 (Relabel), VE-P18 (pgQFT bounds) and
VE-P9 (phase sites).
-/
import ForShor.Extensions.VE2.Relabel
import ForShor.Extensions.VE2.U4Circuit

/-!
# Window assembly: the remaining lemmas (VE-P24 targets)

* `DiagOnSpanClaim` (C1): a diagonal phase map within `η` turns of `T` on every ket is within `2πη` (operator norm)
  of any linear map that is exactly `e^{2πi T}` on the kets of a predicate `P`, on the span of those kets. This is
  VE-P9's `DiagNormClaim` restricted to a span.
* `MiddleActsOffClaim` (C2): the exact middle of `chainG` (everything strictly between the two `LKJ`s) acts off the
  junk, the address and the lookup ancillas, and is diagonal on `Lj`. This is the hypothesis of VE-P22 for the
  middle, given the U4 instance's layout.
-/

open Shor Shor.W1 Shor.VE2.Leaf

namespace Shor.VE2

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- **C1.** -/
def DiagOnSpanClaim : Prop :=
  ∀ (U : DiagPhase qs) (T : qs.Basis → ℚ) (η : ℚ) (P : qs.Basis → Prop) (V : qs.State →ₗ[ℂ] qs.State),
    (∀ b, P b → distZ (U.turn b - T b) ≤ η) →
    (∀ b, P b → V (qs.ket b) = Complex.exp (2 * Real.pi * Complex.I * ((T b : ℝ) : ℂ)) • qs.ket b) →
    ∀ ψ ∈ Submodule.span ℂ {φ | ∃ b, P b ∧ φ = qs.ket b},
      ‖U.op ψ - V ψ‖ ≤ 2 * Real.pi * (η : ℝ) * ‖ψ‖

end Shor.VE2

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η)

/-- The exact middle of `chainG` (between the two joint lookups). -/
def middleG : Gate :=
  let Rw := revGate s.w.env.work.active
  let Rd := revGate (s.w.env.data.grow 1).active
  (Rw ;; s.w.U1g ;; Rw) ;; (Rw ;; s.w.GQ1) ;;
    (Gate.QFT s.w.env.circuit_workspace.step2Workspace.zExt ;; Rd) ;;
    (Rd ;; Gate.PhaseProdUsing ((2 * (s.w.env.N : ℚ)) /
        (2 : ℚ) ^ (regSize s.w.env.work.active + regSize (s.w.env.data.grow 1).active))
      s.w.env.work.active (s.w.env.data.grow 1).active s.w.env.circuit_workspace.step2Workspace ;; Rd) ;;
    (Rd ;; IQFT s.w.env.circuit_workspace.step2Workspace.zExt) ;; s.w.G3 ;; s.sU4 ;;
    (Gate.adj s.w.GQ1 ;; Rw) ;; (Rw ;; s.w.U5g ;; Rw)

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [MeasureClass qs]

/-- **C2.** -/
def MiddleActsOffClaim : Prop :=
  ∀ (_u : U4Inst s),
    MapActsOff qs (Frame.evalL (qs := qs) s.middleG) (s.junkQ ++ s.w.A.qubits ++ s.w.anc.qubits) ∧
    ∀ q ∈ s.w.Lj.qubits, ∀ (o : ℕ) (φ : qs.State),
      MeasureClass.measProj (qubitReg q) o (qs.eval s.middleG φ) =
        qs.eval s.middleG (MeasureClass.measProj (qubitReg q) o φ)

end Shor.VE2.Setup
