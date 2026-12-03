import ForShor.ShorVerification.Implementation.Lowerer.Instances
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Workspace
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Dynamic

/-!
# The order-finding circuit through an abstract phase-product lowerer

What the ported Shor layer gives without the number-theoretic half of
`Shor/Proofs/Correctness.lean`: under the readiness package
`LoweredShorReady qs L …`, the order-finding circuit has the workspace `L`'s
lowering needs (`LoweredShorReady.workspace`), that workspace is clean on the
input ket (`LoweredShorReady.workspace_clean`), and therefore the lowered
circuit acts on the input ket exactly as the order-finding circuit does.

The success-probability statement (`PhaseProductLowerer.ShorCorrectApproxLowered`)
is stated in `Statement.lean` and proved in `Correctness.lean`
(`PhaseProductLowerer.Shor_correct_approx_lowered`).
-/

namespace Shor

namespace PhaseProductLowerer

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  {L : PhaseProductLowerer} {η : ℝ} {a N : ℕ} {x y work scratch : ExtReg} {flag : ℕ}
  {b0 : qs.Basis}

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
/-- The order-finding circuit of a readiness package has the workspace its
lowering through `L` needs. -/
theorem LoweredShorReady.circuit_workspace
    (h : LoweredShorReady qs L η a N x y work scratch flag b0) :
    L.GateWorkspaceOK h.circuit :=
  h.workspace

/-- **The lowered order-finding circuit is the order-finding circuit**, on the
input ket of a readiness package, for every phase-product lowerer whose policy
is admissible. -/
theorem LoweredShorReady.evalL_lowerGate_circuit (hP : L.policy.Admissible)
    (h : LoweredShorReady qs L η a N x y work scratch flag b0)
    (hws : L.GateWorkspaceOK h.circuit) :
    LowerGateClass.evalL (qs := qs) (L.lowerGate h.circuit hws) (qs.ket b0)
      = qs.eval h.circuit (qs.ket b0) :=
  lowerGate_correctness qs L hP h.circuit hws (qs.ket b0) (h.workspace_clean hP)

end PhaseProductLowerer

namespace Tree

open PhaseProductLowerer

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  {η : ℝ} {a N : ℕ} {x y work scratch : ExtReg} {flag : ℕ} {b0 : qs.Basis}

/-- The order-finding circuit, with every phase product lowered through the
tree `t`, acts on the input ket exactly as the order-finding circuit does. -/
theorem orderFinding_lowerGate_correct (P : ShorLoweringPolicy) (hP : P.Admissible)
    (t : ShorLoweringTree)
    (h : PhaseProductLowerer.LoweredShorReady qs (ofTree P t) η a N x y work scratch flag b0)
    (hws : GateWorkspaceOK P t h.circuit) :
    LowerGateClass.evalL (qs := qs) (lowerGate P t h.circuit hws) (qs.ket b0)
      = qs.eval h.circuit (qs.ket b0) :=
  PhaseProductLowerer.LoweredShorReady.evalL_lowerGate_circuit (L := ofTree P t) hP h hws

/-- The same at a tree submission. -/
theorem submission_orderFinding_lowerGate_correct (s : ShorTreeSubmission)
    (h : PhaseProductLowerer.LoweredShorReady qs (ofTree s.policy s.tree) η a N x y work scratch flag b0)
    (hws : GateWorkspaceOK s.policy s.tree h.circuit) :
    LowerGateClass.evalL (qs := qs) (lowerGate s.policy s.tree h.circuit hws) (qs.ket b0)
      = qs.eval h.circuit (qs.ket b0) :=
  orderFinding_lowerGate_correct s.policy s.policy_admissible s.tree h hws

end Tree

end Shor
