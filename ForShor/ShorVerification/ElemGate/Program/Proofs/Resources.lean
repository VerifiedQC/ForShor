import ForShor.ShorVerification.ElemGate.Program.Statement

/-!
# Lemmas on resources

`Resources.gates` is additive, and `ElemGate.resources` counts the same gates as `ElemGate.gateCount`.
-/

namespace Shor

theorem Resources.gates_add (a b : Resources) : (a + b).gates = a.gates + b.gates := by
  change (a.toffoli + b.toffoli) + (a.cnot + b.cnot) + (a.h + b.h) + (a.x + b.x) + (a.rotation + b.rotation) = _
  simp only [Resources.gates]
  omega

/-- The gates counted by `ElemGate.resources` are those counted by `ElemGate.gateCount`. -/
theorem ElemGate.gates_resources : ∀ E : ElemGate, E.resources.gates = E.gateCount
  | .id | .H _ | .X _ | .Phase _ _ | .CNOT _ _ | .Toffoli _ _ _ | .SWAP _ _ => rfl
  | .seq U V => by
    rw [ElemGate.resources, Resources.gates_add, gates_resources U, gates_resources V]; rfl
  | .adj U => gates_resources U

theorem Prog.resources_gate (E : ElemGate) : (Prog.gate E).resources = E.resources := rfl

end Shor
