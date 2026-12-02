import Primitive

namespace StreamedComparator.ForShor

open Shor
open PhaseProduct.Physical

def lowerPhaseGate : PhaseProduct.Physical.Gate Nat → LowGate
  | .x t => .X t
  | .cx a t => .CNOT a t
  | .ccx a b t => .Toffoli a b t
  | .phase t θ => .Phase t θ

/-- Exact lowering in the common pi-unit phase convention. The separate
phase-free translator remains the entry point for arithmetic circuits. -/
def lowerPhased : Circuit Nat → LowGate
  | [] => .id
  | g :: p => lowerPhaseGate g ;; lowerPhased p

private theorem phase_add (x y : ℚ) :
    PhaseProduct.phase 1 (x+y) = PhaseProduct.phase 1 x * PhaseProduct.phase 1 y := by
  unfold PhaseProduct.phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_zero : PhaseProduct.phase 1 0 = 1 := by simp [PhaseProduct.phase]

private theorem phase_matches_angle (θ : Angle) :
    Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I) = PhaseProduct.phase 1 θ := by
  simp only [PhaseProduct.phase, Angle.toReal, Complex.ofReal_mul, Complex.ofReal_one, mul_one]
  congr 1
  ring

private theorem primitive_gate_phased (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (g : PhaseProduct.Physical.Gate Nat) (hv : g.Valid) (b : qs.Basis)
    (hl : lower [g] = some (lowerPhaseGate g ;; LowGate.id))
    (hz : g.angle (bits b) = 0) :
    ∃ out, bits out = g.step (bits b) ∧
      LowerGateClass.evalL (qs := qs) (lowerPhaseGate g) (qs.ket b) =
        PhaseProduct.phase 1 (g.angle (bits b)) • qs.ket out := by
  obtain ⟨out, hr, he⟩ := eval_lower_ket qs (p := [g]) (by simpa [Valid] using hv) hl b
  simp only [LowerGateClass.evalL_seq, LowerGateClass.evalL_id] at he
  refine ⟨out, (congrArg Prod.fst hr).symm, ?_⟩
  simpa only [hz, phase_zero, one_smul] using he

private theorem eval_phaseGate (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (g : PhaseProduct.Physical.Gate Nat) (hv : g.Valid) (b : qs.Basis) :
    ∃ out, bits out = g.step (bits b) ∧
      LowerGateClass.evalL (qs := qs) (lowerPhaseGate g) (qs.ket b) =
        PhaseProduct.phase 1 (g.angle (bits b)) • qs.ket out := by
  cases g with
  | x t => exact primitive_gate_phased qs _ hv b rfl rfl
  | cx a t => exact primitive_gate_phased qs _ hv b rfl rfl
  | ccx a c t => exact primitive_gate_phased qs _ hv b rfl rfl
  | phase t θ =>
    refine ⟨b, rfl, ?_⟩
    change LowerGateClass.evalL (qs := qs) (LowGate.Phase t θ) (qs.ket b) =
      PhaseProduct.phase 1 (if bits b t then θ else 0) • qs.ket b
    rw [LowerGateClass.evalL_Phase_ket]
    change (if bits b t then _ else _) = _
    cases bits b t <;> simp [phase_zero, phase_matches_angle]

/-- The exact complex phase and full output basis action of a literal circuit
are interpreted by ForShor's low-level evaluator. -/
theorem eval_lower_phased_ket (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    {p : Circuit Nat} (hv : Valid p) (b : qs.Basis) :
    ∃ out, bits out = (run p (bits b)).1 ∧
      LowerGateClass.evalL (qs := qs) (lowerPhased p) (qs.ket b) =
        PhaseProduct.phase 1 (run p (bits b)).2 • qs.ket out := by
  induction p generalizing b with
  | nil =>
    exact ⟨b, rfl, by simp [lowerPhased, LowerGateClass.evalL_id, phase_zero]⟩
  | cons g p ih =>
    obtain ⟨mid, hmid, hg⟩ := eval_phaseGate qs g (hv g (by simp)) b
    obtain ⟨out, hout, hp⟩ := ih (fun a ha => hv a (by simp [ha])) mid
    refine ⟨out, ?_, ?_⟩
    · simpa only [run_cons, ← hmid] using hout
    · simp only [lowerPhased, LowerGateClass.evalL_seq, hg, LowerGateClass.evalL_smul, hp,
        smul_smul, run_cons, ← hmid, phase_add]

theorem eval_lower_phased_ket_of_run (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    {p : Circuit Nat} (hv : Valid p) {b out : qs.Basis} {θ : ℚ}
    (h : run p (bits b) = (bits out, θ)) :
    LowerGateClass.evalL (qs := qs) (lowerPhased p) (qs.ket b) =
      PhaseProduct.phase 1 θ • qs.ket out := by
  obtain ⟨out', hb, he⟩ := eval_lower_phased_ket qs hv b
  rw [h] at hb he
  have h' : out' = out := RegEncoding.basis_ext _ _ (congrFun hb)
  simpa only [h'] using he

#print axioms eval_lower_phased_ket
#print axioms eval_lower_phased_ket_of_run

end StreamedComparator.ForShor
