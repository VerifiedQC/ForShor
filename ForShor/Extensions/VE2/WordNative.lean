import ForShor.Extensions.VE2.WordSynthesis
import ForShor.Extensions.VE2.LoweredWindow

/-! Exact link to the D8(f) native list. This is a substitution on preparation
only; `NOp.toX` itself continues to interpret rotations exactly. -/

open Shor Shor.W1
namespace Shor.VE2.Native.Words

def substitutePrep (p : NProg) : LowGate :=
  p.foldl (fun acc op => acc ;; match op with
    | .rot q k true => actualWord q k
    | _ => op.coh) LowGate.id

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- Same wires, pulse order and denominator indices as the actual run's prep list. -/
theorem native_assignment (R : RunLayout) (ψ : qs.State) :
    LowerGateClass.evalL (substitutePrep R.run.prep) ψ = LowerGateClass.evalL (actualPrep R.cat) ψ := by
  have aux (n : ℕ) : LowerGateClass.evalL (substitutePrep ((List.range n).flatMap fun i =>
        [NOp.h (Lookup.qAt R.cat i), NOp.rot (Lookup.qAt R.cat i) (R.cat.width - i) true])) ψ =
      LowerGateClass.evalL (actualPrefix R.cat n) ψ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, prefix_succ, LowerGateClass.evalL_seq, ← ih]
      simp only [substitutePrep, List.foldl_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.foldl_cons, List.foldl_nil, NOp.coh, stepWord, LowerGateClass.evalL_seq]
  exact aux R.cat.width

theorem native_aligned (H_syn : WordAccuracy qs) (R : RunLayout) (hw : R.cat.width = 33)
    (b : qs.Basis) (hb : RegEncoding.toNat R.cat b = 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖LowerGateClass.evalL (substitutePrep R.run.prep) (qs.ket b) -
      z • Grad.gradState R.cat b‖ ≤ prepError := by
  simp only [native_assignment, ← Reference.ve_p8_prep qs R.cat b hb]
  exact prep_aligned H_syn ⟨R.cat, hw⟩ b

end Shor.VE2.Native.Words

#print axioms Shor.VE2.Native.Words.native_assignment
#print axioms Shor.VE2.Native.Words.native_aligned
