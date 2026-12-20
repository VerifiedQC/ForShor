import ForShor.Extensions.VE2.Windowed.ObserveMass
import ForShor.Extensions.VE2.Windowed.RequeryChecks
import ForShor.Extensions.VE2.Windowed.Suffix

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open ChunkProgram
open scoped Classical
noncomputable section

private theorem measured_loop {p : NProg} {x : Model.qs.Basis}
    (hp : p.Pure) (run : EncodeY.Runs Model.qs p x x) :
    MeasuredAction p (Model.qs.ket x) (Model.qs.ket x) := by
  exact ⟨hp, run.adjoints, run.computes, run.ket,
    Fused60.catalyst_records p hp _ _ run.adjoints run.computes run.ket⟩

/-- The selected row flips wire 4. Revisiting it with helper 3 instead of 2
restores the input ket but produces eight private measurement bits. -/
theorem observe_requery_nonzero :
    let x : Model.qs.Basis := fun i => decide (i = 0)
    let T : List Bool → ℕ := fun a => if a = [true, false] then 1 else 0
    let φ := Model.qs.ket x
    let p : NProg := []
    let q : NProg := query 0 [1] [2] [4] T ++ query 0 [1] [3] [4] T
    φ ≠ 0 ∧ T ([0, 1].map fun i => RegEncoding.bit i x) = 1 ∧
    RegEncoding.bit 4 x = false ∧
    MeasuredAction p φ φ ∧ MeasuredAction q φ φ ∧
    p.numMeas = 0 ∧ q.numMeas = 8 ∧ p.numMeas ≠ q.numMeas ∧
    ∀ (F : Model.qs.State → ℝ), MassObservation F → ∀ (h : Record) (c : ℂ),
      publicMass F p (prefixInput h c φ) = publicMass F q (prefixInput h c φ) := by
  intro x T φ p q
  have idle : EncodeY.Runs Model.qs [] x x := by
    refine ⟨?_, trivial, trivial⟩
    rw [NProg.coh, LowerGateClass.evalL_id]
  have hp : MeasuredAction p φ φ := measured_loop pure_nil idle
  have pureQ : q.Pure := pure_append
    (query_static 0 [1] [2] [4] T (by decide) (by decide)).1
    (query_static 0 [1] [3] [4] T (by decide) (by decide)).1
  obtain ⟨_, selected, clear, run⟩ := requery_nonzero
  have hq : MeasuredAction q φ φ := measured_loop pureQ run
  have count : q.numMeas = 8 := by
    unfold q
    rw [NProg.numMeas_append, (query_count 0 [1] [2] [4] T).2.2.1,
      (query_count 0 [1] [3] [4] T).2.2.1]
    rfl
  refine ⟨Model.qs.ket_ne_zero x, selected, clear, hp, hq, rfl, count, ?_, ?_⟩
  · rw [count]
    exact ne_of_lt (by decide : 0 < 8)
  · intro F hF h c
    exact publicMass_eq hp hq hF h c

#print axioms observe_requery_nonzero

end
end Shor.VE2.Native.GeneralLeaf
