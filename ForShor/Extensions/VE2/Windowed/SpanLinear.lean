import ForShor.Extensions.VE2.Windowed.Consumer

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open Borrowed Leaf NativeBody BasisTrace
open scoped Classical

theorem measuredAction_linear {p : NProg} {n : ℕ} (hn : 0 < n)
    (a : ℕ → ℂ) (φ χ : ℕ → Model.qs.State)
    (term : ∀ i < n, MeasuredAction p (φ i) (χ i)) :
    MeasuredAction p (∑ i ∈ Finset.range n, a i • φ i)
      (∑ i ∈ Finset.range n, a i • χ i) := by
  have hp : p.Pure := (term 0 hn).1
  have whole := Fused60.catalyst_linear p n hn
    (fun i => a i • φ i) (fun i => a i • χ i) (by
      intro i hi
      obtain ⟨_, ha, hf, action, _⟩ := term i hi
      refine ⟨andOK_smul p (a i) ha, Forward.coh_smul p (a i) hf, ?_⟩
      rw [LowerGateClass.evalL_smul, action])
  obtain ⟨ha, hf, action⟩ := whole
  exact ⟨hp, ha, hf, action, Fused60.catalyst_records p hp _ _ ha hf action⟩

#print axioms measuredAction_linear

end Shor.VE2.Native.GeneralLeaf
