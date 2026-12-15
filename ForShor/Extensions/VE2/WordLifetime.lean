import ForShor.Extensions.VE2.WordNative
import ForShor.Extensions.VE2.CatalystAligned

/-! VE-cat consumer for the pulse substitution on the D8(f) native prep list. -/
namespace Shor.VE2.Native.Words

open Shor Shor.VE2.Catalyst Shor.VE2.Compose

theorem native_lifetime_selected31 {qs : QSemantics} [RegEncoding qs.Basis]
    [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs]
    (H_syn : WordAccuracy qs) (R : RunLayout) (hw : R.cat.width = 33)
    (b : qs.Basis) (hc : RegEncoding.toNat R.cat b = 0)
    {ideal actual : List MGateX} {ε : ℕ → ℝ} (body : BodyBound qs R.cat b ideal actual ε) :
    lawDist qs (lifetime (substitutePrep R.run.prep) actual (qs.ket b))
        (lifetime (Grad.prepGrad R.cat) ideal (qs.ket b)) / 2 ≤
      (∑ k ∈ Finset.range ideal.length, ε k) + 8.6e-12 := by
  refine lifetime_selected31_aligned ⟨R.cat, hw⟩ (L := substitutePrep R.run.prep)
    (Ecat := prepError) hc ?_ body ?_ prepError_le
  · intro _ φ
    change ‖LowerGateClass.evalL (substitutePrep R.run.prep) φ‖ = ‖φ‖
    rw [native_assignment, actualPrep_isom (qs := qs) R.cat φ]
  · obtain ⟨z, hz, he⟩ := prep_aligned H_syn ⟨R.cat, hw⟩ b
    refine ⟨z, hz, ?_⟩
    rw [native_assignment]
    exact he

end Shor.VE2.Native.Words

#print axioms Shor.VE2.Native.Words.native_lifetime_selected31
