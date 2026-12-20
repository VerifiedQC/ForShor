import ForShor.Extensions.VE2.Windowed.EraseDefs

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open Borrowed Leaf NativeBody BasisTrace
open scoped Classical
noncomputable section

/-- Coherent cancellation at a single output. The replacement is checked on
the suffix input η, and the two suffixes need not produce the same records. -/
theorem measured_replace_suffix (P D U : NProg) (φ η χ : Model.qs.State)
    (ha : AndOK (P ++ D) φ) (hf : Forward.CohOK (P ++ D) φ)
    (old : LowerGateClass.evalL (qs := Model.qs) (NProg.coh (P ++ D)) φ = χ)
    (preimage : LowerGateClass.evalL (qs := Model.qs) D.coh η = χ)
    (hp : NProg.Pure (P ++ U)) (ua : AndOK U η) (uf : Forward.CohOK U η)
    (undo : LowerGateClass.evalL (qs := Model.qs) U.coh η = χ) :
    MeasuredAction (P ++ U) φ χ := by
  have prefixState : LowerGateClass.evalL (qs := Model.qs) P.coh φ = η := by
    rw [sf_coh_append] at old
    have cancelled := congrArg
      (fun ψ : Model.qs.State => LowerGateClass.evalL (qs := Model.qs) (LowGate.adj D.coh) ψ)
      (old.trans preimage.symm)
    simpa only [LowerGateClass.evalL_adj_apply] using cancelled
  rw [sf_andOK_append] at ha
  rw [Forward.coh_append] at hf
  have legal : AndOK (P ++ U) φ := by
    rw [sf_andOK_append, prefixState]
    exact ⟨ha.1, ua⟩
  have forward : Forward.CohOK (P ++ U) φ := by
    rw [Forward.coh_append, prefixState]
    exact ⟨hf.1, uf⟩
  have action : LowerGateClass.evalL (qs := Model.qs) (NProg.coh (P ++ U)) φ = χ := by
    rw [sf_coh_append, prefixState]
    exact undo
  exact ⟨hp, legal, forward, action,
    Fused60.catalyst_records (P ++ U) hp φ χ legal forward action⟩

#print axioms measured_replace_suffix

end
end Shor.VE2.Native.GeneralLeaf
