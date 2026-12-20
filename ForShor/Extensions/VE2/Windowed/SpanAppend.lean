import ForShor.Extensions.VE2.Windowed.Consumer

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open Borrowed Leaf NativeBody BasisTrace
open scoped Classical

section Sequential

theorem measuredAction_append {p q : NProg} {φ η χ : Model.qs.State}
    (hp : MeasuredAction p φ η) (hq : MeasuredAction q η χ) :
    MeasuredAction (p ++ q) φ χ ∧
    NProg.tcost (p ++ q) = p.tcost + q.tcost ∧
    NProg.numMeas (p ++ q) = p.numMeas + q.numMeas := by
  refine ⟨?_, NProg.tcost_append p q, NProg.numMeas_append p q⟩
  obtain ⟨pp, ap, fp, ep, _⟩ := hp
  obtain ⟨pq, aq, fq, eq, _⟩ := hq
  have purePQ := pure_append pp pq
  have ha : AndOK (p ++ q) φ := by
    rw [sf_andOK_append (qs := Model.qs) p q φ, ep]
    exact ⟨ap, aq⟩
  have hf : Forward.CohOK (p ++ q) φ := by
    rw [Forward.coh_append (qs := Model.qs) p q φ, ep]
    exact ⟨fp, fq⟩
  have action : LowerGateClass.evalL (qs := Model.qs) (NProg.coh (p ++ q)) φ = χ := by
    rw [sf_coh_append (qs := Model.qs) p q φ, ep, eq]
  exact ⟨purePQ, ha, hf, action,
    Fused60.catalyst_records (p ++ q) purePQ φ χ ha hf action⟩

#print axioms measuredAction_append

end Sequential

section Observation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem append_publicMass_linear_eq {p q u v : NProg} {φ η ξ χ : Model.qs.State}
    (hp : MeasuredAction p φ η) (hu : MeasuredAction u η χ)
    (hq : MeasuredAction q φ ξ) (hv : MeasuredAction v ξ χ)
    (pre : Record) (c : ℂ) (T : Model.qs.State →ₗ[ℂ] E) :
    publicMass (fun y => ‖T y‖ ^ 2) (p ++ u) (prefixInput pre c φ) =
      publicMass (fun y => ‖T y‖ ^ 2) (q ++ v) (prefixInput pre c φ) := by
  exact publicMass_linear_eq (measuredAction_append hp hu).1
    (measuredAction_append hq hv).1 pre c T

#print axioms append_publicMass_linear_eq

end Observation

end Shor.VE2.Native.GeneralLeaf
