import ForShor.Extensions.VE2.ForwardCoh
import ForShor.Extensions.VE2.LoweredGuard

open Shor

namespace Shor.VE2.Native.Forward

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

omit [GateSemanticsFacts qs] in
/-- The coherent obligations on lane ve's branches suffice on the native
branches of Q1 `Sim`, including zero-amplitude and invalid-length records. -/
theorem of_sim {K : ℕ} {π : List Bool} {amp : Record → ℂ} {Ψ Φ : MState qs}
    (h : Sim K π amp Ψ Φ) (p : NProg) (hp : p.Pure)
    (ha : ∀ y, AndOK p (Φ y)) (hc : ∀ y, CohOK p (Φ y)) : OK p Ψ := by
  apply of_pure p hp h.low
  · intro x
    by_cases hx : x.length = K + π.length
    · rw [h.rel x hx]; exact andOK_smul p _ (ha _)
    · rw [h.low x hx]; simpa only [zero_smul] using andOK_smul p 0 (ha [])
  · intro x
    by_cases hx : x.length = K + π.length
    · rw [h.rel x hx]; exact coh_smul p _ (hc _)
    · rw [h.low x hx]; exact coh_zero p (hc [])

/-- Guarded U4 transport. On a disabled branch there is no compute. The
skipped inverse measurements still run and have Q1's own clean premise. -/
theorem of_guard (f : Record → Bool) (o : ℕ) (hf : ReadsSlot f o)
    (p : NProg) (hp : p.Pure) {k : ℕ} {Ψ : MState qs} (hok : o < k)
    (hs : ∀ r : Record, r.length ≠ k → Ψ r = 0)
    (ha : ∀ x, x.length = k → f x = true → AndOK p (Ψ x))
    (hc : ∀ x, x.length = k → f x = true → CohOK p (Ψ x))
    (hz : CohOK p (0 : qs.State))
    (hide : ∀ x, x.length = k → f x = false → ∀ t ∈ adjTargets p, ZeroAt t (Ψ x)) :
    OK (NProg.when f p) Ψ := by
  induction p generalizing k Ψ with
  | nil => trivial
  | cons op p ih =>
    have hop := hp op List.mem_cons_self
    obtain ⟨hA, hB⟩ := guard_step f o hf op hop k Ψ hok hs
      (fun x hx h => ⟨(ha x hx h).1, trivial⟩)
      (fun x hx h t ht => hide x hx h t ((adjTargets_cons op p).mpr (Or.inl ht)))
    refine ⟨fun r hr => ?_, ih (fun u hu => hp u (List.mem_cons_of_mem _ hu)) (by omega : o < k + op.numMeas)
      hB ?_ ?_ (coh_zero _ hz.2) ?_⟩
    · by_cases h : r.length = k
      · exact coh_head hop (hc r h hr) r
      · rw [hs r h]; exact coh_head hop hz r
    · intro r hlen hr
      have hl : (r.take k).length = k := by simp; omega
      have ht : f (r.take k) = true := by rw [← hf _ (r.drop k) (by omega), List.take_append_drop, hr]
      rw [← List.take_append_drop k r, hA _ _ hl (by simp; omega), ite_eq_left ht]
      exact andOK_smul p _ (ha _ hl ht).2
    · intro r hlen hr
      have hl : (r.take k).length = k := by simp; omega
      have ht : f (r.take k) = true := by rw [← hf _ (r.drop k) (by omega), List.take_append_drop, hr]
      rw [← List.take_append_drop k r, hA _ _ hl (by simp; omega), ite_eq_left ht]
      exact coh_smul p _ (hc _ hl ht).2
    · intro r hlen hr t ht
      have hl : (r.take k).length = k := by simp; omega
      have hskip : f (r.take k) = false := by rw [← hf _ (r.drop k) (by omega), List.take_append_drop, hr]
      rw [← List.take_append_drop k r, hA _ _ hl (by simp; omega), ite_eq_right (by simp [hskip])]
      split
      · exact hide _ hl hskip t ((adjTargets_cons op p).mpr (Or.inr ht))
      · exact CleanClosure.zero

end Shor.VE2.Native.Forward

#print axioms Shor.VE2.Native.Forward.of_sim
#print axioms Shor.VE2.Native.Forward.of_guard
