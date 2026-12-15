import ForShor.Extensions.VE2.Forward

open Shor

namespace Shor.VE2.Native.Forward

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- Forward companion to `AndOK` for Q1's *pure* component proofs. -/
def CohOK : NProg → qs.State → Prop
  | [], _ => True
  | o :: p, φ =>
      (match o with
       | .and a b t _ _ => a ≠ b ∧ a ≠ t ∧ b ≠ t ∧ ZeroAt t φ
       | _ => True) ∧ CohOK p (LowerGateClass.evalL o.coh φ)

theorem coh_append (p q : NProg) (φ : qs.State) :
    CohOK (p ++ q) φ ↔ CohOK p φ ∧ CohOK q (LowerGateClass.evalL p.coh φ) := by
  induction p generalizing φ with
  | nil => simp [CohOK, NProg.coh, LowerGateClass.evalL_id]
  | cons o p ih =>
    cases o <;> simp only [List.cons_append, CohOK, ih, NProg.coh, LowerGateClass.evalL_seq, and_assoc]

theorem coh_smul (p : NProg) (a : ℂ) {φ : qs.State} (h : CohOK p φ) : CohOK p (a • φ) := by
  induction p generalizing φ with
  | nil => trivial
  | cons o p ih =>
    refine ⟨?_, ?_⟩
    · cases o <;> try trivial
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, CleanClosure.smul a h.1.2.2.2⟩
    · rw [LowerGateClass.evalL_smul]; exact ih h.2

theorem coh_zero (p : NProg) {φ : qs.State} (h : CohOK p φ) : CohOK p (0 : qs.State) := by
  simpa only [zero_smul] using coh_smul p 0 h

theorem coh_add (p : NProg) {φ χ : qs.State} (h : CohOK p φ) (k : CohOK p χ) : CohOK p (φ + χ) := by
  induction p generalizing φ χ with
  | nil => trivial
  | cons o p ih =>
    refine ⟨?_, ?_⟩
    · cases o <;> try trivial
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, CleanClosure.add h.1.2.2.2 k.1.2.2.2⟩
    · rw [LowerGateClass.evalL_add]; exact ih h.2 k.2

theorem coh_span (p : NProg) {P : qs.Basis → Prop} (F : qs.State →ₗ[ℂ] qs.State)
    (h0 : CohOK p (0 : qs.State)) (hk : ∀ b, P b → CohOK p (F (qs.ket b)))
    {φ : qs.State} (h : CleanClosure P φ) : CohOK p (F φ) := by
  induction h with
  | zero => rwa [map_zero]
  | ket b hb => exact hk b hb
  | add _ _ ih ik => rw [map_add]; exact coh_add p ih ik
  | smul a _ ih => rw [map_smul]; exact coh_smul p a ih

theorem coh_of_cc (p : NProg) {P : qs.Basis → Prop} (h0 : CohOK p (0 : qs.State))
    (hk : ∀ b, P b → CohOK p (qs.ket b)) {φ : qs.State} (h : CleanClosure P φ) : CohOK p φ :=
  coh_span p LinearMap.id h0 hk h

theorem coh_head {o : NOp} {p : NProg} (ho : o.Pure) {φ : qs.State} (h : CohOK (o :: p) φ)
    (r : Record) : Enabled o r φ := by
  cases o <;> try trivial
  · exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, h.1.2.2.2⟩

variable [MeasureClass qs]

/-- The *measured* branches meet the forward condition, including all intermediate
prefixes. `AndOK` transports the coherent trace over earlier measurements. -/
theorem of_pure (p : NProg) (hp : p.Pure) {k : ℕ} {Ψ : MState qs}
    (hs : ∀ r : Record, r.length ≠ k → Ψ r = 0)
    (ha : ∀ r, AndOK p (Ψ r)) (hc : ∀ r, CohOK p (Ψ r)) : OK p Ψ := by
  induction p generalizing k Ψ with
  | nil => trivial
  | cons o p ih =>
    have ho := hp o List.mem_cons_self
    obtain ⟨hA, hB⟩ := pure_step o ho k Ψ hs (fun r => ⟨(ha r).1, trivial⟩)
    refine ⟨fun r => coh_head ho (hc r) r, ih (fun u hu => hp u (List.mem_cons_of_mem _ hu)) hB ?_ ?_⟩
    · intro r
      by_cases hr : r.length = k + o.numMeas
      · rw [← List.take_append_drop k r, hA _ _ (by simp; omega) (by simp; omega)]
        exact andOK_smul p _ (ha _).2
      · rw [hB r hr]
        simpa only [zero_smul] using andOK_smul p 0 (ha []).2
    · intro r
      by_cases hr : r.length = k + o.numMeas
      · rw [← List.take_append_drop k r, hA _ _ (by simp; omega) (by simp; omega)]
        exact coh_smul p _ (hc _).2
      · rw [hB r hr]; exact coh_zero p (hc []).2

end Shor.VE2.Native.Forward

#print axioms Shor.VE2.Native.Forward.of_pure
