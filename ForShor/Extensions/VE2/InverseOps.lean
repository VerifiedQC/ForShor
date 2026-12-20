import ForShor.Extensions.VE2.EncodeY

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.EncodeY

theorem Runs.append {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    {p q : NProg} {x mid out : qs.Basis} (hp : Runs qs p x mid) (hq : Runs qs q mid out) :
    Runs qs (p ++ q) x out := by
  constructor
  · rw [sf_coh_append, hp.ket, hq.ket]
  · rw [sf_andOK_append, hp.ket]
    exact ⟨hp.adjoints, hq.adjoints⟩
  · rw [Forward.coh_append, hp.ket]
    exact ⟨hp.computes, hq.computes⟩

variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]

-- Map the entire clean span. Membership of a ket need not imply P on its label.
private theorem step_closure (o : NOp) (ho : sf_Cl o) (x : qs.Basis)
    {P Q : qs.Basis → Prop} (h : CleanClosure P (qs.ket x))
    (hPQ : ∀ b, P b → Q (sf_stepB o b)) : CleanClosure Q (qs.ket (sf_stepB o x)) := by
  let F : qs.State →ₗ[ℂ] qs.State :=
    { toFun := LowerGateClass.evalL (qs := qs) o.coh
      map_add' := LowerGateClass.evalL_add o.coh
      map_smul' := LowerGateClass.evalL_smul o.coh }
  rw [← sf_coh_ket_op o ho]
  change CleanClosure Q (F (qs.ket x))
  refine W1.Step.cc_map F (fun b hb => ?_) h
  change CleanClosure Q (LowerGateClass.evalL o.coh (qs.ket b))
  rw [sf_coh_ket_op o ho]
  exact CleanClosure.ket _ (hPQ b hb)

private theorem undo_basis {B : Type*} [RegEncoding B] (o : NOp) (ho : sf_Cl o) (x : B) :
    sf_stepB o.adjOp (sf_stepB o x) = x := by
  refine RegEncoding.basis_ext _ _ (fun r => ?_)
  rw [sf_bit_stepB, sf_bits_stepB]
  cases o with
  | x t =>
    by_cases hr : r = t <;> simp [NOp.adjOp, sf_stepF, Function.update, hr]
  | cx c t =>
    have hct : c ≠ t := ho
    by_cases hr : r = t <;> simp [NOp.adjOp, sf_stepF, Function.update, hr, hct]
  | and a b t v w | andAdj a b t v w =>
    obtain ⟨_, hat, hbt⟩ := ho
    by_cases hr : r = t <;> simp [NOp.adjOp, sf_stepF, Function.update, hr, hat, hbt]
    by_cases h₁ : RegEncoding.bit a x = v <;> by_cases h₂ : RegEncoding.bit b x = w <;> simp [h₁, h₂]
  | _ => exact absurd ho id

theorem inverse_op (o : NOp) (ho : sf_Cl o) (x : qs.Basis)
    (ha : AndOK [o] (qs.ket x)) (hc : Forward.CohOK [o] (qs.ket x)) :
    Runs qs [o.adjOp] (sf_stepB o x) x := by
  have hadj : sf_Cl o.adjOp := by
    cases o with
    | x _ | cx _ _ | and _ _ _ _ _ | andAdj _ _ _ _ _ => exact ho
    | _ => exact absurd ho id
  have hk : LowerGateClass.evalL (NProg.coh [o.adjOp]) (qs.ket (sf_stepB o x)) = qs.ket x := by
    rw [NProg.coh, NProg.coh, LowerGateClass.evalL_seq, LowerGateClass.evalL_id,
      sf_coh_ket_op o.adjOp hadj, undo_basis o ho]
  cases o with
  | x _ | cx _ _ => exact ⟨hk, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  | and a b t v w =>
    obtain ⟨hab, hat, hbt⟩ := ho
    refine ⟨hk, ⟨⟨hab, hat, hbt, ?_⟩, trivial⟩, ⟨trivial, trivial⟩⟩
    refine step_closure qs (.and a b t v w) ⟨hab, hat, hbt⟩ x
      (P := fun z => RegEncoding.bit t z = false) hc.1.2.2.2 ?_
    intro z hz
    simp [AndHolds, hat, hbt, hz]
    by_cases h₁ : RegEncoding.bit a z = v <;> by_cases h₂ : RegEncoding.bit b z = w <;> simp [h₁, h₂]
  | andAdj a b t v w =>
    obtain ⟨hab, hat, hbt⟩ := ho
    refine ⟨hk, ⟨trivial, trivial⟩, ⟨⟨hab, hat, hbt, ?_⟩, trivial⟩⟩
    refine step_closure qs (.andAdj a b t v w) ⟨hab, hat, hbt⟩ x
      (P := AndHolds (qs := qs) a b t v w) (Q := fun z => RegEncoding.bit t z = false)
      ha.1.2.2.2 ?_
    intro z hz
    unfold AndHolds at hz
    simp [hz]
    by_cases h₁ : RegEncoding.bit a z = v <;> by_cases h₂ : RegEncoding.bit b z = w <;> simp [h₁, h₂]
  | _ => exact absurd ho id

theorem inverse_runs {p : NProg} (hp : ∀ o ∈ p, sf_Cl o)
    {x out : qs.Basis} (h : Runs qs p x out) :
    Runs qs (NProg.adj p) out x := by
  induction p generalizing x out with
  | nil =>
    have hk := h.ket
    rw [NProg.coh, LowerGateClass.evalL_id] at hk
    change Runs qs [] out x
    refine ⟨?_, trivial, trivial⟩
    rw [NProg.coh, LowerGateClass.evalL_id, hk]
  | cons o p ih =>
    have ho := hp o List.mem_cons_self
    have ht : ∀ u ∈ p, sf_Cl u := fun u hu => hp u (List.mem_cons_of_mem _ hu)
    have ha := (sf_andOK_append [o] p (qs.ket x)).mp h.adjoints
    have hc := (Forward.coh_append [o] p (qs.ket x)).mp h.computes
    have hk := h.ket
    have single : LowerGateClass.evalL (NProg.coh [o]) (qs.ket x) = qs.ket (sf_stepB o x) := by
      rw [NProg.coh, NProg.coh, LowerGateClass.evalL_seq, LowerGateClass.evalL_id, sf_coh_ket_op o ho]
    rw [single] at ha hc
    rw [NProg.coh, LowerGateClass.evalL_seq, sf_coh_ket_op o ho] at hk
    have tail : Runs qs p (sf_stepB o x) out := ⟨hk, ha.2, hc.2⟩
    have head := inverse_op qs o ho x ha.1 hc.1
    have rev : NProg.adj (o :: p) = NProg.adj p ++ [o.adjOp] := by simp [NProg.adj]
    rw [rev]
    exact (ih ht tail).append head

end Shor.VE2.Native.EncodeY
