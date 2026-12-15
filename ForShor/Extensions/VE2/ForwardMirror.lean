import ForShor.Extensions.VE2.ForwardCoh
import ForShor.Extensions.VE2.NativeU3
import ForShor.Extensions.VE2.LoweredCountsQ

/-! A matched compute/uncompute around a flag-only update is stronger than
an arbitrary net ket law. The opposite member's `AndOK` forces the zero
needed by each compute, including computes in the inverse half. -/

open Shor

namespace Shor.VE2.Native.Forward

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

omit [LowerGateClass qs] in
private theorem ket_mem {P : qs.Basis → Prop} {x : qs.Basis} (h : CleanClosure P (qs.ket x)) : P x := by
  by_contra hn
  have vanish : ∀ ψ : qs.State, CleanClosure P ψ → inner ℂ (qs.ket x) ψ = 0 := by
    intro ψ hp
    induction hp with
    | zero => simp
    | ket b hb => exact qs.ket_inner_eq_zero_of_ne (fun he => hn (he.symm ▸ hb))
    | add _ _ a b => simp [inner_add_right, a, b]
    | smul a _ ih => simp [inner_smul_right, ih]
  exact one_ne_zero ((qs.ket_inner_eq_of_eq (b₁ := x) rfl).symm.trans (vanish _ h))

def Same {B : Type} [RegEncoding B] (f : ℕ) (x y : B) :=
  ∀ q, q ≠ f → RegEncoding.bit q x = RegEncoding.bit q y

variable (qs) in
def Return (f : ℕ) (p : NProg) : Prop :=
  ∀ x : qs.Basis, AndOK p (qs.ket x) → CohOK p (qs.ket x) ∧
    ∃ y, LowerGateClass.evalL p.coh (qs.ket x) = qs.ket y ∧ Same f x y

variable (qs) in
def Mirror (f : ℕ) (p q : NProg) : Prop :=
  ∀ m, Return qs f m → Return qs f (p ++ m ++ q)

theorem Mirror.seq {f : ℕ} {a b c d : NProg} (h : Mirror qs f a b) (k : Mirror qs f c d) :
    Mirror qs f (a ++ c) (d ++ b) := by
  intro m hm
  simpa only [List.append_assoc] using h _ (k m hm)

theorem mirror_nil (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (f : ℕ) :
    Mirror qs f [] [] := by intro m hm; simpa using hm

theorem Return.seq {f : ℕ} {p q : NProg} (h : Return qs f p) (k : Return qs f q) : Return qs f (p ++ q) := by
  intro x ha
  rw [sf_andOK_append] at ha
  obtain ⟨hp,y,hy,hxy⟩ := h x ha.1
  rw [hy] at ha
  obtain ⟨hq,z,hz,hyz⟩ := k y ha.2
  rw [coh_append, sf_coh_append, hy]
  exact ⟨⟨hp,hq⟩,z,hz,fun i hi => (hxy i hi).trans (hyz i hi)⟩

theorem around {f : ℕ} {p q : NProg}
    (step : ∀ x : qs.Basis, ∀ χ : qs.State, AndOK p (qs.ket x) → AndOK q χ →
      ∃ y, LowerGateClass.evalL p.coh (qs.ket x) = qs.ket y ∧
        ∀ z, Same f y z → AndOK q (qs.ket z) → CohOK p (qs.ket x) ∧ CohOK q (qs.ket z) ∧
          ∃ w, LowerGateClass.evalL q.coh (qs.ket z) = qs.ket w ∧ Same f x w) : Mirror qs f p q := by
  intro m hm x h
  rw [sf_andOK_append, sf_andOK_append, sf_coh_append] at h
  obtain ⟨y,hy,hs⟩ := step x _ h.1.1 h.2
  rw [hy] at h
  obtain ⟨hc,z,hz,he⟩ := hm y h.1.2
  rw [hz] at h
  simp only [coh_append, sf_coh_append, hy, hz]
  obtain ⟨a,b,c⟩ := hs z he h.2
  exact ⟨⟨⟨a,hc⟩,b⟩,c⟩

private theorem pair_and (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    {f a b t : ℕ} (v w rev : Bool) (ha : a ≠ f) (hb : b ≠ f) (ht : t ≠ f) :
    let op := if rev then NOp.andAdj a b t v w else NOp.and a b t v w
    Mirror qs f [op] [op.adjOp] := by
  intro op
  refine around (fun x χ hp hq => ?_)
  have hd : Separate a b t := by
    cases rev <;> simp only [op, Bool.false_eq_true, ite_false, ite_true, NOp.adjOp] at hp hq
    · exact ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1⟩
    · exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1⟩
  let gate := NOp.and a b t v w
  have e : ∀ u, LowerGateClass.evalL (NProg.coh [op]) (qs.ket u) = qs.ket (sf_stepB gate u) ∧
      LowerGateClass.evalL (NProg.coh [op.adjOp]) (qs.ket u) = qs.ket (sf_stepB gate u) := by
    intro u
    have hk := sf_coh_ket_op (qs := qs) gate hd u
    cases rev <;> simp only [op, Bool.false_eq_true, ite_false, ite_true, NProg.coh, NOp.adjOp,
      LowerGateClass.evalL_seq, LowerGateClass.evalL_id] <;> exact ⟨hk,hk⟩
  refine ⟨_, (e x).1, fun z he hz => ?_⟩
  have ha' := he a ha
  have hb' := he b hb
  have ht' := he t ht
  simp [gate, hd.2.1, hd.2.2] at ha' hb' ht'
  have cancel : ∀ x y : Bool, x = ((x ^^ y) ^^ y) := by decide
  have clean : ∀ x y : Bool, (x ^^ y) = y → x = false := by decide
  have self : ∀ x : Bool, (x ^^ x) = false := by decide
  have ret : Same f x (sf_stepB gate z) := by
    intro i hi
    by_cases h : i = t
    · subst i
      simp only [gate, sf_bit_stepB, sf_stepF_and, Function.update_self, sf_bits_apply, ← ha', ← hb', ← ht']
      exact cancel _ _
    · have := he i hi
      simp [gate,h] at this ⊢
      exact this
  refine ⟨?_, ?_, _, (e z).2, ret⟩
  · cases rev
    · have hh : AndHolds (qs := qs) a b t v w z := ket_mem hz.1.2.2.2
      unfold AndHolds at hh
      rw [← ha', ← hb', ← ht'] at hh
      exact ⟨⟨hd.1, hd.2.1, hd.2.2, CleanClosure.ket _ (clean _ _ hh)⟩, trivial⟩
    · exact ⟨trivial,trivial⟩
  · cases rev
    · exact ⟨trivial,trivial⟩
    · have hh : AndHolds (qs := qs) a b t v w x := ket_mem hp.1.2.2.2
      unfold AndHolds at hh
      rw [hh] at ht'
      exact ⟨⟨hd.1, hd.2.1, hd.2.2, CleanClosure.ket _ (ht'.symm.trans (self _))⟩,trivial⟩

def ClassicalOp : NOp → Prop
  | .x .. | .cx .. | .and .. | .andAdj .. => True
  | _ => False

private theorem pair_op (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (f : ℕ) (o : NOp) (hc : ClassicalOp o) (hoff : f ∉ o.qubits) : Mirror qs f [o] [o.adjOp] := by
  cases o with
  | and a b t v w =>
    simp [NOp.qubits] at hoff
    exact pair_and qs v w false (Ne.symm hoff.1) (Ne.symm hoff.2.1) (Ne.symm hoff.2.2)
  | andAdj a b t v w =>
    simp [NOp.qubits] at hoff
    exact pair_and qs v w true (Ne.symm hoff.1) (Ne.symm hoff.2.1) (Ne.symm hoff.2.2)
  | x t =>
    refine around (fun x _ _ _ => ?_)
    have e (u : qs.Basis) : LowerGateClass.evalL (NProg.coh [.x t]) (qs.ket u) = qs.ket (flipB t u) := by
      simp [NProg.coh,NOp.coh,LowerGateClass.evalL_seq,LowerGateClass.evalL_id,evalL_X_flip]
    refine ⟨_, e x, fun z he _ => ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩,_,e z,fun i hi => ?_⟩⟩
    by_cases h : i = t
    · subst i; rw [bit_flipB_self, ← he t hi, bit_flipB_self, Bool.not_not]
    · rw [bit_flipB_ne h, ← he i hi, bit_flipB_ne h]
  | cx c t =>
    refine around (fun x _ _ _ => ?_)
    have e (u : qs.Basis) : LowerGateClass.evalL (NProg.coh [.cx c t]) (qs.ket u) = qs.ket (cnotBasis c t u) := by
      simp [NProg.coh,NOp.coh,LowerGateClass.evalL_seq,LowerGateClass.evalL_id,LowerGateClass.evalL_CNOT_ket]
    refine ⟨_, e x, fun z he _ => ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩,_,e z,fun i hi => ?_⟩⟩
    have hh : c ≠ f := fun h => hoff (by simp [NOp.qubits,h])
    have hc' := he c hh
    have hi' := he i hi
    by_cases h : c = t
    · simpa [cnotBasis,h] using hi'
    rw [Readout.bit_cnotBasis_of_ne h] at hc'
    by_cases hit : i = t
    · subst i
      have bit (u : qs.Basis) : RegEncoding.bit t (cnotBasis c t u) =
          (RegEncoding.bit t u ^^ RegEncoding.bit c u) := by
        have aux := sf_bit_stepB (.cx c t) u t
        have heq := qs.ket_inj ((LowerGateClass.evalL_CNOT_ket (qs := qs) c t u).symm.trans
          (sf_coh_ket_op (qs := qs) (.cx c t) h u))
        rw [heq, aux]; simp
      rw [bit, ← hi', bit, ← hc']; simp
    · rw [Readout.bit_cnotBasis_of_ne hit, ← hi', Readout.bit_cnotBasis_of_ne hit]
  | _ => exact False.elim hc

theorem paired (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (f : ℕ) (p : NProg)
    (hc : ∀ o ∈ p, ClassicalOp o) (hoff : Within (· ≠ f) p) : Mirror qs f p (NProg.adj p) := by
  induction p with
  | nil => exact mirror_nil qs f
  | cons o p ih =>
    have ho := pair_op qs f o (hc _ List.mem_cons_self) (fun h => hoff _ List.mem_cons_self _ h rfl)
    have hp := ih (fun _ h => hc _ (List.mem_cons_of_mem _ h)) (fun _ h => hoff _ (List.mem_cons_of_mem _ h))
    rw [show o :: p = [o] ++ p from rfl, adj_append]
    exact ho.seq hp

end Shor.VE2.Native.Forward

#print axioms Shor.VE2.Native.Forward.paired
