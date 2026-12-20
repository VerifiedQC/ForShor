import ForShor.Extensions.VE2.InverseOps
import ForShor.Extensions.VE2.LoweredCountsQ
import ForShor.ShorVerification.Model.Standard.LowGates

open Shor

namespace Shor.VE2.Native.EncodeY.Runs

private theorem ket_support {P : Model.qs.Basis → Prop} {x : Model.qs.Basis}
    (h : CleanClosure (qs := Model.qs) P (Model.qs.ket x)) : P x := by
  by_contra hn
  have vanish : ∀ ψ : Model.qs.State, CleanClosure (qs := Model.qs) P ψ →
      inner ℂ (Model.qs.ket x) ψ = 0 := by
    intro ψ hp
    induction hp with
    | zero => simp
    | ket b hb =>
      have hne : x ≠ b := fun he => hn (he.symm ▸ hb)
      exact Shor.ket_inner_ne Model.qs hne
    | add _ _ ih₁ ih₂ => rw [inner_add_right, ih₁, ih₂, add_zero]
    | smul _ _ ih => rw [inner_smul_right, ih, mul_zero]
  exact one_ne_zero ((Shor.ket_inner_self Model.qs x).symm.trans (vanish _ h))

private theorem step_legal {o : NOp} {s s' : Model.qs.Basis} (ho : sf_Cl o)
    (ha : AndOK [o] (Model.qs.ket s)) (hc : Forward.CohOK [o] (Model.qs.ket s))
    (agree : ∀ q ∈ o.qubits, RegEncoding.bit q s' = RegEncoding.bit q s) :
    AndOK [o] (Model.qs.ket s') ∧ Forward.CohOK [o] (Model.qs.ket s') := by
  cases o with
  | x _ | cx _ _ => exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  | and a b t v w =>
    obtain ⟨hab, hat, hbt⟩ := ho
    have hz := ket_support (x := s) (P := fun z => RegEncoding.bit t z = false) hc.1.2.2.2
    have hz' : RegEncoding.bit t s' = false := (agree t (by simp [NOp.qubits])).trans hz
    exact ⟨⟨trivial, trivial⟩, ⟨⟨hab, hat, hbt, CleanClosure.ket s' hz'⟩, trivial⟩⟩
  | andAdj a b t v w =>
    obtain ⟨hab, hat, hbt⟩ := ho
    have held := ket_support (x := s) (P := AndHolds (qs := Model.qs) a b t v w) ha.1.2.2.2
    have held' : AndHolds (qs := Model.qs) a b t v w s' := by
      unfold AndHolds
      rw [agree t (by simp [NOp.qubits]), agree a (by simp [NOp.qubits]),
        agree b (by simp [NOp.qubits])]
      exact held
    exact ⟨⟨⟨hab, hat, hbt, CleanClosure.ket s' held'⟩, trivial⟩, ⟨trivial, trivial⟩⟩
  | _ => exact absurd ho id

variable {n : ℕ} {p : NProg} {s t s' t' : Model.qs.Basis}

private theorem transport_legal (hp : ∀ o ∈ p, sf_Cl o) (hw : Within (fun q => q < n) p)
    (ha : AndOK p (Model.qs.ket s)) (hc : Forward.CohOK p (Model.qs.ket s))
    (agree : ∀ q < n, RegEncoding.bit q s' = RegEncoding.bit q s) :
    AndOK p (Model.qs.ket s') ∧ Forward.CohOK p (Model.qs.ket s') := by
  induction p generalizing s s' with
  | nil => exact ⟨trivial, trivial⟩
  | cons o p ih =>
    have ho := hp o List.mem_cons_self
    have eqo : ∀ q ∈ o.qubits, RegEncoding.bit q s' = RegEncoding.bit q s :=
      fun q hq => agree q (hw o List.mem_cons_self q hq)
    have single (x : Model.qs.Basis) :
        LowerGateClass.evalL (qs := Model.qs) (NProg.coh [o]) (Model.qs.ket x) =
          Model.qs.ket (sf_stepB o x) := by
      rw [NProg.coh, NProg.coh, LowerGateClass.evalL_seq, LowerGateClass.evalL_id,
        sf_coh_ket_op o ho]
    have adj := (sf_andOK_append (qs := Model.qs) [o] p (Model.qs.ket s)).mp ha
    have coh := (Forward.coh_append (qs := Model.qs) [o] p (Model.qs.ket s)).mp hc
    rw [single s] at adj coh
    have head := step_legal (s := s) (s' := s') ho adj.1 coh.1 eqo
    have agreeStep : ∀ q < n,
        RegEncoding.bit q (sf_stepB o s') = RegEncoding.bit q (sf_stepB o s) := by
      intro q hq
      rw [sf_bit_stepB, sf_bit_stepB]
      exact sf_stepF_congr o (sf_bits s') (sf_bits s) eqo q (agree q hq)
    have tail := ih (s := sf_stepB o s) (s' := sf_stepB o s')
      (fun u hu => hp u (List.mem_cons_of_mem _ hu))
      (fun u hu => hw u (List.mem_cons_of_mem _ hu)) adj.2 coh.2 agreeStep
    constructor
    · apply (sf_andOK_append (qs := Model.qs) [o] p (Model.qs.ket s')).mpr
      rw [single s']
      exact ⟨head.1, tail.1⟩
    · apply (Forward.coh_append (qs := Model.qs) [o] p (Model.qs.ket s')).mpr
      rw [single s']
      exact ⟨head.2, tail.2⟩

/-- Footprint: a live spectator may have any value, including at the frontier n. -/
theorem transport (h : EncodeY.Runs Model.qs p s t)
    (hp : ∀ o ∈ p, sf_Cl o) (hw : Within (fun q => q < n) p)
    (agree : ∀ q < n, RegEncoding.bit q s' = RegEncoding.bit q s) :
    EncodeY.Runs Model.qs p s' (sf_runB p s') ∧
      (∀ q < n, RegEncoding.bit q (sf_runB p s') = RegEncoding.bit q t) ∧
      (∀ q, n ≤ q → RegEncoding.bit q (sf_runB p s') = RegEncoding.bit q s') := by
  have legal := transport_legal hp hw h.adjoints h.computes agree
  have output : sf_runB p s = t :=
    Model.qs.ket_inj ((sf_coh_ket (qs := Model.qs) p hp s).symm.trans h.ket)
  have bound : ∀ q ∈ p.flatMap NOp.qubits, q < n := by
    intro q hq
    obtain ⟨o, ho, hmem⟩ := List.mem_flatMap.mp hq
    exact hw o ho q hmem
  refine ⟨⟨sf_coh_ket (qs := Model.qs) p hp s', legal.1, legal.2⟩, ?_, ?_⟩
  · intro q hq
    rw [← output, sf_bit_runB, sf_bit_runB]
    by_cases hm : q ∈ p.flatMap NOp.qubits
    · exact sf_runF_congr p (sf_bits s') (sf_bits s) (fun r hr => agree r (bound r hr)) q hm
    · rw [sf_runF_of_not_mem p _ q hm, sf_runF_of_not_mem p _ q hm]
      exact agree q hq
  · intro q hq
    have hm : q ∉ p.flatMap NOp.qubits := fun hmem => Nat.not_lt_of_ge hq (bound q hmem)
    rw [sf_bit_runB, sf_runF_of_not_mem p _ q hm, sf_bits_apply]

/-- Footprint, inverse direction: the spectators may change again before uncomputation. -/
theorem transport_adjoint (h : EncodeY.Runs Model.qs p s t)
    (hp : ∀ o ∈ p, sf_Cl o) (hw : Within (fun q => q < n) p)
    (agree : ∀ q < n, RegEncoding.bit q t' = RegEncoding.bit q t) :
    EncodeY.Runs Model.qs (NProg.adj p) t' (sf_runB (NProg.adj p) t') ∧
      (∀ q < n, RegEncoding.bit q (sf_runB (NProg.adj p) t') = RegEncoding.bit q s) ∧
      (∀ q, n ≤ q → RegEncoding.bit q (sf_runB (NProg.adj p) t') = RegEncoding.bit q t') := by
  have rev := EncodeY.inverse_runs Model.qs hp h
  have classicalAdj : ∀ o ∈ NProg.adj p, sf_Cl o := by
    intro u hu
    simp only [NProg.adj, List.mem_map, List.mem_reverse] at hu
    obtain ⟨o, ho, rfl⟩ := hu
    have cl := hp o ho
    cases o with
    | x _ | cx _ _ | and _ _ _ _ _ | andAdj _ _ _ _ _ => exact cl
    | _ => exact absurd cl id
  exact transport rev classicalAdj (within_adj hw) agree

end Shor.VE2.Native.EncodeY.Runs
