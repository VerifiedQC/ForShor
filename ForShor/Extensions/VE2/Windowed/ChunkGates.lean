import ForShor.Extensions.VE2.Windowed.ChunkProgram

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.ChunkProgram

theorem gateX (q : ℕ) (x : Model.qs.Basis) :
    ∃ y, EncodeY.Runs Model.qs [NOp.x q] x y ∧
      ∀ i, RegEncoding.bit i y =
        if i = q then !RegEncoding.bit i x else RegEncoding.bit i x := by
  have h := sf_ket_and (qs := Model.qs) [NOp.x q] (by simp [sf_Cl]) x (by simp)
  refine ⟨sf_runB [NOp.x q] x, ⟨h.1, h.2, ⟨trivial, trivial⟩⟩, ?_⟩
  intro i
  simp only [sf_bit_runB, sf_runF_cons, sf_runF_nil, sf_stepF_x, Function.update_apply,
    sf_bits_apply]
  by_cases hi : i = q
  · subst i
    rfl
  · rw [ite_eq_right hi, ite_eq_right hi]

private theorem decideBitTrue (b : Bool) [inst : Decidable (b = true)] :
    @decide (b = true) inst = b := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]

theorem gateAnd (c q t : ℕ) (x : Model.qs.Basis)
    (hcq : c ≠ q) (hct : c ≠ t) (hqt : q ≠ t) (ht : RegEncoding.bit t x = false) :
    ∃ y, EncodeY.Runs Model.qs [NOp.and c q t true true] x y ∧
      ∀ i, RegEncoding.bit i y =
        if i = t then (RegEncoding.bit c x && RegEncoding.bit q x) else RegEncoding.bit i x := by
  have h := sf_ket_and (qs := Model.qs) [NOp.and c q t true true]
    (by simp [sf_Cl, hcq, hct, hqt]) x (by simp)
  refine ⟨sf_runB [NOp.and c q t true true] x,
    ⟨h.1, h.2, ⟨⟨hcq, hct, hqt, CleanClosure.ket x ht⟩, trivial⟩⟩, ?_⟩
  intro i
  rw [sf_bit_runB, sf_runF_cons, sf_runF_nil, sf_stepF_and, Function.update_apply]
  simp only [decideBitTrue]
  simp only [sf_bits_apply, ht, Bool.false_xor]

theorem gateUndo (c q t : ℕ) (x : Model.qs.Basis)
    (hcq : c ≠ q) (hct : c ≠ t) (hqt : q ≠ t)
    (ht : RegEncoding.bit t x = (RegEncoding.bit c x && RegEncoding.bit q x)) :
    ∃ y, EncodeY.Runs Model.qs [NOp.andAdj c q t true true] x y ∧
      ∀ i, RegEncoding.bit i y = if i = t then false else RegEncoding.bit i x := by
  have ha : sf_AndF [NOp.andAdj c q t true true] (sf_bits x) := by
    rw [sf_AndF_cons_andAdj]
    refine ⟨?_, trivial⟩
    simp only [decideBitTrue]
    exact ht
  have h := sf_ket_and (qs := Model.qs) [NOp.andAdj c q t true true]
    (by simp [sf_Cl, hcq, hct, hqt]) x ha
  refine ⟨sf_runB [NOp.andAdj c q t true true] x, ⟨h.1, h.2, ⟨trivial, trivial⟩⟩, ?_⟩
  intro i
  rw [sf_bit_runB, sf_runF_cons, sf_runF_nil, sf_stepF_andAdj, Function.update_apply]
  simp only [decideBitTrue]
  simp only [sf_bits_apply, ht, Bool.xor_self]

theorem gateLoad (c : ℕ) (R : List ℕ) (k : ℕ) (x : Model.qs.Basis)
    (hR : R.Nodup) (hc : c ∉ R) :
    ∃ y, EncodeY.Runs Model.qs (loadK c R k) x y ∧
      ∀ i, RegEncoding.bit i y = (RegEncoding.bit i x ^^
        (RegEncoding.bit c x && (decide (i ∈ R) && k.testBit (R.idxOf i)))) := by
  have h := sf_ket_and (qs := Model.qs) (loadK c R k) (sf_u3_loadK_cl c R k hc) x
    (sf_u3_loadK_and c R k (sf_bits x))
  refine ⟨sf_runB (loadK c R k) x, ⟨h.1, h.2, ?_⟩, ?_⟩
  · have cx : ∀ (indices : List ℕ) (φ : Model.qs.State),
        Forward.CohOK (indices.map fun j => NOp.cx c (gq R j)) φ := by
      intro indices
      induction indices with
      | nil => intro φ; trivial
      | cons j rest ih => intro φ; exact ⟨trivial, ih _⟩
    exact cx ((List.range R.length).filter fun j => k.testBit j) _
  · intro i
    rw [sf_bit_runB]
    exact sf_u3_runF_loadK c R k hR hc (sf_bits x) i

end Shor.VE2.Native.ChunkProgram
