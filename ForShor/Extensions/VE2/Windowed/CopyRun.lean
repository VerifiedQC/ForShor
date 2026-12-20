import ForShor.Extensions.VE2.Windowed.GatherDefs

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf.Rec56

theorem copies_run (n : ℕ) (c t : Wires) (b : Model.qs.Basis) (h : Layout n c t b) :
    let p := copies n c t
    let out := sf_runB p b
    (∀ o ∈ p, sf_Cl o) ∧ EncodeY.Runs Model.qs p b out ∧ Effect n c t b out := by
  dsimp only
  induction n with
  | zero =>
    have cl : ∀ o ∈ ([] : NProg), sf_Cl o := by simp
    obtain ⟨ket, adj⟩ := sf_ket_and (qs := Model.qs) [] cl b (by trivial)
    refine ⟨cl, ⟨ket, adj, by trivial⟩, ⟨?_, ?_⟩⟩
    · intro i hi
      exact (Nat.not_lt_zero i hi).elim
    · intro q _
      rfl
  | succ n ih =>
    have small : Layout n c t b :=
      ⟨fun i hi j hj => h.uniqueTarget i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj),
       fun i hi j hj => h.separate i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj),
       fun i hi => h.zero i (Nat.lt_succ_of_lt hi)⟩
    obtain ⟨cl, run, effect⟩ := ih small
    have hn := Nat.lt_succ_self n
    have lastCl : ∀ o ∈ [NOp.cx (c n) (t n)], sf_Cl o := by
      intro o ho
      rw [List.mem_singleton] at ho
      subst o
      exact h.separate n hn n hn
    let mid := sf_runB (copies n c t) b
    have lastRun : EncodeY.Runs Model.qs [NOp.cx (c n) (t n)] mid
        (sf_stepB (.cx (c n) (t n)) mid) := by
      obtain ⟨ket, adj⟩ := sf_ket_and (qs := Model.qs) [NOp.cx (c n) (t n)] lastCl mid (by simp)
      exact ⟨ket, adj, ⟨trivial, trivial⟩⟩
    have splitCopies : copies (n + 1) c t = copies n c t ++ [NOp.cx (c n) (t n)] := by
      unfold copies
      rw [List.range_succ, List.map_append]
      rfl
    rw [splitCopies, sf_runB_append, sf_runB_cons, sf_runB_nil]
    refine ⟨?_, run.append lastRun, ⟨?_, ?_⟩⟩
    · intro o ho
      exact (List.mem_append.mp ho).elim (cl o) (lastCl o)
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ilt | ieq
      · have ne : t i ≠ t n := fun eq => (Nat.ne_of_lt ilt) (h.uniqueTarget i hi n hn eq)
        rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne ne, sf_bits_apply]
        exact effect.read i ilt
      · subst i
        have ctrl := effect.frame (c n) (fun j hj => h.separate n hn j (Nat.lt_succ_of_lt hj))
        have tgt := effect.frame (t n) (by
          intro j hj eq
          exact (Nat.ne_of_lt hj) (h.uniqueTarget j (Nat.lt_succ_of_lt hj) n hn eq.symm))
        simp only [sf_bit_stepB, sf_stepF_cx, Function.update_self, sf_bits_apply,
          tgt, ctrl, h.zero n hn, Bool.false_xor]
    · intro q away
      rw [sf_bit_stepB, sf_stepF_cx, Function.update_of_ne (away n hn), sf_bits_apply]
      exact effect.frame q (fun i hi => away i (Nat.lt_succ_of_lt hi))

#print axioms copies_run

end Shor.VE2.Native.GeneralLeaf.Rec56
