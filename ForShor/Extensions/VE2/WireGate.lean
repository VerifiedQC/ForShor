import ForShor.Extensions.VE2.WireCore

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Wired

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs]
variable {x : qs.Basis} {n : ℕ}

private theorem slot_ok (p : NProg) (v : Bool) (h : Clean n x)
    (ops : ∀ o ∈ p, sf_Cl o ∧ o.Pure ∧ ∀ q ∈ o.qubits, q < n+1)
    (ok : AndOK p (qs.ket x) ∧ Forward.CohOK p (qs.ket x))
    (cost : p.tcost = 0 ∧ (NProg.adj p).tcost = 0 ∧
      p.numMeas = 0 ∧ (NProg.adj p).numMeas = 0)
    (target : sf_runF p (sf_bits x) n = v)
    (keep : ∀ q, q ≠ n → sf_runF p (sf_bits x) q = RegEncoding.bit q x) :
    ∃ y, Good qs n (n+1) p 0 x y ∧ RegEncoding.bit n y = v := by
  have cl : ∀ o ∈ p, sf_Cl o := fun o ho => (ops o ho).1
  have frame (q : ℕ) (hq : q ≠ n) : RegEncoding.bit q (sf_runB p x) = RegEncoding.bit q x :=
    (sf_bit_runB p x q).trans (keep q hq)
  obtain ⟨ht, hr, hm, he⟩ := cost
  refine ⟨sf_runB p x, ⟨Nat.le_succ n, ⟨sf_coh_ket (qs := qs) p cl x, ok.1, ok.2⟩,
    fun o ho => (ops o ho).2.1, cl, fun o ho => (ops o ho).2.2,
    fun q hq => frame q (by omega), ?_, ht, hr, hm, he⟩, (sf_bit_runB p x n).trans target⟩
  intro q hq
  exact (frame q (by omega)).trans (h q (by omega))

theorem push_ok (a : ℕ) (inv : Bool) (ha : a < n) (h : Clean n x) :
    ∃ y, Good qs n (n+1) (push a n inv) 0 x y ∧ RegEncoding.bit n y = (RegEncoding.bit a x ^^ inv) := by
  apply slot_ok (qs := qs) (push a n inv) (RegEncoding.bit a x ^^ inv) h
  · cases inv <;> simp [push, sf_Cl, NOp.Pure, NOp.qubits, ha.ne] <;> omega
  · cases inv <;> simp [push, AndOK, Forward.CohOK]
  · cases inv <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · cases inv <;> simp [push, Function.update_apply, h n le_rfl]
  · intro q hq
    cases inv <;> simp [push, Function.update_apply, hq]

theorem pad_ok (u : Bool) (h : Clean n x) :
    ∃ y, Good qs n (n+1) (pad n u) 0 x y ∧ RegEncoding.bit n y = u := by
  apply slot_ok (qs := qs) (pad n u) u h
  · cases u <;> simp [pad, sf_Cl, NOp.Pure, NOp.qubits]
  · cases u <;> simp [pad, AndOK, Forward.CohOK]
  · cases u <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · cases u <;> simp [pad, Function.update_apply, h n le_rfl]
  · intro q hq
    cases u <;> simp [pad, Function.update_apply, hq]

theorem shortcut_ok (top : Bool) (a : ℕ) (ha : a < n) (h : Clean n x) :
    ∃ y, Good qs n (advance top n) (shortcut top a n) 0 x y ∧
      RegEncoding.bit n y = !(RegEncoding.bit a x) ∧
      readBits y (carry top n) = (if top then [] else [RegEncoding.bit a x]) := by
  obtain ⟨y, g₁, hy⟩ := push_ok (qs := qs) a true ha h
  have flipped : RegEncoding.bit n y = !(RegEncoding.bit a x) := by
    rw [hy] <;> cases RegEncoding.bit a x <;> rfl
  cases top with
  | true => exact ⟨y, g₁, flipped, rfl⟩
  | false =>
    obtain ⟨z, g₂, hz⟩ := push_ok (qs := qs) a false (Nat.lt_succ_of_lt ha) g₁.clean
    refine ⟨z, g₁.join g₂, (g₂.frame n (Or.inl (Nat.lt_succ_self n))).trans flipped, ?_⟩
    change [RegEncoding.bit (n+1) z] = [RegEncoding.bit a x]
    rw [hz, g₁.frame a (Or.inl ha)] <;> cases RegEncoding.bit a x <;> rfl

end Shor.VE2.Native.Wired
