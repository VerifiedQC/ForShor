import ForShor.Extensions.VE2.LoweredArith
import ForShor.Extensions.VE2.NativeU3
import ForShor.Extensions.VE2.NativeU3Forward
import ForShor.Extensions.VE2.LoweredCountsT

/- HeapFullAdder: heap.py:225–243. -/
open Shor Shor.W1

namespace Shor.VE2.Native.HeapFullAdder

/-- Inputs a,b,c; allocated outputs s (sum), t (carry). -/
def program (a b c s t : ℕ) : NProg :=
  [.cx a s, .cx b s, .cx c s,
   .cx c a, .cx c b, .and a b t true true, .cx c t,
   .cx c b, .cx c a]

/-- Independent output specification: parity and at least two set inputs. -/
def output {B : Type*} [RegEncoding B] (a b c s t : ℕ) (x : B) : B :=
  let u := RegEncoding.bit a x
  let v := RegEncoding.bit b x
  let w := RegEncoding.bit c x
  let parity := (u ^^ v) ^^ w
  let carry := (u && v) || (u && w) || (v && w)
  RegEncoding.writeNat (qubitReg t) (if carry then 1 else 0)
    (RegEncoding.writeNat (qubitReg s) (if parity then 1 else 0) x)

variable (a b c s t : ℕ)

theorem costs :
    NProg.tcost (program a b c s t) = 4 ∧
    NProg.tcost (NProg.adj (program a b c s t)) = 0 := by
  rw [tcost_adj, tcost_split]
  exact ⟨rfl, rfl⟩

private theorem adj_program :
    NProg.adj (program a b c s t) =
      [.cx c a, .cx c b, .cx c t, .andAdj a b t true true,
       .cx c b, .cx c a, .cx c s, .cx b s, .cx a s] := rfl

private theorem wireNe (hd : [a, b, c, s, t].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ s ∧ a ≠ t ∧ b ≠ c ∧ b ≠ s ∧ b ≠ t ∧ c ≠ s ∧ c ≠ t ∧ s ≠ t := by
  simpa [List.nodup_cons, and_assoc] using hd

theorem classical (hd : [a, b, c, s, t].Nodup) :
    (∀ o ∈ program a b c s t, sf_Cl o) ∧
    (∀ o ∈ NProg.adj (program a b c s t), sf_Cl o) := by
  obtain ⟨hab, hac, ha_s, hat, hbc, hbs, hbt, hcs, hct, -⟩ := wireNe a b c s t hd
  rw [adj_program]
  simp [program, List.forall_mem_cons, sf_Cl, hab, hac.symm, ha_s, hat, hbc.symm, hbs, hbt, hcs, hct]

section Basis
variable {B : Type*} [RegEncoding B]

private theorem majority (u v w : Bool) :
    ((u && v) || (u && w) || (v && w)) = (((u ^^ w) && (v ^^ w)) ^^ w) := by
  cases u <;> cases v <;> cases w <;> rfl

private theorem xorTwice (u v : Bool) : ((u ^^ v) ^^ v) = u := by
  cases u <;> cases v <;> rfl

theorem compute (hd : [a, b, c, s, t].Nodup) (x : B)
    (hs : RegEncoding.bit s x = false) (ht : RegEncoding.bit t x = false) :
    sf_runB (program a b c s t) x = output a b c s t x := by
  obtain ⟨hab, hac, ha_s, hat, hbc, hbs, hbt, hcs, hct, hst⟩ := wireNe a b c s t hd
  apply sf_runB_eq_of_bits
  intro q
  by_cases hq : q = a ∨ q = b ∨ q = c ∨ q = s ∨ q = t
  · rcases hq with h | h | h | h | h <;> subst q <;>
      simp only [program, sf_runF_cons, sf_runF_nil, sf_stepF_cx, sf_stepF_and,
        Function.update_apply, sf_bits_apply, output, sf_bit_wq, *, hab.symm, hac.symm,
        ha_s.symm, hat.symm, hbc.symm, hbs.symm, hbt.symm, hst.symm, ↓reduceIte,
        Bool.false_xor, Bool.decide_eq_true, xorTwice, majority]
  · simp only [not_or] at hq
    obtain ⟨hqa, hqb, hqc, hqs, hqt⟩ := hq
    rw [sf_runF_of_not_mem]
    · simp only [sf_bits_apply, output, sf_bit_wq, hqt, hqs, ↓reduceIte]
    · simp [program, List.flatMap_cons, NOp.qubits, hqa, hqb, hqc, hqs, hqt]

theorem uncompute (hd : [a, b, c, s, t].Nodup) (x : B)
    (hs : RegEncoding.bit s x = false) (ht : RegEncoding.bit t x = false) :
    sf_AndF (NProg.adj (program a b c s t)) (sf_bits (output a b c s t x)) ∧
    sf_runB (NProg.adj (program a b c s t)) (output a b c s t x) = x := by
  obtain ⟨hab, hac, ha_s, hat, hbc, hbs, hbt, hcs, hct, hst⟩ := wireNe a b c s t hd
  rw [adj_program]
  constructor
  · -- At AND†, the first three CXs have restored the two controls and their product.
    simp only [sf_AndF_cons_cx, sf_AndF_cons_andAdj, sf_AndF_nil, and_true, sf_stepF_cx,
      Function.update_apply, sf_bits_apply, output, sf_bit_wq, *, hab.symm, hac.symm,
      hat.symm, hbc.symm, hbt.symm, hst.symm, ↓reduceIte, Bool.decide_eq_true, majority, xorTwice]
  · apply sf_runB_eq_of_bits
    intro q
    by_cases hq : q = a ∨ q = b ∨ q = c ∨ q = s ∨ q = t
    · rcases hq with h | h | h | h | h <;> subst q <;>
        simp only [sf_runF_cons, sf_runF_nil, sf_stepF_cx, sf_stepF_andAdj,
          Function.update_apply, sf_bits_apply, output, sf_bit_wq, *, hab.symm, hac.symm,
          ha_s.symm, hat.symm, hbc.symm, hbs.symm, hbt.symm, hst.symm, ↓reduceIte,
          Bool.decide_eq_true, majority, xorTwice, Bool.xor_self]
    · simp only [not_or] at hq
      obtain ⟨hqa, hqb, hqc, hqs, hqt⟩ := hq
      rw [sf_runF_of_not_mem]
      · simp only [sf_bits_apply, output, sf_bit_wq, hqt, hqs, ↓reduceIte]
      · simp [List.flatMap_cons, NOp.qubits, hqa, hqb, hqc, hqs, hqt]

end Basis

end Shor.VE2.Native.HeapFullAdder
