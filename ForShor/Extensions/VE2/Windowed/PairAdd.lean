import ForShor.Extensions.VE2.Windowed.MultiplyDefs
import ForShor.Extensions.VE2.InverseOps

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.PTPMultiply

variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]

structure Workspace (s y c : Reg) (f : ℕ) (x : qs.Basis) : Prop where
  layout : EncodeY.Layout s y c
  free : EncodeY.Free s y f
  outsideCarry : f ∉ c.qubits
  flag : RegEncoding.bit f x = false
  load : RegEncoding.toNat s x = 0
  carry : RegEncoding.toNat c x = 0

def Separated (s y c : Reg) (f a b : ℕ) : Prop :=
  a ≠ b ∧ a ≠ f ∧ b ≠ f ∧ EncodeY.Free s y a ∧ EncodeY.Free s y b ∧
    a ∉ c.qubits ∧ b ∉ c.qubits

private theorem decideBitTrue (b : Bool) [inst : Decidable (b = true)] :
    @decide (b = true) inst = b := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]

private theorem computeFlag (a b f : ℕ) (x : qs.Basis)
    (hab : a ≠ b) (haf : a ≠ f) (hbf : b ≠ f) (hf : RegEncoding.bit f x = false) :
    ∃ z, EncodeY.Runs qs [NOp.and a b f true true] x z ∧
      ∀ q, RegEncoding.bit q z =
        if q = f then (RegEncoding.bit a x && RegEncoding.bit b x) else RegEncoding.bit q x := by
  have h := sf_ket_and (qs := qs) [NOp.and a b f true true]
    (by simp [sf_Cl, hab, haf, hbf]) x (by simp)
  refine ⟨sf_runB [NOp.and a b f true true] x,
    ⟨h.1, h.2, ⟨⟨hab, haf, hbf, CleanClosure.ket x hf⟩, trivial⟩⟩, ?_⟩
  intro q
  rw [sf_bit_runB, sf_runF_cons, sf_runF_nil, sf_stepF_and, Function.update_apply]
  simp only [decideBitTrue]
  simp only [sf_bits_apply, hf, Bool.false_xor]

private theorem enabledResidue (e : Bool) (k t m : ℕ) :
    ((if e then k % m else 0) + t) % m = ((if e then k else 0) + t) % m := by
  cases e with
  | false => rfl
  | true =>
    change (k % m + t) % m = (k + t) % m
    rw [Nat.add_mod (k % m) t m, Nat.mod_mod]
    exact (Nat.add_mod k t m).symm

theorem pair_runs (s y c : Reg) (f a b i j : ℕ) (x : qs.Basis)
    (hw : Workspace qs s y c f x) (hd : Separated s y c f a b) :
    EncodeY.Runs qs (pair s y c f a b i j) x
      (RegEncoding.writeNat y
        (((if RegEncoding.bit a x && RegEncoding.bit b x then 2 ^ (i + j) else 0) +
          RegEncoding.toNat y x) % 2 ^ y.width) x) := by
  obtain ⟨hab, haf, hbf, ha, hb, _, _⟩ := hd
  obtain ⟨z, start, bits⟩ := computeFlag qs a b f x hab haf hbf hw.flag
  have frame (r : Reg) (hr : f ∉ r.qubits) : RegEncoding.toNat r z = RegEncoding.toNat r x := by
    apply sf_toNat_congr
    intro q hq
    have ne : q ≠ f := fun e => hr (e ▸ hq)
    rw [bits q, if_neg ne]
  have enabled : RegEncoding.bit f z = (RegEncoding.bit a x && RegEncoding.bit b x) := by
    rw [bits f, if_pos rfl]
  have add := EncodeY.step_runs qs s y c f (2 ^ (i + j) % 2 ^ y.width) hw.layout hw.free z
    ((frame s hw.free.1).trans hw.load) ((frame c hw.outsideCarry).trans hw.carry)
  rw [enabled, frame y hw.free.2, enabledResidue] at add
  let v := ((if RegEncoding.bit a x && RegEncoding.bit b x then 2 ^ (i + j) else 0) +
    RegEncoding.toNat y x) % 2 ^ y.width
  -- Compute on the updated accumulator to witness the adjoint's input.
  have clean : RegEncoding.bit f (RegEncoding.writeNat y v x) = false :=
    (sf_bit_writeNat_out y v x f hw.free.2).trans hw.flag
  obtain ⟨w, replay, written⟩ := computeFlag qs a b f (RegEncoding.writeNat y v x) hab haf hbf clean
  have commute : w = RegEncoding.writeNat y v z := by
    apply RegEncoding.basis_ext
    intro q
    rw [written q]
    by_cases hq : q ∈ y.qubits
    · have ne : q ≠ f := fun e => hw.free.2 (e ▸ hq)
      rw [if_neg ne]
      exact RegEncoding.bit_writeNat_in y v x z q hq
    · rw [sf_bit_writeNat_out y v x a ha.2, sf_bit_writeNat_out y v x b hb.2,
        sf_bit_writeNat_out y v x q hq, sf_bit_writeNat_out y v z q hq, bits q]
  rw [commute] at replay
  have undo := EncodeY.inverse_runs qs (by simp [sf_Cl, hab, haf, hbf]) replay
  exact (start.append add).append undo

#print axioms pair_runs

end Shor.VE2.Native.PTPMultiply
