import ForShor.Extensions.VE2.PhaseFuse
import ForShor.Extensions.VE2.PhaseRows
import ForShor.Extensions.VE2.PhaseCounts

namespace Shor.VE2.Native.Borrowed.PhaseJoint
open Leaf PhaseRows

def operand (Y i : ℕ) (inv : Bool) : ℕ × Bool :=
  (if inv then 2 ^ 33 - 1 - kept Y i else kept Y i,
   if inv then !(guardBit Y i) else guardBit Y i)

def inputs (Y : ℕ) (x : ℕ → Bool) : List (ℕ × Bool) :=
  ((List.range 77).map fun i => operand Y i (if i = 76 then x i else !(x i))) ++
    [operand Y 0 true]

private theorem operand_lt (Y i : ℕ) (hi : i < 77) (b : Bool) :
    (operand Y i b).1 < 2^33 := by
  have h := (guard_units Y i hi).2.1
  cases b <;> simp only [operand, Bool.false_eq_true, if_false, if_true] <;> omega

private theorem input_sum (Y : ℕ) (x : ℕ → Bool) :
    (↑(((inputs Y x).map fun p => p.1 + p.2.toNat).sum : ℕ) : ℤ) +
      (finalParity Y : ℤ) * 2^32 = total Y x := by
  have data (l : List ℕ) :
      (↑((l.map fun i =>
        let p := operand Y i (if i = 76 then x i else !(x i))
        p.1 + p.2.toNat).sum : ℕ) : ℤ) = (l.map (rowAddend Y x)).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, ih]
      rfl
  unfold inputs total
  rw [List.map_append, List.sum_append, Nat.cast_add, List.map_map]
  exact congrArg (fun v => v + correctionAddend Y + (finalParity Y : ℤ) * 2^32)
    (data (List.range 77))

theorem all_rows (x z : ℕ → Bool) (B : ℕ) (hB : B < 2^30) :
    let Y := encY rec60.τ rec60.wz rec60.A z
    let xs := inputs Y x
    let out := PhaseFuse.run B xs
    xs.length = 78 ∧ (∀ p ∈ xs, p.1 < 2^33) ∧
      Grad.kick 33 (-(B : ℤ)) * out.2 * Grad.kick 33 ((finalParity Y : ℤ) * 2^32) =
        Grad.kick 33 (word 33 (leafTurn rec60.τ rec60.wx rec60.wz rec60.A rec60.b x z)) *
          Grad.kick 33 (-(out.1 : ℤ)) := by
  intro Y xs out
  have bounds : ∀ p ∈ xs, p.1 < 2^33 := by
    intro p hp
    change p ∈ inputs Y x at hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact operand_lt Y i (List.mem_range.mp hi) _
    · rw [List.mem_singleton] at h
      subst p
      exact operand_lt Y 0 (by decide) true
  refine ⟨by simp [xs, inputs], bounds, ?_⟩
  have hk := PhaseFuse.kick_modEq (w := 33) (phaseRows_rec60 x z).2
  dsimp only [out]
  rw [(PhaseFuse.phaseFuse_list B xs hB bounds).2, mul_right_comm,
    ← PhaseFuse.kick_add, show xs = inputs Y x from rfl, input_sum, hk]

end Shor.VE2.Native.Borrowed.PhaseJoint
