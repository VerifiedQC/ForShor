import ForShor.Extensions.VE2.HeapNAF

namespace Shor.VE2.HeapDigits

open Shor.AF.Kick

/-- HeapDigits, constant component, including the signed top coefficient. -/
theorem retained_encC (τ : ℚ) (wz A j : ℕ) (hA : 1 ≤ A) (hj : j < wz) :
    let C := (Leaf.encC τ wz A j : ℤ)
    let rows := rowsOfK (C % (2 : ℤ) ^ A).toNat A 0
    let pos := (rows.filter fun r => r.2 == 1).map (·.1)
    let negCols := (rows.filter fun r => r.2 == -1).map (·.1)
    ((pos.map fun i => (2 : ℤ) ^ i).sum - (negCols.map fun i => (2 : ℤ) ^ i).sum) %
      (2 : ℤ) ^ A = C % (2 : ℤ) ^ A := by
  intro C rows pos negCols
  exact (congrArg (fun s : ℤ => s % (2 : ℤ) ^ A) (split_weights C A hA)).trans
    (retained_digits C A hA).2.2

private theorem sum_columns (M : ℤ) (js : List ℕ) (copy weight : ℕ → ℤ) (term : ℕ → ℕ)
    (h : ∀ j ∈ js, (copy j - weight j) % M = (term j : ℤ) % M) :
    ((js.map copy).sum - (js.map weight).sum) % M = ((js.map term).sum : ℤ) % M := by
  induction js with
  | nil => simp
  | cons j tail ih =>
    have headEq := h j (List.mem_cons.mpr (Or.inl rfl))
    have tailEq := ih (fun k hk => h k (List.mem_cons.mpr (Or.inr hk)))
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [show copy j + (tail.map copy).sum - (weight j + (tail.map weight).sum) =
          (copy j - weight j) + ((tail.map copy).sum - (tail.map weight).sum) by ring]
    rw [Int.add_emod, headEq, tailEq, ← Int.add_emod]

/-- HeapDigits, whole word. K is reduced once over all negative copies, even for clear bits. -/
theorem heap_eq_encY (τ : ℚ) (wz A : ℕ) (z : ℕ → Bool) (hA : 1 ≤ A) :
    let M := (2 : ℤ) ^ A
    let js := List.range wz
    let rows := fun j => rowsOfK ((Leaf.encC τ wz A j : ℤ) % M).toNat A 0
    let pos := fun j => ((rows j).filter fun r => r.2 == 1).map (·.1)
    let negCols := fun j => ((rows j).filter fun r => r.2 == -1).map (·.1)
    let K := (-(js.map fun j => ((negCols j).map fun i => (2 : ℤ) ^ i).sum).sum) % M
    let copies := js.map fun j =>
      ((pos j).map fun i => if z j then (2 : ℤ) ^ i else 0).sum +
      ((negCols j).map fun i => if z j then (0 : ℤ) else 2 ^ i).sum
    (copies.sum + K) % M = (Leaf.encY τ wz A z : ℤ) := by
  intro M js rows pos negCols K copies
  let weight := fun j => ((negCols j).map fun i => (2 : ℤ) ^ i).sum
  let copy := fun j =>
    ((pos j).map fun i => if z j then (2 : ℤ) ^ i else 0).sum +
    ((negCols j).map fun i => if z j then (0 : ℤ) else 2 ^ i).sum
  let term := fun j => if z j then Leaf.encC τ wz A j else 0
  have zeroSum (indices : List ℕ) : (indices.map fun _ => (0 : ℤ)).sum = 0 := by
    induction indices with
    | nil => rfl
    | cons i tail ih => simp only [List.map_cons, List.sum_cons, ih, zero_add]
  have column : ∀ j ∈ js, (copy j - weight j) % M = (term j : ℤ) % M := by
    intro j hj
    by_cases hz : z j = true
    · simp only [copy, weight, term, ite_eq_left hz, zeroSum, add_zero]
      exact retained_encC τ wz A j hA (List.mem_range.mp hj)
    · simp only [copy, weight, term, ite_eq_right hz, zeroSum, zero_add, sub_self, Nat.cast_zero]
  -- Move the single reduction of K through the final reduction before summing columns.
  have reduceOffset (x y : ℤ) : (x + y % M) % M = (x + y) % M := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have castModulus : ((2 ^ A : ℕ) : ℤ) = M := by simp [M]
  change ((js.map copy).sum + (-(js.map weight).sum) % M) % M = _
  rw [reduceOffset, ← sub_eq_add_neg, Leaf.encY, Int.natCast_emod, castModulus]
  exact sum_columns M js copy weight term column

/-- The set sign bit has weight −2. Its carry at index 3 is discarded. -/
example : Leaf.sw 2 1 = -2 ∧ Leaf.encC (1/8) 2 3 1 = 6 ∧
    rowsOfK (Leaf.encC (1/8) 2 3 1 % 8) 3 0 = [(1, -1)] ∧
    Leaf.encY (1/8) 2 3 (fun j => j == 1) = 6 := by
  decide +kernel

end Shor.VE2.HeapDigits
