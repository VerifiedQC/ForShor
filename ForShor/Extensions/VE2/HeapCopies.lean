import ForShor.Extensions.VE2.HeapWord

namespace Shor.VE2.HeapCopies

open Shor.AF.Kick
open scoped BigOperators

/-- The two projections used locally in `HeapDigits.heap_eq_encY` (d = 1 or -1). -/
def positions (τ : ℚ) (wz A j : ℕ) (d : ℤ) : List ℕ :=
  let rows := rowsOfK ((Leaf.encC τ wz A j : ℤ) % (2 : ℤ) ^ A).toNat A 0
  (rows.filter fun r => r.2 == d).map (·.1)

/-- One reduction over all negative positions, independent of the control bits. -/
def offset (τ : ℚ) (wz A : ℕ) : ℤ :=
  (-(List.range wz |>.map fun j =>
    ((positions τ wz A j (-1)).map fun i => (2 : ℤ) ^ i).sum).sum) % (2 : ℤ) ^ A

/-- Emit one wire per matching occurrence, including wires whose value is false. -/
def emit (is : List ℕ) (b : Bool) (c : ℕ) : List Bool :=
  (is.filter fun i => i == c).map fun _ => b

def entries (τ : ℚ) (wz A : ℕ) (z : ℕ → Bool) (c : ℕ) : List Bool :=
  (List.range wz).flatMap fun j =>
    emit (positions τ wz A j 1) (z j) c ++
    emit (positions τ wz A j (-1)) (!(z j)) c

/-- Fresh columns in sweep order, before adding any incoming carries or K bits. -/
def columns (τ : ℚ) (wz A : ℕ) (z : ℕ → Bool) : List (List Bool) :=
  (List.range A).map (entries τ wz A z)

def weighted (A : ℕ) (xs : ℕ → List Bool) : ℤ :=
  ∑ c ∈ Finset.range A, (2 : ℤ) ^ c * ((xs c).count true : ℤ)

theorem columns_length (τ : ℚ) (wz A : ℕ) (z : ℕ → Bool) :
    (columns τ wz A z).length = A := by
  simp only [columns, List.length_map, List.length_range]

theorem columns_get (τ : ℚ) (wz A : ℕ) (z : ℕ → Bool) (c : ℕ) (hc : c < A) :
    (columns τ wz A z)[c]? = some (entries τ wz A z c) := by
  have h : c < (columns τ wz A z).length := by rwa [columns_length]
  rw [List.getElem?_eq_getElem h]
  simp only [columns, List.getElem_map, List.getElem_range]

theorem entries_length (τ : ℚ) (wz A : ℕ) (z : ℕ → Bool) (c : ℕ) :
    (entries τ wz A z c).length = ((List.range wz).map fun j =>
      (positions τ wz A j 1).count c + (positions τ wz A j (-1)).count c).sum := by
  have emitLen (is : List ℕ) (b : Bool) : (emit is b c).length = is.count c := by
    rw [emit, List.length_map, List.count_eq_length_filter]
  unfold entries
  generalize List.range wz = js
  induction js with
  | nil => simp
  | cons j tail ih =>
    simp only [List.flatMap_cons, List.length_append, emitLen, ih, List.map_cons, List.sum_cons]

theorem positions_lt (τ : ℚ) (wz A j : ℕ) (d : ℤ) (hA : 1 ≤ A) :
    ∀ i ∈ positions τ wz A j d, i < A := by
  intro i hi
  unfold positions at hi
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
  have bound := (HeapDigits.retained_digits (Leaf.encC τ wz A j : ℤ) A hA).2.1
  exact (bound r (List.mem_filter.mp hr).1).1

theorem weighted_append (A : ℕ) (xs ys : ℕ → List Bool) :
    weighted A (fun c => xs c ++ ys c) = weighted A xs + weighted A ys := by
  simp only [weighted, List.count_append, Nat.cast_add, mul_add, Finset.sum_add_distrib]

theorem weighted_emit (A : ℕ) (is : List ℕ) (b : Bool) (hi : ∀ i ∈ is, i < A) :
    weighted A (emit is b) = (is.map fun i => if b then (2 : ℤ) ^ i else 0).sum := by
  have single (i : ℕ) (hlt : i < A) :
      weighted A (emit [i] b) = if b then (2 : ℤ) ^ i else 0 := by
    unfold weighted
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hlt)]
    · cases b <;> simp [emit, List.count_cons]
    · intro c _ hne
      simp [emit, List.filter_cons, Ne.symm hne]
  induction is with
  | nil => simp [weighted, emit]
  | cons i tail ih =>
    have hlt := hi i List.mem_cons_self
    have ht := ih (fun k hk => hi k (List.mem_cons_of_mem _ hk))
    have splitHead : emit (i :: tail) b = fun c => emit [i] b c ++ emit tail b c := by
      funext c
      by_cases h : i = c <;> simp [emit, List.filter_cons, h]
    rw [splitHead, weighted_append, single i hlt, ht, List.map_cons, List.sum_cons]

theorem weighted_entries (τ : ℚ) (wz A : ℕ) (z : ℕ → Bool) (hA : 1 ≤ A) :
    weighted A (entries τ wz A z) = ((List.range wz).map fun j =>
      ((positions τ wz A j 1).map fun i => if z j then (2 : ℤ) ^ i else 0).sum +
      ((positions τ wz A j (-1)).map fun i => if z j then (0 : ℤ) else 2 ^ i).sum).sum := by
  -- Fix the signed word width while varying only the list of control indices.
  unfold entries
  generalize List.range wz = js
  induction js with
  | nil => simp [weighted]
  | cons j tail ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [weighted_append, ih, weighted_append,
        weighted_emit A _ _ (positions_lt τ wz A j 1 hA),
        weighted_emit A _ _ (positions_lt τ wz A j (-1) hA)]
    cases hz : z j <;> simp [hz]

/-- HeapCopies: read precisely the A fresh queues, least significant first. -/
theorem columns_eq_encY (τ : ℚ) (wz A : ℕ) (z : ℕ → Bool) (hA : 1 ≤ A) :
    let cols := columns τ wz A z
    (weighted A (fun c => (cols[c]?).getD []) + offset τ wz A) % (2 : ℤ) ^ A =
      (Leaf.encY τ wz A z : ℤ) := by
  intro cols
  have lookup : weighted A (fun c => (cols[c]?).getD []) = weighted A (entries τ wz A z) := by
    unfold weighted
    apply Finset.sum_congr rfl
    intro c hc
    have get : cols[c]? = some (entries τ wz A z c) :=
      columns_get τ wz A z c (Finset.mem_range.mp hc)
    simp only [get, Option.getD_some]
  rw [lookup, weighted_entries τ wz A z hA]
  exact HeapDigits.heap_eq_encY τ wz A z hA

/-- Two true copies collide behind a false copy. The signed top bit is set. -/
example : columns (15/32) 3 3 (fun j => j != 1) = [[false, true, true], [], [true]] ∧
    offset (15/32) 3 3 = 6 ∧
    (weighted 3 (fun c => ((columns (15/32) 3 3 (fun j => j != 1))[c]?).getD []) +
      offset (15/32) 3 3) % (2 : ℤ) ^ 3 = 4 := by
  refine ⟨?_, ?_, (columns_eq_encY (15/32) 3 3 (fun j => j != 1) (by decide)).trans ?_⟩
  all_goals decide +kernel

end Shor.VE2.HeapCopies
