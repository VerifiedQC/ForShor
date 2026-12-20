import ForShor.Extensions.VE2.HeapSemantic
import ForShor.ShorVerification.Implementation.Shor.Proofs.NaiveShor.OrderFindingAnalysis

namespace Shor.VE2.ChunkLaw

open scoped Classical
noncomputable section

variable (τ : ℚ) (wz A : ℕ)

/-- Evaluate the chunk on the restriction of the original input to its indices. -/
def lookup (B : List ℕ) (z : ℕ → Bool) : ℕ :=
  (B.map fun j => if z j then Leaf.encC τ wz A j else 0).sum % 2 ^ A

/-- Bit of the OR of all table entries. The address outside B is immaterial. -/
def possible (B : List ℕ) (i : ℕ) : Prop :=
  ∃ a : ℕ → Bool, (lookup τ wz A B a).testBit i = true

/-- A retained wire contributes even when its current value is false. -/
def entry (B : List ℕ) (z : ℕ → Bool) (i : ℕ) : Option Bool :=
  if possible τ wz A B i then some ((lookup τ wz A B z).testBit i) else none

def entries (chunks : List (List ℕ)) (z : ℕ → Bool) (i : ℕ) : List Bool :=
  chunks.filterMap fun B => entry τ wz A B z i

def columns (chunks : List (List ℕ)) (z : ℕ → Bool) : List (List Bool) :=
  (List.range A).map (entries τ wz A chunks z)

theorem entry_none_iff (B : List ℕ) (z : ℕ → Bool) (i : ℕ) :
    entry τ wz A B z i = none ↔
      ∀ a : ℕ → Bool, (lookup τ wz A B a).testBit i = false := by
  constructor
  · intro h a
    cases hb : (lookup τ wz A B a).testBit i with
    | false => rfl
    | true =>
      have hp : possible τ wz A B i := ⟨a, hb⟩
      rw [entry, if_pos hp] at h
      contradiction
  · intro h
    unfold entry
    apply if_neg
    rintro ⟨a, ha⟩
    rw [h a] at ha
    contradiction

theorem entry_count (B : List ℕ) (z : ℕ → Bool) (i : ℕ) :
    (entry τ wz A B z i).toList.count true = ((lookup τ wz A B z).testBit i).toNat := by
  by_cases hp : possible τ wz A B i
  · rw [entry, if_pos hp]
    cases (lookup τ wz A B z).testBit i <;> rfl
  · have h : entry τ wz A B z i = none := if_neg hp
    rw [h, (entry_none_iff τ wz A B z i).mp h z] <;> rfl

theorem weighted_chunk (B : List ℕ) (z : ℕ → Bool) :
    HeapCopies.weighted A (fun i => (entry τ wz A B z i).toList) =
      (lookup τ wz A B z : ℤ) := by
  have hv : lookup τ wz A B z < 2 ^ A := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have bits := Shor.sum_two_pow_toNat_testBit A (lookup τ wz A B z) hv
  simpa only [HeapCopies.weighted, entry_count, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ℤ)) bits

private theorem entries_cons (B : List ℕ) (bs : List (List ℕ)) (z : ℕ → Bool) (i : ℕ) :
    entries τ wz A (B :: bs) z i =
      (entry τ wz A B z i).toList ++ entries τ wz A bs z i := by
  cases h : entry τ wz A B z i <;> simp [entries, List.filterMap_cons, h]

theorem weighted_entries (chunks : List (List ℕ)) (z : ℕ → Bool) :
    HeapCopies.weighted A (entries τ wz A chunks z) =
      ((chunks.map fun B => lookup τ wz A B z).sum : ℕ) := by
  induction chunks with
  | nil => simp [HeapCopies.weighted, entries]
  | cons B bs ih =>
    rw [funext (entries_cons τ wz A B bs z), HeapCopies.weighted_append,
      weighted_chunk, ih, List.map_cons, List.sum_cons, Nat.cast_add]

theorem columns_length (chunks : List (List ℕ)) (z : ℕ → Bool) :
    (columns τ wz A chunks z).length = A := by
  simp only [columns, List.length_map, List.length_range]

theorem columns_get (chunks : List (List ℕ)) (z : ℕ → Bool) (i : ℕ) (hi : i < A) :
    (columns τ wz A chunks z)[i]? = some (entries τ wz A chunks z i) := by
  have h : i < (columns τ wz A chunks z).length := by rwa [columns_length]
  rw [List.getElem?_eq_getElem h]
  simp only [columns, List.getElem_map, List.getElem_range]

theorem columns_shape (chunks : List (List ℕ)) (z z' : ℕ → Bool) :
    (columns τ wz A chunks z).map List.length = (columns τ wz A chunks z').map List.length := by
  simp only [columns, List.map_map]
  apply congrArg (fun f : ℕ → ℕ => (List.range A).map f)
  funext i
  change (entries τ wz A chunks z i).length = (entries τ wz A chunks z' i).length
  induction chunks with
  | nil => rfl
  | cons B bs ih =>
    simp only [entries_cons, List.length_append, ih]
    by_cases hp : possible τ wz A B i <;> simp [entry, hp]

theorem mass_eq_lookups (chunks : List (List ℕ)) (z : ℕ → Bool) :
    HeapSweep.mass (columns τ wz A chunks z) = (chunks.map fun B => lookup τ wz A B z).sum := by
  apply Int.ofNat_inj.mp
  rw [HeapSemantic.mass_eq_weighted, columns_length]
  refine Eq.trans ?_ (weighted_entries τ wz A chunks z)
  unfold HeapCopies.weighted
  apply Finset.sum_congr rfl
  intro i hi
  simp only [columns_get τ wz A chunks z i (Finset.mem_range.mp hi), Option.getD_some]

theorem lookups_mod_flatten (chunks : List (List ℕ)) (z : ℕ → Bool) :
    (chunks.map fun B => lookup τ wz A B z).sum % 2 ^ A =
      (chunks.flatten.map fun j => if z j then Leaf.encC τ wz A j else 0).sum % 2 ^ A := by
  induction chunks with
  | nil => rfl
  | cons B bs ih =>
    rw [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append]
    have head : lookup τ wz A B z % 2 ^ A =
        (B.map fun j => if z j then Leaf.encC τ wz A j else 0).sum % 2 ^ A :=
      Nat.mod_mod _ _
    rw [Nat.add_mod, head, ih, ← Nat.add_mod]

theorem lookups_mod_encY (chunks : List (List ℕ))
    (partition : chunks.flatten.Perm (List.range wz)) (z : ℕ → Bool) :
    (chunks.map fun B => lookup τ wz A B z).sum % 2 ^ A = Leaf.encY τ wz A z := by
  rw [lookups_mod_flatten, Leaf.encY,
    (partition.map (fun j => if z j then Leaf.encC τ wz A j else 0)).sum_eq]

/-- ChunkLaw (U1/U5): empty incoming carries, no negative literals, zero offset. -/
theorem sweep_eq_encY (chunks : List (List ℕ))
    (partition : chunks.flatten.Perm (List.range wz)) (z : ℕ → Bool) :
    let out := HeapSweep.sweep (columns τ wz A chunks z) [] 0
    out.bits.length = A ∧ HeapSweep.value out.bits = Leaf.encY τ wz A z := by
  intro out
  obtain ⟨hlen, hval⟩ := HeapSweep.sweep_spec (columns τ wz A chunks z) 0
  refine ⟨hlen.trans (columns_length τ wz A chunks z), hval.trans ?_⟩
  rw [Nat.add_zero, columns_length, mass_eq_lookups, lookups_mod_encY τ wz A chunks partition z]

theorem sparse_witness :
    let chunks : List (List ℕ) := [[0, 1], [2]]
    chunks.flatten.Perm (List.range 3) ∧
      columns (1/3) 3 3 chunks (fun _ => true) = [[true, true], [true], [true, true]] ∧
      columns (1/3) 3 3 chunks (fun _ => false) = [[false, false], [false], [false, false]] ∧
      Leaf.encY (1/3) 3 3 (fun _ => true) = 4 := by
  -- The all-true address realizes the full support of each of these two tables.
  have first : lookup (1/3) 3 3 [0, 1] (fun _ => true) = 7 := by decide +kernel
  have last : lookup (1/3) 3 3 [2] (fun _ => true) = 5 := by decide +kernel
  have p0 : possible (1/3) 3 3 [0, 1] 0 := ⟨fun _ => true, by rw [first] <;> decide⟩
  have p1 : possible (1/3) 3 3 [0, 1] 1 := ⟨fun _ => true, by rw [first] <;> decide⟩
  have p2 : possible (1/3) 3 3 [0, 1] 2 := ⟨fun _ => true, by rw [first] <;> decide⟩
  have q0 : possible (1/3) 3 3 [2] 0 := ⟨fun _ => true, by rw [last] <;> decide⟩
  have q2 : possible (1/3) 3 3 [2] 2 := ⟨fun _ => true, by rw [last] <;> decide⟩
  have q1 : ¬ possible (1/3) 3 3 [2] 1 := by
    rintro ⟨a, ha⟩
    have h : (lookup (1/3) 3 3 [2] a).testBit 1 = false := by
      simp only [lookup, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      cases a 2 <;> decide +kernel
    rw [h] at ha
    contradiction
  dsimp only
  refine ⟨List.Perm.refl _, ?_, ?_, by decide +kernel⟩
  all_goals
    simp only [columns, show List.range 3 = [0, 1, 2] by rfl, List.map_cons, List.map_nil,
      entries_cons, entry, if_pos p0, if_pos p1, if_pos p2, if_pos q0, if_neg q1, if_pos q2,
      first, last] <;> decide +kernel

end
end Shor.VE2.ChunkLaw
