import ForShor.Extensions.VE2.Windowed.GeoDefs

namespace Shor.VE2.Native.Visit.Geo

variable (d k r A : ℕ)

-- Group 1: intervals, block shape and flattening

theorem interval (a l : ℕ) :
    (I a l).length = l ∧ Wired.Range a (a + l) (I a l) := by
  refine ⟨by simp [I], ?_, ?_⟩
  · have hinj : Function.Injective (fun j : ℕ => a + j) :=
      fun _ _ h => Nat.add_left_cancel h
    exact List.Nodup.map hinj List.nodup_range
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact ⟨Nat.le_add_right a j, Nat.add_lt_add_left (List.mem_range.mp hj) a⟩

theorem split_range (a l : ℕ) : List.range a ++ I a l = List.range (a + l) := by
  unfold I
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.range_succ, List.map_append, ← List.append_assoc, ih, Nat.add_succ,
      List.range_succ]
    rfl

theorem interval_cons (a l : ℕ) : I a (l + 1) = a :: I (a + 1) l := by
  have h : List.range (l + 1) = 0 :: I 1 l := by
    rw [Nat.add_comm l 1, ← split_range]
    rfl
  unfold I
  rw [h]
  simp [I, List.map_map, Function.comp_def, Nat.add_assoc]

theorem shape (hr : 0 < r) (hrk : r ≤ k) (T : List ℕ) (i : ℕ) (hi : i ≤ d) :
    let x := block d k r A T i
    x.B = B d k r i ∧ x.B.length = b d k r i ∧ x.B.headD 0 = i * k ∧
      ∀ j, src d k r A x.B j = p d k r A i + (A - 1 - j) := by
  have hk : 0 < k := lt_of_lt_of_le hr hrk
  have hb : 1 ≤ b d k r i := by
    unfold b
    split <;> omega
  have hB : (block d k r A T i).B = B d k r i := by
    calc
      _ = I (i * k) (b d k r i - 1 + 1) := (interval_cons _ _).symm
      _ = B d k r i := by rw [Nat.sub_add_cancel hb]; rfl
  refine ⟨hB, ?_, rfl, ?_⟩
  · rw [hB]
    exact (interval _ _).1
  · intro j
    change p d k r A (i * k / k) + (A - 1 - j) = _
    rw [Nat.mul_div_cancel i hk]

theorem map_blocks (hr : 0 < r) (hrk : r ≤ k) (T : List ℕ) :
    (bs d k r A T).map Block.B = chunks d k r := by
  unfold bs chunks
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact (shape d k r A hr hrk T i (Nat.le_of_lt_succ (List.mem_range.mp hi))).1

theorem flatten_prefix (t : ℕ) (ht : t ≤ d) :
    ((List.range t).map (B d k r)).flatten = List.range (t * k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hne : t ≠ d := by omega
    rw [List.range_succ, List.map_append, List.flatten_append, ih (by omega), Nat.succ_mul]
    simpa [B, b, hne] using split_range (t * k) k

theorem flatten_chunks : (chunks d k r).flatten = List.range (w d k r) := by
  unfold chunks
  rw [List.range_succ, List.map_append, List.flatten_append, flatten_prefix d k r d le_rfl]
  simpa [B, b, w] using split_range (d * k) r

end Shor.VE2.Native.Visit.Geo
