import ForShor.Extensions.VE2.Windowed.GeoGood

namespace Shor.VE2.Native.Visit.Geo

variable (d k r A : ℕ)

theorem cost_append (xs ys : List Block) : cost (xs ++ ys) = cost xs + cost ys := by
  induction xs with
  | nil => simp [cost]
  | cons x xs ih => simp only [List.cons_append, cost, ih, Nat.add_assoc]

theorem costPrefix (hr : 0 < r) (hrk : r ≤ k) (T : List ℕ) (t : ℕ) (ht : t ≤ d) :
    cost ((List.range t).map (block d k r A T)) = t * c k := by
  induction t with
  | zero => simp [cost]
  | succ t ih =>
    have htd : t < d := ht
    have hlen : (block d k r A T t).B.length = k := by
      rw [(shape d k r A hr hrk T t htd.le).2.1, b, if_neg htd.ne]
    rw [List.range_succ, List.map_append, cost_append, ih htd.le, Nat.succ_mul]
    simp only [List.map_cons, List.map_nil, cost, hlen, Nat.add_zero, c]

theorem cost_blocks (hr : 0 < r) (hrk : r ≤ k) (T : List ℕ) :
    cost (bs d k r A T) = d * c k + c r := by
  have hlen : (block d k r A T d).B.length = r := by
    rw [(shape d k r A hr hrk T d le_rfl).2.1, b, if_pos rfl]
  rw [bs, List.range_succ, List.map_append, cost_append,
    costPrefix d k r A hr hrk T d le_rfl]
  simp only [List.map_cons, List.map_nil, cost, hlen, Nat.add_zero, c]

theorem geometry (τ : ℚ) (hr : 0 < r) (hrk : r ≤ k) (hA : 0 < A) (hk : k - 1 ≤ A) :
    let xs := bs d k r A (E d k r A τ).bits.reverse
    let F := (E d k r A τ).next
    (xs.map Block.B).flatten.Perm (List.range (w d k r)) ∧
      w d k r ≤ n d k r A ∧ δ r ≤ A ∧
      Good (src d k r A) (w d k r) A (n d k r A) (δ r) F xs ∧
      F ≤ (SparseJoin.joined (src d k r A) τ (w d k r) A (n d k r A) (xs.map Block.B)
        (Q (src d k r A) τ (w d k r) A xs)).next ∧
      cost xs = d * c k + c r := by
  intro xs F
  have hmap : xs.map Block.B = chunks d k r :=
    map_blocks d k r A hr hrk (E d k r A τ).bits.reverse
  rw [hmap, flatten_chunks]
  refine ⟨List.Perm.refl _, Nat.le_add_right _ _, Nat.le_trans (Nat.sub_le_sub_right hrk 1) hk,
    ?_, le_rfl, cost_blocks d k r A hr hrk _⟩
  obtain ⟨hlen, hT, hF⟩ := heap d k r A τ hA
  refine combine d k r A hr hrk hk (E d k r A τ).bits.reverse F hlen hT hF
    (List.range (d + 1)) ?_ ?_
  · apply List.pairwise_lt_range
  · intro i hi
    exact Nat.le_of_lt_succ (List.mem_range.mp hi)

#print axioms geometry

end Shor.VE2.Native.Visit.Geo
