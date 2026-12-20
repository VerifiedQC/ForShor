import ForShor.Extensions.VE2.Windowed.GeoShape

namespace Shor.VE2.Native.Visit.Geo

variable (d k r A : ℕ)

private theorem reflected_range (lo m : ℕ) (xs : List ℕ) (f : ℕ → ℕ)
    (nd : xs.Nodup) (bound : ∀ j ∈ xs, j < m)
    (hf : ∀ j, f j = lo + (m - 1 - j)) :
    Wired.Range lo (lo + m) (xs.map f) := by
  constructor
  · unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ nd
    intro i j hi hj hij heq
    have hi' := bound i hi
    have hj' := bound j hj
    change f i = f j at heq
    rw [hf i, hf j] at heq
    apply hij
    omega
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have := bound j hj
    rw [hf j]
    omega

theorem portsAt (hr : 0 < r) (hrk : r ≤ k) (T : List ℕ) (i : ℕ) (hi : i ≤ d) :
    let x := block d k r A T i
    Wired.Range 0 (w d k r) (D (w d k r) x) ∧
      Wired.Range (p d k r A i) (p d k r A (i + 1)) (R (src d k r A) A x) := by
  intro x
  have hx := shape d k r A hr hrk T i hi
  constructor
  · have hB : x.B = B d k r i := hx.1
    have htop : i * k + b d k r i ≤ w d k r := by
      unfold b w
      split
      · subst i
        exact le_rfl
      · rw [← Nat.succ_mul]
        exact le_trans (Nat.mul_le_mul_right k (show i + 1 ≤ d by omega))
          (Nat.le_add_right _ _)
    unfold D
    rw [hB]
    have hI := (interval (i * k) (b d k r i)).2
    have hbound : ∀ j ∈ B d k r i, j < w d k r :=
      fun j hj => lt_of_lt_of_le (hI.2 j hj).2 htop
    simpa only [Nat.zero_add] using reflected_range 0 (w d k r) (B d k r i)
      (GeneralLeaf.zWire (w d k r)) hI.1 hbound (by intro j; simp [GeneralLeaf.zWire])
  · have hp : p d k r A (i + 1) = p d k r A i + A := by
      simp only [p, Nat.succ_mul, Nat.add_assoc]
    rw [hp]
    exact reflected_range (p d k r A i) A (List.range A) (src d k r A x.B)
      List.nodup_range (fun _ hj => List.mem_range.mp hj) hx.2.2.2

end Shor.VE2.Native.Visit.Geo
