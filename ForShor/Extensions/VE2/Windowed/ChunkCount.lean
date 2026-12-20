import ForShor.Extensions.VE2.Windowed.ChunkProgram

namespace Shor.VE2.Native.ChunkProgram

private theorem weighted_query (first : ℕ) (rest scratch R : List ℕ) (T : List Bool → ℕ)
    (F : NOp → ℕ) (a d : ℕ)
    (hx : ∀ q, F (.x q) = 0) (hcx : ∀ c t, F (.cx c t) = 0)
    (ha : ∀ c q t, F (.and c q t true true) = a)
    (hd : ∀ c q t, F (.andAdj c q t true true) = d) :
    cnt F (query first rest scratch R T) =
      (2 ^ ((first :: rest).length + 1) - 4) * (a + d) := by
  have subtree (c : ℕ) (addr S : List ℕ) (U : List Bool → ℕ) :
      cnt F (below c addr S R U) = (2 ^ addr.length - 1) * (2 * (a + d)) := by
    induction addr generalizing c S U with
    | nil => simp [below, loadK, cnt_map, hcx]
    | cons q qs ih =>
      have pos : 1 ≤ 2 ^ qs.length := Nat.one_le_two_pow
      have step : 2 ^ (qs.length + 1) - 1 = 2 * (2 ^ qs.length - 1) + 1 := by
        rw [pow_succ]
        omega
      simp only [below, branch, cnt_append, cnt_cons, cnt_nil, hx, ha, hd, ih,
        List.length_cons, step]
      ring
  have pos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
  have root : 2 ^ ((first :: rest).length + 1) - 4 = (2 ^ rest.length - 1) * 4 := by
    rw [List.length_cons, pow_succ, pow_succ]
    omega
  rw [root]
  simp only [query, cnt_append, cnt_cons, cnt_nil, hx, subtree]
  ring

theorem query_count (first : ℕ) (rest scratch R : List ℕ) (T : List Bool → ℕ) :
    let p := query first rest scratch R T
    let count : ℕ := 2 ^ ((first :: rest).length + 1) - 4
    cnt NOp.nAnd p = count ∧
    cnt NOp.nAdj p = count ∧
    p.numMeas = count ∧
    p.tcost = 4 * count := by
  intro p count
  have weight := weighted_query first rest scratch R T
  have ha : cnt NOp.nAnd p = count := by
    simpa only [Nat.add_zero, Nat.mul_one] using
      weight NOp.nAnd 1 0 (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
  have hd : cnt NOp.nAdj p = count := by
    simpa only [Nat.zero_add, Nat.mul_one] using
      weight NOp.nAdj 0 1 (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
  have hm : cnt NOp.numMeas p = count := by
    simpa only [Nat.zero_add, Nat.mul_one] using
      weight NOp.numMeas 0 1 (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
  have hr : cnt NOp.rotT p = 0 := by
    simpa only [Nat.add_zero, Nat.mul_zero] using
      weight NOp.rotT 0 0 (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
  refine ⟨ha, hd, hm, ?_⟩
  rw [tcost_split, ha, hr, Nat.add_zero]

end Shor.VE2.Native.ChunkProgram
