import ForShor.Extensions.VE2.PhaseWord
import ForShor.ShorVerification.Model.Standard.LowGates

namespace Shor.VE2.Native.Fused60

theorem cnt_const_map (F : NOp → ℕ) (l : List ℕ) (f : ℕ → NOp)
    (h : ∀ a, F (f a) = 0) : cnt F (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, cnt_cons, h, ih, Nat.zero_add]

set_option maxHeartbeats 800000 in
theorem add_counts (q : ℕ → ℕ) (i : ℕ) :
    (add q i).tcost = 122 ∧ (add q i).numMeas = 30 := by
  change cnt NOp.tcost (add q i) = 122 ∧ cnt NOp.numMeas (add q i) = 30
  unfold add
  dsimp only
  simp only [cnt_append]
  rw [cnt_flatMap_const NOp.tcost (List.range 29) _ 4 (by intros; rfl),
      cnt_flatMap_const NOp.tcost (List.range 30).reverse _ 0 (by intros; rfl),
      cnt_flatMap_const NOp.numMeas (List.range 29) _ 0 (by intros; rfl),
      cnt_flatMap_const NOp.numMeas (List.range 30).reverse _ 1 (by intros; rfl),
      List.length_reverse, List.length_range, List.length_range]
  constructor <;> rfl

private theorem invert_counts (q : ℕ → ℕ) (i : ℕ) (correction : Bool) :
    (invert q i correction).tcost = 0 ∧ (invert q i correction).numMeas = 0 := by
  change cnt NOp.tcost (invert q i correction) = 0 ∧ cnt NOp.numMeas (invert q i correction) = 0
  unfold invert
  dsimp only
  split
  · constructor <;> apply cnt_const_map <;> intro a <;> rfl
  · simp only [cnt_append]
    rw [cnt_const_map NOp.tcost _ (NOp.cx (q (76-i))) (by intros; rfl),
        cnt_const_map NOp.numMeas _ (NOp.cx (q (76-i))) (by intros; rfl)]
    split <;> constructor <;> rfl

theorem row_counts (q : ℕ → ℕ) (i : ℕ) (correction : Bool) :
    (row q i correction).tcost = 122 ∧ (row q i correction).numMeas = 30 := by
  obtain ⟨ht, hm⟩ := invert_counts q i correction
  obtain ⟨atc, am⟩ := add_counts q i
  simp only [row, NProg.tcost_append, NProg.numMeas_append, ht, hm, atc, am,
    Nat.zero_add, Nat.add_zero, and_self]

theorem body_counts (q : ℕ → ℕ) :
    (body q).tcost = 9516 ∧ (body q).numMeas = 2340 := by
  have ht := cnt_flatMap_const NOp.tcost (List.range 77)
      (fun i => row q i false) 122 (fun i _ => (row_counts q i false).1)
  have hm := cnt_flatMap_const NOp.numMeas (List.range 77)
      (fun i => row q i false) 30 (fun i _ => (row_counts q i false).2)
  obtain ⟨ct, cm⟩ := row_counts q 0 true
  change cnt NOp.tcost (row q 0 true) = 122 at ct
  change cnt NOp.numMeas (row q 0 true) = 30 at cm
  change cnt NOp.tcost (body q) = 9516 ∧ cnt NOp.numMeas (body q) = 2340
  simp only [body, cnt_append, ht, hm, ct, cm, List.length_range]
  rw [cnt_const_map NOp.tcost (List.range 76) (fun i => .rot (q (77+i)) 1 false) (by intros; rfl),
      cnt_const_map NOp.numMeas (List.range 76) (fun i => .rot (q (77+i)) 1 false) (by intros; rfl)]
  constructor <;> rfl

theorem leaf_counts : leaf.tcost = 21148 ∧ leaf.numMeas = 5248 := by
  obtain ⟨x, y, _, _, h, _⟩ := Wired.wired60_witness (qs := Shor.Model.qs)
  have ht : heap.prog.tcost = 4 * 2908 := h.t
  have hm : heap.prog.numMeas = 0 := h.meas
  have rt : (NProg.adj heap.prog).tcost = 0 := h.rev
  have rm : (NProg.adj heap.prog).numMeas = 2908 := h.erase
  obtain ⟨bt, bm⟩ := body_counts (place heap.bits)
  unfold leaf
  rw [NProg.tcost_append, NProg.tcost_append, ht, bt, rt,
    NProg.numMeas_append, NProg.numMeas_append, hm, bm, rm]
  constructor <;> rfl

end Shor.VE2.Native.Fused60
