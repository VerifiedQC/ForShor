import ForShor.Extensions.VE2.LoweredWinSim
import ForShor.Extensions.VE2.LoweredPeak

/-! The skipped U4 guard still measures every AND-adjoint target. Track the target
of either orientation syntactically, so reversing a row or the tree preserves the bound. -/

namespace Shor.VE2.Native

namespace U4Targets

private def targetIn (H : List ℕ) : NOp → Prop
  | .and _ _ t _ _ | .andAdj _ _ t _ _ => t ∈ H
  | _ => True

private def confined (H : List ℕ) (p : NProg) : Prop := ∀ o ∈ p, targetIn H o

variable {H : List ℕ} {p q : NProg}

private theorem join (hp : confined H p) (hq : confined H q) : confined H (p ++ q) :=
  fun o ho => (List.mem_append.mp ho).elim (hp o) (hq o)

private theorem reverse (hp : confined H p) : confined H (NProg.adj p) := by
  intro o ho
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho
  have h := hp u (List.mem_reverse.mp hu)
  cases u <;> exact h

private theorem targets (hp : confined H p) : ∀ t ∈ adjTargets p, t ∈ H := by
  induction p with
  | nil => simp [adjTargets]
  | cons o p ih =>
    intro t ht
    rcases (adjTargets_cons o p).mp ht with ht | ht
    · have ho := hp o List.mem_cons_self
      cases o <;> simp [adjTargets] at ht
      subst t
      exact ho
    · exact ih (fun u hu => hp u (List.mem_cons_of_mem _ hu)) t ht

private theorem add (a b c : List ℕ) (hc : b.length - 1 ≤ c.length) (hs : c ⊆ H) :
    confined H (addN a b c) := by
  unfold addN
  dsimp only
  split
  · simp [confined]
  split
  · simp [confined, targetIn]
  have h0 : gq c 0 ∈ H := hs (gq_mem (by omega))
  refine join (join (join (join ?_ ?_) ?_) ?_) ?_
  · simpa [confined, targetIn] using h0
  · intro o ho
    obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp ho
    have hlen := List.mem_range.mp hd
    have ht : gq c (d + 1) ∈ H := hs (gq_mem (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · exact ht
    · trivial
  · simp [confined, targetIn]
  · intro o ho
    obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp ho
    have hlen := List.mem_range.mp (List.mem_reverse.mp hd)
    have ht : gq c (d + 1) ∈ H := hs (gq_mem (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · trivial
    · exact ht
    · trivial
    · trivial
  · simpa [confined, targetIn] using h0

private theorem extend (acc : List ℕ) (a b : ℕ) : confined H (extendN acc a b) := by
  unfold extendN
  split
  · simp [confined]
  intro o ho
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ho
  trivial

private theorem row (m g : ℕ) (work acc pd car : List ℕ) (r : U4Row) (rev : Bool)
    (hc : r.w - 1 ≤ car.length) (hs : car ⊆ H) :
    confined H (applyRowN m g work acc pd car r rev) := by
  have ha := add (operandN m g work pd r) (acc.take r.w) car (by rw [List.length_take]; omega) hs
  unfold applyRowN
  dsimp only
  split
  · exact reverse ha
  · exact ha

private theorem tree (fuel : ℕ) (x y : List ℕ) (off : ℕ) (h : off + 3 * (x.length - 1) ≤ H.length) :
    confined H (treeN H fuel x y off) := by
  have mixer (a b c d j : ℕ) (hj : j + 2 < H.length) :
      confined H (mixerN a b c d (gq H j) (gq H (j + 1)) (gq H (j + 2))) := by
    have h1 : gq H (j + 1) ∈ H := gq_mem (by omega)
    have h2 : gq H (j + 2) ∈ H := gq_mem hj
    simpa [confined, mixerN, targetIn] using And.intro h1 h2
  induction fuel generalizing x y off with
  | zero => simp [treeN, confined]
  | succ fuel ih =>
    rw [treeN]
    split
    · simp [confined]
    split
    · exact mixer _ _ _ _ _ (by omega)
    · dsimp only
      refine join (join (ih _ _ _ ?_) (ih _ _ _ ?_)) (mixer _ _ _ _ _ (by omega))
      · rw [List.length_take]; omega
      · rw [List.length_drop]; omega

private theorem greater (a b : List ℕ) (f : ℕ) (ha : 1 ≤ a.length) (h : 3 * a.length - 1 ≤ H.length) :
    confined H (greaterN a b f H) := by
  have ht := tree (H := H) a.length a.reverse b.reverse 0 (by rw [List.length_reverse]; omega)
  have hs : gq H (3 * (a.length - 1)) ∈ H := gq_mem (by omega)
  have hp := join ht (show confined H (sqcN (gq a.reverse (a.length - 1)) (gq b.reverse (a.length - 1))
      (gq H (3 * (a.length - 1))) (gq H (3 * (a.length - 1) + 1))) by
        simpa [confined, sqcN, targetIn] using hs)
  unfold greaterN
  dsimp only
  exact join (join (join hp (by simp [confined, targetIn])) (reverse hp)) (by simp [confined, targetIn])

/-- In particular, no data, work or flag bit is needed clean by the skipped guard. -/
theorem block (n m N g : ℕ) (dc work : List ℕ) (f : ℕ) (acc rp gh : List ℕ)
    (hw : 1 ≤ u4Wc n m N g) (ha : acc.length = u4Wc n m N g)
    (hg : gh.length = 3 * u4Wc n m N g - 1)
    (hr : ∀ r ∈ u4RowPlan n m N g, r.w ≤ u4Wc n m N g) :
    ∀ t ∈ adjTargets (u4Block n m N g dc work f acc rp gh), t ∈ gh := by
  let wc := u4Wc n m N g
  let car := (gh.drop wc).take (wc - 1)
  have hc : car.length = wc - 1 := by simp only [car, List.length_take, List.length_drop, wc]; omega
  have sub : car ⊆ gh := fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)
  have bound (i : ℕ) (hi : i ∈ List.range (u4RowPlan n m N g).length) :
      ((u4RowPlan n m N g).getD i ⟨0, true, 0⟩).w - 1 ≤ car.length := by
    rw [List.getD_eq_getElem _ _ (List.mem_range.mp hi), hc]
    exact Nat.sub_le_sub_right (hr _ (List.getElem_mem _)) _
  apply targets
  unfold u4Block u4BodyN
  dsimp only
  refine join (join (by simp [confined, targetIn]) ?_) (by simp [confined, targetIn])
  refine join (join (join (join (join (join ?_ (extend _ _ _)) (by simp [confined, targetIn]))
    (greater _ _ _ ?_ ?_)) (by simp [confined, targetIn])) (extend _ _ _)) ?_
  · intro o ho
    obtain ⟨i, hi, hi'⟩ := List.mem_flatMap.mp ho
    exact join (extend _ _ _) (row _ _ _ _ _ _ _ false (bound i hi) sub) o hi'
  · rw [List.length_take]; omega
  · rw [List.length_take]; omega
  · intro o ho
    obtain ⟨i, hi, hi'⟩ := List.mem_flatMap.mp ho
    exact join (row _ _ _ _ _ _ _ true (bound i (List.mem_reverse.mp hi)) sub) (extend _ _ _) o hi'

end U4Targets

open RunLayout

theorem RunLayout.u4B_adjTargets {R : RunLayout} (h : R.Shape) :
    ∀ t ∈ adjTargets R.u4B, t ∈ R.hp.qubits := by
  intro t ht
  have hp := h.hp
  have hw := wc_eq h
  have rows : ∀ r ∈ u4RowPlan R.n R.m R.N R.g, r.w ≤ R.wc := by
    rw [hw, h.n, h.m, h.N, h.g]
    exact fun r hr => (u4Rows_fixture r hr).2
  have hg : ((R.hp.qubits.drop (2 * R.wc - R.n - 1)).take (3 * R.wc - 1)).length = 3 * R.wc - 1 := by
    change 16395 ≤ R.hp.qubits.length at hp
    rw [List.length_take, List.length_drop, hw, h.n]; omega
  have ha : (R.hp.qubits.take R.wc).length = R.wc := by
    change 16395 ≤ R.hp.qubits.length at hp
    rw [List.length_take, hw]; omega
  have hm := U4Targets.block R.n R.m R.N R.g R.dc R.work.qubits R.flag _
    ((R.hp.qubits.drop R.wc).take (R.wc - R.n - 1)) _ (show 1 ≤ R.wc by omega) ha hg rows t ht
  exact List.mem_of_mem_drop (List.mem_of_mem_take hm)

end Shor.VE2.Native
