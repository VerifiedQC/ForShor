import ForShor.Extensions.VE2.ForwardLookup

open Shor Shor.W1 Shor.W1.Lookup

namespace Shor.VE2.Native.Forward

theorem walk (n : ℕ) (Z : ℕ → List ℕ) (f : ℕ → NProg)
    (h : ∀ i < n, Rule (Z i) (Z (i+1)) (f i)) :
    Rule (Z 0) (Z n) ((List.range n).flatMap f) := by
  induction n with
  | zero => exact noop _
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (ih fun i hi => h i (by omega)).seq (h n (by omega))

theorem Rule.input {A B C : List ℕ} {p : NProg} (h : B ⊆ A) (hp : Rule B C p) : Rule A C p :=
  fun S hs => hp S (fun t ht => hs t (h ht))

private def unused (oh anc : Reg) (k : ℕ) :=
  ((List.range oh.width).filter (k ≤ ·)).map (qAt oh) ++ anc.qubits

private theorem unused_mem (oh anc : Reg) (k t : ℕ) : t ∈ unused oh anc k ↔
    (∃ j, (j < oh.width ∧ k ≤ j) ∧ qAt oh j = t) ∨ t ∈ anc.qubits := by
  simp [unused]

private theorem unused_sub (oh anc : Reg) {i j : ℕ} (h : i ≤ j) : unused oh anc j ⊆ unused oh anc i := by
  intro t ht
  rw [unused_mem] at ht ⊢
  rcases ht with ⟨a, ⟨ha,hj⟩, rfl⟩ | ht
  · exact Or.inl ⟨a, ⟨ha, h.trans hj⟩, rfl⟩
  · exact Or.inr ht

private theorem old (oh anc : Reg) (hd : oh.qubits.Disjoint anc.qubits)
    {k j : ℕ} (hj : j < k) (hb : j < oh.width) : qAt oh j ∉ unused oh anc k := by
  rw [unused_mem]
  rintro (⟨i, ⟨hi, h⟩, he⟩ | ha)
  · have := qAt_inj oh hi hb he; omega
  · exact hd (qAt_mem _ hb) ha

private theorem external (oh anc : Reg) {q : ℕ} (h : q ∉ oh.qubits) (g : q ∉ anc.qubits) (k : ℕ) :
    q ∉ unused oh anc k := by
  rw [unused_mem]
  rintro (⟨j, ⟨hj, _⟩, rfl⟩ | hg)
  · exact h (qAt_mem _ hj)
  · exact g hg

theorem skipCX {S : List ℕ} {a b : ℕ} (ha : a ∉ S) (hb : b ∉ S) : Rule S S [.cx a b] := by
  apply skip (fun _ => rfl)
  intro x hx h
  simp [NOp.qubits] at h
  rcases h with rfl | rfl <;> contradiction

private theorem node (oh anc : Reg) (hd : oh.qubits.Disjoint anc.qubits) (q p k : ℕ)
    (hq : q ∉ oh.qubits) (ha : q ∉ anc.qubits) (hp : p < k) (hk : k + 1 < oh.width) :
    Rule (unused oh anc k) (unused oh anc (k+2))
      [.and (qAt oh p) q (qAt oh (k+1)) true true, .cx (qAt oh p) (qAt oh k),
       .cx (qAt oh (k+1)) (qAt oh k)] := by
  have h1 := old oh anc hd (k := k+2) (j := p) (by omega) (by omega)
  have h2 := old oh anc hd (k := k+2) (j := k) (by omega) (by omega)
  have h3 := old oh anc hd (k := k+2) (j := k+1) (by omega) hk
  have hs : Separate (qAt oh p) q (qAt oh (k+1)) := by
    refine ⟨fun e => hq (e ▸ qAt_mem oh (by omega : p < oh.width)), ?_, fun e => hq (e.symm ▸ qAt_mem oh hk)⟩
    intro e; have := qAt_inj oh (by omega : p < oh.width) hk e; omega
  have ht : qAt oh (k+1) ∈ unused oh anc k := (unused_mem _ _ _ _).mpr
    (Or.inl ⟨_, ⟨hk, by omega⟩, rfl⟩)
  have h : Rule (unused oh anc k) (unused oh anc (k+2)) [.and (qAt oh p) q (qAt oh (k+1)) true true] := by
    apply reserve hs ht
    intro x hx
    exact ⟨unused_sub oh anc (by omega : k ≤ k+2) hx, fun e => h1 (e ▸ hx),
      fun e => external oh anc hq ha _ (e ▸ hx), fun e => h3 (e ▸ hx)⟩
  exact h.seq ((skipCX h1 h2).seq (skipCX h3 h2))

theorem oneHot (oh anc : Reg) (bits : List ℕ) (hw : oh.width = 2 ^ (bits.length+1) - 2)
    (hd : oh.qubits.Disjoint anc.qubits) (ho : bits.Disjoint oh.qubits) (ha : bits.Disjoint anc.qubits) :
    Rule (oh.qubits ++ anc.qubits) anc.qubits (oneHotOps oh bits) := by
  cases bits with
  | nil => exact Rule.weaken (List.subset_append_right _ _) (noop _)
  | cons b rest =>
    rw [List.length_cons] at hw
    have bound : ∀ i ≤ rest.length, 2 ^ (i+2) ≤ oh.width + 2 := by
      intro i hi
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+2 ≤ rest.length+1+1)
      omega
    let Z := fun i => unused oh anc (2 ^ (i+2) - 2)
    have base : 2 ≤ oh.width := by have := bound 0 (Nat.zero_le _); norm_num at this; omega
    have hb : b ∉ Z 0 := external oh anc (ho List.mem_cons_self) (ha List.mem_cons_self) _
    have h0 : ohQ oh 1 0 ∉ Z 0 := old oh anc hd (j := 0) (k := 2) (by decide) (by omega)
    have h1 : ohQ oh 1 1 ∉ Z 0 := old oh anc hd (j := 1) (k := 2) (by decide) (by omega)
    have hx : Rule (Z 0) (Z 0) [.x (ohQ oh 1 0)] := skip (fun _ => rfl) (by
      intro x h hx; simp [NOp.qubits] at hx; exact h0 (hx ▸ h))
    have hsub : Z 0 ⊆ oh.qubits ++ anc.qubits := by
      intro x h
      rcases (unused_mem _ _ _ _).mp h with ⟨j, ⟨hj,_⟩,rfl⟩ | h
      · exact List.mem_append_left _ (qAt_mem _ hj)
      · exact List.mem_append_right _ h
    rw [oneHotOps]
    refine Rule.weaken (B := Z rest.length) (List.subset_append_right _ _) ?_
    refine (Rule.input hsub ((skipCX hb h0).seq (hx.seq (skipCX hb h1)))).seq ?_
    apply walk rest.length Z
    intro d hd'
    let Y := fun i => unused oh anc (2 ^ (d+2) - 2 + 2*i)
    have pow := Nat.one_le_two_pow (n := d)
    have hw' := bound (d+1) hd'
    have endY : Z (d+1) = Y (2 ^ (d+1)) := by
      unfold Z Y
      congr 1
      simp only [pow_succ]; omega
    rw [endY]
    change Rule (Y 0) _ _
    apply walk _ Y
    intro i hi
    have hbit : rest.getD d 0 ∈ b :: rest := List.mem_cons_of_mem _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd']; exact List.getElem_mem _)
    unfold Y ohQ
    rw [show 2^(d+2)-2+2*(i+1) = 2^(d+2)-2+2*i+2 by omega, ← Nat.add_assoc _ (2*i) 1]
    apply node oh anc hd _ _ _ (ho hbit) (ha hbit)
    · simp only [pow_succ] at hi ⊢; omega
    · simp only [pow_succ] at hi hw' ⊢; omega

private theorem undo (oh : Reg) (bits : List ℕ) (A : List ℕ) : Rule A [] (oneHotUndo oh bits) := by
  intro S _
  refine ⟨?_, by simp⟩
  have h : ∀ u ∈ oneHotOps oh bits, ∀ T, need u.inv T = true := by
    cases bits with
    | nil => simp [oneHotOps]
    | cons b rest =>
      intro u hu T
      rw [oneHotOps] at hu
      rcases List.mem_append.mp hu with h | h
      · simp at h; rcases h with rfl | rfl | rfl <;> rfl
      · obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp h
        obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hd
        simp at hi; rcases hi with rfl | rfl | rfl <;> rfl
  have all : ∀ l : NProg, (∀ u ∈ l, ∀ T, need u.inv T = true) → ∀ T, Plan (l.map NOp.inv) T = true := by
    intro l hl
    induction l with
    | nil => exact fun _ => rfl
    | cons u l ih =>
      intro T
      simp [Plan, hl u List.mem_cons_self, ih (fun x hx => hl _ (List.mem_cons_of_mem _ hx))]
  exact all _ (fun u hu => h u (List.mem_reverse.mp hu)) S

theorem erase (A bank oh anc : Reg) (B : ℕ → ℕ) (o : ℕ) (hc : 2 ≤ A.width)
    (hw : oh.width = 2 ^ (A.width / 2 + 1) - 2)
    (ho : A.qubits.Disjoint oh.qubits) (ha : A.qubits.Disjoint anc.qubits)
    (hbo : bank.qubits.Disjoint oh.qubits) (hba : bank.qubits.Disjoint anc.qubits)
    (hd : oh.qubits.Disjoint anc.qubits) :
    Rule (oh.qubits ++ anc.qubits) [] (eraseN A bank oh anc B o) := by
  have hsep : ∀ q ∈ bank.qubits, (oh.qubits ++ anc.qubits).Disjoint [q] := by
    intro q hq x hx he
    rw [List.mem_singleton.mp he] at hx
    exact (List.mem_append.mp hx).elim (hbo hq) (hba hq)
  have lo : loBits A ⊆ A.qubits := by intro q h; exact List.mem_of_mem_take (List.mem_reverse.mp h)
  have hi : hiBits A ⊆ A.qubits := by intro q h; exact List.mem_of_mem_drop (List.mem_reverse.mp h)
  have hw' : oh.width = 2 ^ ((loBits A).length+1) - 2 := by
    have le : A.width / 2 ≤ A.qubits.length := Nat.div_le_self _ _
    rw [loBits, List.length_reverse, List.length_take, min_eq_left le, hw]
  have hh : (hiBits A ++ anc.qubits).Nodup := List.nodup_append.mpr
    ⟨List.nodup_reverse.mpr A.nodup.drop, anc.nodup, fun _ h _ h' e => ha (hi h) (e.symm ▸ h')⟩
  have hn : hiBits A ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [hiBits, List.length_reverse, List.length_drop]
    change 0 < A.width - A.width / 2
    omega
  unfold eraseN
  refine Rule.seq (Rule.seq (Rule.seq (Rule.seq (B := oh.qubits ++ anc.qubits) ?_ ?_) (oneHot oh anc _ hw' hd
    (fun _ h => ho (lo h)) (fun _ h => ha (lo h)))) ?_) (undo _ _ anc.qubits)
  · apply skipMap; exact fun q hq => skip (fun _ => rfl) (hsep q hq)
  · apply skipMap; exact fun q hq => skip (fun _ => rfl) (hsep q hq)
  · apply unary _ _ _ hn hh
    intro S hS i c hctl
    unfold eraseLeaf
    apply skipMap
    intro j hj
    have hj' := List.mem_range.mp hj
    have hm : ohQ oh (A.width / 2) j ∈ oh.qubits := by
      apply qAt_mem
      have hpow : 2 ^ 1 ≤ 2 ^ (A.width / 2) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [hw, pow_succ]; omega
    apply skip (fun _ => rfl)
    intro q hq h
    simp [NOp.qubits] at h
    rcases h with rfl | rfl
    · contradiction
    · exact hd hm (hS hq)

end Shor.VE2.Native.Forward

#print axioms Shor.VE2.Native.Forward.erase
