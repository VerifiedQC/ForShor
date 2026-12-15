import ForShor.Extensions.VE2.Forward
import ForShor.Extensions.VE2.LoweredErase
import ForShor.Extensions.VE2.Proofs.QROAM

open Shor Shor.W1

namespace Shor.VE2.Native.Forward

/-- Compositional rule, with an explicit guaranteed subset at exit. -/
def Rule (A B : List ℕ) (p : NProg) : Prop :=
  ∀ S, (∀ t ∈ A, t ∈ S) → Plan p S = true ∧ ∀ t ∈ B, t ∈ post p S

theorem Rule.seq {A B C : List ℕ} {p q : NProg} (hp : Rule A B p) (hq : Rule B C q) :
    Rule A C (p ++ q) := by
  intro S h
  obtain ⟨ha, hb⟩ := hp S h
  obtain ⟨hc, hd⟩ := hq _ hb
  rw [plan_append, ha, hc]
  exact ⟨rfl, by simpa [post] using hd⟩

theorem noop (A : List ℕ) : Rule A A [] := fun _ h => ⟨rfl, h⟩

theorem Rule.weaken {A B C : List ℕ} {p : NProg} (h : C ⊆ B) (hp : Rule A B p) : Rule A C p := by
  intro S hs
  obtain ⟨a,b⟩ := hp _ hs
  exact ⟨a, fun t ht => b t (h ht)⟩

theorem loop {α : Type} {l : List α} {f : α → NProg} {A : List ℕ}
    (hf : ∀ x ∈ l, Rule A A (f x)) : Rule A A (l.flatMap f) := by
  induction l with
  | nil => exact noop _
  | cons a l ih => exact (hf a List.mem_cons_self).seq (ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)))

theorem skip {A : List ℕ} {o : NOp} (h : ∀ S, need o S = true) (hd : A.Disjoint o.qubits) :
    Rule A A [o] := by
  intro S hs
  refine ⟨by simp [Plan, h], fun t ht => ?_⟩
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hs _ ht, fun hm => hd ht (List.mem_toFinset.mp hm)⟩)

theorem skipMap {α : Type} {l : List α} {f : α → NOp} {A : List ℕ}
    (hf : ∀ x ∈ l, Rule A A [f x]) : Rule A A (l.map f) := by
  induction l with
  | nil => exact noop _
  | cons a l ih => exact (hf a List.mem_cons_self).seq (ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)))

theorem reserve {a b t : ℕ} {v w : Bool} {A B : List ℕ}
    (hd : Separate a b t) (ht : t ∈ A) (h : ∀ q ∈ B, q ∈ A ∧ q ≠ a ∧ q ≠ b ∧ q ≠ t) :
    Rule A B [.and a b t v w] := by
  intro S hs
  refine ⟨by simp [Plan, need, hd.1, hd.2.1, hd.2.2, hs _ ht], fun q hq => ?_⟩
  obtain ⟨hm, ha, hb, ht'⟩ := h q hq
  simp [post, advance, NOp.qubits, hs _ hm, ha, hb, ht']

theorem release {a b t : ℕ} {v w : Bool} {A : List ℕ}
    (ha : a ≠ t) (hb : b ≠ t) (hd : A.Disjoint [a,b,t]) : Rule A (t :: A) [.andAdj a b t v w] := by
  intro S hs
  refine ⟨rfl, ?_⟩
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hm
  · simp [post, advance, resets, ha, hb]
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hs _ hm, fun hx => hd hm (List.mem_toFinset.mp hx)⟩)

private theorem tree (act : ℕ → ℕ → NProg)
    (ctl : ℕ) (sel anc : List ℕ) (l : ℕ) (hd : (ctl :: sel ++ anc).Nodup)
    (leaf : ∀ A ⊆ anc, ∀ i c, c ∉ A → Rule A A (act i c)) :
    Rule anc anc (segtree act ctl sel anc l) := by
  induction sel generalizing ctl anc l with
  | nil =>
    simp only [segtree]
    exact leaf _ (List.Subset.refl _) _ _ (List.nodup_cons.mp hd).1
  | cons q sel ih =>
    cases anc with
    | nil => exact noop _
    | cons t anc =>
      simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append,
        not_or, List.nodup_append] at hd
      obtain ⟨⟨hcq, _, hct, hc⟩, ⟨_, hqt, hq⟩, hsel, ⟨ht, hn⟩, hs⟩ := hd
      have sub : (t :: sel ++ anc).Nodup := by
        simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or, List.nodup_append]
        exact ⟨⟨fun h => hs _ h t (Or.inl rfl) rfl, ht⟩, hsel, hn,
          fun _ h _ h' => hs _ h _ (Or.inr h')⟩
      have recStep := fun j => ih t anc j sub (fun A hA => leaf A (by intro x hx; exact List.mem_cons_of_mem _ (hA hx)))
      have ds : anc.Disjoint [ctl, q, t] := by
        intro x hx hy
        simp at hy
        rcases hy with rfl | rfl | rfl <;> contradiction
      rw [segtree]
      refine ((((reserve ⟨hcq, hct, hqt⟩ List.mem_cons_self ?_).seq (recStep _)).seq
        (skip (fun _ => rfl) ?_)).seq (recStep _)).seq (release hct hqt ds)
      · intro x hx
        have hx' := ds hx
        simp at hx'
        exact ⟨List.mem_cons_of_mem _ hx, hx'⟩
      · intro x hx h
        exact ds hx (by simp [NOp.qubits] at h; simp; tauto)

/-- One ancilla per depth. The reset at each return makes the sibling's
reuse safe on every measurement outcome, without the lookup ket law. -/
theorem unary (act : ℕ → ℕ → NProg) (sel anc : List ℕ) (hne : sel ≠ [])
    (hd : (sel ++ anc).Nodup) (leaf : ∀ A ⊆ anc, ∀ i c, c ∉ A → Rule A A (act i c)) :
    Rule anc anc (unaryIter act sel anc) := by
  cases sel with
  | nil => contradiction
  | cons q sel =>
    have hq : q ∉ anc := fun h => (List.nodup_cons.mp hd).1 (List.mem_append_right _ h)
    have hx : Rule anc anc [.x q] := skip (fun _ => rfl) (by
      intro x h hx; simp [NOp.qubits] at hx; subst x; contradiction)
    rw [unaryIter]
    exact ((hx.seq (tree act q sel anc _ hd leaf)).seq hx).seq (tree act q sel anc _ hd leaf)

theorem swap (c a b t : ℕ) (hc : c ≠ b) (ht : t ∉ [c,a,b]) : Rule [t] [t] (cswapN c a b t) := by
  simp at ht
  have hcx : Rule [t] [t] [.cx a b] := skip (fun _ => rfl) (by simp [NOp.qubits, ht])
  have h1 : Rule [t] [] [.and c b t true true] :=
    reserve ⟨hc, Ne.symm ht.1, Ne.symm ht.2.2⟩ List.mem_cons_self (by simp)
  have h2 : Rule [] [] [.cx t a] := skip (fun _ => rfl) (by simp)
  have h3 : Rule [] [t] [.andAdj c b t true true] := release (Ne.symm ht.1) (Ne.symm ht.2.2) (by simp)
  exact hcx.seq (h1.seq (h2.seq (h3.seq hcx)))

theorem swaps (Alo bank : Reg) (W t : ℕ) (hd : Alo.qubits.Disjoint bank.qubits)
    (ha : t ∉ Alo.qubits) (hb : t ∉ bank.qubits) (hw : bank.width = 2 ^ Alo.width * W) :
    Rule [t] [t] (swapNetN Alo bank W t) := by
  unfold swapNetN
  apply loop
  intro i hi
  have hi' := List.mem_range.mp (List.mem_reverse.mp hi)
  have hctl := Lookup.qAt_mem Alo hi'
  unfold swapLevelN
  apply loop
  intro j hj
  have hj' := List.mem_range.mp hj
  have hpow : 2 ^ (i + 1) ≤ 2 ^ Alo.width := Nat.pow_le_pow_right (by decide) hi'
  rw [pow_succ] at hpow
  unfold cswapRegN
  apply loop
  intro k hk
  have hk' := List.mem_range.mp hk
  have hleft := QROAM.sf_word_mem bank W j (Lookup.qAt_mem _ hk')
  have hr : k < (QROAM.word bank W (j + 2 ^ i)).width := by
    rw [QROAM.sf_word_width bank W _ hw (by omega)] at hk' ⊢
    exact hk'
  have hright := QROAM.sf_word_mem bank W _ (Lookup.qAt_mem _ hr)
  apply swap
  · exact fun h => hd hctl (h.symm ▸ hright)
  · simp
    exact ⟨fun h => ha (h.symm ▸ hctl), fun h => hb (h.symm ▸ hleft), fun h => hb (h.symm ▸ hright)⟩

theorem lookup (Ahi Alo bank anc : Reg) (W : ℕ) (T : ℕ → ℕ)
    (hh : Ahi.qubits.Disjoint anc.qubits) (hl : Alo.qubits.Disjoint anc.qubits)
    (hb : bank.qubits.Disjoint anc.qubits) (hd : Alo.qubits.Disjoint bank.qubits)
    (ha : 1 ≤ Ahi.width) (ht : 1 ≤ anc.width) (hw : bank.width = 2 ^ Alo.width * W) :
    Rule anc.qubits [Lookup.qAt anc 0] (lookupN Ahi Alo bank anc W T) := by
  have hx := Lookup.qAt_mem anc ht
  unfold lookupN selectN
  apply Rule.seq _ (swaps Alo bank W _ hd (hl.symm hx) (hb.symm hx) hw)
  apply Rule.weaken (B := anc.qubits) (by simpa using hx)
  apply unary
  · exact List.ne_nil_of_length_pos (by rw [List.length_reverse]; exact ha)
  · exact List.nodup_append.mpr ⟨List.nodup_reverse.mpr Ahi.nodup, anc.nodup,
      fun _ h _ h' he => hh (List.mem_reverse.mp h) (he.symm ▸ h')⟩
  · intro A hA i c hc
    unfold fanout
    apply skipMap
    intro j hj
    have hm := Lookup.qAt_mem bank (List.mem_range.mp (List.mem_filter.mp hj).1)
    apply skip (fun _ => rfl)
    intro q hq h
    simp [NOp.qubits] at h
    rcases h with rfl | rfl
    · contradiction
    · exact hb hm (hA hq)

end Shor.VE2.Native.Forward

#print axioms Shor.VE2.Native.Forward.lookup
