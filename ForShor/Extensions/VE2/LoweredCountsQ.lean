/-
Provenance (VE-2 Q2b, lane VE-Q1, D6; by hand). IF's allocation convention is VE-P10's `TreePeak`; the helper
leases are IF's (`blocked_lookup.census`, `measured_lookup.census`, `gradient_census_msb`, Qualtran `AddK`,
`SignedU4.recipe_counts`). Here they are read off the native programs: the qubits each touches outside the window.
-/
import ForShor.Extensions.VE2.LoweredRunT

/-!
# Footprints of the native components (Q2b)

For each native component: `support p ⊆ X ∪ H` (`X` the window registers it reads) and `H ⊆ support p`, where `H`
is its helper lease. Hence `NProg.helpers p iface = |H|` whenever `X ⊆ iface` and `H` is disjoint from it.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

/-! ## Generic -/

theorem mem_support {p : NProg} {q : ℕ} : q ∈ NProg.support p ↔ ∃ o ∈ p, q ∈ o.qubits := by
  simp [NProg.support, List.mem_flatMap]

theorem gq_mem {l : List ℕ} {i : ℕ} (h : i < l.length) : gq l i ∈ l := by
  simp only [gq, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

/-- Every qubit of `p` lies in `S`. -/
def Within (S : ℕ → Prop) (p : NProg) : Prop := ∀ o ∈ p, ∀ q ∈ o.qubits, S q

theorem within_nil (S : ℕ → Prop) : Within S [] := fun _ h => by simp at h

theorem within_append {S : ℕ → Prop} {p q : NProg} (hp : Within S p) (hq : Within S q) : Within S (p ++ q) := by
  intro o ho; rcases List.mem_append.1 ho with h | h
  · exact hp o h
  · exact hq o h

theorem within_cons {S : ℕ → Prop} {o : NOp} {p : NProg} (ho : ∀ q ∈ o.qubits, S q) (hp : Within S p) :
    Within S (o :: p) := by
  intro o' h; rcases List.mem_cons.1 h with rfl | h
  · exact ho
  · exact hp o' h

theorem within_flatMap {α : Type*} {S : ℕ → Prop} {l : List α} {f : α → NProg} (h : ∀ a ∈ l, Within S (f a)) :
    Within S (l.flatMap f) := by
  intro o ho; obtain ⟨a, ha, ho⟩ := List.mem_flatMap.1 ho; exact h a ha o ho

theorem within_map {α : Type*} {S : ℕ → Prop} {l : List α} {f : α → NOp} (h : ∀ a ∈ l, ∀ q ∈ (f a).qubits, S q) :
    Within S (l.map f) := by
  intro o ho; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ho; exact h a ha

theorem within_reverse {S : ℕ → Prop} {p : NProg} (h : Within S p) : Within S p.reverse :=
  fun o ho => h o (List.mem_reverse.1 ho)

theorem qubits_adjOp (o : NOp) : o.adjOp.qubits = o.qubits := by
  induction o with
  | When f o ih => simp only [NOp.adjOp, NOp.qubits, ih]
  | _ => rfl

theorem within_adj {S : ℕ → Prop} {p : NProg} (h : Within S p) : Within S (NProg.adj p) := by
  intro o ho
  simp only [NProg.adj, List.mem_map, List.mem_reverse] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  rw [qubits_adjOp]; exact h o' ho'

theorem within_mono {S T : ℕ → Prop} (hST : ∀ q, S q → T q) {p : NProg} (h : Within S p) : Within T p :=
  fun o ho q hq => hST q (h o ho q hq)

theorem support_subset_of_within {S : Finset ℕ} {p : NProg} (h : Within (· ∈ S) p) : NProg.support p ⊆ S := by
  intro q hq; obtain ⟨o, ho, hq⟩ := mem_support.1 hq; exact h o ho q hq

theorem support_adj (p : NProg) : NProg.support (NProg.adj p) = NProg.support p := by
  ext q; simp only [mem_support, NProg.adj, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨_, ⟨o, ho, rfl⟩, hq⟩; rw [qubits_adjOp] at hq; exact ⟨o, ho, hq⟩
  · rintro ⟨o, ho, hq⟩; exact ⟨o.adjOp, ⟨o, ho, rfl⟩, by rw [qubits_adjOp]; exact hq⟩

/-- **Helpers from a footprint.** If `p` touches only `X ∪ H`, touches all of `H`, `X ⊆ I` and `H` misses `I`, its
helper count against the interface `I` is `|H|`. -/
theorem helpers_eq {p : NProg} {I X H : Finset ℕ} (hW : NProg.support p ⊆ X ∪ H) (hH : H ⊆ NProg.support p)
    (hX : X ⊆ I) (hHI : _root_.Disjoint H I) : NProg.helpers p I = H.card := by
  unfold NProg.helpers
  congr 1
  ext q
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨hq, hqI⟩
    rcases Finset.mem_union.1 (hW hq) with h | h
    · exact absurd (hX h) hqI
    · exact h
  · intro hq
    exact ⟨hH hq, Finset.disjoint_left.1 hHI hq⟩

/-! ## Unary iteration -/

theorem within_segtree {S : ℕ → Prop} (act : ℕ → ℕ → NProg) (hact : ∀ l c, S c → Within S (act l c)) :
    ∀ (sel anc : List ℕ) (ctl l : ℕ), S ctl → (∀ x ∈ sel, S x) → (∀ x ∈ anc, S x) →
      Within S (segtree act ctl sel anc l) := by
  intro sel
  induction sel with
  | nil => intro anc ctl l hc _ _; exact hact l ctl hc
  | cons sq sel ih =>
    intro anc ctl l hc hsel hanc
    cases anc with
    | nil => exact within_nil S
    | cons a anc =>
      have ha : S a := hanc a (by simp)
      have hsq : S sq := hsel sq (by simp)
      have hs' : ∀ x ∈ sel, S x := fun x hx => hsel x (by simp [hx])
      have ha' : ∀ x ∈ anc, S x := fun x hx => hanc x (by simp [hx])
      simp only [segtree]
      refine within_append (within_append (within_append (within_append ?_ (ih anc a l ha hs' ha')) ?_)
        (ih anc a _ ha hs' ha')) ?_
      · exact within_cons (by simp [NOp.qubits, hc, hsq, ha]) (within_nil S)
      · exact within_cons (by simp [NOp.qubits, hc, ha]) (within_nil S)
      · exact within_cons (by simp [NOp.qubits, hc, hsq, ha]) (within_nil S)

theorem within_unaryIter {S : ℕ → Prop} (act : ℕ → ℕ → NProg) (hact : ∀ l c, S c → Within S (act l c))
    (sel anc : List ℕ) (h1 : sel ≠ []) (hsel : ∀ x ∈ sel, S x) (hanc : ∀ x ∈ anc, S x) :
    Within S (unaryIter act sel anc) := by
  cases sel with
  | nil => exact absurd rfl h1
  | cons s₀ sel =>
    have hs₀ : S s₀ := hsel s₀ (by simp)
    have hs' : ∀ x ∈ sel, S x := fun x hx => hsel x (by simp [hx])
    simp only [unaryIter]
    refine within_append (within_append (within_append ?_ (within_segtree act hact sel anc s₀ 0 hs₀ hs' hanc)) ?_)
      (within_segtree act hact sel anc s₀ _ hs₀ hs' hanc)
    · exact within_cons (by simp [NOp.qubits, hs₀]) (within_nil S)
    · exact within_cons (by simp [NOp.qubits, hs₀]) (within_nil S)

/-- The segment tree touches its first `|sel|` ancillas. -/
theorem covers_segtree (act : ℕ → ℕ → NProg) :
    ∀ (sel anc : List ℕ) (ctl l : ℕ), ∀ x ∈ anc.take sel.length, x ∈ NProg.support (segtree act ctl sel anc l) := by
  intro sel
  induction sel with
  | nil => intro anc ctl l x hx; simp at hx
  | cons sq sel ih =>
    intro anc ctl l x hx
    cases anc with
    | nil => simp at hx
    | cons a anc =>
      simp only [List.length_cons, List.take_succ_cons, List.mem_cons] at hx
      simp only [segtree, NProg.support_append, Finset.mem_union]
      rcases hx with rfl | hx
      · left; left; left; left
        exact mem_support.2 ⟨_, List.mem_singleton_self _, by simp [NOp.qubits]⟩
      · left; left; left; right; exact ih anc a l x hx

theorem covers_unaryIter (act : ℕ → ℕ → NProg) (sel anc : List ℕ) (h : sel.length = anc.length + 1) :
    ∀ x ∈ anc, x ∈ NProg.support (unaryIter act sel anc) := by
  intro x hx
  cases sel with
  | nil => simp at h
  | cons s₀ sel =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [unaryIter, NProg.support_append, Finset.mem_union]
    left; left; right
    exact covers_segtree act sel anc s₀ 0 x (by rw [h, List.take_length]; exact hx)

/-! ## The lookup -/

/-- **Footprint of the native lookup**: `Ahi ∪ Alo ∪ bank ∪ anc`, and all of `anc`. -/
theorem support_lookupN (Ahi Alo bank anc : Reg) (W : ℕ) (T : ℕ → ℕ) (h1 : 1 ≤ Ahi.width)
    (hanc : Ahi.width = anc.width + 1) (ha : 1 ≤ anc.width) (hb : bank.width = 2 ^ Alo.width * W) :
    NProg.support (lookupN Ahi Alo bank anc W T) ⊆
        (Ahi.qubits ++ Alo.qubits ++ bank.qubits).toFinset ∪ anc.qubits.toFinset ∧
      anc.qubits.toFinset ⊆ NProg.support (lookupN Ahi Alo bank anc W T) := by
  set S : ℕ → Prop := fun q => q ∈ (Ahi.qubits ++ Alo.qubits ++ bank.qubits).toFinset ∪ anc.qubits.toFinset with hS
  have hA : ∀ x ∈ Ahi.qubits, S x := fun x hx => by simp [hS, hx]
  have hL : ∀ x ∈ Alo.qubits, S x := fun x hx => by simp [hS, hx]
  have hB : ∀ x ∈ bank.qubits, S x := fun x hx => by simp [hS, hx]
  have hN : ∀ x ∈ anc.qubits, S x := fun x hx => by simp [hS, hx]
  refine ⟨support_subset_of_within ?_, ?_⟩
  · refine within_append ?_ ?_
    · refine within_unaryIter _ (fun l c hc => within_map fun t ht => ?_) _ _ ?_ (fun x hx => hA x
        (List.mem_reverse.1 hx)) hN
      · have ht' := (List.mem_filter.1 ht).1
        rw [List.mem_range] at ht'
        simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
        rintro q (rfl | rfl)
        · exact hc
        · exact hB _ (Lookup.qAt_mem bank ht')
      · simp [Reg.width] at h1 ⊢; intro h; simp [h] at h1
    · refine within_flatMap fun i hi => within_flatMap fun j hj => within_flatMap fun x hx => ?_
      rw [List.mem_reverse, List.mem_range] at hi
      rw [List.mem_range] at hj hx
      have hc : S (Lookup.qAt Alo i) := hL _ (Lookup.qAt_mem Alo hi)
      have hj2 : j + 2 ^ i < 2 ^ Alo.width := by
        have : 2 ^ (i + 1) ≤ 2 ^ Alo.width := Nat.pow_le_pow_right (by norm_num) hi
        rw [pow_succ] at this; omega
      have hw1 := width_word bank W j (2 ^ Alo.width) hb (by omega)
      have hw2 := width_word bank W (j + 2 ^ i) (2 ^ Alo.width) hb hj2
      have hsub : ∀ k, ∀ y ∈ (QROAM.word bank W k).qubits, S y := fun k y hy =>
        hB y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
      have ht : S (Lookup.qAt anc 0) := hN _ (Lookup.qAt_mem anc (by omega))
      have e1 := hsub j _ (Lookup.qAt_mem _ (by rw [hw1]; rw [hw1] at hx; exact hx))
      have e2 := hsub (j + 2 ^ i) _ (Lookup.qAt_mem _ (by rw [hw2]; rw [hw1] at hx; exact hx))
      simp only [cswapN]
      intro o ho q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl <;> simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff,
        or_false] at hq <;> rcases hq with rfl | rfl | rfl <;> assumption
  · intro x hx
    rw [List.mem_toFinset] at hx
    simp only [lookupN, NProg.support_append, Finset.mem_union]
    left
    exact covers_unaryIter _ _ _ (by simp [Reg.width] at hanc ⊢; omega) x hx

/-! ## The gradient QFT -/

theorem within_single {S : ℕ → Prop} {o : NOp} (h : ∀ q ∈ o.qubits, S q) : Within S [o] :=
  within_cons h (within_nil S)

theorem within_gradAddN {S : ℕ → Prop} (a b cs : List ℕ) (hm : 1 ≤ a.length) (hL : 4 ≤ b.length)
    (hcs : cs.length = b.length - 2) (ha : ∀ x ∈ a, S x) (hb : ∀ x ∈ b, S x) (hc : ∀ x ∈ cs, S x) :
    Within S (gradAddN a b cs) := by
  have A : ∀ i, i < a.length → S (gq a i) := fun i h => ha _ (gq_mem h)
  have B : ∀ i, i < b.length → S (gq b i) := fun i h => hb _ (gq_mem h)
  have C : ∀ i, i < cs.length → S (gq cs i) := fun i h => hc _ (gq_mem h)
  have ctl : ∀ d, d - 1 < cs.length → S (if d < a.length then gq a d else gq cs (d - 1)) := by
    intro d hd; split_ifs with h
    · exact A d h
    · exact C _ hd
  unfold gradAddN gradAddTop
  dsimp only
  refine within_append (within_append (within_append (within_append ?_ ?_) ?_) ?_) ?_
  · exact within_single (by simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]; rintro q (rfl | rfl | rfl) <;> first | exact A 0 (by omega) | exact B 0 (by omega) | exact C 0 (by omega))
  · refine within_flatMap fun d' hd => ?_
    rw [List.mem_range] at hd
    refine within_append ?_ ?_
    · split_ifs with h
      · exact within_single (by simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]; rintro q (rfl | rfl); exacts [C _ (by omega), A _ h])
      · exact within_nil S
    · refine within_cons ?_ (within_cons ?_ (within_single ?_)) <;>
        simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
      · rintro q (rfl | rfl); exacts [C _ (by omega), B _ (by omega)]
      · rintro q (rfl | rfl | rfl); exacts [ctl _ (by omega), B _ (by omega), C _ (by omega)]
      · rintro q (rfl | rfl); exacts [C _ (by omega), C _ (by omega)]
  · refine within_append (within_append ?_ ?_) ?_
    · split_ifs with h
      · exact within_single (by simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]; rintro q (rfl | rfl); exacts [C _ (by omega), A _ h])
      · exact within_nil S
    · refine within_cons ?_ (within_cons ?_ (within_single ?_)) <;>
        simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
      · rintro q (rfl | rfl); exacts [C _ (by omega), B _ (by omega)]
      · rintro q (rfl | rfl); exacts [ctl _ (by omega), B _ (by omega)]
      · rintro q rfl; exact C _ (by omega)
    · split_ifs with h
      · refine within_cons ?_ (within_single ?_) <;> simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
        · rintro q (rfl | rfl); exacts [C _ (by omega), A _ h]
        · rintro q (rfl | rfl); exacts [A _ h, B _ (by omega)]
      · exact within_nil S
  · refine within_flatMap fun d' hd => ?_
    rw [List.mem_reverse, List.mem_range] at hd
    refine within_append (within_single ?_) ?_
    · simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
      rintro q (rfl | rfl); exacts [C _ (by omega), C _ (by omega)]
    · split_ifs with h
      · refine within_cons ?_ (within_cons ?_ (within_single ?_)) <;>
          simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
        · rintro q (rfl | rfl | rfl); exacts [A _ h, B _ (by omega), C _ (by omega)]
        · rintro q (rfl | rfl); exacts [C _ (by omega), A _ h]
        · rintro q (rfl | rfl); exacts [A _ h, B _ (by omega)]
      · exact within_single (by simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]; rintro q (rfl | rfl | rfl); exacts [C _ (by omega), B _ (by omega), C _ (by omega)])
  · refine within_cons ?_ (within_single ?_) <;> simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
    · rintro q (rfl | rfl | rfl); exacts [A 0 (by omega), B 0 (by omega), C 0 (by omega)]
    · rintro q (rfl | rfl); exacts [A 0 (by omega), B 0 (by omega)]

theorem within_negGradN {S : ℕ → Prop} (xs : List ℕ) (p : ℕ) (cat hel : List ℕ) (hp : 2 ≤ p)
    (hcat : p + xs.length - 1 ≤ cat.length) (hhel : p + xs.length - 1 - 2 ≤ hel.length)
    (hx : ∀ x ∈ xs, S x) (hc : ∀ x ∈ cat, S x) (hh : ∀ x ∈ hel, S x) : Within S (negGradN xs p cat hel) := by
  unfold negGradN
  dsimp only
  split_ifs with h0 h3
  · exact within_nil S
  · exact within_map fun i hi => by
      rw [List.mem_range] at hi
      simp only [NOp.qubits, List.mem_singleton]; rintro q rfl; exact hx _ (gq_mem hi)
  · have hl : 1 ≤ xs.length := by
      rcases xs with _ | _
      · exact absurd rfl h0
      · simp
    refine within_adj (within_gradAddN _ _ _ (by simpa using hl) (by simp; omega) (by simp; omega)
      (fun x h => hx x (List.mem_reverse.1 h)) (fun x h => hc x (List.mem_of_mem_take (List.mem_reverse.1 h)))
      (fun x h => hh x (List.mem_of_mem_take h)))

theorem within_rowsN {S : ℕ → Prop} (b : ℕ) (cat hel : List ℕ) (hb : 3 ≤ b) (hcat : b ≤ cat.length)
    (hhel : b - 2 ≤ hel.length) (hc : ∀ x ∈ cat, S x) (hh : ∀ x ∈ hel, S x) :
    ∀ qs : List ℕ, (∀ x ∈ qs, S x) → Within S (rowsN b cat hel qs) := by
  intro qs
  induction qs with
  | nil => intro _; exact within_nil S
  | cons q rest ih =>
    intro hq
    have hq0 : S q := hq q (by simp)
    have hr : ∀ x ∈ rest, S x := fun x hx => hq x (by simp [hx])
    have hjs : ∀ x ∈ rest.take (b - 2), S x := fun x hx => hr x (List.mem_of_mem_take hx)
    have hlen : (rest.take (b - 2)).length ≤ b - 2 := by simp
    simp only [rowsN]
    refine within_append (within_append (within_append (within_append (within_single ?_) ?_) ?_) ?_) (ih hr)
    · simp only [NOp.qubits, List.mem_singleton]; rintro x rfl; exact hq0
    · exact within_map fun j hj => by
        simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
        rintro x (rfl | rfl); exacts [hq0, hjs _ hj]
    · exact within_negGradN _ 3 cat hel (by norm_num) (by omega) (by omega) hjs hc hh
    · exact within_map fun j hj => by
        simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
        rintro x (rfl | rfl); exacts [hq0, hjs _ (List.mem_reverse.1 hj)]

theorem within_qftN {S : ℕ → Prop} (qs : List ℕ) (b : ℕ) (cat hel : List ℕ) (hb : 3 ≤ b) (hcat : b ≤ cat.length)
    (hhel : b - 2 ≤ hel.length) (hq : ∀ x ∈ qs, S x) (hc : ∀ x ∈ cat, S x) (hh : ∀ x ∈ hel, S x) :
    Within S (qftN qs b cat hel) := by
  have hs : Within S (sLayerN qs) := within_map fun a h => by
    simp only [NOp.qubits, List.mem_singleton]; intro x hx; rw [hx]; exact hq a h
  have l1 : (qs.take (b - 1)).length ≤ b - 1 := by simp
  have l2 : (qs.reverse.take (b - 1)).length ≤ b - 1 := by simp
  simp only [qftN]
  refine within_append (within_append (within_append (within_append hs ?_) (within_rowsN b cat hel hb hcat hhel hc hh
    qs hq)) hs) ?_
  · exact within_negGradN _ 2 cat hel (by norm_num) (by omega) (by omega)
      (fun x h => hq x (List.mem_of_mem_take h)) hc hh
  · exact within_negGradN _ 2 cat hel (by norm_num) (by omega) (by omega)
      (fun x h => hq x (List.mem_reverse.1 (List.mem_of_mem_take h))) hc hh

/-- The first endpoint gradient uses all `b − 2` carries. -/
theorem covers_qftN (qs : List ℕ) (b : ℕ) (cat hel : List ℕ) (hb : 4 ≤ b) (hcat : b ≤ cat.length)
    (hhel : b - 2 ≤ hel.length) (hqs : b - 1 ≤ qs.length) :
    ∀ x ∈ hel.take (b - 2), x ∈ NProg.support (qftN qs b cat hel) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ : ∃ i, i < b - 2 ∧ gq (hel.take (b - 2)) i = x := by
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hx
    refine ⟨i, ?_, ?_⟩
    · simp only [List.length_take] at hi; omega
    · simp only [gq, List.getD_eq_getElem _ _ hi]; exact he
  have hlen : (qs.take (b - 1)).length = b - 1 := by simp; omega
  have hL : 2 + (qs.take (b - 1)).length - 1 = b := by omega
  simp only [qftN, NProg.support_append, Finset.mem_union]
  left; left; left; right
  rw [negGradN]
  rw [ite_eq_right (by intro h; rw [h] at hlen; simp at hlen; omega), ite_eq_right (by omega), support_adj, hL]
  unfold gradAddN
  dsimp only
  simp only [NProg.support_append, Finset.mem_union]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · left; left; left; left
    exact mem_support.2 ⟨_, List.mem_singleton_self _, by simp [NOp.qubits]⟩
  · left; left; left; right
    refine mem_support.2 ⟨NOp.and (if i - 1 + 1 < (List.take (b - 1) qs).reverse.length then
        gq (List.take (b - 1) qs).reverse (i - 1 + 1) else gq (List.take (b - 2) hel) (i - 1 + 1 - 1))
        (gq (List.take b cat).reverse (i - 1 + 1)) (gq (List.take (b - 2) hel) (i - 1 + 1)) true true,
      List.mem_flatMap.2 ⟨i - 1, List.mem_range.2 (by simp; omega), ?_⟩, ?_⟩
    · simp
    · simp [NOp.qubits, show i - 1 + 1 = i by omega]

/-! ## U3 -/

theorem within_addN {S : ℕ → Prop} (a b c : List ℕ) (hab : b.length ≤ a.length) (hc : b.length - 1 ≤ c.length)
    (ha : ∀ x ∈ a, S x) (hb : ∀ x ∈ b, S x) (hcc : ∀ x ∈ c, S x) : Within S (addN a b c) := by
  have A : ∀ i, i < b.length → S (gq a i) := fun i h => ha _ (gq_mem (by omega))
  have B : ∀ i, i < b.length → S (gq b i) := fun i h => hb _ (gq_mem h)
  have C : ∀ i, i + 1 < b.length → S (gq c i) := fun i h => hcc _ (gq_mem (by omega))
  unfold addN
  dsimp only
  split_ifs with h0 h1
  · exact within_nil S
  · exact within_single (by simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]; rintro q (rfl | rfl); exacts [A 0 (by omega), B 0 (by omega)])
  · refine within_append (within_append (within_append (within_append (within_single ?_) ?_) ?_) ?_) ?_
    · simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
      rintro q (rfl | rfl | rfl); exacts [A 0 (by omega), B 0 (by omega), C 0 (by omega)]
    · refine within_flatMap fun d' hd => ?_
      rw [List.mem_range] at hd
      intro o ho q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false] at hq
        <;> rcases hq with rfl | rfl | rfl <;>
        first | exact A _ (by omega) | exact B _ (by omega) | exact C _ (by omega)
    · refine within_cons ?_ (within_single ?_) <;> simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
      · rintro q (rfl | rfl); exacts [C _ (by omega), B _ (by omega)]
      · rintro q (rfl | rfl); exacts [A _ (by omega), B _ (by omega)]
    · refine within_flatMap fun d' hd => ?_
      rw [List.mem_reverse, List.mem_range] at hd
      intro o ho q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false] at hq
        <;> rcases hq with rfl | rfl | rfl <;>
        first | exact A _ (by omega) | exact B _ (by omega) | exact C _ (by omega)
    · refine within_cons ?_ (within_single ?_) <;> simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
      · rintro q (rfl | rfl | rfl); exacts [A 0 (by omega), B 0 (by omega), C 0 (by omega)]
      · rintro q (rfl | rfl); exacts [A 0 (by omega), B 0 (by omega)]

/-- `addN` touches every qubit of `a` (equal widths) and the first `|b| − 1` of `c`. -/
theorem covers_addN (a b c : List ℕ) (hab : a.length = b.length) (hc : b.length - 1 ≤ c.length) :
    (∀ i < a.length, gq a i ∈ NProg.support (addN a b c)) ∧
      (∀ i, i + 1 < b.length → gq c i ∈ NProg.support (addN a b c)) := by
  unfold addN
  dsimp only
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · split_ifs with h0 h1
    · omega
    · exact mem_support.2 ⟨_, List.mem_singleton_self _, by simp [NOp.qubits, show i = 0 by omega]⟩
    · simp only [NProg.support_append, Finset.mem_union]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · left; left; left; left
        exact mem_support.2 ⟨_, List.mem_singleton_self _, by simp [NOp.qubits]⟩
      · by_cases hl : i = b.length - 1
        · left; left; right
          exact mem_support.2 ⟨NOp.cx (gq a (b.length - 1)) (gq b (b.length - 1)), by simp, by simp [NOp.qubits, hl]⟩
        · left; left; left; right
          refine mem_support.2 ⟨NOp.cx (gq c (i - 1 + 1 - 1)) (gq a (i - 1 + 1)),
            List.mem_flatMap.2 ⟨i - 1, List.mem_range.2 (by omega), by simp⟩, ?_⟩
          simp [NOp.qubits, show i - 1 + 1 = i by omega]
  · replace hi : i < min (b.length - 1) c.length := by rw [min_eq_left hc]; omega
    split_ifs with h0 h1
    · omega
    · omega
    · simp only [NProg.support_append, Finset.mem_union]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · left; left; left; left
        exact mem_support.2 ⟨_, List.mem_singleton_self _, by simp [NOp.qubits]⟩
      · left; left; left; right
        refine mem_support.2 ⟨NOp.and (gq a (i - 1 + 1)) (gq b (i - 1 + 1)) (gq c (i - 1 + 1)) true true,
          List.mem_flatMap.2 ⟨i - 1, List.mem_range.2 (by omega), by simp⟩, ?_⟩
        simp [NOp.qubits, show i - 1 + 1 = i by omega]

theorem within_ltConstN {S : ℕ → Prop} (xs : List ℕ) (N tgt eq : ℕ) (an : List ℕ) (han : xs.length ≤ an.length)
    (hx : ∀ x ∈ xs, S x) (han' : ∀ x ∈ an, S x) (ht : S tgt) (he : S eq) : Within S (ltConstN xs N tgt eq an) := by
  unfold ltConstN
  dsimp only
  split_ifs
  · exact within_single (by simp [NOp.qubits, ht])
  · have Q : ∀ i < xs.length, S (gq xs.reverse i) := fun i h => hx _ (List.mem_reverse.1 (gq_mem (by simpa using h)))
    have A : ∀ i < xs.length, S (gq an i) := fun i h => han' _ (gq_mem (by omega))
    refine within_append (within_append (within_append (within_single ?_) ?_) (within_reverse ?_)) (within_single ?_)
    · simp [NOp.qubits, he]
    · refine within_flatMap fun i hi => ?_
      rw [List.mem_range] at hi
      unfold ltFwd
      split_ifs <;> intro o ho q hq <;> simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho <;>
        rcases ho with rfl | rfl | rfl | rfl <;> simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false] at hq
        <;> rcases hq with rfl | rfl | rfl <;> first | exact Q i hi | exact A i hi | exact ht | exact he
    · refine within_flatMap fun i hi => ?_
      rw [List.mem_range] at hi
      unfold ltAdj
      split_ifs <;> intro o ho q hq <;> simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho <;>
        rcases ho with rfl | rfl | rfl <;> simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false] at hq
        <;> rcases hq with rfl | rfl | rfl <;> first | exact Q i hi | exact A i hi | exact he
    · simp [NOp.qubits, he]

theorem covers_ltConstN (xs : List ℕ) (N tgt eq : ℕ) (an : List ℕ) (hN : N < 2 ^ xs.length) :
    eq ∈ NProg.support (ltConstN xs N tgt eq an) ∧
      ∀ i < xs.length, gq an i ∈ NProg.support (ltConstN xs N tgt eq an) := by
  unfold ltConstN
  dsimp only
  rw [ite_eq_right (by omega)]
  simp only [NProg.support_append, Finset.mem_union]
  refine ⟨?_, fun i hi => ?_⟩
  · left; left; left
    exact mem_support.2 ⟨_, List.mem_singleton_self _, by simp [NOp.qubits]⟩
  · left; left; right
    refine mem_support.2 ⟨NOp.and (gq xs.reverse i) eq (gq an i) true true,
      List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, ?_⟩, by simp [NOp.qubits]⟩
    unfold ltFwd; split_ifs <;> simp

theorem gq_take {l : List ℕ} {n i : ℕ} (h : i < n) : gq (l.take n) i = gq l i := by
  simp only [gq, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

theorem gq_drop {l : List ℕ} {n i : ℕ} : gq (l.drop n) i = gq l (n + i) := by
  simp only [gq, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem mem_gq {l : List ℕ} {x : ℕ} (h : x ∈ l) : ∃ j < l.length, gq l j = x := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 h
  exact ⟨j, hj, by simp only [gq, List.getD_eq_getElem _ _ hj]; exact he⟩

/-- **Footprint of IF's native U3**: `dc ∪ {flag} ∪ H`, and all of `H`. -/
theorem support_u3N (n N : ℕ) (dc : List ℕ) (flag : ℕ) (H : List ℕ) (hdc : dc.length = n + 1)
    (hH : H.length = 2 * n + 1) (hN : N < 2 ^ (n + 1)) (hn : 1 ≤ n) :
    NProg.support (u3N n N dc flag H) ⊆ (dc ++ [flag]).toFinset ∪ H.toFinset ∧
      H.toFinset ⊆ NProg.support (u3N n N dc flag H) := by
  set S : ℕ → Prop := fun q => q ∈ (dc ++ [flag]).toFinset ∪ H.toFinset with hS
  have hD : ∀ x ∈ dc, S x := fun x hx => by simp [hS, hx]
  have hF : S flag := by simp [hS]
  have hHH : ∀ x ∈ H, S x := fun x hx => by simp [hS, hx]
  have hdrop : ∀ k j x, x ∈ (H.drop k).take j → x ∈ H := fun k j x h => List.mem_of_mem_drop (List.mem_of_mem_take h)
  refine ⟨support_subset_of_within ?_, ?_⟩
  · simp only [u3N]
    refine within_append (within_append (within_append (within_append ?_ (within_single (by simp [NOp.qubits])))
      ?_) ?_) ?_
    · exact within_ltConstN dc N flag _ _ (by simp; omega) hD (fun x h => hHH x (hdrop 1 _ x h)) hF
        (hHH _ (gq_mem (by omega)))
    · exact within_map fun t ht => by
        simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
        rintro x (rfl | rfl)
        · exact hF
        · exact hHH _ (List.mem_of_mem_take (gq_mem (List.mem_range.1 (List.mem_filter.1 ht).1)))
    · exact within_addN _ _ _ (by simp; omega) (by simp; omega) (fun x h => hHH x (List.mem_of_mem_take h)) hD
        (fun x h => hHH x (hdrop _ _ x h))
    · exact within_map fun t ht => by
        simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
        rintro x (rfl | rfl)
        · exact hF
        · exact hHH _ (List.mem_of_mem_take (gq_mem (List.mem_range.1 (List.mem_filter.1 ht).1)))
  · intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨j, hj, rfl⟩ := mem_gq hx
    simp only [u3N, NProg.support_append, Finset.mem_union]
    have hlt := covers_ltConstN dc N flag (gq H 0) ((H.drop 1).take (n + 1)) (by rw [hdc]; exact hN)
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · left; left; left; left; exact hlt.1
    · by_cases hj1 : j ≤ n + 1
      · left; left; left; left
        have := hlt.2 (j - 1) (by omega)
        rwa [gq_take (by omega), gq_drop, show 1 + (j - 1) = j by omega] at this
      · left; right
        have := (covers_addN (H.take (n + 1)) dc ((H.drop (n + 1)).take n) (by simp; omega) (by simp; omega)).2
          (j - (n + 1)) (by omega)
        rwa [gq_take (by omega), gq_drop, show n + 1 + (j - (n + 1)) = j by omega] at this

/-! ## The erase -/

theorem ohQ_mem (oh : Reg) {d i : ℕ} (u : ℕ) (hd : 1 ≤ d) (hdu : d ≤ u) (hi : i < 2 ^ d)
    (hoh : oh.width = 2 ^ (u + 1) - 2) : ohQ oh d i ∈ oh.qubits := by
  unfold ohQ
  apply Lookup.qAt_mem
  have h1 : 2 ^ (d + 1) ≤ 2 ^ (u + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ≤ 2 ^ d := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hd; simpa using this
  rw [pow_succ] at h1
  omega

theorem qubits_inv (o : NOp) : (NOp.inv o).qubits = o.qubits := by cases o <;> rfl

theorem within_oneHotOps {S : ℕ → Prop} (oh : Reg) (bits : List ℕ) (hoh : oh.width = 2 ^ (bits.length + 1) - 2)
    (hb : ∀ x ∈ bits, S x) (ho : ∀ x ∈ oh.qubits, S x) : Within S (oneHotOps oh bits) := by
  cases bits with
  | nil => exact within_nil S
  | cons b₀ rest =>
    have hb₀ : S b₀ := hb b₀ (by simp)
    have O : ∀ d i, 1 ≤ d → d ≤ rest.length + 1 → i < 2 ^ d → S (ohQ oh d i) :=
      fun d i h1 h2 h3 => ho _ (ohQ_mem oh (rest.length + 1) h1 h2 h3 (by simpa using hoh))
    simp only [oneHotOps]
    refine within_append ?_ (within_flatMap fun d' hd => within_flatMap fun i hi => ?_)
    · intro o ho' q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho'
      rcases ho' with rfl | rfl | rfl <;> simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false] at hq <;>
        rcases hq with rfl | rfl <;> first | exact hb₀ | exact O 1 _ le_rfl (by omega) (by norm_num)
    · rw [List.mem_range] at hd hi
      have hbit : S (rest.getD d' 0) := hb _ (by
        simp only [List.mem_cons]; right; rw [List.getD_eq_getElem _ _ hd]; exact List.getElem_mem hd)
      have hi2 : 2 * i + 1 < 2 ^ (d' + 2) := by rw [pow_succ]; omega
      intro o ho' q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho'
      rcases ho' with rfl | rfl | rfl <;> simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false] at hq <;>
        rcases hq with rfl | rfl | rfl <;> first | exact hbit | exact O (d' + 1) i (by omega) (by omega) hi | exact O (d' + 2) _ (by omega) (by omega) hi2 | exact O (d' + 2) _ (by omega) (by omega) (by omega)

theorem covers_oneHotOps (oh : Reg) (bits : List ℕ) (h1 : 1 ≤ bits.length) :
    ∀ d i, 1 ≤ d → d ≤ bits.length → i < 2 ^ d → ohQ oh d i ∈ NProg.support (oneHotOps oh bits) := by
  intro d i hd1 hd hi
  cases bits with
  | nil => simp at h1
  | cons b₀ rest =>
    simp only [oneHotOps, NProg.support_append, Finset.mem_union]
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · left
      have : d = 1 := by omega
      subst this
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact mem_support.2 ⟨_, by simp, show _ ∈ (NOp.cx b₀ (ohQ oh 1 0)).qubits by simp [NOp.qubits]⟩
      · exact mem_support.2 ⟨_, by simp, show _ ∈ (NOp.cx b₀ (ohQ oh 1 1)).qubits by simp [NOp.qubits]⟩
    · right
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
      have hd' : d' < rest.length := by simp at hd; omega
      have hi' : i / 2 < 2 ^ (d' + 1) := by rw [pow_succ] at hi ⊢; omega
      rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
      · refine mem_support.2 ⟨NOp.cx (ohQ oh (d' + 1) (i / 2)) (ohQ oh (d' + 2) (2 * (i / 2))),
          List.mem_flatMap.2 ⟨d', List.mem_range.2 hd', List.mem_flatMap.2 ⟨i / 2, List.mem_range.2 hi', by simp⟩⟩, ?_⟩
        simp [NOp.qubits, show 2 * (i / 2) = i by omega]
      · refine mem_support.2 ⟨NOp.and (ohQ oh (d' + 1) (i / 2)) (rest.getD d' 0) (ohQ oh (d' + 2) (2 * (i / 2) + 1))
          true true, List.mem_flatMap.2 ⟨d', List.mem_range.2 hd', List.mem_flatMap.2 ⟨i / 2, List.mem_range.2 hi',
            by simp⟩⟩, ?_⟩
        simp [NOp.qubits, show 2 * (i / 2) + 1 = i by omega]

/-- Every qubit of the one-hot register is a node. -/
theorem oh_node (oh : Reg) (u : ℕ) (hoh : oh.width = 2 ^ (u + 1) - 2) {x : ℕ} (hx : x ∈ oh.qubits) :
    ∃ d i, 1 ≤ d ∧ d ≤ u ∧ i < 2 ^ d ∧ ohQ oh d i = x := by
  obtain ⟨j, hj, rfl⟩ := (Lookup.mem_iff_qAt oh).1 hx
  set d := Nat.log 2 (j + 2) with hd
  have h1 : 2 ^ d ≤ j + 2 := Nat.pow_log_le_self 2 (by omega)
  have h2 : j + 2 < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hd1 : 1 ≤ d := by
    by_contra h
    have : d = 0 := by omega
    rw [this] at h2; omega
  have hdu : d ≤ u := by
    by_contra h
    have : 2 ^ (u + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.one_le_two_pow (n := u + 1)
    omega
  refine ⟨d, j + 2 - 2 ^ d, hd1, hdu, by rw [pow_succ] at h2; omega, ?_⟩
  unfold ohQ
  congr 1
  have : 2 ≤ 2 ^ d := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hd1; simpa using this
  omega

/-- **Footprint of IF's measured erase**: `A ∪ bank ∪ oh ∪ anc`, and all of `oh` and `anc`. -/
theorem support_eraseN (A bank oh anc : Reg) (B : ℕ → ℕ) (o : ℕ) (hc : 2 ≤ A.width)
    (hoh : oh.width = 2 ^ (A.width / 2 + 1) - 2) (hanc : anc.width + 1 = A.width - A.width / 2) :
    NProg.support (eraseN A bank oh anc B o) ⊆ (A.qubits ++ bank.qubits).toFinset ∪ (oh.qubits ++ anc.qubits).toFinset ∧
      (oh.qubits ++ anc.qubits).toFinset ⊆ NProg.support (eraseN A bank oh anc B o) := by
  set S : ℕ → Prop := fun q => q ∈ (A.qubits ++ bank.qubits).toFinset ∪ (oh.qubits ++ anc.qubits).toFinset with hS
  have hlo : (loBits A).length = A.width / 2 := by simp [loBits, Reg.width]; omega
  have hhi : (hiBits A).length = A.width - A.width / 2 := by simp [hiBits, Reg.width]
  have hA : ∀ x ∈ A.qubits, S x := fun x hx => by simp [hS, hx]
  have hB : ∀ x ∈ bank.qubits, S x := fun x hx => by simp [hS, hx]
  have hO : ∀ x ∈ oh.qubits, S x := fun x hx => by simp [hS, hx]
  have hN : ∀ x ∈ anc.qubits, S x := fun x hx => by simp [hS, hx]
  have hloS : ∀ x ∈ loBits A, S x := fun x hx => hA x (List.mem_of_mem_take (List.mem_reverse.1 hx))
  have hhiS : ∀ x ∈ hiBits A, S x := fun x hx => hA x (List.mem_of_mem_drop (List.mem_reverse.1 hx))
  have hW1 := within_oneHotOps (S := S) oh (loBits A) (by rw [hlo, hoh]) hloS hO
  refine ⟨support_subset_of_within ?_, ?_⟩
  · simp only [eraseN]
    refine within_append (within_append (within_append (within_append ?_ ?_) hW1) ?_) ?_
    · exact within_map fun q h => by simp only [NOp.qubits, List.mem_singleton]; intro x hx; rw [hx]; exact hB q h
    · exact within_map fun q h => by simp only [NOp.qubits, List.mem_singleton]; intro x hx; rw [hx]; exact hB q h
    · refine within_unaryIter _ (fun h c hc => within_map fun l hl => ?_) _ _ ?_ hhiS hN
      · rw [List.mem_range] at hl
        simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
        rintro x (rfl | rfl)
        · exact hc
        · exact hO _ (ohQ_mem oh (A.width / 2) (by omega) le_rfl hl hoh)
      · intro h; rw [h] at hhi; simp at hhi; omega
    · intro o' ho' q hq
      simp only [oneHotUndo, List.mem_map, List.mem_reverse] at ho'
      obtain ⟨o'', ho'', rfl⟩ := ho'
      rw [qubits_inv] at hq
      exact hW1 o'' ho'' q hq
  · intro x hx
    rw [List.mem_toFinset, List.mem_append] at hx
    simp only [eraseN, NProg.support_append, Finset.mem_union]
    rcases hx with hx | hx
    · left; left; right
      obtain ⟨d, i, h1, h2, h3, rfl⟩ := oh_node oh (A.width / 2) hoh hx
      exact covers_oneHotOps oh (loBits A) (by rw [hlo]; omega) d i h1 (by rw [hlo]; exact h2) h3
    · left; right
      exact covers_unaryIter _ _ _ (by rw [hhi]; simp [Reg.width] at hanc ⊢; omega) x hx

/-! ## The signed U4 -/

theorem within_mixerN {S : ℕ → Prop} {xm xl ym yl a₀ a₁ a₂ : ℕ} (h : ∀ q ∈ [xm, xl, ym, yl, a₀, a₁, a₂], S q) :
    Within S (mixerN xm xl ym yl a₀ a₁ a₂) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  intro o ho q hq
  simp only [mixerN, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with ((((rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)) | rfl) <;>
    simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false] at hq <;>
    rcases hq with rfl | rfl | rfl <;> assumption

theorem within_treeN {S : ℕ → Prop} (gh : List ℕ) (hg : ∀ x ∈ gh, S x) :
    ∀ (f : ℕ) (X Y : List ℕ) (off : ℕ), X.length ≤ f → Y.length = X.length → off + 3 * (X.length - 1) ≤ gh.length →
      (∀ x ∈ X, S x) → (∀ x ∈ Y, S x) → Within S (treeN gh f X Y off) := by
  intro f
  induction f with
  | zero => intro X Y off _ _ _ _ _; exact within_nil S
  | succ f ih =>
    intro X Y off hf hY hoff hX hYS
    have GX : ∀ i < X.length, S (gq X i) := fun i h => hX _ (gq_mem h)
    have GY : ∀ i < X.length, S (gq Y i) := fun i h => hYS _ (gq_mem (by omega))
    have GG : ∀ i < gh.length, S (gq gh i) := fun i h => hg _ (gq_mem h)
    unfold treeN
    split_ifs with h1 h2
    · exact within_nil S
    · exact within_mixerN (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
          first | exact GX _ (by omega) | exact GY _ (by omega) | exact GG _ (by omega))
    · dsimp only
      have hk : 1 ≤ X.length / 2 := by omega
      refine within_append (within_append (ih _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)
        (fun x h => hX x (List.mem_of_mem_take h)) (fun x h => hYS x (List.mem_of_mem_take h)))
        (ih _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)
        (fun x h => hX x (List.mem_of_mem_drop h)) (fun x h => hYS x (List.mem_of_mem_drop h)))) ?_
      exact within_mixerN (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
          first | exact GX _ (by omega) | exact GY _ (by omega) | exact GG _ (by omega))

theorem covers_mixerN (xm xl ym yl a₀ a₁ a₂ : ℕ) :
    ∀ q ∈ [xm, xl, ym, yl, a₀, a₁, a₂], q ∈ NProg.support (mixerN xm xl ym yl a₀ a₁ a₂) := by
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rw [mem_support]
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨NOp.cx ym q, by simp [mixerN], by simp [NOp.qubits]⟩
  · exact ⟨NOp.cx yl q, by simp [mixerN], by simp [NOp.qubits]⟩
  · exact ⟨NOp.cx q xm, by simp [mixerN], by simp [NOp.qubits]⟩
  · exact ⟨NOp.cx q xl, by simp [mixerN], by simp [NOp.qubits]⟩
  · exact ⟨NOp.x q, by simp [mixerN], by simp [NOp.qubits]⟩
  · exact ⟨NOp.and xm a₀ q true true, by simp [mixerN], by simp [NOp.qubits]⟩
  · exact ⟨NOp.and xm yl q true true, by simp [mixerN], by simp [NOp.qubits]⟩

/-- The mixer tree touches every qubit of `X`, `Y` (length ≥ 2) and `gh[off, off + 3(|X| − 1))`. -/
theorem covers_treeN (gh : List ℕ) :
    ∀ (f : ℕ) (X Y : List ℕ) (off : ℕ), X.length ≤ f → Y.length = X.length → 2 ≤ X.length →
      (∀ i < X.length, gq X i ∈ NProg.support (treeN gh f X Y off) ∧ gq Y i ∈ NProg.support (treeN gh f X Y off)) ∧
      (∀ j < 3 * (X.length - 1), gq gh (off + j) ∈ NProg.support (treeN gh f X Y off)) := by
  intro f
  induction f with
  | zero => intro X Y off hf; omega
  | succ f ih =>
    intro X Y off hf hY h2
    unfold treeN
    split_ifs with h1 h2'
    · omega
    · have cm := covers_mixerN (gq X 0) (gq X 1) (gq Y 0) (gq Y 1) (gq gh off) (gq gh (off + 1)) (gq gh (off + 2))
      refine ⟨fun i hi => ⟨cm _ (by have : i = 0 ∨ i = 1 := by omega
                                    rcases this with rfl | rfl <;> simp), cm _ (by
                                      have : i = 0 ∨ i = 1 := by omega
                                      rcases this with rfl | rfl <;> simp)⟩, fun j hj => cm _ (by
          have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases this with rfl | rfl | rfl <;> simp)⟩
    · dsimp only
      set k := X.length / 2 with hk
      have hk1 : 1 ≤ k := by omega
      have lt : (X.take k).length = k := by simp; omega
      have ld : (X.drop k).length = X.length - k := by simp
      have cm := covers_mixerN (gq X (k - 1)) (gq X (X.length - 1)) (gq Y (k - 1)) (gq Y (Y.length - 1))
        (gq gh (off + 3 * (X.length - 2))) (gq gh (off + 3 * (X.length - 2) + 1)) (gq gh (off + 3 * (X.length - 2) + 2))
      have R := ih (X.drop k) (Y.drop k) (off + 3 * (k - 1)) (by rw [ld]; omega) (by simp; omega) (by rw [ld]; omega)
      simp only [NProg.support_append, Finset.mem_union]
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · by_cases hik : i < k
        · by_cases hk2 : 2 ≤ k
          · have L := ih (X.take k) (Y.take k) off (by rw [lt]; omega) (by simp; omega) (by rw [lt]; exact hk2)
            have := (L.1 i (by rw [lt]; exact hik))
            rw [gq_take hik, gq_take hik] at this
            exact ⟨Or.inl (Or.inl this.1), Or.inl (Or.inl this.2)⟩
          · have hi0 : i = k - 1 := by omega
            subst hi0
            exact ⟨Or.inr (cm _ (by simp)), Or.inr (cm _ (by simp))⟩
        · have := R.1 (i - k) (by rw [ld]; omega)
          rw [gq_drop, gq_drop, show k + (i - k) = i by omega] at this
          exact ⟨Or.inl (Or.inr this.1), Or.inl (Or.inr this.2)⟩
      · by_cases hj1 : j < 3 * (k - 1)
        · have hk2 : 2 ≤ k := by omega
          have L := ih (X.take k) (Y.take k) off (by rw [lt]; omega) (by simp; omega) (by rw [lt]; exact hk2)
          exact Or.inl (Or.inl (L.2 j (by rw [lt]; exact hj1)))
        · by_cases hj2 : j < 3 * (X.length - 2)
          · have := R.2 (j - 3 * (k - 1)) (by rw [ld]; omega)
            rw [show off + 3 * (k - 1) + (j - 3 * (k - 1)) = off + j by omega] at this
            exact Or.inl (Or.inr this)
          · refine Or.inr (cm _ ?_)
            have : j = 3 * (X.length - 2) ∨ j = 3 * (X.length - 2) + 1 ∨ j = 3 * (X.length - 2) + 2 := by omega
            rcases this with rfl | rfl | rfl <;> simp [add_assoc]

theorem within_greaterN {S : ℕ → Prop} (a b : List ℕ) (tgt : ℕ) (gh : List ℕ) (hab : b.length = a.length)
    (h1 : 1 ≤ a.length) (hgh : 3 * a.length - 1 ≤ gh.length) (ha : ∀ x ∈ a, S x) (hb : ∀ x ∈ b, S x)
    (ht : S tgt) (hg : ∀ x ∈ gh, S x) : Within S (greaterN a b tgt gh) := by
  have GX : ∀ i < a.length, S (gq a.reverse i) := fun i h => ha _ (List.mem_reverse.1 (gq_mem (by simpa using h)))
  have GY : ∀ i < a.length, S (gq b.reverse i) := fun i h => hb _ (List.mem_reverse.1 (gq_mem (by simp; omega)))
  have GG : ∀ i < gh.length, S (gq gh i) := fun i h => hg _ (gq_mem h)
  have hfwd : Within S (treeN gh a.length a.reverse b.reverse 0 ++
      sqcN (gq a.reverse (a.length - 1)) (gq b.reverse (a.length - 1)) (gq gh (3 * (a.length - 1)))
        (gq gh (3 * (a.length - 1) + 1))) := by
    refine within_append (within_treeN gh hg _ _ _ _ (by simp) (by simp; omega) (by simp; omega)
      (fun x h => ha x (List.mem_reverse.1 h)) (fun x h => hb x (List.mem_reverse.1 h))) ?_
    intro o ho q hq
    simp only [sqcN, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false] at hq <;>
      rcases hq with rfl | rfl | rfl <;> first | exact GX _ (by omega) | exact GY _ (by omega) | exact GG _ (by omega)
  unfold greaterN
  dsimp only
  refine within_append (within_append (within_append hfwd ?_) (within_adj hfwd)) (within_single ?_)
  · refine within_cons (by simp [NOp.qubits, ht]) (within_single ?_)
    simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
    rintro q (rfl | rfl); exacts [GG _ (by omega), ht]
  · simp [NOp.qubits, ht]

theorem covers_greaterN (a b : List ℕ) (tgt : ℕ) (gh : List ℕ) (hab : b.length = a.length) (h2 : 2 ≤ a.length) :
    (∀ x ∈ a, x ∈ NProg.support (greaterN a b tgt gh)) ∧ (∀ x ∈ b, x ∈ NProg.support (greaterN a b tgt gh)) ∧
      (∀ j < 3 * a.length - 1, gq gh j ∈ NProg.support (greaterN a b tgt gh)) := by
  have T := covers_treeN gh a.length a.reverse b.reverse 0 (by simp) (by simp; omega) (by simp; omega)
  have sub : NProg.support (treeN gh a.length a.reverse b.reverse 0) ⊆ NProg.support (greaterN a b tgt gh) := by
    unfold greaterN; dsimp only
    simp only [NProg.support_append]
    intro x hx; simp [hx]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun j hj => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_gq (List.mem_reverse.2 hx)
    exact sub (T.1 i (by simpa using hi)).1
  · obtain ⟨i, hi, rfl⟩ := mem_gq (List.mem_reverse.2 hx)
    exact sub (T.1 i (by simp at hi ⊢; omega)).2
  · by_cases hj' : j < 3 * (a.length - 1)
    · exact sub (by simpa using T.2 j (by simpa using hj'))
    · unfold greaterN; dsimp only
      simp only [NProg.support_append, Finset.mem_union]
      left; left; left; right
      have : j = 3 * (a.length - 1) ∨ j = 3 * (a.length - 1) + 1 := by omega
      rcases this with rfl | rfl
      · exact mem_support.2 ⟨NOp.and (gq a.reverse (a.length - 1)) (gq b.reverse (a.length - 1))
          (gq gh (3 * (a.length - 1))) false true, by simp [sqcN], by simp [NOp.qubits]⟩
      · exact mem_support.2 ⟨NOp.cx (gq gh (3 * (a.length - 1))) (gq gh (3 * (a.length - 1) + 1)),
          by simp [sqcN], by simp [NOp.qubits]⟩

theorem within_extendN {S : ℕ → Prop} (acc : List ℕ) (a b : ℕ) (hb : b ≤ acc.length) (h : ∀ x ∈ acc, S x) :
    Within S (extendN acc a b) := by
  unfold extendN
  split_ifs
  · exact within_nil S
  · exact within_map fun t ht => by
      rw [List.mem_range] at ht
      simp only [NOp.qubits, List.mem_cons, List.mem_nil_iff, or_false]
      rintro x (rfl | rfl)
      · exact h _ (gq_mem (by omega))
      · exact h _ (gq_mem (by omega))

theorem within_applyRowN {S : ℕ → Prop} (m g : ℕ) (work acc pd car : List ℕ) (r : U4Row) (rev : Bool)
    (hw : work.length = m) (hacc : r.w ≤ acc.length) (hpd : r.w ≤ pd.length) (hcar : r.w - 1 ≤ car.length)
    (hW : ∀ x ∈ work, S x) (hA : ∀ x ∈ acc, S x) (hP : ∀ x ∈ pd, S x) (hC : ∀ x ∈ car, S x) :
    Within S (applyRowN m g work acc pd car r rev) := by
  have hop : ∀ x ∈ operandN m g work pd r, S x := by
    intro x hx
    simp only [operandN, List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    split_ifs with h
    · exact hW _ (gq_mem (by omega))
    · exact hP _ (gq_mem (by omega))
  have hl : (operandN m g work pd r).length = r.w := by simp [operandN]
  have hA' : Within S (addN (operandN m g work pd r) (acc.take r.w) car) :=
    within_addN _ _ _ (by simp [hl]) (by rw [List.length_take, min_eq_left hacc]; exact hcar)
      hop (fun x h => hA x (List.mem_of_mem_take h)) hC
  unfold applyRowN
  dsimp only
  split_ifs
  · exact within_adj hA'
  · exact hA'

theorem within_when {S : ℕ → Prop} (f : Record → Bool) {p : NProg} (h : Within S p) : Within S (NProg.when f p) := by
  intro o ho q hq
  simp only [NProg.when, List.mem_map] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  exact h o' ho' q hq

theorem support_when (f : Record → Bool) (p : NProg) : NProg.support (NProg.when f p) = NProg.support p := by
  ext q; simp only [mem_support, NProg.when, List.mem_map]
  constructor
  · rintro ⟨_, ⟨o, ho, rfl⟩, hq⟩; exact ⟨o, ho, hq⟩
  · rintro ⟨o, ho, hq⟩; exact ⟨NOp.When f o, ⟨o, ho, rfl⟩, hq⟩

/-- **Footprint of IF's measured signed U4**: `dc ∪ work ∪ {flag} ∪ acc ∪ rp ∪ gh`, and all of `acc ∪ rp ∪ gh`. -/
theorem support_u4MeasN (n m N g : ℕ) (dc work : List ℕ) (flag : ℕ) (acc rp gh : List ℕ) (o : ℕ)
    (hdc : dc.length = n + 1) (hwk : work.length = m) (hwc2 : 2 ≤ u4Wc n m N g)
    (hacc : acc.length = u4Wc n m N g) (hrp : rp.length + n + 1 = u4Wc n m N g) (hg : g ≤ rp.length)
    (hgh : gh.length = 3 * u4Wc n m N g - 1)
    (hrows : ∀ r ∈ u4RowPlan n m N g, 1 ≤ r.w ∧ r.w ≤ u4Wc n m N g) :
    NProg.support (u4MeasN n m N g dc work flag acc rp gh o) ⊆
        (dc ++ work ++ [flag]).toFinset ∪ (acc ++ rp ++ gh).toFinset ∧
      (acc ++ rp ++ gh).toFinset ⊆ NProg.support (u4MeasN n m N g dc work flag acc rp gh o) := by
  set wc := u4Wc n m N g with hwcdef
  set S : ℕ → Prop := fun q => q ∈ (dc ++ work ++ [flag]).toFinset ∪ (acc ++ rp ++ gh).toFinset with hS
  have hD : ∀ x ∈ dc, S x := fun x hx => by simp [hS, hx]
  have hW : ∀ x ∈ work, S x := fun x hx => by simp [hS, hx]
  have hF : S flag := by simp [hS]
  have hA : ∀ x ∈ acc, S x := fun x hx => by simp [hS, hx]
  have hR : ∀ x ∈ rp, S x := fun x hx => by simp [hS, hx]
  have hG : ∀ x ∈ gh, S x := fun x hx => by simp [hS, hx]
  have hrhs : (rp.take g ++ dc ++ rp.drop g).length = wc := by simp; omega
  have hRH : ∀ x ∈ rp.take g ++ dc ++ rp.drop g, S x := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (h | h) | h
    · exact hR x (List.mem_of_mem_take h)
    · exact hD x h
    · exact hR x (List.mem_of_mem_drop h)
  have hws : ∀ ix, ((u4RowPlan n m N g).map U4Row.w).getD ix 0 ≤ wc := by
    intro ix
    by_cases h : ix < (u4RowPlan n m N g).length
    · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
      exact (hrows _ (List.getElem_mem h)).2
    · rw [List.getD_eq_default _ _ (by simpa using h)]; omega
  have hrow : ∀ ix, ix < (u4RowPlan n m N g).length →
      1 ≤ ((u4RowPlan n m N g).getD ix ⟨0, true, 0⟩).w ∧ ((u4RowPlan n m N g).getD ix ⟨0, true, 0⟩).w ≤ wc :=
    fun ix h => hrows _ (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
  have hlast : ((u4RowPlan n m N g).map U4Row.w).getLastD 0 ≤ wc := by
    rw [List.getLastD_eq_getLast?]
    cases hl : ((u4RowPlan n m N g).map U4Row.w).getLast? with
    | none => simp
    | some v =>
      simp only [Option.getD_some]
      have := List.mem_of_getLast? hl
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 this
      exact (hrows r hr).2
  have hbody : Within S (u4BodyN n m N g dc work flag acc rp gh) := by
    unfold u4BodyN
    dsimp only
    rw [← hwcdef]
    refine within_append (within_append (within_append (within_append (within_append (within_append ?_ ?_) ?_) ?_)
      ?_) ?_) ?_
    · refine within_flatMap fun ix hix => within_append (within_extendN acc _ _ (by rw [hacc]; exact hws ix) hA) ?_
      rw [List.mem_range] at hix
      exact within_applyRowN m g work acc _ _ _ false hwk (by rw [hacc]; exact (hrow ix hix).2)
        (by rw [List.length_take]; have := (hrow ix hix).2; omega)
        (by rw [List.length_take, List.length_drop]; have := (hrow ix hix).2; omega) hW hA
        (fun x h => hG x (List.mem_of_mem_take h))
        (fun x h => hG x (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    · exact within_extendN acc _ _ (by omega) hA
    · refine within_cons ?_ (within_single ?_) <;> simp only [NOp.qubits, List.mem_singleton] <;> rintro x rfl
      · exact hA _ (gq_mem (by omega))
      · exact hRH _ (gq_mem (by omega))
    · exact within_greaterN _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)
        (fun x h => hA x (List.mem_of_mem_take h)) (fun x h => hRH x (List.mem_of_mem_take h)) hF hG
    · refine within_cons ?_ (within_single ?_) <;> simp only [NOp.qubits, List.mem_singleton] <;> rintro x rfl
      · exact hRH _ (gq_mem (by omega))
      · exact hA _ (gq_mem (by omega))
    · exact within_extendN acc _ _ (by omega) hA
    · refine within_flatMap fun ix hix => within_append ?_ (within_extendN acc _ _ (by rw [hacc]; exact hws ix) hA)
      rw [List.mem_reverse, List.mem_range] at hix
      exact within_applyRowN m g work acc _ _ _ true hwk (by rw [hacc]; exact (hrow ix hix).2)
        (by rw [List.length_take]; have := (hrow ix hix).2; omega)
        (by rw [List.length_take, List.length_drop]; have := (hrow ix hix).2; omega) hW hA
        (fun x h => hG x (List.mem_of_mem_take h))
        (fun x h => hG x (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  refine ⟨support_subset_of_within ?_, ?_⟩
  · unfold u4MeasN
    refine within_append (within_cons (by simp [NOp.qubits]) (within_single (by simp [NOp.qubits])))
      (within_when _ (within_append (within_append (within_cons (by simp [NOp.qubits])
        (within_single (by simp [NOp.qubits]))) hbody) (within_cons (by simp [NOp.qubits])
          (within_single (by simp [NOp.qubits])))))
  · have C := covers_greaterN (acc.take wc) ((rp.take g ++ dc ++ rp.drop g).take wc) flag gh (by simp; omega)
      (by simp; omega)
    have sub : NProg.support (greaterN (acc.take wc) ((rp.take g ++ dc ++ rp.drop g).take wc) flag gh) ⊆
        NProg.support (u4MeasN n m N g dc work flag acc rp gh o) := by
      intro x hx
      unfold u4MeasN
      rw [NProg.support_append, support_when, NProg.support_append, NProg.support_append]
      refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      unfold u4BodyN
      dsimp only
      rw [← hwcdef]
      rw [NProg.support_append, NProg.support_append, NProg.support_append, NProg.support_append,
        NProg.support_append, NProg.support_append]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    intro x hx
    rw [List.mem_toFinset, List.mem_append, List.mem_append] at hx
    apply sub
    rcases hx with (h | h) | h
    · exact C.1 x (by rw [List.take_of_length_le (by omega)]; exact h)
    · apply C.2.1 x
      rw [List.take_of_length_le (by omega)]
      by_cases hx' : x ∈ rp.take g
      · simp [hx']
      · have : x ∈ rp.drop g := by
          rw [← List.take_append_drop g rp] at h
          rcases List.mem_append.1 h with h | h
          · exact absurd h hx'
          · exact h
        simp [this]
    · obtain ⟨j, hj, rfl⟩ := mem_gq h
      exact C.2.2 j (by simp; omega)

end Shor.VE2.Native
