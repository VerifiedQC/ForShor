import ForShor.Extensions.VE2.ForwardLookup
import ForShor.Extensions.VE2.LoweredCountsQ

open Shor

namespace Shor.VE2.Native.Forward

/-- To reverse a ripple, type both directions. In particular a backwards
adjoint becomes a *new* compute and needs its own reserve proof. -/
def Both (A B : List ℕ) (p : NProg) : Prop := Rule A B p ∧ Rule B A (NProg.adj p)

theorem Both.seq {A B C : List ℕ} {p q : NProg} (h : Both A B p) (g : Both B C q) :
    Both A C (p ++ q) := ⟨h.1.seq g.1, by rw [adj_append]; exact g.2.seq h.2⟩

theorem Both.rev {A B : List ℕ} {p : NProg} (h : Both A B p) : Both B A (NProg.adj p) :=
  ⟨h.2, by rw [adj_adj]; exact h.1⟩

private theorem idle (A : List ℕ) : Both A A [] := ⟨noop _, noop _⟩

private theorem one {S : List ℕ} {o : NOp} (h : ∀ T, need o T = true) (g : ∀ T, need o.adjOp T = true)
    (d : S.Disjoint o.qubits) : Both S S [o] :=
  ⟨skip h d, skip g (by rw [qubits_adjOp]; exact d)⟩

private theorem cx {S : List ℕ} {a b : ℕ} (ha : a ∉ S) (hb : b ∉ S) : Both S S [.cx a b] := by
  apply one (fun _ => rfl) (fun _ => rfl)
  intro x hx h
  simp [NOp.qubits] at h
  rcases h with rfl | rfl <;> contradiction

private theorem rot {S : List ℕ} {a j : ℕ} {ng : Bool} (ha : a ∉ S) : Both S S [.rot a j ng] := by
  apply one (fun _ => rfl) (fun _ => rfl)
  intro x hx h; simp [NOp.qubits] at h; exact ha (h ▸ hx)

private theorem takeBit {S : List ℕ} {a b t : ℕ} (hd : a ≠ b) (ha : a ∉ t :: S) (hb : b ∉ t :: S)
    (ht : t ∉ S) : Both (t :: S) S [.and a b t true true] := by
  simp at ha hb
  have hs : S.Disjoint [a,b,t] := by
    intro x hx h; simp at h; rcases h with rfl | rfl | rfl <;> tauto
  refine ⟨reserve ⟨hd, ha.1, hb.1⟩ List.mem_cons_self ?_, release ha.1 hb.1 hs⟩
  intro x hx
  have h := hs hx
  simp at h
  exact ⟨List.mem_cons_of_mem _ hx, h⟩

private theorem rise (n : ℕ) (Z : ℕ → List ℕ) (f : ℕ → NProg)
    (h : ∀ i < n, Both (Z i) (Z (i+1)) (f i)) :
    Both (Z 0) (Z n) ((List.range n).flatMap f) := by
  induction n with
  | zero => exact idle _
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (ih fun i hi => h i (by omega)).seq (h n (by omega))

private theorem fall (n : ℕ) (Z : ℕ → List ℕ) (f : ℕ → NProg)
    (h : ∀ i < n, Both (Z (i+1)) (Z i) (f i)) :
    Both (Z n) (Z 0) ((List.range n).reverse.flatMap f) := by
  induction n with
  | zero => exact idle _
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.flatMap_append,
      List.flatMap_singleton]
    exact (h n (by omega)).seq (ih fun i hi => h i (by omega))

private theorem top (a b cs S : List ℕ) (ha : a.Disjoint S) (hb : b.Disjoint S)
    (hc : cs.Disjoint S) (hw : 4 ≤ b.length) (hl : cs.length = b.length - 2) :
    Both S S (gradAddTop a b cs) := by
  have hp := hc (gq_mem (by omega : b.length - 2 - 1 < cs.length))
  have hq := hb (gq_mem (by omega : b.length - 2 < b.length))
  have mid (x : ℕ) (hx : x ∉ S) : Both S S [.cz x (gq b (b.length-2))] := by
    apply one (fun _ => rfl) (fun _ => rfl)
    intro y hy h; simp [NOp.qubits] at h; rcases h with rfl | rfl <;> contradiction
  unfold gradAddTop
  dsimp only
  split
  · rename_i h
    have ha' := ha (gq_mem h)
    exact ((cx hp ha').seq ((cx hp hq).seq ((mid _ ha').seq (rot hp)))).seq
      ((cx hp ha').seq (cx ha' hq))
  · exact ((idle _).seq ((cx hp hq).seq ((mid _ hp).seq (rot hp)))).seq (idle _)

theorem gradient (a b hel : List ℕ) (ha : 0 < a.length) (hw : 4 ≤ b.length)
    (hl : b.length - 2 ≤ hel.length) (hn : hel.Nodup)
    (hab : a.Disjoint b) (hac : a.Disjoint hel) (hbc : b.Disjoint hel) :
    Both hel hel (gradAddN a b (hel.take (b.length - 2))) := by
  let cs := hel.take (b.length-2)
  let Z := fun d => hel.drop d
  have hcs : cs.length = b.length - 2 := by simp [cs, min_eq_left hl]
  have splitZ : ∀ d < cs.length, Z d = gq cs d :: Z (d+1) := by
    intro d hd
    have lt : d < hel.length := by omega
    unfold Z cs
    rw [gq_take (by omega), List.drop_eq_getElem_cons lt]
    simp [gq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
  have gone : ∀ d < cs.length, gq cs d ∉ Z (d+1) := by
    intro d hd
    have nd : (Z d).Nodup := hn.drop
    rw [splitZ d hd] at nd
    exact (List.nodup_cons.mp nd).1
  have aa : ∀ i < a.length, ∀ d, gq a i ∉ Z d := fun _ hi _ h => hac (gq_mem hi) (List.mem_of_mem_drop h)
  have bb : ∀ i < b.length, ∀ d, gq b i ∉ Z d := fun _ hi _ h => hbc (gq_mem hi) (List.mem_of_mem_drop h)
  have lease (d : ℕ) (hd : d < cs.length) (x : ℕ) (hx : x ∉ Z d) (hx' : x ∉ b) :
      Both (Z d) (Z (d+1)) [.and x (gq b d) (gq cs d) true true] := by
    have hbd := bb d (by omega) d
    rw [splitZ d hd] at hx hbd ⊢
    exact takeBit (fun e => hx' (e.symm ▸ gq_mem (by omega : d < b.length))) hx hbd (gone d hd)
  have first := lease 0 (by omega) _ (aa 0 ha 0) (hab (gq_mem ha))
  have endZ : Z (b.length - 3 + 1) = hel.drop (b.length - 2) := by
    unfold Z; rw [show b.length - 3 + 1 = b.length - 2 by omega]
  have ht : Both (Z (b.length-3+1)) (Z (b.length-3+1)) (gradAddTop a b cs) := by
    rw [endZ]
    apply top _ _ _ _ (fun _ h h' => hac h (List.mem_of_mem_drop h'))
      (fun _ h h' => hbc h (List.mem_of_mem_drop h')) _ hw hcs
    have nd : (cs ++ hel.drop (b.length-2)).Nodup := by simpa [cs] using hn
    exact fun _ h h' => (List.nodup_append.mp nd).2.2 _ h _ h' rfl
  unfold gradAddN
  dsimp only
  refine (((first.seq ?_).seq ht).seq ?_).seq (first.rev.seq (cx (aa 0 ha 0) (bb 0 (by omega) 0)))
  · apply rise _ (fun i => Z (i+1))
    intro i hi
    have hp := gone i (by omega)
    have hq := bb (i+1) (by omega) (i+1)
    have hcur := gone (i+1) (by omega)
    have hp' : gq cs i ∉ Z (i+1+1) := fun h => hp (by rw [splitZ (i+1) (by omega)]; exact List.mem_cons_of_mem _ h)
    have hm : gq cs i ∉ b := hbc.symm (List.mem_of_mem_take (gq_mem (by omega : i < cs.length)))
    split
    · rename_i h
      have hx := aa (i+1) h (i+1)
      exact (cx hp hx).seq ((cx hp hq).seq ((lease _ (by omega) _ hx (hab (gq_mem h))).seq (cx hp' hcur)))
    · exact (idle _).seq ((cx hp hq).seq ((lease _ (by omega) _ hp hm).seq (cx hp' hcur)))
  · apply fall _ (fun i => Z (i+1))
    intro i hi
    have hp := gone i (by omega)
    have hq := bb (i+1) (by omega) (i+1)
    have hcur := gone (i+1) (by omega)
    have hp' : gq cs i ∉ Z (i+1+1) := fun h => hp (by rw [splitZ (i+1) (by omega)]; exact List.mem_cons_of_mem _ h)
    have hm : gq cs i ∉ b := hbc.symm (List.mem_of_mem_take (gq_mem (by omega : i < cs.length)))
    split
    · rename_i h
      have hx := aa (i+1) h (i+1)
      exact (cx hp' hcur).seq ((lease _ (by omega) _ hx (hab (gq_mem h))).rev.seq
        ((cx hp hx).seq (cx hx hq)))
    · exact (cx hp' hcur).seq (lease _ (by omega) _ hp hm).rev

private theorem mapping {α : Type} {l : List α} {f : α → NOp} {S : List ℕ}
    (h : ∀ i ∈ l, Both S S [f i]) : Both S S (l.map f) := by
  induction l with
  | nil => exact idle _
  | cons a l ih => exact (h _ List.mem_cons_self).seq (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem negative (xs cat hel : List ℕ) (p : ℕ) (hc : p + xs.length - 1 ≤ cat.length)
    (hh : p + xs.length - 1 - 2 ≤ hel.length) (hn : hel.Nodup)
    (hxc : xs.Disjoint cat) (hxh : xs.Disjoint hel) (hch : cat.Disjoint hel) :
    Both hel hel (negGradN xs p cat hel) := by
  unfold negGradN
  dsimp only
  split
  · exact idle _
  · rename_i hne
    split
    · apply mapping
      intro i hi
      exact rot (hxh (gq_mem (List.mem_range.mp hi)))
    · rename_i h
      have hl : (cat.take (p + xs.length - 1)).reverse.length = p + xs.length - 1 := by
        rw [List.length_reverse, List.length_take, min_eq_left hc]
      have g := gradient xs.reverse (cat.take (p + xs.length - 1)).reverse hel
        (by rw [List.length_reverse]; exact List.length_pos_of_ne_nil hne) (by omega) (by omega) hn
        (fun _ a b => hxc (List.mem_reverse.mp a) (List.mem_of_mem_take (List.mem_reverse.mp b)))
        (fun _ a => hxh (List.mem_reverse.mp a))
        (fun _ a => hch (List.mem_of_mem_take (List.mem_reverse.mp a)))
      rw [hl] at g
      exact g.rev

/-- Both actual QFT programs, including all short rotations, top layers and
repeated carry reuse. No gradient-state or arithmetic ket law is needed. -/
theorem qft (xs cat hel : List ℕ) (b : ℕ) (hb : 3 ≤ b) (hc : b ≤ cat.length)
    (hh : b - 2 ≤ hel.length) (hn : hel.Nodup)
    (hxc : xs.Disjoint cat) (hxh : xs.Disjoint hel) (hch : cat.Disjoint hel) :
    Both hel hel (qftN xs b cat hel) := by
  have layer (ys : List ℕ) (p : ℕ) (hs : ys ⊆ xs) (hl : p + ys.length - 1 ≤ b) :
      Both hel hel (negGradN ys p cat hel) :=
    negative ys cat hel p (by omega) (by omega) hn (fun _ hy => hxc (hs hy)) (fun _ hy => hxh (hs hy)) hch
  have phase : Both hel hel (sLayerN xs) := mapping (fun _ hx => rot (hxh hx))
  have rows (l : List ℕ) (hs : l ⊆ xs) : Both hel hel (rowsN b cat hel l) := by
    induction l with
    | nil => exact idle _
    | cons q l ih =>
      have hq := hxh (hs List.mem_cons_self)
      have hH : Both hel hel [.h q] := one (fun _ => rfl) (fun _ => rfl) (by
        intro x hx he; simp [NOp.qubits] at he; exact hq (he ▸ hx))
      have tail : l ⊆ xs := by intro x hx; exact hs (List.mem_cons_of_mem _ hx)
      have sub : l.take (b-2) ⊆ xs := by intro x hx; exact tail (List.mem_of_mem_take hx)
      have fan (ys : List ℕ) (hy : ys ⊆ xs) : Both hel hel (ys.map (NOp.cx q)) :=
        mapping (fun _ h => cx hq (hxh (hy h)))
      rw [rowsN]
      exact (((hH.seq (fan _ sub)).seq (layer _ 3 sub (by simp only [List.length_take]; omega))).seq
        (fan _ (by intro x hx; exact sub (List.mem_reverse.mp hx)))).seq (ih tail)
  unfold qftN
  refine (((phase.seq (layer _ 2 ?_ ?_)).seq (rows xs (List.Subset.refl _))).seq phase).seq (layer _ 2 ?_ ?_)
  · intro x hx; exact List.mem_of_mem_take hx
  · simp only [List.length_take]; omega
  · intro x hx; exact List.mem_reverse.mp (List.mem_of_mem_take hx)
  · simp only [List.length_take]; omega

end Shor.VE2.Native.Forward

#print axioms Shor.VE2.Native.Forward.gradient
#print axioms Shor.VE2.Native.Forward.qft
