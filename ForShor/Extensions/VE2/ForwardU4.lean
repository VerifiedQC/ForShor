import ForShor.Extensions.VE2.ForwardMirror
import ForShor.Extensions.VE2.ForwardGuard
import ForShor.Extensions.VE2.LoweredPureOps

open Shor

namespace Shor.VE2.Native.Forward

variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]

private theorem onlyCX (c : ℕ) (f : ℕ → ℕ) (L : List ℕ) (φ : qs.State) :
    CohOK (L.map (fun i => NOp.cx c (f i))) φ := by
  induction L generalizing φ with
  | nil => trivial
  | cons i L ih => exact ⟨trivial, ih _⟩

/-- Shrinking uses the same order as extension, not the reversed list.
The CX fanout is involutory because the common control is not a target. -/
private theorem extendPair (f : ℕ) (acc : List ℕ) (a b : ℕ) (ha : acc.Nodup) (hf : f ∉ acc)
    (hb : b ≤ acc.length) : Mirror qs f (extendN acc a b) (shrinkN acc a b) := by
  unfold shrinkN extendN
  split
  · exact mirror_nil _ _
  · rename_i h
    by_cases hlt : a < b
    · let c := gq acc (a-1)
      let target := fun i => gq acc (a+i)
      let l := List.range (b-a)
      let p := l.map fun i => NOp.cx c (target i)
      have hc : c ≠ f := fun e => hf (e ▸ gq_mem (by omega : a-1 < acc.length))
      have nd : (l.map target).Nodup := by
        apply List.Nodup.map_on _ List.nodup_range
        intro i hi j hj he
        rw [List.mem_range] at hi hj
        have := (sf_gq_inj acc ha (a+i) (a+j) (by omega) (by omega)).mp he
        omega
      have hn : c ∉ l.map target := by
        intro hh
        obtain ⟨i,hi,he⟩ := List.mem_map.mp hh
        have hi' := List.mem_range.mp hi
        have := (sf_gq_inj acc ha (a+i) (a-1) (by omega) (by omega)).mp he
        omega
      have cl : ∀ u ∈ p, sf_Cl u := by
        intro u hu
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
        exact fun e => hn (List.mem_map.mpr ⟨_,hi,e.symm⟩)
      change Mirror qs f p p
      refine around (fun x _ _ _ => ⟨_, sf_coh_ket p cl x, fun z he _ =>
        ⟨onlyCX qs _ _ _ _, onlyCX qs _ _ _ _, _, sf_coh_ket p cl z, ?_⟩⟩)
      intro i hi
      have ec := he c hc
      have ei := he i hi
      simp only [sf_bit_runB, p, sf_u3_runF_mapcx c target l nd hn, sf_bits_apply] at ec ei ⊢
      simp only [hn, decide_false, Bool.and_false, Bool.xor_false] at ec
      rw [← ei, ← ec]
      exact (show ∀ x y : Bool, x = ((x ^^ y) ^^ y) by decide) _ _
    · rw [show b - a = 0 by omega]
      exact mirror_nil _ _

private theorem flagX (f : ℕ) : Return qs f [.x f] := by
  intro x _
  refine ⟨⟨trivial,trivial⟩,flipB f x,?_, fun q hq => (bit_flipB_ne hq x).symm⟩
  simp [NProg.coh, NOp.coh, LowerGateClass.evalL_id, LowerGateClass.evalL_seq, evalL_X_flip]

private theorem flagCX (c f : ℕ) : Return qs f [.cx c f] := by
  intro x _
  refine ⟨⟨trivial,trivial⟩,cnotBasis c f x,?_,fun _ hq => (Readout.bit_cnotBasis_of_ne hq x).symm⟩
  simp [NProg.coh, NOp.coh, LowerGateClass.evalL_id, LowerGateClass.evalL_seq, LowerGateClass.evalL_CNOT_ket]

private def Cl (p : NProg) := ∀ o ∈ p, ClassicalOp o

private theorem combine {p q : NProg} (hp : Cl p) (hq : Cl q) : Cl (p ++ q) :=
  fun o ho => (List.mem_append.mp ho).elim (hp o) (hq o)

private theorem clAdj {p : NProg} (hp : Cl p) : Cl (NProg.adj p) := by
  intro o ho
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ho
  have h := hp _ (List.mem_reverse.mp hu)
  cases u <;> trivial

private theorem clTree (gh : List ℕ) (k : ℕ) (x y : List ℕ) (off : ℕ) : Cl (treeN gh k x y off) := by
  have mixer (a b c d i j l : ℕ) : Cl (mixerN a b c d i j l) := by
    simp [Cl, mixerN, ClassicalOp]
  induction k generalizing x y off with
  | zero => simp [treeN, Cl]
  | succ k ih =>
    rw [treeN]
    split
    · simp [Cl]
    · split
      · exact mixer _ _ _ _ _ _ _
      · exact combine (combine (ih _ _ _) (ih _ _ _)) (mixer _ _ _ _ _ _ _)

theorem greater (a b gh : List ℕ) (f : ℕ) (hw : 1 ≤ a.length) (hb : b.length = a.length)
    (hg : 3 * a.length - 1 ≤ gh.length) (ha' : f ∉ a) (hb' : f ∉ b) (hg' : f ∉ gh) :
    Return qs f (greaterN a b f gh) := by
  let pre := treeN gh a.length a.reverse b.reverse 0 ++
    sqcN (gq a.reverse (a.length-1)) (gq b.reverse (a.length-1)) (gq gh (3*(a.length-1)))
      (gq gh (3*(a.length-1)+1))
  have cl : Cl pre := combine (clTree _ _ _ _ _) (by simp [Cl,sqcN,ClassicalOp])
  have off : Within (· ≠ f) pre := by
    have hm := within_greaterN (S := (· ≠ f)) a b (gq gh 0) gh hb hw hg
      (fun _ h e => ha' (e ▸ h)) (fun _ h e => hb' (e ▸ h))
      (fun e => hg' (e ▸ gq_mem (by omega : 0 < gh.length))) (fun _ h e => hg' (e ▸ h))
    intro op ho
    exact hm op (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ho)))
  exact (paired qs f pre cl off _ ((flagX qs f).seq (flagCX qs _ f))).seq (flagX qs f)

private theorem clAdd (a b c : List ℕ) : Cl (addN a b c) := by
  unfold addN
  dsimp only
  split
  · simp [Cl]
  · split
    · simp [Cl, ClassicalOp]
    · refine combine (combine (combine (combine ?_ ?_) ?_) ?_) ?_
      · simp [Cl, ClassicalOp]
      · intro o ho
        obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ho
        simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> trivial
      · simp [Cl, ClassicalOp]
      · intro o ho
        obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ho
        simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> trivial
      · simp [Cl, ClassicalOp]

private theorem row (m g f : ℕ) (work acc pd car : List ℕ) (r : U4Row)
    (ho : Within (· ≠ f) (applyRowN m g work acc pd car r false)) :
    Mirror qs f (applyRowN m g work acc pd car r false) (applyRowN m g work acc pd car r true) := by
  have he : applyRowN m g work acc pd car r true = NProg.adj (applyRowN m g work acc pd car r false) := by
    cases h : r.pos <;> simp [applyRowN, h, adj_adj]
  rw [he]
  apply paired _ _ _ _ ho
  unfold applyRowN
  dsimp only
  split
  · exact clAdj (clAdd _ _ _)
  · exact clAdd _ _ _

private theorem mirroredRows (f : ℕ) (l : List ℕ) (a b : ℕ → NProg)
    (h : ∀ i ∈ l, Mirror qs f (a i) (b i)) : Mirror qs f (l.flatMap a) (l.reverse.flatMap b) := by
  induction l with
  | nil => exact mirror_nil _ _
  | cons i l ih =>
    rw [List.flatMap_cons, List.reverse_cons, List.flatMap_append, List.flatMap_singleton]
    exact (h i List.mem_cons_self).seq (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- All forward targets of the signed body are certified by its existing
adjoint law, using the *specific* mirrored layout and the flag-only center.
This implication does not hold for arbitrary pure programs. -/
theorem signed (n m N g : ℕ) (dc work : List ℕ) (f : ℕ) (acc rp gh : List ℕ)
    (hdc : dc.length = n+1) (hwk : work.length = m) (hwc : 2 ≤ u4Wc n m N g)
    (hacc : acc.length = u4Wc n m N g) (hrp : rp.length + n + 1 = u4Wc n m N g)
    (hg : g ≤ rp.length) (hgh : gh.length = 3 * u4Wc n m N g - 1)
    (hn : acc.Nodup) (hf : f ∉ dc ++ work ++ acc ++ rp ++ gh)
    (hrows : ∀ r ∈ u4RowPlan n m N g, r.w ≤ u4Wc n m N g) :
    Return qs f (u4BodyN n m N g dc work f acc rp gh) := by
  set wc := u4Wc n m N g with hdef
  simp only [List.mem_append,not_or] at hf
  obtain ⟨⟨⟨⟨hD,hW⟩,hA⟩,hR⟩,hG⟩ := hf
  let rhs := rp.take g ++ dc ++ rp.drop g
  have hlen : rhs.length = wc := by simp [rhs]; omega
  have hF : f ∉ rhs := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact (List.mem_append.mp h).elim (fun h => hR (List.mem_of_mem_take h)) hD
    · exact hR (List.mem_of_mem_drop h)
  let rows := u4RowPlan n m N g
  let ws := rows.map U4Row.w
  let prev := fun i : ℕ => if i = 0 then 0 else ws.getD (i-1) 0
  let pd := gh.take wc
  let car := (gh.drop wc).take (wc-1)
  let digit := fun i => rows.getD i ⟨0,true,0⟩
  let left := fun i => extendN acc (prev i) (ws.getD i 0) ++ applyRowN m g work acc pd car (digit i) false
  let right := fun i => applyRowN m g work acc pd car (digit i) true ++ shrinkN acc (prev i) (ws.getD i 0)
  have pair := mirroredRows qs f (List.range rows.length) left right (by
    intro i hi
    have hi' := List.mem_range.mp hi
    have hd : (digit i).w ≤ wc := hrows _ (by unfold digit; rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem _)
    have hw : ws.getD i 0 ≤ acc.length := by
      unfold ws
      rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, hacc]
      exact hrows _ (List.getElem_mem _)
    refine (extendPair qs f acc _ _ hn hA hw).seq (row qs m g f work acc pd car (digit i) ?_)
    refine within_applyRowN m g work acc pd car (digit i) false hwk (by omega)
      (by simp [pd]; omega) (by simp [car]; omega) ?_ ?_ ?_ ?_
    · exact fun _ h e => hW (e ▸ h)
    · exact fun _ h e => hA (e ▸ h)
    · exact fun _ h e => hG (List.mem_of_mem_take (e ▸ h))
    · exact fun _ h e => hG (List.mem_of_mem_drop (List.mem_of_mem_take (e ▸ h))))
  let bias := [NOp.x (gq acc (wc-1)), NOp.x (gq rhs (wc-1))]
  have hb : Mirror qs f bias (NProg.adj bias) := by
    apply paired _ _ _ (by simp [bias,ClassicalOp])
    intro u hu x hx
    simp [bias] at hu
    rcases hu with rfl | rfl
    · simp [NOp.qubits] at hx; exact fun e => hA (e ▸ hx.symm ▸ gq_mem (by omega : wc-1 < acc.length))
    · simp [NOp.qubits] at hx; exact fun e => hF (e ▸ hx.symm ▸ gq_mem (by omega : wc-1 < rhs.length))
  have mid := greater qs (acc.take wc) (rhs.take wc) gh f (by simp; omega) (by simp; omega)
    (by simp; omega) (fun h => hA (List.mem_of_mem_take h)) (fun h => hF (List.mem_of_mem_take h)) hG
  have result := (pair.seq (extendPair qs f acc (ws.getLastD 0) wc hn hA hacc.ge) |>.seq hb) _ mid
  change Return qs f (((List.range rows.length).flatMap left ++ extendN acc (ws.getLastD 0) wc ++ bias ++
    greaterN (acc.take wc) (rhs.take wc) f gh ++ NProg.adj bias ++ shrinkN acc (ws.getLastD 0) wc ++
    (List.range rows.length).reverse.flatMap right))
  simpa only [List.append_assoc] using result

end Shor.VE2.Native.Forward

#print axioms Shor.VE2.Native.Forward.signed
