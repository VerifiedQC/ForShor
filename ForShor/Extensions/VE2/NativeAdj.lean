import ForShor.Extensions.VE2.LoweredRunT

open Shor Shor.W1
namespace Shor.VE2.Native.Slots

theorem unary (F : NOp → ℕ) (act : ℕ → ℕ → NProg) (hz : ∀ l c, cnt F (act l c) = 0)
    (ha : ∀ a b t x y, F (.and a b t x y) = 0) (hb : ∀ a b t x y, F (.andAdj a b t x y) = 1)
    (hx : ∀ q, F (.x q) = 0) (hc : ∀ a b, F (.cx a b) = 0)
    (sel anc : List ℕ) (h : 1 ≤ sel.length) (he : sel.length ≤ anc.length + 1) :
    cnt F (unaryIter act sel anc) = 2^sel.length - 2 := by
  cases sel with
  | nil => simp at h
  | cons q sel =>
    have le : sel.length ≤ anc.length := by simpa using he
    have e := cnt_segtree F act hz 0 0 1 ha hc hb sel anc
    simp only [unaryIter,cnt_append,cnt_cons,cnt_nil,hx,e q 0 le,e q _ le,List.length_cons,pow_succ]
    omega

theorem lookup (a b bank anc : Reg) (w : ℕ) (T : ℕ → ℕ) (h : 1 ≤ a.width)
    (he : a.width ≤ anc.width + 1) (hw : bank.width = 2^b.width * w) :
    cnt NOp.nAdj (lookupN a b bank anc w T) = 2^a.width - 2 + (2^b.width - 1)*w := by
  rw [lookupN, cnt_append, selectN, unary NOp.nAdj _ (by intros; simp [fanout,cnt_map,NOp.nAdj])
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) _ _
    (by simpa [Reg.width] using h) (by simpa [Reg.width] using he), List.length_reverse]
  congr 1
  have level : ∀ i ∈ List.range b.width, cnt NOp.nAdj (swapLevelN b bank w i (Lookup.qAt anc 0)) = 2^i*w := by
    intro i hi
    rw [List.mem_range] at hi
    rw [swapLevelN,cnt_flatMap_const _ _ _ w, List.length_range]
    intro j hj
    have hwj := width_word bank w j _ hw (lt_of_lt_of_le (List.mem_range.mp hj)
      (Nat.pow_le_pow_right (by decide) hi.le))
    rw [cswapRegN, cnt_flatMap_const _ _ _ 1, List.length_range, hwj, mul_one]
    intros; rfl
  rw [swapNetN,cnt_flatMap,List.map_reverse,List.sum_reverse,List.map_congr_left level,
    List.sum_map_mul_right, ← sum_pow_two b.width, Nat.add_sub_cancel]

theorem u3 (n N : ℕ) (xs : List ℕ) (flag : ℕ) (H : List ℕ) (hl : xs.length = n+1) (hn : N < 2^xs.length) :
    cnt NOp.nAdj (u3N n N xs flag H) = 2*n+1 := by
  have hf : ∀ q a b, cnt NOp.nAdj (ltFwd flag (gq H 0) q a b) = 0 := by
    intro q a b; cases b <;> rfl
  have hd : ∀ q a b, cnt NOp.nAdj (ltAdj (gq H 0) q a b) = 1 := by
    intro q a b; cases b <;> rfl
  unfold u3N ltConstN
  dsimp only
  rw [ite_eq_right (by omega)]
  simp only [cnt_append, cnt_addN NOp.nAdj 0 1 (by intros; rfl) (by intros; rfl) (by intros; rfl),
    cnt_reverse,cnt_flatMap,hf,hd, sum_range_const,loadK,cnt_map,cnt_cons,cnt_nil,NOp.nAdj]
  simp [hl]; omega

theorem greater (a b : List ℕ) (t : ℕ) (gh : List ℕ) (h : 1 ≤ a.length) :
    cnt NOp.nAdj (greaterN a b t gh) = 2*a.length - 1 := by
  have rev (o : NOp) : o.adjOp.nAdj = o.nAnd := by
    rw [← NOp.nAnd_adjOp,adjOp_adjOp]
  unfold greaterN
  dsimp only
  simp only [cnt_append,cnt_adj,rev, cnt_treeN NOp.nAnd 1 (by intros; rfl) (by intros; rfl) (by intros; rfl),
    cnt_treeN NOp.nAdj 0 (by intros; rfl) (by intros; rfl) (by intros; rfl), List.length_reverse, le_refl]
  simp [sqcN,NOp.nAnd,NOp.nAdj]; omega

theorem row (m g : ℕ) (work acc pd car : List ℕ) (r : U4Row) (rev : Bool) (h : r.w ≤ acc.length) :
    cnt NOp.nAdj (applyRowN m g work acc pd car r rev) = r.w - 1 := by
  unfold applyRowN
  dsimp only
  split_ifs
  · rw [cnt_adj,cnt_addN _ 1 0 (by intros; rfl) (by intros; rfl) (by intros; rfl),List.length_take,min_eq_left h]
    simp
  · rw [cnt_addN _ 0 1 (by intros; rfl) (by intros; rfl) (by intros; rfl),List.length_take,min_eq_left h]
    simp

theorem body (n m N g : ℕ) (dc work : List ℕ) (flag : ℕ) (acc rp gh : List ℕ)
    (hr : ∀ r ∈ u4RowPlan n m N g, r.w ≤ acc.length) (hw : u4Wc n m N g ≤ acc.length)
    (hp : 1 ≤ u4Wc n m N g) :
    4 * cnt NOp.nAdj (u4BodyN n m N g dc work flag acc rp gh) = u4TFormula n m N g := by
  have ext (a b : ℕ) : cnt NOp.nAdj (extendN acc a b) = 0 := by
    unfold extendN; split <;> simp [cnt_map,NOp.nAdj]
  have hm : ∀ i < (u4RowPlan n m N g).length, ((u4RowPlan n m N g).getD i ⟨0,true,0⟩).w ≤ acc.length :=
    fun i hi => hr _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  unfold u4BodyN
  dsimp only
  simp only [cnt_append]
  rw [cnt_flatMap_range_getD NOp.nAdj _ ⟨0,true,0⟩ _ (fun r => r.w - 1),
    cnt_flatMap_range_getD_rev NOp.nAdj _ ⟨0,true,0⟩ _ (fun r => r.w - 1)]
  · rw [greater _ _ _ _ (by simp; omega)]
    simp only [shrinkN,ext,List.length_take,min_eq_left hw,cnt_cons,cnt_nil,NOp.nAdj,u4TFormula]
    omega
  · intro i hi; rw [cnt_append,shrinkN,ext, row _ _ _ _ _ _ _ _ (hm i hi),add_zero]
  · intro i hi; rw [cnt_append,ext,row _ _ _ _ _ _ _ _ (hm i hi),zero_add]

def grad (m p : ℕ) := if m = 0 ∨ p+m-1 ≤ 3 then 0 else p+m-1-2
def rows (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => grad (min l (p-2)) 3 + rows p l
def qcount (w p : ℕ) := grad (min w (p-1)) 2 + rows p w + grad (min w (p-1)) 2

theorem gradientCount (xs : List ℕ) (p : ℕ) (cat hel : List ℕ) (hc : p + xs.length - 1 ≤ cat.length) :
    cnt NOp.nAdj (negGradN xs p cat hel) = grad xs.length p ∧
    cnt NOp.nAdj (NProg.adj (negGradN xs p cat hel)) = grad xs.length p := by
  unfold negGradN grad
  dsimp only
  by_cases h : xs = []
  · subst xs; exact ⟨rfl,rfl⟩
  have hl : xs.length ≠ 0 := by simpa using h
  rw [ite_eq_right h]
  by_cases hs : p + xs.length - 1 ≤ 3
  · rw [ite_eq_left hs, ite_eq_left (Or.inr hs),cnt_adj]; simp [cnt_map,NOp.nAdj,NOp.adjOp]
  · have he : (cat.take (p + xs.length - 1)).reverse.length = p + xs.length - 1 := by simp; omega
    rw [ite_eq_right hs, ite_eq_right (by omega), adj_adj]
    have rev (o : NOp) : o.adjOp.nAdj = o.nAnd := by rw [← NOp.nAnd_adjOp,adjOp_adjOp]
    rw [cnt_adj]
    simp only [rev,cnt_gradAddN_nAnd _ _ _ (by rw [he]; omega),cnt_gradAddN_nAdj _ _ _ (by rw [he]; omega),he,and_self]

theorem rev_add (a b : NProg) : cnt NOp.nAdj (NProg.adj (a ++ b)) =
    cnt NOp.nAdj (NProg.adj a) + cnt NOp.nAdj (NProg.adj b) := by rw [adj_append,cnt_append,add_comm]

theorem qft (qs : List ℕ) (p : ℕ) (cat hel : List ℕ) (hp : 3 ≤ p) (hc : p ≤ cat.length) :
    cnt NOp.nAdj (qftN qs p cat hel) = qcount qs.length p ∧
    cnt NOp.nAdj (NProg.adj (qftN qs p cat hel)) = qcount qs.length p := by
  have hr : cnt NOp.nAdj (rowsN p cat hel qs) = rows p qs.length ∧
      cnt NOp.nAdj (NProg.adj (rowsN p cat hel qs)) = rows p qs.length := by
    induction qs with
    | nil => exact ⟨rfl,rfl⟩
    | cons q rest ih =>
      have ng := gradientCount (rest.take (p-2)) 3 cat hel (by simp; omega)
      rw [List.length_take,min_comm] at ng
      have cx (l : List ℕ) : cnt NOp.nAdj (l.map (NOp.cx q)) = 0 ∧
          cnt NOp.nAdj (NProg.adj (l.map (NOp.cx q))) = 0 := by
        rw [cnt_adj]; simp [cnt_map,NOp.nAdj,NOp.adjOp]
      have e : cnt NOp.nAdj (NProg.adj [NOp.h q]) = 0 := rfl
      simp only [rowsN,cnt_append,rev_add,(cx _).1,(cx _).2,ng.1,ng.2,e,ih.1,ih.2,List.length_cons,rows]
      simp [NOp.nAdj]
  have e1 := gradientCount (qs.take (p-1)) 2 cat hel (by simp; omega)
  have e2 := gradientCount (qs.reverse.take (p-1)) 2 cat hel (by simp; omega)
  rw [List.length_take,min_comm] at e1
  rw [List.length_take,List.length_reverse,min_comm] at e2
  have s : cnt NOp.nAdj (sLayerN qs) = 0 ∧ cnt NOp.nAdj (NProg.adj (sLayerN qs)) = 0 := by
    rw [cnt_adj]; simp [sLayerN,cnt_map,NOp.nAdj,NOp.adjOp]
  simp only [qftN,qcount,cnt_append,rev_add,e1.1,e1.2,e2.1,e2.2,s.1,s.2,hr.1,hr.2,zero_add,add_zero,and_self]

set_option maxRecDepth 100000 in
theorem qcounts : qcount 2106 31 = 60696 ∧ qcount 2049 31 = 59043 := by decide +kernel
end Shor.VE2.Native.Slots
