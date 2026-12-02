import Hybrid.KMYProvider

namespace Hybrid
open PhaseProduct.Physical
open PhaseProduct.Physical.Cuccaro PhaseProduct.Physical.KMY

namespace KMYGeometry

private theorem addr_mem (p : Cells Nat) (q : Nat) :
    q ∈ addr p ↔ q ∈ src p ++ dst p := by
  induction p with
  | nil => simp [src,dst]
  | cons pair p ih =>
    obtain ⟨a,b⟩ := pair
    simp [src,dst,ih,List.mem_append,or_left_comm]

private theorem good_of_nodup (p : Cells Nat) (c : Nat)
    (h : (src p ++ dst p).Nodup) (hc : c ∉ addr p) : Good c p := by
  induction p generalizing c with
  | nil => trivial
  | cons pair p ih =>
    obtain ⟨a,b⟩ := pair
    have hh := List.nodup_append.mp h
    have hl : a ∉ src p ∧ (src p).Nodup := List.nodup_cons.mp hh.1
    have hr : b ∉ dst p ∧ (dst p).Nodup := List.nodup_cons.mp hh.2.1
    have hleft : a ∉ dst p := fun ha => hh.2.2 a (by simp [src]) a (by simp [dst,ha]) rfl
    have hright : b ∉ src p := fun hb => hh.2.2 b (by simp [src,hb]) b (by simp [dst]) rfl
    have hab : a ≠ b := hh.2.2 a (by simp [src]) b (by simp [dst])
    have htail : (src p ++ dst p).Nodup := List.nodup_append.mpr
      ⟨hl.2,hr.2,fun x hx y hy => hh.2.2 x (by simp [src,hx]) y (by simp [dst,hy])⟩
    have hfa : a ∉ addr p := by rw [addr_mem,List.mem_append]; exact fun h => h.elim hl.1 hleft
    have hfb : b ∉ addr p := by rw [addr_mem,List.mem_append]; exact fun h => h.elim hright hr.1
    change c ≠ a ∧ c ≠ b ∧ a ≠ b ∧ c ∉ addr p ∧ a ∉ addr p ∧ b ∉ addr p ∧ Good a p
    exact ⟨fun he => hc (mem_addr_cons .. |>.mpr (Or.inl he)),
      fun he => hc (mem_addr_cons .. |>.mpr (Or.inr (Or.inl he))), hab,
      fun hm => hc (mem_addr_cons .. |>.mpr (Or.inr (Or.inr hm))),
      hfa,hfb,ih a htail hfa⟩

/-- The supplied views and their named last pair determine all KMY
separation conditions. This uses only ordered injectivity and disjointness. -/
private theorem legal (site : PhaseSite) (h : site.Apart)
    (x z : Cells Nat) (d e : Nat)
    (left : site.left = src (x ++ [(d,e)]) ++ dst (x ++ [(d,e)]))
    (right : site.right = src z ++ dst z) : ReuseLegal site.control d e x z := by
  have hln : ((src x ++ [d]) ++ (dst x ++ [e])).Nodup := by
    simpa [left,src,dst] using h.1
  have hrn : (src z ++ dst z).Nodup := by simpa [right] using h.2.1
  have hn := List.nodup_append.mp hln
  have hd : d ∉ src x := fun hm => (List.nodup_append.mp hn.1).2.2 d hm d (by simp) rfl
  have he : e ∉ dst x := fun hm => (List.nodup_append.mp hn.2.1).2.2 e hm e (by simp) rfl
  have hd' : d ∉ dst x := fun hm => hn.2.2 d (by simp) d (by simp [hm]) rfl
  have he' : e ∉ src x := fun hm => hn.2.2 e (by simp [hm]) e (by simp) rfl
  have de : e ≠ d := (hn.2.2 d (by simp) e (by simp)).symm
  have hxn : (src x ++ dst x).Nodup := List.nodup_append.mpr
    ⟨(List.nodup_append.mp hn.1).1,(List.nodup_append.mp hn.2.1).1,
      fun q hq r hr => hn.2.2 q (by simp [hq]) r (by simp [hr])⟩
  have hdx : d ∉ addr x := by rw [addr_mem,List.mem_append]; exact fun h => h.elim hd hd'
  have hex : e ∉ addr x := by rw [addr_mem,List.mem_append]; exact fun h => h.elim he' he
  have dleft : d ∈ site.left := by simp [left,src,dst]
  have eleft : e ∈ site.left := by simp [left,src,dst]
  have xleft (q : Nat) (hq : q ∈ addr x) : q ∈ site.left := by
    rw [left,←addr_mem]
    exact addr_snoc.mpr (Or.inl hq)
  have zright (q : Nat) (hq : q ∈ addr z) : q ∈ site.right := by rwa [right,←addr_mem]
  have hdz : d ∉ addr z := fun hz => h.2.2.1 d dleft d (zright d hz) rfl
  have hez : e ∉ addr z := fun hz => h.2.2.1 e eleft e (zright e hz) rfl
  exact ⟨⟨good_of_nodup x d hxn hdx,good_of_nodup z d hrn hdz,hdx,hdz,
    fun q hq hz => h.2.2.1 q (xleft q hq) q (zright q hz) rfl,
    fun q hq => (h.2.2.2 q hq).1 d dleft,
    fun q hq hx => (h.2.2.2 q hq).1 q (xleft q hx) rfl,
    fun q hq hz => (h.2.2.2 q hq).2 q (zright q hz) rfl⟩,
    hex,de,hez,fun q hq => (h.2.2.2 q hq).1 e eleft⟩

def paired (qs : List Nat) (k : Nat) : Cells Nat := (qs.take k).zip (qs.drop k)

theorem paired_length (qs : List Nat) (k : Nat) (h : qs.length = 2*k) :
    (paired qs k).length = k := by
  simp only [paired,List.length_zip,List.length_take,List.length_drop,h]
  omega

theorem paired_views (qs : List Nat) (k : Nat) (h : qs.length = 2*k) :
    src (paired qs k) ++ dst (paired qs k) = qs := by
  have hl : (qs.take k).length = (qs.drop k).length := by
    simp only [List.length_take,List.length_drop,h]
    omega
  change (List.zip (qs.take k) (qs.drop k)).map Prod.fst ++
      (List.zip (qs.take k) (qs.drop k)).map Prod.snd = _
  rw [List.map_fst_zip hl.le,List.map_snd_zip hl.ge,List.take_append_drop]

/-- Construct the actual internal provider by splitting each supplied
word into two ordered halves. The left final pair is removed from the
dirty sum geometry and supplied separately as borrowed/excluded. -/
def plan (site : PhaseSite) (k : Nat) (h : site.Apart) (hk : 2 ≤ k)
    (hl : site.left.length = 2*k) (hr : site.right.length = 2*k) : KMYPlan site := by
  let x := paired site.left k
  let z := paired site.right k
  have hx : x.length = k := paired_length _ _ hl
  have hz : z.length = k := paired_length _ _ hr
  have hn : x ≠ [] := fun he => by simp [he] at hx; omega
  let last := x.getLast hn
  have hwhole : x.dropLast ++ [(last.1,last.2)] = x := List.dropLast_concat_getLast hn
  have hleft : site.left = src (x.dropLast ++ [(last.1,last.2)]) ++ dst (x.dropLast ++ [(last.1,last.2)]) := by
    rw [hwhole]
    exact (paired_views _ _ hl).symm
  have hright : site.right = src z ++ dst z := (paired_views _ _ hr).symm
  refine ⟨h,x.dropLast,z,last.1,last.2,legal site h _ _ _ _ hleft hright,?_,?_,hleft,hright⟩
  · rw [hwhole,hx,hz]
  · rw [List.length_dropLast,hx]
    omega

/-- One proposed square size for a rectangular site. Callers can instead
supply any eligible even size; this proposal is independent of admission. -/
def suggestedSquareWidth (leftWidth rightWidth : Nat) : Nat :=
  2 * (min leftWidth rightWidth / 2)

theorem suggestedSquareWidth_bounds (leftWidth rightWidth : Nat) :
    suggestedSquareWidth leftWidth rightWidth ≤ leftWidth ∧
    suggestedSquareWidth leftWidth rightWidth ≤ rightWidth ∧
    suggestedSquareWidth leftWidth rightWidth % 2 = 0 := by
  have hl := Nat.min_le_left leftWidth rightWidth
  have hr := Nat.min_le_right leftWidth rightWidth
  unfold suggestedSquareWidth
  omega

theorem suggestedSquareWidth_admitted (leftWidth rightWidth : Nat)
    (hl : 4 ≤ leftWidth) (hr : 4 ≤ rightWidth) :
    4 ≤ suggestedSquareWidth leftWidth rightWidth := by
  have hh : 4 ≤ min leftWidth rightWidth := le_min hl hr
  unfold suggestedSquareWidth
  omega

#print axioms paired_views
#print axioms plan
#print axioms suggestedSquareWidth_bounds
#print axioms suggestedSquareWidth_admitted

end KMYGeometry
end Hybrid
