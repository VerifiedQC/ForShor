import ForShor.Extensions.VE2.NativeSlots
import ForShor.Extensions.VE2.LoweredSim
import ForShor.Extensions.VE2.RunLayoutX

namespace Shor.VE2.Native.Slots

theorem pattern_succ (i : ℕ) : pattern (i+1) = pattern i ++ block i := by
  simp [pattern,List.range_succ]

theorem pattern_size (i : ℕ) : (pattern i).length = start i ∧ nMain (pattern i) = compact i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [pattern_succ,next,next_compact]
    simp only [block,List.length_append,List.length_replicate,List.length_singleton,nMain_append,
      nMain_replicate_true,nMain_replicate_false,nMain_single_false,ih.1,ih.2,read,erase,flag]
    constructor <;> omega

theorem proj_length {x : Record} (h : x.length = 520200563) :
    (proj 0 (pattern 157) x).length = 82317469 := by
  rw [length_proj (by rw [(pattern_size _).1, h]; rfl), (pattern_size _).2]
  rfl

-- The default agrees even on short records, so this also works while the
-- current window is still appending outcomes.
theorem retained (a b : List Bool) (x : Record) :
    (keepMain (a ++ false :: b) x).getD (nMain a) false = x.getD a.length false := by
  induction a generalizing x with
  | nil => cases x <;> rfl
  | cons t a ih =>
    cases x with
    | nil => simp [keepMain,List.getD_eq_getElem?_getD]
    | cons y x =>
      cases t <;> simp [keepMain,nMain_cons_true,nMain_cons_false,List.getD_eq_getElem?_getD,
        show (keepMain (a ++ false :: b) x)[nMain a]?.getD false = x[a.length]?.getD false by
          simpa only [List.getD_eq_getElem?_getD] using ih x]

theorem inside (a b : List Bool) (x : Record) {j n : ℕ} (hj : j < n) :
    (keepMain (a ++ List.replicate n false ++ b) x).getD (nMain a + j) false = x.getD (a.length + j) false := by
  have e := retained (a ++ List.replicate j false) (List.replicate (n-j-1) false ++ b) x
  rw [nMain_append,nMain_replicate_false,List.length_append,List.length_replicate] at e
  rw [show n = j + (n-j-1+1) by omega,List.replicate_add,List.replicate_succ,← List.append_assoc]
  simpa only [List.append_assoc,List.cons_append] using e

theorem split_pattern {i m : ℕ} (h : i < m) : ∃ tail, pattern m = (pattern i ++ block i) ++ tail := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [pattern_succ]
    by_cases hi : i = m
    · subst i; exact ⟨[],by simp⟩
    · obtain ⟨t,ht⟩ := ih (by omega)
      exact ⟨t ++ block m, by rw [ht,List.append_assoc]⟩

def front (i : ℕ) := pattern i ++ List.replicate (before i) true
def middle (i : ℕ) := front i ++ [false] ++ List.replicate 1497845 true
def back (i : ℕ) := middle i ++ List.replicate 524288 false ++ List.replicate (after i) true

theorem front_size (i : ℕ) : (front i).length = flag i ∧ nMain (front i) = compact i := by
  simp only [front,List.length_append,List.length_replicate,nMain_append,nMain_replicate_true,
    (pattern_size i).1,(pattern_size i).2,flag,add_zero,and_self]
theorem middle_size (i : ℕ) : (middle i).length = erase i ∧ nMain (middle i) = compact i + 1 := by
  simp only [middle,List.length_append,List.length_replicate,nMain_append,nMain_single_false,
    List.length_singleton,nMain_replicate_true,(front_size i).1,(front_size i).2,erase,add_zero,and_self]
private theorem back_general (i n : ℕ) :
    let b := middle i ++ List.replicate n false ++ List.replicate (after i) true
    b.length = erase i + n + after i ∧ nMain b = compact i + (1+n) := by
  dsimp only
  simp only [List.length_append,List.length_replicate,nMain_append,nMain_replicate_false,
    nMain_replicate_true,(middle_size i).1,(middle_size i).2,add_zero,Nat.add_assoc,and_self]

theorem back_size (i : ℕ) : (back i).length = read i ∧ nMain (back i) = compact i + 524289 :=
  back_general i 524288

theorem project_at {i m : ℕ} (hi : i < m) (x : Record) :
    (proj 0 (pattern m) x).getD (compact i) false = x.getD (flag i) false ∧
    (∀ j < 524288, (proj 0 (pattern m) x).getD (compact i + 1 + j) false = x.getD (erase i + j) false) ∧
    (∀ j < width i, (proj 0 (pattern m) x).getD (compact i + 524289 + j) false = x.getD (read i + j) false) := by
  obtain ⟨t,ht⟩ := split_pattern hi
  simp only [proj,List.take_zero,List.drop_zero,List.nil_append,ht]
  have e : pattern i ++ block i = back i ++ List.replicate (width i) false := by
    simp only [block,back,middle,front,List.append_assoc]
  rw [e]
  refine ⟨?_,fun j hj => ?_,fun j hj => ?_⟩
  · rw [back,middle]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    rw [← (front_size i).2,← (front_size i).1,retained]
  · rw [back,List.append_assoc (middle i ++ _),List.append_assoc (middle i ++ _),
      ← (middle_size i).2,← (middle_size i).1,inside _ _ _ hj]
  · rw [← (back_size i).2,← (back_size i).1,inside _ _ _ hj]

variable {R : RunLayout} {η : ℝ} {S : ℕ → Setup η}

theorem with_run (h : R.Shape) (a : Run.Aligned S R) (r : Routed R)
    {i : ℕ} (hi : i < R.sched.length) (x : Record) :
    let y := proj 0 (pattern R.sched.length) x
    y.getD (Run.flag S i) false = x.getD (R.oFlag i) false ∧
    (∀ j < (Run.bank S i).width, y.getD (Run.erase S i + j) false = x.getD (R.oErase i + j) false) ∧
    (∀ j < (Run.addr S i).width, y.getD (Run.pos S R.sched.length (Run.offset S i+j)) false =
      x.getD (R.slot (Run.offset S i+j)) false) := by
  dsimp only
  have hf : Run.flag S i = compact i := by rw [Run.flag_eq a hi.le,offset_at h hi.le,h.bank]; rfl
  have e := project_at hi x
  rw [Run.erase,hf,a.bank_eq i hi,h.bank,Run.width_eq a hi,width_at h hi,r.oFlag i hi,r.oErase i hi]
  refine ⟨e.1,e.2.1,fun j hj => ?_⟩
  rw [Run.pos_at S hi (by rwa [Run.width_eq a hi,width_at h hi]), Run.erase,hf,a.bank_eq i hi,h.bank,
    Run.offset_eq a hi.le,offset_at h hi.le,r.slot _ (in_range hi hj),bit_at hj]
  rw [Nat.add_assoc (compact i) 1]
  exact e.2.2 j hj

theorem read_history (h : R.Shape) (a : Run.Aligned S R) (r : Routed R)
    {i j d : ℕ} (hi : i < R.sched.length) (hj : j < R.sched.getD i 0)
    (hd : d < min 25 (R.offset i + j)) (x : Record) :
    let u := R.offset i + j - (d+1)
    R.slot u < read i + j ∧
    x.getD (R.slot u) false = (proj 0 (pattern R.sched.length) x).getD (Run.pos S R.sched.length u) false := by
  dsimp only
  have hu : R.offset i + j - (d+1) < R.offset i + j := by omega
  constructor
  · rw [width_at h hi] at hj
    rw [offset_at h hi.le] at hu ⊢
    rw [r.slot _ (hu.trans (in_range hi hj)),← bit_at hj]
    exact bit_strict hu
  · have le : R.offset i+j < Run.offset S R.sched.length := by
      rw [Run.offset_eq a le_rfl, offset_at h le_rfl,offset_at h hi.le]
      rw [width_at h hi] at hj
      have hm : Monotone offset := monotone_nat_of_le_succ fun k => by rw [next_offset]; omega
      have e := hm (show i+1 ≤ R.sched.length from hi)
      rw [next_offset] at e; omega
    obtain ⟨k,hk,t,ht,eq⟩ := Run.locate S (lt_trans hu le)
    rw [eq]; exact ((with_run h a r hk x).2.2 t ht).symm

end Shor.VE2.Native.Slots
