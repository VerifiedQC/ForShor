import ForShor.Extensions.VE2.NativeRunSlots

namespace Shor.VE2.Native.Slots
variable {R : RunLayout} {η : ℝ} {S : ℕ → Setup η} {i j : ℕ}

theorem no_alias (h : R.Linked S) (hi : i < R.sched.length) (hj : j < R.sched.getD i 0) :
    start i < R.oFlag i ∧ R.oFlag i + 1 < R.oErase i ∧
    R.oErase i + R.bank.width < read i ∧ R.slot (R.offset i + j) = read i + j ∧
    R.slot (R.offset i + j) < start (i+1) ∧ ∀ k > i, start (i+1) ≤ start k := by
  have r := (route_iff h.shape).mp h.slots
  rw [width_at h.shape hi] at hj
  rw [r.oFlag i hi,r.oErase i hi,h.shape.bank,offset_at h.shape hi.le,
    r.slot _ (in_range hi hj),bit_at hj]
  have hm : Monotone start := monotone_nat_of_le_succ fun n => by
    rw [next,read,erase,flag]; omega
  refine ⟨?_,?_,?_,rfl,?_,fun k hk => hm hk⟩
  all_goals simp only [next,read,erase,flag,before,after]; split_ifs <;> omega

theorem slot_fixed (o : ℕ) : ReadsSlot (fun x => x.getD o false) o := by
  intro x w hx
  dsimp only
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hx]

/-- The r.getLastD of the inverse-AND correction is precisely the newly
appended slot, even when earlier native measurements have shifted it. -/
theorem adj_slot (a b t : ℕ) (v w : Bool) (x : Record) (z : Bool) :
    wires (NOp.andAdj a b t v w).toX = [t] ∧
    (x ++ [z]).getD x.length false = z ∧ (x ++ [z]).getLastD false = z ∧
    (if (x ++ [z]).getLastD false then andFixL a b v w else LowGate.id) =
      (if (x ++ [z]).getD x.length false then andFixL a b v w else LowGate.id) := by
  have e : (x ++ [z]).getD x.length false = z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have el : (x ++ [z]).getLastD false = z := by simp only [List.getLastD_concat]
  exact ⟨rfl,e,el,by rw [e,el]⟩

theorem adj_index (p q : NProg) (a b t : ℕ) (v w : Bool) :
    (wires (NProg.toX (p ++ [NOp.andAdj a b t v w] ++ q)))[p.numMeas]? = some t := by
  rw [append,append,List.append_assoc,← wire_count,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem skipped_index (p q : NProg) (f : Record → Bool) (a b t : ℕ) (v w : Bool) :
    (wires (NProg.when f (p ++ [NOp.andAdj a b t v w] ++ q)).toX)[p.numMeas]? = some t := by
  rw [when_wires,adj_index]

theorem u4_selector (h : R.Linked S) (hi : i < R.sched.length) (x z : Record)
    (hx : x.length = flag i + 1) :
    (x ++ z).getD (R.oFlag i) false = (proj 0 (front i ++ [false]) x).getLastD false := by
  have r := (route_iff h.shape).mp h.slots
  have stable : (x ++ z).getD (flag i) false = x.getD (flag i) false := slot_fixed (flag i) x z (by omega)
  rw [r.oFlag i hi,stable]
  have hy : (proj 0 (front i ++ [false]) x).length = Run.erase S i := by
    rw [length_proj (by rw [List.length_append,(front_size i).1,List.length_singleton,zero_add,hx]),
      nMain_append,(front_size i).2,nMain_single_false,Run.erase,Run.flag_eq h.aligned hi.le,
      offset_at h.shape hi.le,h.shape.bank,zero_add]; rfl
  rw [Run.flag_read S hy,Run.flag_eq h.aligned hi.le,offset_at h.shape hi.le,h.shape.bank]
  change x.getD (flag i) false = (proj 0 (front i ++ [false]) x).getD (compact i) false
  rw [← (front_size i).1,← (front_size i).2]
  simpa only [proj,List.take_zero,List.nil_append,List.drop_zero] using (retained (front i) [] x).symm

theorem after_bank (a z extra : Record) : slotBlock a.length z.length (a ++ z ++ extra) = z := by
  rw [slotBlock,List.append_assoc,List.drop_left,List.take_left]

/-- The physical parity coefficient reads the very same bank string as the
compact correction. `extra` may contain any number of unary-adjoint outcomes. -/
theorem erase_selector (h : R.Linked S) (hi : i < R.sched.length) (a z extra : Record)
    (ha : a.length = erase i) (hz : z.length = R.bank.width) :
    slotBlock (R.oErase i) R.bank.width (a ++ z ++ extra) = z ∧
    lastBits (Run.bank S i).width (proj 0 (middle i ++ List.replicate R.bank.width false) (a ++ z)) = z := by
  have r := (route_iff h.shape).mp h.slots
  constructor
  · rw [r.oErase i hi,← ha,← hz,after_bank]
  · have he : a.length = 0 + (middle i).length := by rw [zero_add,(middle_size i).1,ha]
    rw [proj_append he,← hz,keepMain_replicate_false,h.aligned.bank_eq i hi,← hz,lastBits,
      List.length_append,Nat.add_sub_cancel,List.drop_left]

theorem prefix_proj (p q : List Bool) (x : Record) (hx : x.length = p.length) :
    proj 0 (p ++ q) x = proj 0 p x := by
  have e := keepMain_append p q x [] hx
  have he : keepMain q [] = [] := by cases q <;> rfl
  simpa only [proj,List.take_zero,List.nil_append,List.drop_zero,he,List.append_nil] using e

def live (i j : ℕ) := back i ++ List.replicate j false

theorem live_at (h : R.Shape) (hi : i < R.sched.length) (hj : j ≤ R.sched.getD i 0) :
    (live i j).length = read i + j ∧ nMain (live i j) = compact i + 524289 + j ∧
    ∃ t, pattern R.sched.length = live i j ++ t := by
  rw [width_at h hi] at hj
  unfold live
  rw [List.length_append,List.length_replicate,nMain_append,nMain_replicate_false,(back_size i).1,(back_size i).2]
  obtain ⟨t,e⟩ := split_pattern hi
  refine ⟨rfl,rfl,List.replicate (width i-j) false ++ t,?_⟩
  have a : pattern i ++ block i = back i ++ List.replicate (width i) false := by
    simp only [block,back,middle,front,List.append_assoc]
  rw [e,a,List.append_assoc,List.append_assoc,← List.append_assoc (List.replicate j false),
    ← List.replicate_add,Nat.add_sub_of_le hj]

theorem read_prefix (R : RunLayout) (c P : ℕ) (hj : j ≤ c) :
    (wires (NProg.toX (((List.range c).take j).flatMap (bitOps R c P)))).length = j ∧
    R.readoutP c P = ((List.range c).take j).flatMap (bitOps R c P) ++
      ((List.range c).drop j).flatMap (bitOps R c P) := by
  rw [readout_wires,List.length_map,List.length_take,List.length_range,min_eq_left hj,
    ← List.flatMap_append,List.take_append_drop]
  exact ⟨rfl,rfl⟩

theorem before_word (h : R.Shape) (hi : i < R.sched.length) (hj : j < R.sched.getD i 0) :
    let c := R.sched.getD i 0
    let p : NProg := ((List.range c).take j).flatMap (bitOps R c (R.offset i))
    ((List.range i).flatMap fun k => RunLayout.writes (R.window k).toX).length +
      (RunLayout.writes (R.window i).bodyX).length + (wires p.toX).length = (live i j).length := by
  dsimp only
  rw [RunLayout.prefix_length,RunLayout.body_length,(read_prefix R _ (R.offset i) hj.le).1,
    (live_at h hi hj.le).1,← (raw h hi).2.2]
  rfl

/-- This is the prefix in `Sim` *before* readout j. No default and no
future read, including words straddling a change of window width. -/
theorem live_word (h : R.Linked S) (hi : i < R.sched.length) (hj : j < R.sched.getD i 0)
    {d : ℕ} (hd : d < min 25 (R.offset i + j)) (x : Record) (hx : x.length = (live i j).length) :
    let u := R.offset i + j - (d+1)
    R.slot u < x.length ∧ x.getD (R.slot u) false =
      (proj 0 (live i j) x).getD (Run.pos S R.sched.length u) false := by
  obtain ⟨le,_,t,ht⟩ := live_at h.shape hi hj.le
  have e := read_history h.shape h.aligned ((route_iff h.shape).mp h.slots) hi hj hd x
  rw [← le,← hx] at e
  have eq : proj 0 (pattern R.sched.length) x = proj 0 (live i j) x := by rw [ht,prefix_proj _ _ _ hx]
  rwa [eq] at e

theorem endpoints : (pattern 0 = [] ∧ proj 0 (pattern 0) [] = []) ∧
    (flag 0,erase 0,erase 0 + 524287,bit 0) = (1751645,3249491,3773778,3798351) ∧
    (flag 156,erase 156,erase 156 + 524287,read 156,bit 4095) =
      (518162023,519659869,520184156,520200537,520200562) ∧
    (compact 0,compact 0 + 1,compact 0 + 524289,compact 156 + 524288,compact 157 - 1) =
      (0,1,524289,82317442,82317468) := by decide +kernel

#print axioms selected31
#print axioms physical_count
#print axioms initial_support
#print axioms route_iff
#print axioms guarded_count
#print axioms recovery_count
#print axioms with_run
#print axioms no_alias
#print axioms adj_slot
#print axioms skipped_index
#print axioms before_word
#print axioms u4_selector
#print axioms erase_selector
#print axioms live_word
#print axioms boundaries
#print axioms endpoints
end Shor.VE2.Native.Slots
