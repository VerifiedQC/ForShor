import ForShor.Extensions.VE2.M1ShortState
import ForShor.Extensions.VE2.WordReadout

namespace Shor.VE2.Native.M1

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η}

private theorem starts : Monotone Slots.start := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Slots.next]
  unfold Slots.read Slots.erase Slots.flag
  omega

/-- Every position inside the U4 call is suppressed exactly when its own
flag is false. Earlier or later disabled guards cannot overlap this block. -/
theorem guard_span (h : R.Linked S) (x : Record) {i j : ℕ} (hi : i < R.sched.length)
    (hj : j < R.u4B.numMeas) :
    skipped R x (R.oFlag i + 1 + j) = !(x.getD (R.oFlag i) false) := by
  have route := (Slots.route_iff h.shape).mp h.slots
  have hn : R.u4B.numMeas = 1437149 := Slots.correction_count h.shape
  apply Bool.eq_iff_iff.mpr
  simp only [skipped, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, off, lo, up⟩
    by_cases e : a = i
    · exact e ▸ off
    rw [route.oFlag a ha, route.oFlag i hi] at lo up
    rcases lt_or_gt_of_ne e with lt | gt
    · have bound := starts (show a + 1 ≤ i from lt)
      rw [Slots.next] at bound
      unfold Slots.read Slots.erase Slots.flag at *
      omega
    · have bound := starts (show i + 1 ≤ a from gt)
      rw [Slots.next] at bound
      unfold Slots.read Slots.erase Slots.flag at *
      omega
  · intro off
    exact ⟨i, hi, off, by omega, by omega⟩

/-- Addresses in this window after its own guarded block and before the
next window are outside *every* omitted block. -/
theorem after_guard (h : R.Linked S) {i j : ℕ} (_hi : i < R.sched.length)
    (lo : Slots.erase i ≤ j) (up : j < Slots.start (i+1)) (x : Record) :
    skipped R x j = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨a, ha, hd⟩ := List.any_eq_true.mp he
  have ht := of_decide_eq_true (Bool.and_eq_true_iff.mp hd).2
  have ha' := List.mem_range.mp ha
  have hn : R.u4B.numMeas = 1437149 := Slots.correction_count h.shape
  rw [((Slots.route_iff h.shape).mp h.slots).oFlag a ha', hn] at ht
  rcases lt_trichotomy a i with lt | rfl | gt
  · have e := starts (show a + 1 ≤ i from lt)
    rw [Slots.next] at e
    unfold Slots.read Slots.erase Slots.flag at *
    omega
  · unfold Slots.erase at lo; omega
  · have e := starts (show i+1 ≤ a from gt)
    unfold Slots.flag at ht
    omega

theorem emit_guard (h : R.Linked S) {i : ℕ} (hi : i < R.sched.length) (x z : Record)
    (hx : x.length = R.oFlag i + 1) (hz : z.length ≤ R.u4B.numMeas) :
    physical R (x ++ z) = physical R x ++ (if x.getD (R.oFlag i) false then z else []) := by
  induction z using List.reverseRecOn with
  | nil => simp
  | append_singleton z v ih =>
    rw [List.length_append, List.length_singleton] at hz
    rw [← List.append_assoc, physical_snoc, ih (by omega), List.length_append, hx,
      guard_span h _ hi hz, List.getD_append _ _ _ _ (by omega)]
    cases x.getD (R.oFlag i) false <;> simp

theorem flag_read (h : R.Linked S) {i : ℕ} (hi : i < R.sched.length) (x : Record)
    (hx : R.oFlag i < x.length) :
    (physical R x).getD (cursor R (physical R x) (R.oFlag i)) false = x.getD (R.oFlag i) false :=
  read_live h x hx (flag_live h x hi)

/-- The physical parity computation reads the same full ordered bank word,
including on prefixes which have not yet recorded any later auxiliary bit. -/
theorem erase_read (h : R.Linked S) {i : ℕ} (hi : i < R.sched.length) (x : Record)
    (hx : R.oErase i + R.bank.width ≤ x.length) (j : ℕ) (hj : j < R.bank.width) :
    (physical R x).getD (cursor R (physical R x) (R.oErase i+j)) false = x.getD (R.oErase i+j) false := by
  apply read_live h x (by omega)
  rw [((Slots.route_iff h.shape).mp h.slots).oErase i hi]
  apply after_guard h hi (by omega)
  rw [Slots.next, Slots.read]
  rw [h.shape.bank] at hj
  omega

/-- Reassemble the whole erase selector in its original logical wire order. -/
theorem erase_block (h : R.Linked S) {i : ℕ} (hi : i < R.sched.length) (x : Record)
    (hx : R.oErase i + R.bank.width ≤ x.length) :
    (List.range R.bank.width).map (fun j =>
      (physical R x).getD (cursor R (physical R x) (R.oErase i + j)) false) =
      slotBlock (R.oErase i) R.bank.width x := by
  unfold slotBlock
  apply List.ext_getElem (by simp; omega)
  intro j hj _
  have hj' : j < R.bank.width := by simpa using hj
  rw [List.getElem_map, List.getElem_range, erase_read h hi x hx j hj',
    List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show R.oErase i + j < x.length by omega)]
  rfl

theorem bit_live (h : R.Linked S) {k : ℕ} (hk : k < Run.offset S R.sched.length) (x : Record) :
    skipped R x (R.slot k) = false := by
  obtain ⟨i, hi, j, hj, rfl⟩ := Run.locate S hk
  rw [Run.offset_eq h.aligned hi.le, (Slots.no_alias (j := j) h hi (by rwa [← Run.width_eq h.aligned hi])).2.2.2.1]
  rw [Run.width_eq h.aligned hi, Slots.width_at h.shape hi] at hj
  apply after_guard h hi
  · unfold Slots.read; omega
  · rw [Slots.next]; omega

theorem readout_read (h : R.Linked S) {k : ℕ} (hk : k < Run.offset S R.sched.length)
    (x : Record) (hx : R.slot k < x.length) :
    (physical R x).getD (cursor R (physical R x) (R.slot k)) false = x.getD (R.slot k) false :=
  read_live h x hx (bit_live h hk x)

/-- All earlier bits, including earlier windows, in the corrected H1 order.
The strict time condition follows from the concrete slot schedule. -/
theorem ordered_controls (h : R.Linked S) {k : ℕ} (hk : k < Run.offset S R.sched.length)
    (x : Record) (hx : R.slot k ≤ x.length) :
    let ds := (List.range (min 25 k)).reverse
    ds.map (fun d => (Words.control (cursor R (physical R x) ∘ R.slot) k d (physical R x), d+2)) =
      ds.map (fun d => (Words.control R.slot k d x, d+2)) := by
  have route := (Slots.route_iff h.shape).mp h.slots
  have limit := hk
  rw [Run.offset_eq h.aligned le_rfl, Slots.offset_at h.shape le_rfl] at limit
  refine List.map_congr_left fun d hd => ?_
  have hd' := List.mem_range.mp (List.mem_reverse.mp hd)
  have earlier : k - (d+1) < k := by omega
  have prev : R.slot (k-(d+1)) < R.slot k := by
    rw [route.slot _ (earlier.trans limit), route.slot k limit]
    exact Slots.bit_strict earlier
  exact Prod.ext (readout_read h (earlier.trans hk) x (prev.trans_le hx)) rfl

end Shor.VE2.Native.M1
