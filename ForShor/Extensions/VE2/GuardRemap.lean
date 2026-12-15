import ForShor.Extensions.VE2.NativeCausal
import ForShor.Extensions.VE2.WordReadout

/-! One skipped block, at an arbitrary live prefix. All earlier deletions
can already be reflected in `x` and the incoming slot function. -/
namespace Shor.VE2.Native.GuardPadding

/-- Domain: retained positions `j < k` or `k+n ≤ j`. No default is assigned
semantic meaning for an omitted measurement. -/
def remap (k n : ℕ) (on : Bool) (j : ℕ) : ℕ :=
  if on ∨ j < k then j else j - n

theorem selector (x z t : Record) (on : Bool) {j : ℕ}
    (hj : j < x.length ∨ x.length + z.length ≤ j) :
    (x ++ (if on then z else []) ++ t).getD (remap x.length z.length on j) false =
      (x ++ z ++ t).getD j false := by
  cases on
  · simp only [Bool.false_eq_true, ite_false, List.append_nil, remap, false_or]
    rcases hj with h | h
    · rw [ite_eq_left h, List.append_assoc, List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ h]
    · rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega),
        List.length_append, show j - z.length - x.length = j - (x.length + z.length) by omega]
  · simp [remap]

/-- The guard reads the last already-written bit. It is unchanged by deletion. -/
theorem flag (x z t : Record) (on : Bool) (o : ℕ) (ho : o < x.length) :
    (x ++ (if on then z else []) ++ t).getD o false = x.getD o false := by
  rw [List.append_assoc, List.getD_append _ _ _ _ ho]

/-- Erase consumes the same bank outcome string, even when a guard has
removed the measurements before it. `t` can include arbitrary later outcomes. -/
theorem bank (x z t : Record) (on : Bool) (j w : ℕ) (h : x.length + z.length ≤ j) :
    slotBlock (remap x.length z.length on j) w (x ++ (if on then z else []) ++ t) =
      slotBlock j w (x ++ z ++ t) := by
  cases on
  · simp only [Bool.false_eq_true, ite_false, List.append_nil, remap, false_or, slotBlock]
    rw [ite_eq_right (by omega), List.drop_append, List.drop_of_length_le (l := x) (by omega), List.nil_append,
      List.drop_append (l₁ := x ++ z), List.drop_of_length_le (l := x ++ z) (by simpa using h),
      List.nil_append, List.length_append,
      show j - z.length - x.length = j - (x.length + z.length) by omega]
  · simp [remap]

/-- Keep the *ordered* sequence of enabled bits and word indices. The list
`ds` may be IF's oldest-first `(List.range (min 25 k)).reverse`. -/
theorem feedback (x z t : Record) (on : Bool) (slot : ℕ → ℕ) (k : ℕ) (ds : List ℕ)
    (safe : ∀ d ∈ ds, slot (k - (d+1)) < x.length ∨ x.length + z.length ≤ slot (k - (d+1))) :
    ds.map (fun d => (Words.control (remap x.length z.length on ∘ slot) k d
      (x ++ (if on then z else []) ++ t), d+2)) =
    ds.map (fun d => (Words.control slot k d (x ++ z ++ t), d+2)) := by
  refine List.map_congr_left fun d hd => ?_
  exact Prod.ext (selector x z t on (safe d hd)) rfl

/-- Every earlier logical control of a linked readout is outside this
window's U4 block, even when the look-back crosses a window boundary. -/
theorem safe_history {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} (h : R.Linked S)
    {i j d : ℕ} (hi : i < R.sched.length) (hj : j < R.sched.getD i 0)
    (hd : d < min 25 (R.offset i + j)) :
    let a := R.slot (R.offset i + j - (d+1))
    a < R.oFlag i + 1 ∨ R.oFlag i + 1 + 1437149 ≤ a := by
  have route := (Slots.route_iff h.shape).mp h.slots
  have hw := Slots.width_at h.shape hi
  have bound := Slots.in_range hi (show j < Slots.width i by rwa [← hw])
  simp only [Slots.offset_at h.shape hi.le, route.oFlag i hi] at hd ⊢
  rw [route.slot _ (by omega)]
  by_cases old : Slots.offset i + j - (d+1) < Slots.offset i
  · left
    have prev : Slots.bit (Slots.offset i + j - (d+1)) < Slots.start i := by
      cases i with
      | zero => simp [Slots.offset] at old
      | succ n =>
        have pos : 0 < Slots.width n := by unfold Slots.width; split <;> decide
        have last := Slots.bit_at (i := n) (j := Slots.width n - 1) (by omega)
        rw [Slots.next_offset] at old ⊢
        rw [Slots.next]
        have le := Slots.bit_strict.monotone (show Slots.offset n + Slots.width n + j - (d+1) ≤
          Slots.offset n + (Slots.width n - 1) by omega)
        omega
    unfold Slots.flag
    omega
  · right
    let u := Slots.offset i + j - (d+1)
    have hu : u - Slots.offset i < Slots.width i := by unfold u; omega
    have e := Slots.bit_at (i := i) hu
    rw [Nat.add_sub_of_le (show Slots.offset i ≤ u by omega)] at e
    change _ ≤ Slots.bit u
    rw [e, Slots.read, Slots.erase]
    omega

end Shor.VE2.Native.GuardPadding
