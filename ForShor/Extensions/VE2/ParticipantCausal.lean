import ForShor.Extensions.VE2.ParticipantTape
import ForShor.Extensions.VE2.ParticipantLink
import ForShor.Extensions.VE2.NativeCausal

/-! # W04 · participant causal readout, schedule-general

Port of `NativeCausal.read_history` / `live_word` from the fixed selected31
`Linked` predicate to `LinkedOn S ws`.  The raw readout positions are the
executed schedule's `rawBits`; the compact positions are `Run.pos` on the
same schedule.  No fixed width, count, or `sched31` occurs in the statements. -/

namespace Shor.VE2.Native.Participant.Tape

open Shor.VE2.Native
open Shor.VE2.Native.RunLayout
open Shor.VE2.Native.Slots

variable {R : RunLayout} {η : ℝ} {S : ℕ → Setup η} {ws : List ℕ} {i j d : ℕ}

/-- Projection ignores a suffix once the input record ends at the prefix. -/
theorem proj_append_of_length (p q : List Bool) (x : Record) (hx : x.length = p.length) :
    proj 0 (p ++ q) x = proj 0 p x := by
  have e := keepMain_append p q x [] hx
  have he : keepMain q [] = [] := by cases q <;> rfl
  simpa only [proj, List.take_zero, List.nil_append, List.drop_zero, he, List.append_nil] using e

/-- A logical bit strictly before the current readout position reads the same
value in the raw and compact records. -/
theorem read_history_on (h : R.LinkedOn S ws) (hE : EraseFits R)
    (hi : i < R.sched.length) (hj : j < R.sched.getD i 0)
    (hd : d < min 25 (R.offset i + j)) (x : Record) :
    let u := R.offset i + j - (d + 1)
    R.slot u < R.rawBits i + j ∧
    x.getD (R.slot u) false =
      (proj 0 (mask R R.sched.length) x).getD (Run.pos S R.sched.length u) false := by
  dsimp only
  have hu : R.offset i + j - (d + 1) < R.offset i + j := by omega
  have hnext : R.offset i + j < R.offset (i + 1) := by rw [R.offset_next hi]; omega
  have hle : R.offset (i + 1) ≤ R.sched.sum := by
    simpa [RunLayout.offset] using
      (R.offset_le (show i + 1 ≤ R.sched.length from hi))
  have hsum : R.offset i + j < ws.sum := by
    rw [← h.sched]
    exact hnext.trans_le hle
  have hslot : R.slot (R.offset i + j - (d + 1)) < R.rawBits i + j := by
    have hp := h.prior hu hsum
    rwa [h.slots.bit i hi j hj] at hp
  refine ⟨hslot, ?_⟩
  have hlt : R.offset i + j - (d + 1) < Run.offset S R.sched.length := by
    rw [h.offset_sum]
    exact hu.trans hsum
  obtain ⟨k, hk, l, hl, heq⟩ := Run.locate S hlt
  have hwr := (with_run hE h.aligned h.slots hk x).2.2 l hl
  rw [heq]
  exact hwr.symm

/-- The physical readout prefix at `(i,j)` reads exactly the compact prefix. -/
theorem live_word_on (h : R.LinkedOn S ws) (hE : EraseFits R)
    (hi : i < R.sched.length) (hj : j < R.sched.getD i 0)
    (hd : d < min 25 (R.offset i + j)) (x : Record)
    (hx : x.length = (live R i j).length) :
    let u := R.offset i + j - (d + 1)
    R.slot u < x.length ∧
    x.getD (R.slot u) false =
      (proj 0 (live R i j) x).getD (Run.pos S R.sched.length u) false := by
  obtain ⟨hlen, _, t, ht⟩ := live_at hE hi hj.le
  have e := read_history_on h hE hi hj hd x
  rw [← hlen, ← hx] at e
  have eq : proj 0 (mask R R.sched.length) x = proj 0 (live R i j) x := by
    rw [ht, proj_append_of_length _ _ _ hx]
  rwa [eq] at e

end Shor.VE2.Native.Participant.Tape