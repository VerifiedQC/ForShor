import ForShor.Extensions.VE2.M1Chronology
import ForShor.Extensions.VE2.NativeProjection

namespace Shor.VE2.Native.M1

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η}

/-- The inverse direction checks the cursor, including short inputs and
unconsumed trailing bits. -/
theorem scan_sound (R : RunLayout) (y : Record) (n : ℕ) :
    let p := scan R y n
    p.1.length = n ∧ ValidLog R p.1 ∧ (p.2 ≤ y.length → physical R p.1 = y.take p.2) := by
  induction n with
  | zero => exact ⟨rfl, fun j hj => False.elim (Nat.not_lt_zero j (show j < 0 from hj)), fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨l, valid, emit⟩ := ih
    let x := (scan R y n).1
    change x.length = n at l
    have snoc (v : Bool) (hz : skipped R x n = true → v = false) : ValidLog R (x ++ [v]) := by
      intro j hj hjd
      have le : j ≤ x.length := by simp at hj; omega
      rw [skipped_append R x _ le] at hjd
      rcases le.eq_or_lt with rfl | lt
      · rw [l] at hjd
        simp [List.getD_eq_getElem?_getD, hz hjd]
      · rw [List.getD_append _ _ _ _ lt]
        exact valid _ lt hjd
    rw [scan]
    dsimp only
    cases h : skipped R (scan R y n).1 n with
    | true =>
      simp only [ite_true]
      refine ⟨by rw [List.length_append, List.length_singleton, show (scan R y n).1.length = n from l],
        snoc false (fun _ => rfl), fun hk => ?_⟩
      rw [physical_snoc, show (scan R y n).1.length = n from l, h, ite_eq_left rfl, List.append_nil]
      exact emit hk
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨by rw [List.length_append, List.length_singleton, show (scan R y n).1.length = n from l],
        snoc _ (by simp [x, h]), fun hk => ?_⟩
      have lt : (scan R y n).2 < y.length := hk
      rw [physical_snoc, show (scan R y n).1.length = n from l, h, ite_eq_right (by decide),
        emit lt.le, List.take_succ_eq_append_getElem lt]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]

/-- Read a virtual prefix using the physical log only. -/
def restoreAt (R : RunLayout) (y : Record) (n : ℕ) := (scan R y n).1

def restore (R : RunLayout) (y : Record) := restoreAt R y (Slots.pattern 157).length

def shortDecoder (R : RunLayout) (y : Record) : Record := proj 0 (Slots.pattern 157) (restore R y)

variable {qs : QSemantics}

/-- Reindex branch amplitudes, discarding malformed physical histories. -/
noncomputable def shortStateAt (R : RunLayout) (u : MState qs) (n : ℕ) : MState qs := fun y =>
  if cursor R y n = y.length then u (restoreAt R y n) else 0

noncomputable def shortState (R : RunLayout) (u : MState qs) : MState qs :=
  shortStateAt R u (Slots.pattern 157).length

def Supported (R : RunLayout) (u : MState qs) : Prop :=
  ∀ x, u x ≠ 0 → x.length = (Slots.pattern 157).length ∧ ValidLog R x

def SupportedOn (R : RunLayout) (u : MState qs) : Prop :=
  ∀ x, u x ≠ 0 → x.length = (Participant.Tape.mask R R.sched.length).length ∧ ValidLog R x

def shortDecoderAt (R : RunLayout) (tape : List Bool) (y : Record) : Record :=
  proj 0 tape (restoreAt R y tape.length)

def shortDecoderOn (R : RunLayout) : Record → Record :=
  shortDecoderAt R (Participant.Tape.mask R R.sched.length)

-- Keep the scan bound symbolic: reducing the benchmark's mask would construct
-- hundreds of millions of list entries during simplification.
private theorem short_branch_at (u : MState qs) (x : Record) (n : ℕ)
    (len : x.length = n)
    (inv : scan R (physical R x ++ []) x.length = (x, (physical R x).length)) :
    shortStateAt R u n (physical R x) = u x ∧ restoreAt R (physical R x) n = x := by
  rw [List.append_nil, len] at inv
  simp only [shortStateAt, restoreAt, cursor, inv, ite_true, and_self]

theorem short_branch (h : R.Linked S) {u : MState qs} (hu : Supported R u) {x : Record} (hx : u x ≠ 0) :
    shortState R u (physical R x) = u x ∧ restore R (physical R x) = x := by
  unfold shortState restore
  exact short_branch_at u x (Slots.pattern 157).length (hu x hx).1 (scan_valid h (hu x hx).2 [])

/-- The supported branch is indexed by the executed mask, not a selected clock. -/
theorem short_branch_on (R : RunLayout) (u : MState qs) (x : Record)
    (len : x.length = (Participant.Tape.mask R R.sched.length).length) (valid : ValidLog R x) :
    let n := (Participant.Tape.mask R R.sched.length).length
    shortStateAt R u n (physical R x) = u x ∧ restoreAt R (physical R x) n = x :=
  short_branch_at u x _ len (scan_valid_on valid [])

private theorem short_origin_at (R : RunLayout) (u : MState qs) (y : Record) (n : ℕ)
    (hy : shortStateAt R u n y ≠ 0) :
    physical R (restoreAt R y n) = y ∧ shortStateAt R u n y = u (restoreAt R y n) := by
  unfold shortStateAt at hy ⊢
  unfold restoreAt at hy ⊢
  have hc : cursor R y n = y.length := by
    by_contra he
    exact hy (ite_eq_right he)
  have e := (scan_sound R y n).2.2 hc.le
  change physical R (scan R y n).1 = y.take (cursor R y n) at e
  rw [hc, List.take_length] at e
  exact ⟨e, ite_eq_left hc⟩

theorem short_origin {u : MState qs} {y : Record} (hy : shortState R u y ≠ 0) :
    physical R (restore R y) = y ∧ shortState R u y = u (restore R y) := by
  unfold shortState at hy ⊢
  unfold restore
  exact short_origin_at R u y (Slots.pattern 157).length hy

/-- The injection is on the supported histories. It would be false on all
lists because ignored, nonzero placeholders also serialize to the empty block. -/
private theorem physical_prob_at (R : RunLayout) (u : MState qs) (n : ℕ)
    (branch : ∀ {x}, u x ≠ 0 → shortStateAt R u n (physical R x) = u x ∧
      restoreAt R (physical R x) n = x) :
    recordProb (shortStateAt R u n) = Cat.push (physical R) (recordProb u) := by
  funext y
  rw [Cat.push, tsum_eq_single (restoreAt R y n)]
  · by_cases hy : shortStateAt R u n y = 0
    · rw [recordProb, hy, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      split
      next he =>
        by_cases h0 : u (restoreAt R y n) = 0
        · simp [recordProb, h0]
        have e := (branch h0).1
        rw [he, hy] at e
        exact (h0 e.symm).elim
      · rfl
    · obtain ⟨he, eq⟩ := short_origin_at R u y n hy
      rw [ite_eq_left he, recordProb, eq, recordProb]
  · intro x hne
    split
    next he =>
      have hx : u x = 0 := by
        by_contra hn
        exact hne (he ▸ (branch hn).2.symm)
      simp [recordProb, hx]
    · rfl

theorem physical_prob (h : R.Linked S) {u : MState qs} (hu : Supported R u) :
    recordProb (shortState R u) = Cat.push (physical R) (recordProb u) :=
  physical_prob_at R u (Slots.pattern 157).length (fun hx => short_branch h hu hx)

theorem physical_prob_on {u : MState qs} (hu : SupportedOn R u) :
    recordProb (shortStateAt R u (Participant.Tape.mask R R.sched.length).length) =
      Cat.push (physical R) (recordProb u) :=
  physical_prob_at R u _ (fun {x} hx => short_branch_on R u x (hu x hx).1 (hu x hx).2)

/-- Normalization precedes regrouping. The second push accounts for every
short record mapping to each compact flag/bank/readout record. -/
private theorem physical_transfer_at (R : RunLayout) (u : MState qs) (tape : List Bool)
    (branch : ∀ {x}, u x ≠ 0 → shortStateAt R u tape.length (physical R x) = u x ∧
      restoreAt R (physical R x) tape.length = x)
    (hm : HasSum (recordProb u) 1) :
    HasSum (recordProb (shortStateAt R u tape.length)) 1 ∧ ∀ y,
      Cat.push (shortDecoderAt R tape) (recordProb (shortStateAt R u tape.length)) y =
      Cat.push (proj 0 tape) (recordProb u) y := by
  rw [physical_prob_at R u tape.length branch]
  refine ⟨Cat.push_sum _ hm, fun y => ?_⟩
  let f (x : Record) := if proj 0 tape x = y then recordProb u x else 0
  have hf : Summable f := by
    apply (hm.summable.indicator {x | proj 0 tape x = y}).congr
    intro x
    by_cases e : proj 0 tape x = y <;> simp [Set.indicator, f, e]
  change _ = ∑' x, f x
  rw [← (Cat.push_sum (physical R) hf.hasSum).tsum_eq]
  unfold Cat.push
  apply tsum_congr
  intro z
  by_cases hz : shortDecoderAt R tape z = y
  · rw [ite_eq_left hz]
    apply tsum_congr
    intro x
    by_cases e : physical R x = z
    · by_cases hx : u x = 0
      · simp [recordProb, hx, f]
      have eq := (branch hx).2
      rw [e] at eq
      rw [shortDecoderAt, eq] at hz
      simp [f, hz]
    · simp [e]
  · rw [ite_eq_right hz]
    refine (show (0 : ℝ) = ∑' _ : Record, (0 : ℝ) from tsum_zero.symm).trans ?_
    apply tsum_congr
    intro x
    by_cases e : physical R x = z
    · by_cases hx : u x = 0
      · simp [recordProb, hx, f]
      have eq := (branch hx).2
      rw [e] at eq
      rw [shortDecoderAt, eq] at hz
      simp [f, hz]
    · simp [e]

theorem physical_transfer (h : R.Linked S) {u : MState qs} (hu : Supported R u)
    (hm : HasSum (recordProb u) 1) :
    HasSum (recordProb (shortState R u)) 1 ∧ ∀ y,
      Cat.push (shortDecoder R) (recordProb (shortState R u)) y =
      Cat.push (proj 0 (Slots.pattern 157)) (recordProb u) y :=
  physical_transfer_at R u (Slots.pattern 157) (fun hx => short_branch h hu hx) hm

theorem physical_transfer_on {u : MState qs} (hu : SupportedOn R u)
    (hm : HasSum (recordProb u) 1) :
    let tape := Participant.Tape.mask R R.sched.length
    HasSum (recordProb (shortStateAt R u tape.length)) 1 ∧ ∀ y,
      Cat.push (shortDecoderOn R) (recordProb (shortStateAt R u tape.length)) y =
      Cat.push (proj 0 tape) (recordProb u) y :=
  physical_transfer_at R u (Participant.Tape.mask R R.sched.length)
    (fun {x} hx => short_branch_on R u x (hu x hx).1 (hu x hx).2) hm

end Shor.VE2.Native.M1
