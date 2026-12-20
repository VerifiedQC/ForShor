import ForShor.Extensions.VE2.ParticipantWinStatic

/-! The physical pulse cut needs the routed match, admissible widths and fixed
register geometry together. It never requires the order of the reference widths. -/
namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {ws : List ℕ} {i : ℕ}

structure PulseLink (R : RunLayout) (S : ℕ → Setup η) : Prop where
  link : R.LinkedOn S R.sched
  fixed : R.FixedHardware
  fit : FitsWindows R.sched

theorem LinkedOn.pulseLink (h : R.LinkedOn S ws) (fixed : R.FixedHardware)
    (fit : FitsWindows ws) : R.PulseLink S :=
  ⟨⟨rfl, h.slots, h.window⟩, fixed, h.sched.symm ▸ fit⟩

set_option maxRecDepth 100000 in
theorem Linked.pulseLink (h : R.Linked S) : R.PulseLink S := by
  refine ⟨⟨rfl, h.slots, h.window⟩, ?_, ?_⟩
  · unfold FixedHardware
    rw [← h.shape.sched]
    exact h.shape
  · rw [h.shape.sched]
    unfold FitsWindows
    decide +kernel

/-- `FixedHardware` is defined via this view. Use it only at cuts whose
statement is definitionally independent of `sched`, never for a prefix. -/
theorem PulseLink.geometry (h : R.PulseLink S) :
    ({ R with sched := sched31 } : RunLayout).Shape := h.fixed

theorem PulseLink.width (h : R.PulseLink S) (hi : i < R.sched.length) :
    9 ≤ R.sched.getD i 0 ∧ R.sched.getD i 0 ≤ 27 := by
  apply h.fit.2
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

/-- The first unary helper is also borrowed by the low-word swaps. At c = 8
the helper list is empty even though one high address bit remains. -/
theorem PulseLink.lookup_widths (h : R.PulseLink S) (hi : i < R.sched.length) :
    let c := R.sched.getD i 0
    let a := R.hp.take (c - R.k - 1)
    (R.Ahi c).width = a.width + 1 ∧ 1 ≤ a.width := by
  have bounds := h.width hi
  have pool : R.pool.width = 27 := h.fixed.pool
  have splitWidth : R.k = 7 := h.fixed.k
  have capacity : 16395 ≤ R.hp.width := h.fixed.hp
  simp only [Ahi, A, width_drop, width_take, pool, splitWidth]
  omega

theorem PulseLink.staticAt (h : R.PulseLink S) (hi : i < R.sched.length) :
    WinStatic R i (S i) 0 (Participant.Tape.mask R i) :=
  LinkedOn.winStatic h.fixed h.link h.fit hi

end Shor.VE2.Native.RunLayout
