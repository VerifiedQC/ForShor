import ForShor.Extensions.VE2.ParticipantRun

/-! Source T in the current fixed arithmetic model. Other providers and physical
success probabilities are outside this statement. -/

namespace Shor.VE2.Native.Participant

private theorem lines (w : ℕ) (lo : 9 ≤ w) (hi : w ≤ 27) :
    2129920 * w ≤ compactWindowT w + 5012328 ∧
    1064960 * w + 22676632 ≤ compactWindowT w ∧
    (2129920 * w = compactWindowT w + 5012328 ↔ w = 26 ∨ w = 27) := by
  interval_cases w <;> decide +kernel

private theorem support (ws : List ℕ) (bounds : ∀ w ∈ ws, 9 ≤ w ∧ w ≤ 27) :
    2129920 * ws.sum ≤ (ws.map compactWindowT).sum + 5012328 * ws.length ∧
    1064960 * ws.sum + 22676632 * ws.length ≤ (ws.map compactWindowT).sum ∧
    (2129920 * ws.sum = (ws.map compactWindowT).sum + 5012328 * ws.length ↔
      ∀ w ∈ ws, w = 26 ∨ w = 27) := by
  induction ws with
  | nil => simp
  | cons w rest ih =>
    obtain ⟨lo, hi⟩ := bounds w (by simp)
    obtain ⟨a, b, e⟩ := lines w lo hi
    obtain ⟨a', b', e'⟩ := ih (fun x hx => bounds x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons, List.map_cons, List.length_cons, List.forall_mem_cons]
    rw [← e, ← e']
    omega

theorem schedule_minimum (ws : List ℕ) (fits : FitsWindows ws) :
    7949344108 ≤ scheduleT ws ∧
      (scheduleT ws = 7949344108 ↔ ws.length = 157 ∧ ∀ w ∈ ws, w = 26 ∨ w = 27) ∧
      (ws.length < 157 → 7954356436 ≤ scheduleT ws) ∧
      (157 < ws.length → 7957111300 ≤ scheduleT ws) := by
  obtain ⟨a, b, eq⟩ := support ws fits.2
  rw [← eq, scheduleT]
  have total := fits.1
  omega

theorem selected_minimum (R : RunLayout) (hw : R.FixedHardware) (ws : List ℕ) (fits : FitsWindows ws) :
    7949344108 ≤ (select R ws).run.tcount := by
  rw [(resources R hw ws fits).2.2.2.1]
  exact (schedule_minimum ws fits).1

end Shor.VE2.Native.Participant
