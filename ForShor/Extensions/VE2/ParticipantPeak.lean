import ForShor.Extensions.VE2.ParticipantSchedule
import ForShor.Extensions.VE2.LoweredPeak

/-! The allocation trace of an arbitrary nonempty sequence of supported windows. -/

namespace Shor.VE2.Native

open Shor.VE2.TreePeak

private theorem window_calls (n k : ℕ) (hk : k ≤ n) :
    ((List.range k).map fun i => It.one (.call i 6264)).foldlM
        (runIt (List.replicate n ⟨6264, 6264, 887083⟩)) ⟨6264, 6264⟩ =
      some ⟨6264, if k = 0 then 6264 else 887083⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have lt : k < n := hk
    rw [List.range_succ, List.map_append, List.foldlM_append, ih lt.le, List.map_singleton]
    cases k <;> simp [runIt, stepAt, lt]

/-- This is a source-model allocation summary, independent of the semantic claims on
the phase sites, measurement process and decoder. -/
theorem RunLayout.schedule_peak (R : RunLayout) (hw : R.FixedHardware) (fits : FitsWindows R.sched) :
    R.run.summary = some ⟨6237, 6237, 887083⟩ := by
  let B : RunLayout := { R with sched := sched31 }
  have base : B.Shape := hw
  have ports : R.ports.card = 6237 := RunLayout.card_ports (R := B) base
  have pool : R.pool.qubits.toFinset.card = 27 := RunLayout.card_pool (R := B) base
  have nonempty : R.sched.length ≠ 0 := by
    intro h
    have he := List.length_eq_zero_iff.mp h
    have total := fits.1
    simp [he] at total
  have windows : (List.map NWindow.summary (List.map R.window (List.range R.sched.length))) =
      List.replicate R.sched.length (some ⟨6264, 6264, 887083⟩) := by
    rw [List.map_map]
    rw [List.map_congr_left (g := fun _ => some (⟨6264, 6264, 887083⟩ : Summary)) (fun i hi => by
      have mem : R.sched.getD i 0 ∈ R.sched := by
        rw [List.getD_eq_getElem _ _ (List.mem_range.mp hi)]
        exact List.getElem_mem _
      obtain ⟨lo, high⟩ := fits.2 _ mem
      exact RunLayout.window_summary_width base i _ lo high (R.window i) rfl rfl rfl)]
    simp
  unfold NRun.summary RunLayout.run
  dsimp only
  rw [windows, RunLayout.allSome_replicate]
  simp only [NRun.items, List.length_map, List.length_range, ports, pool, bodySummary]
  rw [List.foldlM_append, List.foldlM_append]
  have calls := window_calls R.sched.length R.sched.length le_rfl
  rw [ite_eq_right nonempty] at calls
  have alloc : [It.one (.alloc 27)].foldlM
      (runIt (List.replicate R.sched.length ⟨6264, 6264, 887083⟩)) ⟨6237, 6237⟩ = some ⟨6264, 6264⟩ := rfl
  rw [alloc]
  simp only [Option.bind_eq_bind, Option.bind_some, calls]
  rfl

end Shor.VE2.Native
