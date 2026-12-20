import ForShor.Extensions.VE2.ParticipantRunSim
import ForShor.Extensions.VE2.LoweredWinStatic

/-! # W04 · static `WinHyp` fields on the executed schedule

`LinkedOn` forms of `Linked.separation` and `Linked.winStatic`.  The erase
lease widths are proved for every `FitsWindows` width (9–27), not just the
fixed 26/27 schedule. -/

namespace Shor.VE2.Native.RunLayout

open Compose Grad Words
open Shor.VE2.Native.Participant.Tape

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {ws : List ℕ} {i q : ℕ}

private theorem outside (hw : R.FixedHardware) (hq : q ∈ R.cat.qubits ++ R.hp.qubits) :
    q ∉ R.dc ++ R.work.qubits ++ [R.flag] ++ R.bank.qubits ∧ q ∉ R.pool.qubits := by
  have hn := hw.nodup
  unfold allQubits at hn
  have hp := (List.nodup_append.mp hn).2.2
  have hc := (List.nodup_append.mp (List.nodup_append.mp hn).1).2.2
  have hb := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hn).1).1).2.2
  rcases List.mem_append.mp hq with hq | hq
  · exact ⟨fun hh => hb _ hh q hq rfl, fun hh => hc q (List.mem_append_right _ hq) q hh rfl⟩
  · exact ⟨fun hh => hp q (List.mem_append_left _ (List.mem_append_left _ hh)) q hq rfl,
      fun hh => hp q (List.mem_append_right _ hh) q hq rfl⟩

theorem LinkedOn.separation (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) :
    (R.cat.qubits ++ R.hp.qubits).Disjoint (compactWires (S i)) := by
  intro q hq hw'
  have w := h.window i hi
  obtain ⟨out, pool⟩ := outside hw hq
  rw [compactWires, ← w.dc, ← w.work, ← w.flag, ← w.bank, ← w.addr] at hw'
  rcases List.mem_append.mp hw' with hw' | hw'
  · exact (List.mem_append.mp hw').elim out (fun ha => pool (List.mem_of_mem_take ha))
  · exact w.separate (List.mem_append_left _ hq) hw'

private theorem junk_fits (s : Setup η) (v : ℕ) : s.B v < 2 ^ s.bank.width := by
  rw [s.bank_width]
  unfold Setup.B bankJunk QROAM.qroamJunk
  exact QROAM.sf_digit_lt s.Wd _ _ (fun _ _ => s.w.Tj_ASize _)

private theorem erase_widths_on (hw : R.FixedHardware) (fit : FitsWindows R.sched)
    (hi : i < R.sched.length) :
    let c := R.sched.getD i 0
    2 ≤ c ∧ (R.eOh c).width = 2 ^ (c / 2 + 1) - 2 ∧
      (R.eAnc c).width + 1 = c - c / 2 := by
  have mem : R.sched.getD i 0 ∈ R.sched := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  obtain ⟨lo, high⟩ := fit.2 _ mem
  have hp' : 16395 ≤ R.hp.width := hw.hp
  have hpow : 2 ^ (R.sched.getD i 0 / 2 + 1) ≤ 16384 := by
    have h : 2 ^ (R.sched.getD i 0 / 2 + 1) ≤ 2 ^ 14 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at h ⊢
    exact h
  simp only [eOh, eAnc, width_take, width_drop]
  refine ⟨by omega, ?_, ?_⟩
  · rw [min_eq_left (by omega)]
  · rw [min_eq_left (by omega)]
    omega

/-- All static fields, using the executed schedule's own mask. -/
theorem LinkedOn.winStatic (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (fit : FitsWindows R.sched) (hi : i < R.sched.length) :
    WinStatic R i (S i) 0 (mask R i) := by
  have w := h.window i hi
  obtain ⟨h2, hoh, hanc⟩ := erase_widths_on hw fit hi
  have hE : EraseFits R := eraseFits_of_fits hw fit
  have sep : ((S i).w.A.qubits ++ (S i).bank.qubits).Disjoint R.hp.qubits := by
    intro q hq hp'
    apply LinkedOn.separation hw h hi (List.mem_append_right _ hp')
    simp only [compactWires, List.mem_append]
    exact Or.inl ((List.mem_append.mp hq).elim Or.inr (fun hb => Or.inl (Or.inr hb)))
  have ha := (List.disjoint_append_left.mp sep).1
  have hb := (List.disjoint_append_left.mp sep).2
  have ho := win_offsets hE h.slots hi
  refine {
    hA := w.addr, hW := w.work, hflag := w.flag, hbank := w.bank, hB := w.junk
    hoF := by rw [ho.1]; simp [RunLayout.beforeFlag]
    hoE := by rw [ho.2]; simp [RunLayout.beforeFlag, Nat.add_assoc]
    eA2 := by rw [← w.width]; exact h2
    eoh := by rw [← w.width]; exact hoh
    eanc := by rw [← w.width]; exact hanc
    ed1 := (S i).bank_A.symm
    ed2 := fun _ hq ht => ha hq (List.mem_of_mem_take ht)
    ed3 := fun _ hq ht => ha hq (List.mem_of_mem_drop (List.mem_of_mem_take ht))
    ed4 := fun _ hq ht => hb hq (List.mem_of_mem_take ht)
    ed5 := fun _ hq ht => hb hq (List.mem_of_mem_drop (List.mem_of_mem_take ht))
    ed6 := fun _ hq ht => List.disjoint_take_drop R.hp.nodup le_rfl hq (List.mem_of_mem_take ht)
    eB := junk_fits (S i)
    s1 := w.site1, s2 := w.site2, s5 := w.site5 }

end Shor.VE2.Native.RunLayout