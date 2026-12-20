import ForShor.Extensions.VE2.LoweredWindow
import ForShor.Extensions.VE2.SiteCensus

/-! D8(f). Evaluate the actual selected31 boundary and readout word assignments
against arbitrary real weights. No model for the word matrices is assumed here.
Only j ≥ 4 uses synthesis (j = 1, 2, 3 are Z, S, T up to inversion). -/

open Shor Shor.W1.RunSharp Shor.VE2.Leaf

namespace Shor.VE2.Native.Words

def synth (ε : ℕ → ℝ) (j : ℕ) : ℝ := if 4 ≤ j then ε j else 0

def weight (ε : ℕ → ℝ) : NOp → ℝ
  | .ffrot _ _ j _ | .rot _ j _ => synth ε j
  | _ => 0

def charge (ε : ℕ → ℝ) (p : NProg) : ℝ := (p.map (weight ε)).sum

def readoutCharge (ε : ℕ → ℝ) (run : NRun) : ℝ :=
  (run.windows.map fun w => charge ε w.readout).sum

def catalystCharge (ε : ℕ → ℝ) (run : NRun) : ℝ := charge ε run.prep + charge ε run.unprep

private theorem flat_charge {α : Type} (ε : ℕ → ℝ) (l : List α) (f : α → NProg) :
    charge ε (l.flatMap f) = (l.map fun x => charge ε (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [charge, List.flatMap_cons] at ih ⊢; exact ih

private def bitCharge (ε : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (min 25 t), synth ε (d + 2)

private theorem window_charge (ε : ℕ → ℝ) (R : RunLayout) (c P : ℕ) :
    charge ε (R.readoutP c P) = ∑ j ∈ Finset.range c, bitCharge ε (P + j) := by
  rw [RunLayout.readoutP, flat_charge, sf_rows_list_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [charge, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, weight, add_zero, List.map_reverse,
    List.sum_reverse, sf_rows_list_sum, bitCharge]

private theorem prefix_charge (ε : ℕ → ℝ) (R : RunLayout) (i : ℕ) (hi : i ≤ R.sched.length) :
    ∑ k ∈ Finset.range i, charge ε (R.window k).readout =
      ∑ t ∈ Finset.range (R.sched.take i).sum, bitCharge ε t := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : i < R.sched.length := hi
    rw [Finset.sum_range_succ, ih (by omega), List.take_succ_eq_append_getElem h,
      List.sum_append, List.sum_singleton, Finset.sum_range_add]
    simp only [RunLayout.window, window_charge, RunLayout.offset, List.getD_eq_getElem _ _ h]

private theorem by_distance (ε : ℕ → ℝ) (L : ℕ) :
    ∑ t ∈ Finset.range L, bitCharge ε t =
      ∑ d ∈ Finset.range 25, ((L - (d + 1) : ℕ) : ℝ) * synth ε (d + 2) := by
  have expand (t : ℕ) : bitCharge ε t =
      ∑ d ∈ Finset.range 25, if d < t then synth ε (d + 2) else 0 := by
    rw [← Finset.sum_filter]
    have eq : (Finset.range 25).filter (· < t) = Finset.range (min 25 t) := by
      ext d; simp [lt_min_iff]
    rw [eq, bitCharge]
  simp_rw [expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  have eq : (Finset.range L).filter (d < ·) = Finset.Ico (d + 1) L := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [← Finset.sum_filter, eq, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

theorem readout_assignment (ε : ℕ → ℝ) (R : RunLayout) :
    readoutCharge ε R.run =
      ∑ d ∈ Finset.range 25, ((R.sched.sum - (d + 1) : ℕ) : ℝ) * synth ε (d + 2) := by
  unfold readoutCharge RunLayout.run
  simp only [List.map_map, Function.comp_def, sf_rows_list_sum]
  rw [prefix_charge ε R _ le_rfl, List.take_length, by_distance]

/-- Both signs use the same index. The inverse executes in reverse order. -/
theorem catalyst_blocks (R : RunLayout) :
    R.run.prep = (List.range R.cat.width).flatMap (fun i =>
      [NOp.h (W1.Lookup.qAt R.cat i), NOp.rot (W1.Lookup.qAt R.cat i) (R.cat.width - i) true]) ∧
    R.run.unprep = (List.range R.cat.width).reverse.flatMap (fun i =>
      [NOp.rot (W1.Lookup.qAt R.cat i) (R.cat.width - i) false, NOp.h (W1.Lookup.qAt R.cat i)]) := by
  refine ⟨rfl, ?_⟩
  simp only [RunLayout.run, NProg.adj, RunLayout.prepP, List.reverse_flatMap, List.map_flatMap,
    Function.comp_def, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, NOp.adjOp, Bool.not_true]

theorem catalyst_assignment (ε : ℕ → ℝ) (R : RunLayout) :
    catalystCharge ε R.run = 2 * ∑ i ∈ Finset.range R.cat.width, synth ε (R.cat.width - i) := by
  rw [catalystCharge, (catalyst_blocks R).1, (catalyst_blocks R).2, flat_charge, flat_charge,
    List.map_reverse, List.sum_reverse, sf_rows_list_sum, sf_rows_list_sum, two_mul]
  simp [charge, weight]

/-- Exactly the three abstract phase gates of the native component list, in ledger order. -/
def sites (w : NWindow) : List LowGate :=
  w.comps.filterMap fun c => match c with
    | .native .. => none
    | .site g _ _ _ => some g

def siteLedger (w : NWindow) : List (LowGate × ℚ) :=
  (sites w).zip ([1, 2, 5].map (siteAllowance selected31Records))

theorem window_sites (R : RunLayout) (i : ℕ) :
    sites (R.window i) = [R.site1 i, R.site2 i, R.site5 i] := rfl

noncomputable def phaseCharge (run : NRun) : ℝ :=
  (run.windows.map fun w => 2 * Real.pi * (((siteLedger w).map Prod.snd).sum : ℚ)).sum

/-- One copy of each of the three allowances per executed window. -/
noncomputable def phasePer : ℝ := 2 * Real.pi * ((siteAllowance selected31Records 1 +
    siteAllowance selected31Records 2 + siteAllowance selected31Records 5 : ℚ) : ℝ)

theorem phase_assignment_count (R : RunLayout) :
    phaseCharge R.run = R.sched.length * phasePer := by
  unfold phaseCharge RunLayout.run
  simp only [List.map_map, Function.comp_def, siteLedger, window_sites, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_left, List.sum_cons, List.sum_nil, add_zero, ← add_assoc]
  rw [sf_rows_list_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, phasePer]

theorem phase_assignment_of_length (R : RunLayout) (hl : R.sched.length = 157) :
    phaseCharge R.run = Budget.ephaseReal := by
  rw [phase_assignment_count, hl, Nat.cast_ofNat]
  exact selected31_phase

theorem phase_assignment (R : RunLayout) (hs : R.sched = sched31) :
    phaseCharge R.run = Budget.ephaseReal :=
  phase_assignment_of_length R (by rw [hs]; simp [sched31])

/-- The two scalar D5 slots, instantiated at the assigned words. This is a ledger
identity and bound, not a semantic synthesis theorem. -/
theorem assigned_budget_of_schedule (ε : ℕ → ℝ) (R : RunLayout)
    (hl : R.sched.length = 157) (hn : R.sched.sum = 4096) (hc : R.cat.width = 33)
    (H_syn_readout : (∑ d ∈ Finset.range 25, ((4096 - (d + 1) : ℕ) : ℝ) * synth ε (d + 2)) ≤ 1.26e-8)
    (H_syn_catalyst : 2 * (∑ i ∈ Finset.range 33, synth ε (33 - i)) ≤ 8.6e-12) :
    157 * winVal_e + phaseCharge R.run + Budget.eqftReal + Budget.eomReal +
      readoutCharge ε R.run + catalystCharge ε R.run ≤ 0.0046373 := by
  rw [phase_assignment_of_length R hl, readout_assignment, catalyst_assignment, hn, hc]
  exact Budget.total_e_Hsyn H_syn_readout H_syn_catalyst

theorem assigned_budget (ε : ℕ → ℝ) (R : RunLayout) (hs : R.sched = sched31) (hc : R.cat.width = 33)
    (H_syn_readout : (∑ d ∈ Finset.range 25, ((4096 - (d + 1) : ℕ) : ℝ) * synth ε (d + 2)) ≤ 1.26e-8)
    (H_syn_catalyst : 2 * (∑ i ∈ Finset.range 33, synth ε (33 - i)) ≤ 8.6e-12) :
    157 * winVal_e + phaseCharge R.run + Budget.eqftReal + Budget.eomReal +
      readoutCharge ε R.run + catalystCharge ε R.run ≤ 0.0046373 :=
  assigned_budget_of_schedule ε R (by rw [hs]; simp [sched31]) (by rw [hs]; decide +kernel)
    hc H_syn_readout H_syn_catalyst

end Shor.VE2.Native.Words

#print axioms Shor.VE2.Native.Words.readout_assignment
#print axioms Shor.VE2.Native.Words.catalyst_assignment
#print axioms Shor.VE2.Native.Words.phase_assignment
#print axioms Shor.VE2.Native.Words.assigned_budget
