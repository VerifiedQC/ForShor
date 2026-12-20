import ForShor.Extensions.VE2.WordBudget
import ForShor.Extensions.VE2.WordCensus
import ForShor.Extensions.VE2.WordNative
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowFootprintReach

/-! Intrinsic P15 weights on the actual readout and boundary lists. Unlike
`Words.synth`, these include the k=2 and k=3 interval allowances. Both signs
are charged and a record-controlled rotation is charged even if skipped. -/
namespace Shor.VE2.Native.RunLayout
open Words Leaf

def intrinsicWeight : NOp → ℚ
  | .ffrot _ _ k _ | .rot _ k _ => wordError k
  | _ => 0

def intrinsicCharge (p : NProg) := (p.map intrinsicWeight).sum

def assignedReadout (run : NRun) := (run.windows.map fun w => intrinsicCharge w.readout).sum

def assignedPair (run : NRun) := intrinsicCharge run.prep + intrinsicCharge run.unprep

private theorem flat (l : List ℕ) (f : ℕ → NProg) :
    intrinsicCharge (l.flatMap f) = (l.map fun i => intrinsicCharge (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [intrinsicCharge] at ih ⊢; exact ih

variable (R : RunLayout)

theorem assignedPair_eq (hw : R.cat.width = 33) :
    assignedPair R.run = 2 * prefixError 33 33 := by
  rw [assignedPair, (catalyst_blocks R).1, (catalyst_blocks R).2, flat, flat,
    List.map_reverse, List.sum_reverse, hw, two_mul]
  simp only [intrinsicCharge, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    intrinsicWeight, zero_add, add_zero, prefixError]

private def bitCost (t : ℕ) : ℚ := ∑ d ∈ Finset.range (min 25 t), wordError (d + 2)

private theorem window_cost (c p : ℕ) :
    intrinsicCharge (R.readoutP c p) = ∑ j ∈ Finset.range c, bitCost (p + j) := by
  rw [readoutP, flat, sf_rows_list_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [intrinsicCharge, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, intrinsicWeight, add_zero,
    List.map_reverse, List.sum_reverse, sf_rows_list_sum, bitCost]

private theorem prefix_cost (i : ℕ) (hi : i ≤ R.sched.length) :
    ∑ k ∈ Finset.range i, intrinsicCharge (R.window k).readout =
      ∑ t ∈ Finset.range (R.sched.take i).sum, bitCost t := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : i < R.sched.length := hi
    rw [Finset.sum_range_succ, ih (by omega), List.take_succ_eq_append_getElem h,
      List.sum_append, List.sum_singleton, Finset.sum_range_add]
    simp only [window, window_cost, offset, List.getD_eq_getElem _ _ h]

theorem assignedReadout_of_sum (hn : R.sched.sum = 4096) : assignedReadout R.run = readoutWordSum := by
  have expand (t : ℕ) : bitCost t =
      ∑ d ∈ Finset.range 25, if d < t then wordError (d + 2) else 0 := by
    rw [← Finset.sum_filter]
    have e : (Finset.range 25).filter (· < t) = Finset.range (min 25 t) := by
      ext d; simp [lt_min_iff]
    rw [e, bitCost]
  simp only [assignedReadout, run, List.map_map, Function.comp_def, readoutWordSum, sf_rows_list_sum]
  rw [prefix_cost R _ le_rfl, List.take_length, hn]
  simp_rw [expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  have e : (Finset.range 4096).filter (d < ·) = Finset.Ico (d + 1) 4096 := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [← Finset.sum_filter, e, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    show 4096 - (d + 1) = 4095 - d by omega]

theorem assignedReadout_eq (hs : R.sched = sched31) : assignedReadout R.run = readoutWordSum :=
  assignedReadout_of_sum R (by rw [hs]; simp [sched31])

private theorem word_foot (q k : ℕ) : (actualWord q k).ownedFoot ⊆ {q} := by
  unfold actualWord
  split
  · exact le_rfl
  · induction (entry k).pulses.toList with
    | nil => exact Finset.empty_subset _
    | cons c cs ih =>
      rw [List.foldr_cons, LowGate.ownedFoot]
      refine Finset.union_subset ?_ ih
      change (match c with
        | 'h' => LowGate.H q
        | 'x' => LowGate.X q
        | 's' => LowGate.Phase q (1 / 2)
        | 't' => LowGate.Phase q (1 / 4)
        | 'z' => LowGate.Phase q 1
        | _ => LowGate.id).ownedFoot ⊆ _
      split <;> simp [LowGate.ownedFoot]

/-- Physical locality of the actual list substitution, including every pulse. -/
theorem prepFoot : (substitutePrep R.run.prep).ownedFoot ⊆ R.cat.qubits.toFinset := by
  have aux (n : ℕ) (hn : n ≤ R.cat.width) :
      (substitutePrep ((List.range n).flatMap fun i => [NOp.h (W1.Lookup.qAt R.cat i),
        NOp.rot (W1.Lookup.qAt R.cat i) (R.cat.width - i) true])).ownedFoot ⊆ R.cat.qubits.toFinset := by
    induction n with
    | zero => exact Finset.empty_subset _
    | succ n ih =>
      have hq : {W1.Lookup.qAt R.cat n} ⊆ R.cat.qubits.toFinset :=
        Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr (W1.Lookup.qAt_mem R.cat hn))
      rw [List.range_succ, List.flatMap_append]
      simp only [substitutePrep, List.foldl_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.foldl_cons, List.foldl_nil, NOp.coh, LowGate.ownedFoot]
      exact Finset.union_subset (Finset.union_subset (ih (by omega)) hq) ((word_foot _ _).trans hq)
  exact aux R.cat.width le_rfl

#print axioms assignedReadout_eq
#print axioms assignedPair_eq
#print axioms prepFoot
end Shor.VE2.Native.RunLayout
