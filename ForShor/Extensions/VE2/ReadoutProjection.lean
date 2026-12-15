/- VE-2 V8/V9, by hand. Project the compact MGateX record of RunX, not the
raw native record (which also contains AND-adjoint outcomes). The measured
address wires descend within a window; W1 reads the outcomes little-endian. -/
import ForShor.Extensions.VE2.RunX
import ForShor.ShorVerification.Implementation.Readout.Proofs.Record

namespace Shor.VE2.Run

open Compose W1.F0

variable {η : ℝ} (S : ℕ → Setup η)

/-- `M` fixes logical length. `n` counts inserted flag/bank blocks; the actual
and the full-phase compact runs both have `n = M`. -/
def readoutBits (M n : ℕ) (r : Record) : Record :=
  (List.range (offset S M)).map fun j => r.getD (pos S n j) false

def outcomeWithAux (M n : ℕ) (r : Record) : ℕ := readoutOfRecord (readoutBits S M n r)

abbrev logicalOutcome (M : ℕ) := outcomeWithAux S M M

theorem logicalOutcome_lt (M : ℕ) (r : Record) : logicalOutcome S M r < 2 ^ offset S M := by
  simpa only [logicalOutcome, outcomeWithAux, readoutBits, List.length_map, List.length_range] using
    Shor.Readout.readoutOfRecord_lt (readoutBits S M M r)

theorem logical_bit {M j : ℕ} (r : Record) (hj : j < offset S M) :
    (logicalOutcome S M r).testBit j = r.getD (pos S M j) false := by
  rw [logicalOutcome, outcomeWithAux, Shor.Readout.readoutOfRecord_testBit]
  simp [readoutBits, List.getD_eq_getElem?_getD, hj]

/-- Slot, bit significance and measured qubit in *both* bodies. The first bit
after the bank is bit `offset S i`, not bit `offset S (i+1) - 1`. -/
theorem measurement_order {M i t : ℕ} (L : LowGate) (ideal : Bool) (r : Record)
    (hi : i < M) (ht : t < (addr S i).width) :
    let k := flag S i + (1 + (bank S i).width) + t
    (logicalOutcome S M r).testBit (offset S i + t) = r.getD k false ∧
    (writes (frame L (body S M ideal)))[k]? =
      some (W1.Lookup.qAt (addr S i) ((addr S i).width - 1 - t)) := by
  have hmono : Monotone (offset S) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [offset_succ]
    exact Nat.le_add_right _ _
  have h := hmono (show i + 1 ≤ M from hi)
  rw [offset_succ] at h
  have hk : pos S M (offset S i + t) = flag S i + (1 + (bank S i).width) + t :=
    Readout.slots_at (addr S) (bank S) hi ht
  dsimp only
  rw [← hk, logical_bit S r (by omega)]
  exact ⟨rfl, writes_at_pos S L ideal hi ht⟩

/-- Changing only auxiliary outcomes cannot change the selected integer. -/
theorem logicalOutcome_congr {M : ℕ} {r r' : Record}
    (h : ∀ k < flag S M, (∀ i, k < flag S i ∨ erase S i + (bank S i).width ≤ k) →
      r.getD k false = r'.getD k false) : logicalOutcome S M r = logicalOutcome S M r' := by
  apply congrArg readoutOfRecord
  apply List.map_congr_left
  intro j hj
  obtain ⟨hb, ha⟩ := pos_bounds S (M := M) (List.mem_range.mp hj)
  exact h _ hb ha

theorem outcome_ins (M n : ℕ) {r z : Record} (hz : z.length = 1 + (bank S n).width)
    (hr : flag S n ≤ r.length) :
    outcomeWithAux S M (n + 1) (ins (flag S n) z r) = outcomeWithAux S M n r := by
  apply congrArg readoutOfRecord
  apply List.map_congr_left
  intro j _
  exact Readout.getD_shift hz hr (pos S n j)

private theorem outcome_zero (M : ℕ) (r : Record) (hr : r.length = offset S M) :
    outcomeWithAux S M 0 r = readoutOfRecord r := by
  apply congrArg readoutOfRecord
  apply List.ext_getElem (by simp [readoutBits, hr])
  intro j _ hj
  simp [readoutBits, pos, Readout.slots, List.getElem?_eq_getElem hj]

variable {qs : QSemantics}

/-- Pushforward of the full record law; all auxiliary outcomes are summed out. -/
noncomputable def logicalLaw (M : ℕ) (u : MState qs) : ℕ → ℝ := lawSel (logicalOutcome S M) u

/-- One auxiliary block can be removed under the existing normalized `Emb`
contract. This is a law equality; the TV inequality below needs no `Emb`. -/
theorem law_remove_aux [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs]
    [MeasureClass qs] (M n : ℕ) {u v : MState qs} {c : Record → ℂ}
    (he : Emb (flag S n) (1 + (bank S n).width) c u v)
    (hc : ∑ z : Fin (1 + (bank S n).width) → Bool, ‖c (List.ofFn z)‖ ^ 2 = 1)
    (hv : Summable (recordProb v)) :
    lawSel (outcomeWithAux S M (n + 1)) u = lawSel (outcomeWithAux S M n) v := by
  funext o
  exact lawSel_eq_of_emb he hc hv _ _ (fun _ _ hz hr => outcome_ins S M n hz hr) o

private theorem count_w1 (M : ℕ) (U : ℕ → Gate) :
    (W1.windowReadout (addr S) U M).numMeas = offset S M := by
  have bits (A : Reg) (P n : ℕ) : (W1.windowBits A P n).numMeas = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [W1.windowBits, MGate.numMeas, ih]
  induction M with
  | zero => simp [W1.windowReadout, MGate.numMeas, offset, W1.windowOffset]
  | succ i ih => simp [W1.windowReadout, W1.windowRound, MGate.numMeas, bits, ih, offset_succ]

/-- At zero auxiliary blocks recover W1's actual `scLaw`, including its length guard. -/
theorem law_zero_eq_scLaw [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs]
    [MeasureClass qs] (M : ℕ) (U : ℕ → Gate) (b : qs.Basis) :
    lawSel (outcomeWithAux S M 0) ((W1.windowReadout (addr S) U M).eval (MState.init (qs.ket b))) =
      W1.scLaw qs (addr S) U M b := by
  funext o
  unfold lawSel W1.scLaw
  apply tsum_congr
  intro r
  by_cases hr : r.length = offset S M
  · rw [outcome_zero S M r hr]
    change r.length = W1.windowOffset (addr S) M at hr
    simp only [hr, true_and]
  · have hz := MGate.eval_init_support (W1.windowReadout (addr S) U M) (qs.ket b) r
      (by rwa [count_w1])
    simp [recordProb, hz]

/-- Repeated use of the one-block law identity ends at the exact W1 law.
The input family `u n` is the final branching state with just the first `n`
auxiliary blocks retained. The embeddings are hypotheses, not inferred from TV. -/
theorem logicalLaw_eq_scLaw_of_emb [RegEncoding qs.Basis] [GateSemanticsCore qs]
    [LowerGateClass qs] [MeasureClass qs] (M : ℕ) (U : ℕ → Gate) (b : qs.Basis)
    (u : ℕ → MState qs) (c : ℕ → Record → ℂ)
    (h0 : u 0 = (W1.windowReadout (addr S) U M).eval (MState.init (qs.ket b)))
    (he : ∀ n < M, Emb (flag S n) (1 + (bank S n).width) (c n) (u (n + 1)) (u n))
    (hc : ∀ n < M, ∑ z : Fin (1 + (bank S n).width) → Bool, ‖c n (List.ofFn z)‖ ^ 2 = 1)
    (hu : ∀ n < M, Summable (recordProb (u n))) :
    logicalLaw S M (u M) = W1.scLaw qs (addr S) U M b := by
  have h (n : ℕ) (hn : n ≤ M) : lawSel (outcomeWithAux S M n) (u n) = W1.scLaw qs (addr S) U M b := by
    induction n with
    | zero => rw [h0, law_zero_eq_scLaw]
    | succ n ih =>
      exact (law_remove_aux S M n (he n hn) (hc n hn) (hu n hn)).trans (ih (by omega))
  exact h M le_rfl

/-! ## Transfer on the projected law -/

/-- Pull a finite W1 success function back to all physical records, summing
over the full fiber for each outcome. -/
private theorem hasSum_success {M Q : ℕ} (hQ : 2 ^ offset S M = Q) (w : ℕ → ℝ)
    {u : MState qs} (hu : Summable (recordProb u)) :
    HasSum (fun r => w (logicalOutcome S M r) * recordProb u r)
      (weightedSuccess Q w (logicalLaw S M u)) := by
  let f (o : Fin Q) (r : Record) := if logicalOutcome S M r = o.val then recordProb u r else 0
  have hf (o : Fin Q) : HasSum (f o) (logicalLaw S M u o.val) := by
    have hs : Summable (f o) := hu.of_nonneg_of_le
      (fun r => by unfold f recordProb; split <;> positivity)
      (fun r => by unfold f recordProb; split <;> simp)
    exact hs.hasSum
  have h := hasSum_sum (s := Finset.univ) (f := fun (o : Fin Q) r => w o.val * f o r)
    (a := fun o : Fin Q => w o.val * logicalLaw S M u o.val) (fun o _ => (hf o).mul_left _)
  apply h.congr_fun
  intro r
  let j : Fin Q := ⟨logicalOutcome S M r, by rw [← hQ]; exact logicalOutcome_lt S M r⟩
  rw [Finset.sum_eq_single j]
  · simp [f, j]
  · intro o _ ho
    have hne : logicalOutcome S M r ≠ o.val := fun he => ho (Fin.ext he.symm)
    simp [f, hne]
  · simp

/-- For two unit-mass laws the signed difference sums to zero. Center the
success weight to `2w - 1` before taking absolute values, preserving factor 1. -/
theorem logical_success_le {M Q : ℕ} (hQ : 2 ^ offset S M = Q) (w : ℕ → ℝ)
    (hw : ∀ o < Q, 0 ≤ w o ∧ w o ≤ 1) {u v : MState qs}
    (hu : HasSum (recordProb u) 1) (hv : HasSum (recordProb v) 1) :
    |weightedSuccess Q w (logicalLaw S M u) - weightedSuccess Q w (logicalLaw S M v)| ≤
      lawDist qs u v / 2 := by
  have hs := (hasSum_success S hQ w hu.summable).sub (hasSum_success S hQ w hv.summable)
  have hd := hu.sub hv
  have hab : HasSum (fun r => |recordProb u r - recordProb v r|) (lawDist qs u v) :=
    hd.summable.abs.hasSum
  have hb := ((hs.mul_left 2).sub hd).norm_le_of_bounded hab (by
    intro r
    let a := w (logicalOutcome S M r)
    obtain ⟨h0, h1⟩ := hw (logicalOutcome S M r) (by rw [← hQ]; exact logicalOutcome_lt S M r)
    have ha : |2 * a - 1| ≤ 1 := by unfold a; rw [abs_le]; constructor <;> linarith
    change ‖2 * (a * recordProb u r - a * recordProb v r) - (recordProb u r - recordProb v r)‖ ≤ _
    rw [Real.norm_eq_abs, ← mul_sub, ← mul_assoc, ← sub_one_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha)
  rw [sub_self, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
  linarith

/-- Arbitrary success events in the same `Finset (Fin Q)` form as W1's event field. -/
theorem logical_event_le {M Q : ℕ} (hQ : 2 ^ offset S M = Q) (E : Finset (Fin Q))
    {u v : MState qs} (hu : HasSum (recordProb u) 1) (hv : HasSum (recordProb v) 1) :
    |∑ o ∈ E, logicalLaw S M u o.val - ∑ o ∈ E, logicalLaw S M v o.val| ≤ lawDist qs u v / 2 := by
  let post (n : ℕ) := if n ∈ E.image Fin.val then 1 else 0
  have he : Finset.univ.filter (fun o : Fin Q => post o.val = 1) = E := by
    ext o
    simp [post, Finset.mem_image, ← Fin.ext_iff]
  have h := logical_success_le S hQ (hitWeight post 1) (fun o _ => hitWeight_mem post 1 o) hu hv
  rwa [weightedSuccess_hit_eq_event, weightedSuccess_hit_eq_event, he] at h

/-- VE-2, 4096 logical bits. Transfer success from the ideal compact run to the
actual one without any extra loss for projecting or post-processing. -/
theorem run_success_e [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs]
    [MeasureClass qs] {M : ℕ} (hL : offset S M = 4096) (L : LowGate) (B : Reg) (ψ : qs.State)
    (w : ℕ → ℝ) (hw : ∀ o < 2 ^ 4096, 0 ≤ w o ∧ w o ≤ 1)
    (hu : HasSum (recordProb ((runX S M L).eval (MState.init ψ))) 1)
    (hv : HasSum (recordProb ((idealRunX S M B).eval (MState.init ψ))) 1) :
    let u := (runX S M L).eval (MState.init ψ)
    let v := (idealRunX S M B).eval (MState.init ψ)
    |weightedSuccess (2 ^ 4096) w (logicalLaw S M u) - weightedSuccess (2 ^ 4096) w (logicalLaw S M v)| ≤
      lawDist qs u v / 2 :=
  logical_success_le S (congrArg (fun m : ℕ => (2 : ℕ) ^ m) hL) w hw hu hv

/-- Event form on the same 4096-bit output space, with arbitrary acceptance set. -/
theorem run_event_e [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs]
    [MeasureClass qs] {M : ℕ} (hL : offset S M = 4096) (L : LowGate) (B : Reg) (ψ : qs.State)
    (E : Finset (Fin (2 ^ 4096)))
    (hu : HasSum (recordProb ((runX S M L).eval (MState.init ψ))) 1)
    (hv : HasSum (recordProb ((idealRunX S M B).eval (MState.init ψ))) 1) :
    let u := (runX S M L).eval (MState.init ψ)
    let v := (idealRunX S M B).eval (MState.init ψ)
    |∑ o ∈ E, logicalLaw S M u o.val - ∑ o ∈ E, logicalLaw S M v o.val| ≤ lawDist qs u v / 2 :=
  logical_event_le S (M := M) (by rw [hL]) E hu hv

end Shor.VE2.Run

/-- info: 'Shor.VE2.Run.measurement_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Run.measurement_order

/-- info: 'Shor.VE2.Run.logicalLaw_eq_scLaw_of_emb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Run.logicalLaw_eq_scLaw_of_emb

/-- info: 'Shor.VE2.Run.run_success_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Run.run_success_e

/-- info: 'Shor.VE2.Run.run_event_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Run.run_event_e
