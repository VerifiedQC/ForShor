import ForShor.Lowering.Tree

/-!
# The measured Hamming-weight phase leaf: its angle is exact

A Hamming-weight phase leaf applies the same angle `θ` once per set bit of the
measured word `x`, on one target wire. The sum it accumulates is exact:

  `Σ_j θ · x_j = θ · |x|`,

with `|x|` the Hamming weight of `x`. Nothing is approximated here, so the leaf
carries no error item of its own; its chain of `|x|` rotations is the exact
single rotation `Phase t (θ · |x|)` (`evalL_hwpChain_ket_eq_phase`), and the
multiset the T price reads is exactly `|x|` copies of `θ`
(`rotationAngles_hwpChain`).

The statement is per-word and so holds at every width.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- The angle the leaf accumulates over a measured word: `θ` once per set bit. -/
def hwpAngleSum (θ : ℚ) (x : Record) : ℚ := (x.map fun b => if b then θ else 0).sum

/-- The leaf's circuit on one target wire: `Phase t θ` once per set bit of the
measured word, in word order. -/
def hwpChain (t : ℕ) (θ : ℚ) : Record → LowGate
  | [] => LowGate.id
  | b :: xs => (if b then LowGate.Phase t θ else LowGate.id) ;; hwpChain t θ xs

@[simp] theorem hwpAngleSum_nil (θ : ℚ) : hwpAngleSum θ [] = 0 := rfl

@[simp] theorem hwpAngleSum_cons_false (θ : ℚ) (xs : Record) :
    hwpAngleSum θ (false :: xs) = hwpAngleSum θ xs := by simp [hwpAngleSum]

@[simp] theorem hwpAngleSum_cons_true (θ : ℚ) (xs : Record) :
    hwpAngleSum θ (true :: xs) = θ + hwpAngleSum θ xs := by simp [hwpAngleSum]

theorem count_cons_true (xs : Record) : List.count true (true :: xs) = List.count true xs + 1 := by
  simp

theorem count_cons_false (xs : Record) :
    List.count true (false :: xs) = List.count true xs := by
  simp

theorem hwpChain_cons_true (t : ℕ) (θ : ℚ) (xs : Record) :
    hwpChain t θ (true :: xs) = LowGate.Phase t θ ;; hwpChain t θ xs := by
  simp [hwpChain]

theorem hwpChain_cons_false (t : ℕ) (θ : ℚ) (xs : Record) :
    hwpChain t θ (false :: xs) = LowGate.id ;; hwpChain t θ xs := by
  simp [hwpChain]

/-- **`hwp_measured_sum`: the accumulated angle is exactly `θ` times the Hamming
weight of the measured word.** -/
theorem hwp_measured_sum (θ : ℚ) (x : Record) : hwpAngleSum θ x = θ * (x.count true) := by
  induction x with
  | nil => simp
  | cons b xs ih =>
      cases b with
      | false => rw [hwpAngleSum_cons_false, ih, count_cons_false]
      | true =>
          rw [hwpAngleSum_cons_true, ih, count_cons_true]
          push_cast
          ring

/-- The same sum over an index set: the leaf may be billed per wire rather than
per word, and the two agree. -/
theorem hwp_measured_sum_finset (θ : ℚ) (s : Finset ℕ) (x : ℕ → Bool) :
    (∑ j ∈ s, if x j then θ else 0) = θ * ((s.filter fun j => x j = true).card) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The rotations the leaf charges: exactly one `θ` per set bit. -/
theorem rotationAngles_hwpChain (t : ℕ) (θ : ℚ) (x : Record) :
    rotationAngles (hwpChain t θ x) = Multiset.replicate (x.count true) θ := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
      cases b with
      | false =>
          rw [hwpChain_cons_false]
          show rotationAngles LowGate.id + rotationAngles (hwpChain t θ xs) = _
          rw [ih, count_cons_false]
          show (0 : Multiset ℚ) + _ = _
          rw [zero_add]
      | true =>
          rw [hwpChain_cons_true]
          show rotationAngles (LowGate.Phase t θ) + rotationAngles (hwpChain t θ xs) = _
          rw [ih, count_cons_true, Multiset.replicate_succ]
          exact Multiset.singleton_add θ _

/-- The leaf is a chain of phases on one wire: no Toffoli. -/
theorem toffoliCount_hwpChain (m : NegationMethod) (t : ℕ) (θ : ℚ) (x : Record) :
    toffoliCount m (.unitary (hwpChain t θ x)) = 0 := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
      have ih' : (LowGate.resources (shorGateResourceModelFor m) (hwpChain t θ xs)).toffoli = 0 :=
        ih
      cases b with
      | false =>
          show (LowGate.resources (shorGateResourceModelFor m)
            (hwpChain t θ (false :: xs))).toffoli = 0
          rw [hwpChain_cons_false]
          show (GateResources.seq (LowGate.resources (shorGateResourceModelFor m) LowGate.id)
            (LowGate.resources (shorGateResourceModelFor m) (hwpChain t θ xs))).toffoli = 0
          simp [GateResources.seq, LowGate.resources, ih']
      | true =>
          show (LowGate.resources (shorGateResourceModelFor m)
            (hwpChain t θ (true :: xs))).toffoli = 0
          rw [hwpChain_cons_true]
          show (GateResources.seq
            (LowGate.resources (shorGateResourceModelFor m) (LowGate.Phase t θ))
            (LowGate.resources (shorGateResourceModelFor m) (hwpChain t θ xs))).toffoli = 0
          simp [GateResources.seq, LowGate.resources, ih']

section Semantics

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- On a basis state whose target bit is clear the leaf does nothing: a phase
gate is diagonal and the word only says how often it fires. -/
theorem evalL_hwpChain_ket_false (t : ℕ) (θ : ℚ) (x : Record) (b : qs.Basis)
    (hb : RegEncoding.bit t b = false) :
    LowerGateClass.evalL (hwpChain t θ x) (qs.ket b) = qs.ket b := by
  induction x with
  | nil => rw [hwpChain, LowerGateClass.evalL_id]
  | cons c xs ih =>
      cases c with
      | false =>
          rw [hwpChain_cons_false, LowerGateClass.evalL_seq, LowerGateClass.evalL_id, ih]
      | true =>
          rw [hwpChain_cons_true, LowerGateClass.evalL_seq, LowerGateClass.evalL_Phase_ket,
            if_neg (by simp [hb]), ih]

/-- **On a set target bit the leaf's chain is exactly one rotation of the
accumulated angle.** -/
theorem evalL_hwpChain_ket_true (t : ℕ) (θ : ℚ) (x : Record) (b : qs.Basis)
    (hb : RegEncoding.bit t b = true) :
    LowerGateClass.evalL (hwpChain t θ x) (qs.ket b)
      = Complex.exp (((Angle.toReal (hwpAngleSum θ x) : ℝ) : ℂ) * Complex.I) • qs.ket b := by
  induction x with
  | nil =>
      rw [hwpChain, LowerGateClass.evalL_id, hwpAngleSum_nil]
      simp
  | cons c xs ih =>
      cases c with
      | false =>
          rw [hwpChain_cons_false, LowerGateClass.evalL_seq, LowerGateClass.evalL_id, ih,
            hwpAngleSum_cons_false]
      | true =>
          have hcast : ((Angle.toReal (θ + hwpAngleSum θ xs) : ℝ) : ℂ) * Complex.I
              = ((Angle.toReal θ : ℝ) : ℂ) * Complex.I
                + ((Angle.toReal (hwpAngleSum θ xs) : ℝ) : ℂ) * Complex.I := by
            rw [Angle.toReal_add]
            push_cast
            ring
          rw [hwpChain_cons_true, LowerGateClass.evalL_seq, LowerGateClass.evalL_Phase_ket,
            if_pos hb, LowerGateClass.evalL_smul, ih, smul_smul, hwpAngleSum_cons_true, hcast,
            Complex.exp_add]

/-- The exact-angle corollary: the leaf's circuit is the single rotation
`Phase t (θ · |x|)`. -/
theorem evalL_hwpChain_ket_eq_phase (t : ℕ) (θ : ℚ) (x : Record) (b : qs.Basis) :
    LowerGateClass.evalL (hwpChain t θ x) (qs.ket b)
      = LowerGateClass.evalL (LowGate.Phase t (θ * (x.count true))) (qs.ket b) := by
  rw [LowerGateClass.evalL_Phase_ket]
  cases hb : RegEncoding.bit t b with
  | false =>
      rw [evalL_hwpChain_ket_false t θ x b hb]
      simp
  | true =>
      rw [evalL_hwpChain_ket_true t θ x b hb, hwp_measured_sum]
      simp

end Semantics

/-- The number of rotations the leaf charges is the Hamming weight, which is at
most the word length — charging the word length over-counts every word with a
clear bit (`hwp_weight_lt_length_witness`). -/
theorem hwp_card_rotations (t : ℕ) (θ : ℚ) (x : Record) :
    Multiset.card (rotationAngles (hwpChain t θ x)) = x.count true := by
  rw [rotationAngles_hwpChain, Multiset.card_replicate]

/-- The negative: a word with a clear bit has strictly fewer rotations than its
length, so the leaf must be billed by weight and not by width. -/
theorem hwp_weight_lt_length_witness :
    Multiset.card (rotationAngles (hwpChain 0 (1 / 8) [true, false, true]))
      < [true, false, true].length := by
  rw [hwp_card_rotations]
  decide

end ForShor.Lowering.Tree
