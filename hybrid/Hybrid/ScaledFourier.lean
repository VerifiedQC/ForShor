import Hybrid.FourierTranslate
import ForShor.ShorVerification.Implementation.QFT.Proofs.Lowering.PlanSemantics

namespace Hybrid

open Shor ArithmeticAQFT
open scoped BigOperators

/-- The caller selects how each bilinear middle is lowered. Coefficients
are in ForShor's pi units. -/
abbrev Middle := Reg → Reg → Angle → LowGate

def scaledCT (middle : Middle) (a : ℤ) (r : Reg) : LowGate :=
  if h0 : regSize r = 0 then .id
  else if h1 : regSize r = 1 then .H (r.lowQubit (by omega))
  else
    scaledCT middle a (rightReg r) ;;
    middle (leftReg r) (rightReg r) (2 * (a : ℚ) / ASize r) ;;
    scaledCT middle a (leftReg r) ;;
    .RadixReverse r (regSize r / 2)
termination_by regSize r
decreasing_by
  · rw [regSize_rightReg]
    apply Nat.sub_lt (by omega)
    exact Nat.div_pos (by omega) (by decide)
  · rw [regSize_leftReg]
    exact Nat.div_lt_self (by omega) (by decide)

/-- The exact middle can use any physical implementation meeting this
diagonal law on the admitted code. It also restores the whole basis state. -/
def MiddleExact (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (code : qs.Basis → Prop) (middle : Middle) : Prop :=
  ∀ (x z : Reg) (_h : Shor.Disjoint x z) (θ : Angle) (b : qs.Basis), code b →
    LowerGateClass.evalL (qs := qs) (middle x z θ) (qs.ket b) =
      turnPhase (θ / 2 * RegEncoding.toNat x b * RegEncoding.toNat z b) • qs.ket b

/-- The code may constrain reserves but is stable under bounded writes on
subviews of the root transform. -/
def WriteStable {B : Type*} [RegEncoding B] (root : Reg) (code : B → Prop) : Prop :=
  ∀ (r : Reg), r.qubits ⊆ root.qubits → ∀ (n : ℕ) (b : B), n < ASize r →
    code b → code (RegEncoding.writeNat r n b)

private theorem left_sub (r : Reg) : (leftReg r).qubits ⊆ r.qubits :=
  fun _ h => List.mem_of_mem_take h

private theorem right_sub (r : Reg) : (rightReg r).qubits ⊆ r.qubits :=
  fun _ h => List.mem_of_mem_drop h

private theorem splitDisjoint (r : Reg) : Shor.Disjoint (leftReg r) (rightReg r) := by
  exact List.disjoint_take_drop r.nodup (le_refl (halfSplitPoint r).1)

theorem scaledTwiddle (a : ℤ) (A B j k u v : ℕ) (hA : 0 < A) (hB : 0 < B) :
    turnPhase ((a : ℚ) * k * u / B) *
      turnPhase ((a : ℚ) * j * u / (A * B)) *
      turnPhase ((a : ℚ) * j * v / A) =
    turnPhase ((a : ℚ) * (j + (A : ℚ) * k) * (u + (B : ℚ) * v) / (A * B)) := by
  have hAn : (A : ℚ) ≠ 0 := by positivity
  have hBn : (B : ℚ) ≠ 0 := by positivity
  have hphase :
      (a : ℚ) * (j + (A : ℚ) * k) * (u + (B : ℚ) * v) / (A * B) =
        (a : ℚ) * k * u / B + (a : ℚ) * j * u / (A * B) +
          (a : ℚ) * j * v / A + ((a * (k : ℤ) * (v : ℤ) : ℤ) : ℚ) := by
    push_cast
    field_simp
    ring
  rw [hphase, turnPhase_add, turnPhase_integer, mul_one, turnPhase_add, turnPhase_add]

private theorem one_label (qs : QSemantics) [RegEncoding qs.Basis]
    (a : ℤ) (ha : Odd a) (r : Reg) (h : regSize r = 1) (b : qs.Basis) :
    fourierKet qs r (a * (RegEncoding.toNat r b : ℤ)) b =
      fourierKet qs r (RegEncoding.toNat r b : ℤ) b := by
  have hM : ASize r = 2 := by simp [ASize, h]
  have hmod : (a * (RegEncoding.toNat r b : ℤ)) % ASize r =
      (RegEncoding.toNat r b : ℤ) % ASize r := by
    simp only [hM, Nat.cast_ofNat]
    obtain ⟨z, hz⟩ := ha
    rw [hz]
    have hExpand : (2 * z + 1) * (RegEncoding.toNat r b : ℤ) =
        (RegEncoding.toNat r b : ℤ) + (z * (RegEncoding.toNat r b : ℤ)) * 2 := by ring
    rw [hExpand]
    exact Int.add_mul_emod_self_right _ _ _
  rw [← fourierKet_periodic qs r _ b, hmod, fourierKet_periodic]

private theorem zero_label (qs : QSemantics) [RegEncoding qs.Basis]
    (a : ℤ) (r : Reg) (h : regSize r = 0) (b : qs.Basis) :
    fourierKet qs r (a * (RegEncoding.toNat r b : ℤ)) b =
      fourierKet qs r (RegEncoding.toNat r b : ℤ) b := by
  have hz := RegEncoding.toNat_lt_ASize r b
  have hM : ASize r = 1 := by simp [ASize, h]
  rw [hM] at hz
  have hx : RegEncoding.toNat r b = 0 := by omega
  simp [hx]

#print axioms scaledTwiddle

private theorem radix_write (qs : QSemantics)
    [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (r : Reg) (b : qs.Basis) (u : Fin (ASize (rightReg r))) (v : Fin (ASize (leftReg r))) :
    LowerGateClass.evalL (qs := qs) (.RadixReverse r (regSize r / 2))
      (qs.ket (RegEncoding.writeNat (leftReg r) v.val
        (RegEncoding.writeNat (rightReg r) u.val b))) =
    qs.ket (RegEncoding.writeNat r (ASize (rightReg r) * v.val + u.val) b) := by
  rw [LowerGateClass.evalL_radixReverse_ket_total, ← RadixReverseSemantics.eval_RadixReverse_ket_total]
  have h := RadixReverseSemantics.eval_RadixReverse_ket (qs := qs) r (regSize r / 2)
    (halfSplitPoint r).2 b v.val u.val v.isLt u.isLt
  simpa [leftReg, rightReg, halfSplitPoint, radixReverseIndex, Nat.mul_comm, Nat.add_comm] using h

set_option maxHeartbeats 1800000 in
private theorem splitStep
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (r : Reg) (a : ℤ) (R middle L : LowGate) (b : qs.Basis)
    (hR : LowerGateClass.evalL (qs := qs) R (qs.ket b) =
      fourierKet qs (rightReg r) (a * (RegEncoding.toNat (rightReg r) b : ℤ)) b)
    (hM : ∀ u : Fin (ASize (rightReg r)),
      let b' := RegEncoding.writeNat (rightReg r) u.val b
      LowerGateClass.evalL (qs := qs) middle (qs.ket b') =
        turnPhase ((a : ℚ) * RegEncoding.toNat (leftReg r) b * u.val / ASize r) • qs.ket b')
    (hL : ∀ u : Fin (ASize (rightReg r)),
      let b' := RegEncoding.writeNat (rightReg r) u.val b
      LowerGateClass.evalL (qs := qs) L (qs.ket b') =
        fourierKet qs (leftReg r) (a * (RegEncoding.toNat (leftReg r) b : ℤ)) b') :
    LowerGateClass.evalL (qs := qs) (R ;; middle ;; L ;; .RadixReverse r (regSize r / 2))
      (qs.ket b) = fourierKet qs r (a * (RegEncoding.toNat r b : ℤ)) b := by
  let A := ASize (leftReg r)
  let B := ASize (rightReg r)
  have hAB : A * B = ASize r := Asize_eq_lr r (regSize r / 2) (halfSplitPoint r).2
  have hA : 0 < A := by simp [A, ASize]
  have hB : 0 < B := by simp [B, ASize]
  have hread : RegEncoding.toNat r b =
      RegEncoding.toNat (leftReg r) b + A * RegEncoding.toNat (rightReg r) b := by
    exact RegEncoding.toNat_split r (halfSplitPoint r) b
  have hnorm : ((1 / Real.sqrt (ASize r : ℝ) : ℂ)) =
      ((1 / Real.sqrt (A : ℝ) : ℂ)) * ((1 / Real.sqrt (B : ℝ) : ℂ)) := by
    simpa [A, B, ASize, regSize_leftReg, regSize_rightReg] using
      qft_norm_split (regSize r) (regSize r / 2) (halfSplitPoint r).2
  let f := fun i : ℕ =>
    turnPhase (((a * (RegEncoding.toNat r b : ℤ) : ℤ) : ℚ) * i / ASize r) •
      qs.ket (RegEncoding.writeNat r i b)
  have hsum : (∑ u : Fin B, ∑ v : Fin A, f (B*v.val+u.val)) = ∑ y : Fin (ASize r), f y.val := by
    rw [radix_reverse_reindex_sum A B hB f]
    rw [hAB]
  have htarget : fourierKet qs r (a * (RegEncoding.toNat r b : ℤ)) b =
      (((1 / Real.sqrt (A : ℝ) : ℂ)) * ((1 / Real.sqrt (B : ℝ) : ℂ))) •
        ∑ u : Fin B, ∑ v : Fin A, f (B*v.val+u.val) := by
    rw [hsum, ← hnorm]
    rfl
  rw [htarget]
  simp only [LowerGateClass.evalL_seq, hR, fourierKet, LowerGateClass.evalL_smul,
    evalLow_sum, hM, hL, radix_write]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  simp only [smul_smul, f]
  congr 1
  rw [show (ASize r : ℚ) = (A : ℚ) * B by exact_mod_cast hAB.symm]
  have h := scaledTwiddle a A B (RegEncoding.toNat (leftReg r) b)
      (RegEncoding.toNat (rightReg r) b) u.val v.val hA hB
  push_cast at h ⊢
  rw [hread]
  push_cast
  simp only [A, B] at h ⊢
  have htw := h
  ring_nf at htw ⊢
  rw [← htw]
  ring

/- The recursively emitted CT circuit realizes the full scaled DFT kernel.
Oddness is needed at the Hadamard leaves. All nontrivial scaling enters via
the actual bilinear middle resolver. -/
set_option maxHeartbeats 1500000 in
theorem scaledCT_basis
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (middle : Middle) (code : qs.Basis → Prop) (hmiddle : MiddleExact qs code middle)
    (a : ℤ) (ha : Odd a) (r : Reg) (stable : WriteStable r code)
    (b : qs.Basis) (hb : code b) :
    LowerGateClass.evalL (qs := qs) (scaledCT middle a r) (qs.ket b) =
      fourierKet qs r (a * (RegEncoding.toNat r b : ℤ)) b := by
  rw [scaledCT]
  split
  · rename_i h0
    rw [LowerGateClass.evalL_id, zero_label qs a r h0 b, ← qft_ket qs r b]
    exact (QFTSemantics.eval_QFT_size0_ket (r := ExtReg.ofReg r) (b := b) h0).symm
  split
  · rename_i h1
    rw [one_label qs a ha r h1 b, ← qft_ket qs r b,
      QFTSemantics.eval_QFT_size1_ket (r := ExtReg.ofReg r) (b := b) h1,
      LowerGateClass.evalL_H_ket, HadamardSemantics.eval_H_ket]; rfl
  next hn0 hn1 =>
    apply splitStep qs r a _ _ _ b
    · exact scaledCT_basis qs middle code hmiddle a ha (rightReg r)
        (fun r' hs => stable r' (fun _ h => right_sub r (hs h))) b hb
    · intro u
      dsimp only
      have hr := hmiddle (leftReg r) (rightReg r) (splitDisjoint r)
        (2 * (a : ℚ) / ASize r) (RegEncoding.writeNat (rightReg r) u.val b)
        (stable _ (right_sub r) _ _ u.isLt hb)
      rw [RegEncoding.toNat_left_write_right _ _ (splitDisjoint r) b u.val,
        RegEncoding.toNat_writeNat_of_lt _ _ _ u.isLt] at hr
      rw [hr]
      congr 2
      ring
    · intro u
      dsimp only
      rw [← RegEncoding.toNat_left_write_right _ _ (splitDisjoint r) b u.val]
      exact scaledCT_basis qs middle code hmiddle a ha (leftReg r)
        (fun r' hs => stable r' (fun _ h => left_sub r (hs h))) _ (stable _ (right_sub r) _ _ u.isLt hb)
termination_by regSize r
decreasing_by
  · rw [regSize_rightReg]
    apply Nat.sub_lt (by omega)
    exact Nat.div_pos (by omega) (by decide)
  · rw [regSize_leftReg]
    exact Nat.div_lt_self (by omega) (by decide)

#print axioms scaledCT_basis
def fourierMul (middle : Middle) (a : ℤ) (r : Reg) : LowGate :=
  scaledCT middle a r ;; (scaledCT middle 1 r).adj

theorem fourierMul_basis
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (middle : Middle) (code : qs.Basis → Prop) (hmiddle : MiddleExact qs code middle)
    (a : ℤ) (ha : Odd a) (r : Reg) (stable : WriteStable r code)
    (b : qs.Basis) (hb : code b) :
    LowerGateClass.evalL (qs := qs) (fourierMul middle a r) (qs.ket b) =
      qs.ket (RegEncoding.writeNat r ((a * (RegEncoding.toNat r b : ℤ)) % ASize r).toNat b) := by
  let x := a * (RegEncoding.toNat r b : ℤ)
  let k := (x % (ASize r : ℤ)).toNat
  have hpos : 0 < (ASize r : ℤ) := by
    exact_mod_cast (show 0 < ASize r by simp [ASize])
  have hcast : (k : ℤ) = x % ASize r := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hk : k < ASize r := by
    have h := Int.emod_lt_of_pos x hpos
    omega
  have he := scaledCT_basis qs middle code hmiddle 1 (by decide) r stable
    (RegEncoding.writeNat r k b) (stable r (fun _ h => h) k b hk hb)
  rw [one_mul, RegEncoding.toNat_writeNat_of_lt r k b hk, fourierKet_write, hcast,
    fourierKet_periodic] at he
  simp only [fourierMul, LowerGateClass.evalL_seq]
  rw [scaledCT_basis qs middle code hmiddle a ha r stable b hb, ← he]
  exact LowerGateClass.evalL_adj_apply (qs := qs) _ _

#print axioms fourierMul_basis
/- Exact signed product translation on an arbitrary accumulator. The
source and accumulator views are separate operands of the bilinear middle. -/
def scaledTranslation (middle : Middle) (a : ℤ) (source accum : Reg) : LowGate :=
  fourierTranslate (scaledCT middle 1 accum)
    (middle source accum (2 * (a : ℚ) / ASize accum))

set_option maxHeartbeats 1000000 in
theorem scaledTranslation_basis
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (middle : Middle) (code : qs.Basis → Prop) (hmiddle : MiddleExact qs code middle)
    (a : ℤ) (source accum : Reg) (hdis : Shor.Disjoint source accum)
    (stable : WriteStable accum code) (b : qs.Basis) (hb : code b) :
    LowerGateClass.evalL (qs := qs) (scaledTranslation middle a source accum) (qs.ket b) =
      qs.ket (RegEncoding.writeNat accum
        (translatedLabel accum (RegEncoding.toNat accum b : ℤ)
          (a * (RegEncoding.toNat source b : ℤ))) b) := by
  unfold scaledTranslation
  apply fourierTranslate_basis qs accum _ _ _ b
  · simpa only [one_mul] using scaledCT_basis qs middle code hmiddle 1 (by decide) accum stable b hb
  · intro y
    have hs := hmiddle source accum hdis (2 * (a : ℚ) / ASize accum)
      (RegEncoding.writeNat accum y.val b) (stable accum (fun _ h => h) y.val b y.isLt hb)
    rw [RegEncoding.toNat_left_write_right _ _ hdis, RegEncoding.toNat_writeNat_of_lt _ _ _ y.isLt] at hs
    rw [hs]
    congr 2
    push_cast
    ring
  · intro z hz
    rw [scaledCT_basis qs middle code hmiddle 1 (by decide) accum stable _
      (stable accum (fun _ h => h) z b hz hb), one_mul, RegEncoding.toNat_writeNat_of_lt _ _ _ hz]

#print axioms scaledTranslation_basis
end Hybrid

