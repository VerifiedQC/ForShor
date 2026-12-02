import Hybrid.ScaledFourier

namespace Hybrid

open Shor ArithmeticAQFT
open scoped BigOperators

/-- Low word after multiplication by a signed integer. -/
def splitRemainder (width : ℕ) (a : ℤ) (x : ℕ) : ℕ :=
  ((a * (x : ℤ)) % (width : ℤ)).toNat

/-- The corresponding Euclidean quotient, including negative numerators. -/
def splitQuotient (width : ℕ) (a : ℤ) (x : ℕ) : ℤ :=
  (a * (x : ℤ)) / (width : ℤ)

theorem splitRemainder_lt {m : ℕ} (hm : 0 < m) (a : ℤ) (x : ℕ) :
    splitRemainder m a x < m := by
  have hlt := Int.emod_lt_of_pos (a * (x : ℤ)) (by exact_mod_cast hm : 0 < (m : ℤ))
  unfold splitRemainder
  omega

theorem quotient_turns {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (a : ℤ) (x y : ℕ) :
    (a : ℚ) * x * y / (A * B) - (splitRemainder A a x : ℚ) * y / (A * B) =
      (splitQuotient A a x : ℚ) * y / B := by
  have hAm : (A : ℤ) ≠ 0 := by positivity
  have hdiv := Int.mul_ediv_add_emod (a * (x : ℤ)) (A : ℤ)
  have hrem : (splitRemainder A a x : ℤ) = (a * (x : ℤ)) % (A : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hAm)
  have he : (A : ℚ) * (splitQuotient A a x : ℚ) + (splitRemainder A a x : ℚ) =
      (a : ℚ) * x := by
    exact_mod_cast (show (A : ℤ) * splitQuotient A a x + (splitRemainder A a x : ℤ) =
      a * (x : ℤ) by rw [splitQuotient, hrem]; exact hdiv)
  have ha : (A : ℚ) ≠ 0 := by positivity
  have hb : (B : ℚ) ≠ 0 := by positivity
  calc
    _ = (((a : ℚ) * x) - splitRemainder A a x) * y / (A * B) := by ring
    _ = _ := by rw [← he]; ring_nf; field_simp

/-- LowGate skeleton inside the Fourier region. The two separately priced
diagonals surround a low-word basis permutation. -/
def splitActions (F first lowMul second : LowGate) : LowGate :=
  F ;; first ;; lowMul ;; second ;; F.adj

/-- On each Fourier component the low-word permutation leaves the high
frequency intact. Cancellation of the remainder turns then leaves exactly
the signed Euclidean quotient as an integer translation of the high word. -/
theorem splitActions_shifted_basis
    (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (x z : Reg) (a extra : ℤ) (F first lowMul second : LowGate) (b : qs.Basis)
    (_hdis : Shor.Disjoint x z)
    (entry : LowerGateClass.evalL (qs := qs) F (qs.ket b) =
      fourierKet qs z (RegEncoding.toNat z b : ℤ) b)
    (hfirst : ∀ y : Fin (ASize z),
      LowerGateClass.evalL (qs := qs) first (qs.ket (RegEncoding.writeNat z y.val b)) =
        turnPhase ((extra : ℚ) * y.val / ASize z +
          (a : ℚ) * RegEncoding.toNat x b * y.val / (ASize x * ASize z)) •
          qs.ket (RegEncoding.writeNat z y.val b))
    (hMul : ∀ y : Fin (ASize z),
      LowerGateClass.evalL (qs := qs) lowMul (qs.ket (RegEncoding.writeNat z y.val b)) =
        qs.ket (RegEncoding.writeNat z y.val
          (RegEncoding.writeNat x (splitRemainder (ASize x) a (RegEncoding.toNat x b)) b)))
    (hsecond : ∀ y : Fin (ASize z),
      let lo := splitRemainder (ASize x) a (RegEncoding.toNat x b)
      let b' := RegEncoding.writeNat x lo b
      LowerGateClass.evalL (qs := qs) second (qs.ket (RegEncoding.writeNat z y.val b')) =
        turnPhase (-(lo : ℚ) * y.val / (ASize x * ASize z)) •
          qs.ket (RegEncoding.writeNat z y.val b'))
    (exit : ∀ k < ASize z,
      let b' := RegEncoding.writeNat x (splitRemainder (ASize x) a (RegEncoding.toNat x b)) b
      LowerGateClass.evalL (qs := qs) F (qs.ket (RegEncoding.writeNat z k b')) =
        fourierKet qs z (k : ℤ) (RegEncoding.writeNat z k b')) :
    LowerGateClass.evalL (qs := qs) (splitActions F first lowMul second) (qs.ket b) =
      qs.ket (RegEncoding.writeNat z
        (translatedLabel z (RegEncoding.toNat z b : ℤ)
          (splitQuotient (ASize x) a (RegEncoding.toNat x b) + extra))
        (RegEncoding.writeNat x (splitRemainder (ASize x) a (RegEncoding.toNat x b)) b)) := by
  let lo := splitRemainder (ASize x) a (RegEncoding.toNat x b)
  let b' := RegEncoding.writeNat x lo b
  let q := splitQuotient (ASize x) a (RegEncoding.toNat x b) + extra
  let v : ℤ := (RegEncoding.toNat z b : ℤ)
  let k := translatedLabel z v q
  have hk : (k : ℤ) = (v + q) % ASize z := by
    unfold k translatedLabel
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (show 0 < ASize z by simp [ASize]).ne'))
  have hex : LowerGateClass.evalL (qs := qs) F (qs.ket (RegEncoding.writeNat z k b')) =
      fourierKet qs z (v+q) b' := by
    rw [exit k (translatedLabel_lt z v q), fourierKet_write, hk, fourierKet_periodic]
  have hmiddle :
      LowerGateClass.evalL (qs := qs) (first ;; lowMul ;; second) (fourierKet qs z v b) =
        fourierKet qs z (v+q) b' := by
    unfold fourierKet
    simp only [LowerGateClass.evalL_seq, LowerGateClass.evalL_smul, evalLow_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    simp only [LowerGateClass.evalL_smul, hfirst y, hMul y, hsecond y, smul_smul]
    rw [← turnPhase_add, ← turnPhase_add]
    have h := quotient_turns (by simp [ASize] : 0 < ASize x) (by simp [ASize] : 0 < ASize z)
      a (RegEncoding.toNat x b) y.val
    have he :
        (v : ℚ) * y.val / ASize z +
          (((extra : ℚ) * y.val / ASize z + (a : ℚ) * RegEncoding.toNat x b * y.val / (ASize x * ASize z)) +
           -(lo : ℚ) * y.val / (ASize x * ASize z)) =
          ((v+q : ℤ) : ℚ) * y.val / ASize z := by
      change (a : ℚ) * RegEncoding.toNat x b * y.val / (ASize x * ASize z) -
        (lo : ℚ) * y.val / (ASize x * ASize z) =
        (splitQuotient (ASize x) a (RegEncoding.toNat x b) : ℚ) * y.val / ASize z at h
      calc
        _ = ((v : ℚ) + (extra : ℚ)) * y.val / ASize z +
          ((a : ℚ) * RegEncoding.toNat x b * y.val / (ASize x * ASize z) -
            (lo : ℚ) * y.val / (ASize x * ASize z)) := by ring
        _ = _ := by rw [h]; simp only [q, Int.cast_add]; ring
    rw [he]
  simp only [splitActions, LowerGateClass.evalL_seq]
  rw [entry]
  simp only [LowerGateClass.evalL_seq] at hmiddle
  rw [hmiddle, ← hex]
  exact LowerGateClass.evalL_adj_apply (qs := qs) F _

theorem splitActions_basis
    (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (x z : Reg) (a : ℤ) (F first lowMul second : LowGate) (b : qs.Basis)
    (hdis : Shor.Disjoint x z)
    (entry : LowerGateClass.evalL (qs := qs) F (qs.ket b) =
      fourierKet qs z (RegEncoding.toNat z b : ℤ) b)
    (hfirst : ∀ y : Fin (ASize z),
      LowerGateClass.evalL (qs := qs) first (qs.ket (RegEncoding.writeNat z y.val b)) =
        turnPhase ((a : ℚ) * RegEncoding.toNat x b * y.val / (ASize x * ASize z)) •
          qs.ket (RegEncoding.writeNat z y.val b))
    (hMul : ∀ y : Fin (ASize z),
      LowerGateClass.evalL (qs := qs) lowMul (qs.ket (RegEncoding.writeNat z y.val b)) =
        qs.ket (RegEncoding.writeNat z y.val
          (RegEncoding.writeNat x (splitRemainder (ASize x) a (RegEncoding.toNat x b)) b)))
    (hsecond : ∀ y : Fin (ASize z),
      let lo := splitRemainder (ASize x) a (RegEncoding.toNat x b)
      let b' := RegEncoding.writeNat x lo b
      LowerGateClass.evalL (qs := qs) second (qs.ket (RegEncoding.writeNat z y.val b')) =
        turnPhase (-(lo : ℚ) * y.val / (ASize x * ASize z)) •
          qs.ket (RegEncoding.writeNat z y.val b'))
    (exit : ∀ k < ASize z,
      let b' := RegEncoding.writeNat x (splitRemainder (ASize x) a (RegEncoding.toNat x b)) b
      LowerGateClass.evalL (qs := qs) F (qs.ket (RegEncoding.writeNat z k b')) =
        fourierKet qs z (k : ℤ) (RegEncoding.writeNat z k b')) :
    LowerGateClass.evalL (qs := qs) (splitActions F first lowMul second) (qs.ket b) =
      qs.ket (RegEncoding.writeNat z
        (translatedLabel z (RegEncoding.toNat z b : ℤ) (splitQuotient (ASize x) a (RegEncoding.toNat x b)))
        (RegEncoding.writeNat x (splitRemainder (ASize x) a (RegEncoding.toNat x b)) b)) := by
  simpa only [Int.add_zero] using
    (splitActions_shifted_basis qs x z a 0 F first lowMul second b hdis entry
      (by simpa using hfirst) hMul hsecond exit)

#print axioms quotient_turns
#print axioms splitActions_basis
#print axioms splitActions_shifted_basis

/-- The signed first coefficient is used on the combined denominator.
Reducing it modulo the low size would alter the quotient. The only
multiplication of a basis label comes from the two actual CT transforms. -/
def splitTransfer (middle : Middle) (a : ℤ) (x z : Reg) : LowGate :=
  splitActions (scaledCT middle 1 z)
    (middle x z (2 * (a : ℚ) / (ASize x * ASize z)))
    (fourierMul middle a x)
    (middle x z (-2 / (ASize x * ASize z)))

set_option maxHeartbeats 1500000 in
theorem splitTransfer_basis
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (middle : Middle) (code : qs.Basis → Prop) (hmiddle : MiddleExact qs code middle)
    (a : ℤ) (ha : Odd a) (x z : Reg) (hdis : Shor.Disjoint x z)
    (xstable : WriteStable x code) (zstable : WriteStable z code)
    (b : qs.Basis) (hb : code b) :
    LowerGateClass.evalL (qs := qs) (splitTransfer middle a x z) (qs.ket b) =
      qs.ket (RegEncoding.writeNat z
        (translatedLabel z (RegEncoding.toNat z b : ℤ) (splitQuotient (ASize x) a (RegEncoding.toNat x b)))
        (RegEncoding.writeNat x (splitRemainder (ASize x) a (RegEncoding.toNat x b)) b)) := by
  unfold splitTransfer
  apply splitActions_basis qs x z a _ _ _ _ b hdis
  · simpa only [one_mul] using scaledCT_basis qs middle code hmiddle 1 (by decide) z zstable b hb
  · intro y
    have hs := hmiddle x z hdis (2 * (a : ℚ) / (ASize x * ASize z))
      (RegEncoding.writeNat z y.val b) (zstable z (fun _ hp => hp) y.val b y.isLt hb)
    rw [RegEncoding.toNat_left_write_right _ _ hdis, RegEncoding.toNat_writeNat_of_lt _ _ _ y.isLt] at hs
    rw [hs]
    congr 2
    ring
  · intro y
    rw [fourierMul_basis qs middle code hmiddle a ha x xstable _
      (zstable z (fun _ hp => hp) y.val b y.isLt hb),
      RegEncoding.toNat_left_write_right _ _ hdis]
    exact congrArg qs.ket (RegEncoding.writeNat_comm_of_disjoint x z hdis _ _ _)
  · intro y
    dsimp only
    let lo := splitRemainder (ASize x) a (RegEncoding.toNat x b)
    let b' := RegEncoding.writeNat x lo b
    have hlo := splitRemainder_lt (show 0 < ASize x by simp [ASize]) a (RegEncoding.toNat x b)
    have hb' : code b' := xstable x (fun _ hp => hp) lo b hlo hb
    have hs := hmiddle x z hdis (-2 / (ASize x * ASize z))
      (RegEncoding.writeNat z y.val b') (zstable z (fun _ hp => hp) y.val b' y.isLt hb')
    rw [RegEncoding.toNat_left_write_right _ _ hdis, RegEncoding.toNat_writeNat_of_lt _ _ _ y.isLt,
      show RegEncoding.toNat x b' = lo from RegEncoding.toNat_writeNat_of_lt x lo b hlo] at hs
    change LowerGateClass.evalL (qs := qs) _ (qs.ket (RegEncoding.writeNat z y.val b')) = _
    rw [hs]
    congr 2
    ring
  · intro k hk
    dsimp only
    let lo := splitRemainder (ASize x) a (RegEncoding.toNat x b)
    let b' := RegEncoding.writeNat x lo b
    have hlo := splitRemainder_lt (show 0 < ASize x by simp [ASize]) a (RegEncoding.toNat x b)
    have hb' : code b' := xstable x (fun _ hp => hp) lo b hlo hb
    change LowerGateClass.evalL (qs := qs) _ (qs.ket (RegEncoding.writeNat z k b')) = _
    rw [scaledCT_basis qs middle code hmiddle 1 (by decide) z zstable _
      (zstable z (fun _ hp => hp) k b' hk hb'), one_mul, RegEncoding.toNat_writeNat_of_lt _ _ _ hk]

#print axioms splitTransfer_basis
/-- The high digit contributes its own exact product phase inside the
same accumulator Fourier region, with no extra transform pair. -/
def splitTransferRegion (middle : Middle) (a : ℤ) (x high z : Reg) : LowGate :=
  splitActions (scaledCT middle 1 z)
    (middle high z (2 * (a : ℚ) / ASize z) ;;
      middle x z (2 * (a : ℚ) / (ASize x * ASize z)))
    (fourierMul middle a x)
    (middle x z (-2 / (ASize x * ASize z)))

def splitTransferWithHigh (middle : Middle) (a : ℤ) (x high z : Reg) : LowGate :=
  if regSize high = 0 then splitTransfer middle a x z
  else splitTransferRegion middle a x high z

set_option maxHeartbeats 1500000 in
theorem splitTransfer_nonempty_high_basis
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (middle : Middle) (code : qs.Basis → Prop) (hmiddle : MiddleExact qs code middle)
    (a : ℤ) (ha : Odd a) (x high z : Reg) (hdis : Shor.Disjoint x z) (hdisHigh : Shor.Disjoint high z)
    (xstable : WriteStable x code) (zstable : WriteStable z code)
    (b : qs.Basis) (hb : code b) :
    LowerGateClass.evalL (qs := qs) (splitTransferRegion middle a x high z) (qs.ket b) =
      qs.ket (RegEncoding.writeNat z
        (translatedLabel z (RegEncoding.toNat z b : ℤ) (splitQuotient (ASize x) a (RegEncoding.toNat x b) + a * (RegEncoding.toNat high b : ℤ)))
        (RegEncoding.writeNat x (splitRemainder (ASize x) a (RegEncoding.toNat x b)) b)) := by
  unfold splitTransferRegion
  apply splitActions_shifted_basis qs x z a (a * (RegEncoding.toNat high b : ℤ)) _ _ _ _ b hdis
  · simpa only [one_mul] using scaledCT_basis qs middle code hmiddle 1 (by decide) z zstable b hb
  · intro y
    have hs := hmiddle x z hdis (2 * (a : ℚ) / (ASize x * ASize z))
      (RegEncoding.writeNat z y.val b) (zstable z (fun _ hp => hp) y.val b y.isLt hb)
    rw [RegEncoding.toNat_left_write_right _ _ hdis, RegEncoding.toNat_writeNat_of_lt _ _ _ y.isLt] at hs
    have hhigh := hmiddle high z hdisHigh (2 * (a : ℚ) / ASize z)
      (RegEncoding.writeNat z y.val b) (zstable z (fun _ hp => hp) y.val b y.isLt hb)
    rw [RegEncoding.toNat_left_write_right _ _ hdisHigh,
      RegEncoding.toNat_writeNat_of_lt _ _ _ y.isLt] at hhigh
    rw [LowerGateClass.evalL_seq, hhigh, LowerGateClass.evalL_smul, hs, smul_smul, ← turnPhase_add]
    congr 2
    push_cast
    ring
  · intro y
    rw [fourierMul_basis qs middle code hmiddle a ha x xstable _
      (zstable z (fun _ hp => hp) y.val b y.isLt hb),
      RegEncoding.toNat_left_write_right _ _ hdis]
    exact congrArg qs.ket (RegEncoding.writeNat_comm_of_disjoint x z hdis _ _ _)
  · intro y
    dsimp only
    let lo := splitRemainder (ASize x) a (RegEncoding.toNat x b)
    let b' := RegEncoding.writeNat x lo b
    have hlo := splitRemainder_lt (show 0 < ASize x by simp [ASize]) a (RegEncoding.toNat x b)
    have hb' : code b' := xstable x (fun _ hp => hp) lo b hlo hb
    have hs := hmiddle x z hdis (-2 / (ASize x * ASize z))
      (RegEncoding.writeNat z y.val b') (zstable z (fun _ hp => hp) y.val b' y.isLt hb')
    rw [RegEncoding.toNat_left_write_right _ _ hdis, RegEncoding.toNat_writeNat_of_lt _ _ _ y.isLt,
      show RegEncoding.toNat x b' = lo from RegEncoding.toNat_writeNat_of_lt x lo b hlo] at hs
    change LowerGateClass.evalL (qs := qs) _ (qs.ket (RegEncoding.writeNat z y.val b')) = _
    rw [hs]
    congr 2
    ring
  · intro k hk
    dsimp only
    let lo := splitRemainder (ASize x) a (RegEncoding.toNat x b)
    let b' := RegEncoding.writeNat x lo b
    have hlo := splitRemainder_lt (show 0 < ASize x by simp [ASize]) a (RegEncoding.toNat x b)
    have hb' : code b' := xstable x (fun _ hp => hp) lo b hlo hb
    change LowerGateClass.evalL (qs := qs) _ (qs.ket (RegEncoding.writeNat z k b')) = _
    rw [scaledCT_basis qs middle code hmiddle 1 (by decide) z zstable _
      (zstable z (fun _ hp => hp) k b' hk hb'), one_mul, RegEncoding.toNat_writeNat_of_lt _ _ _ hk]

set_option maxHeartbeats 1500000 in
theorem splitTransferWithHigh_basis
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (middle : Middle) (code : qs.Basis → Prop) (hmiddle : MiddleExact qs code middle)
    (a : ℤ) (ha : Odd a) (x high z : Reg) (hdis : Shor.Disjoint x z) (hdisHigh : Shor.Disjoint high z)
    (xstable : WriteStable x code) (zstable : WriteStable z code)
    (b : qs.Basis) (hb : code b) :
    LowerGateClass.evalL (qs := qs) (splitTransferWithHigh middle a x high z) (qs.ket b) =
      qs.ket (RegEncoding.writeNat z
        (translatedLabel z (RegEncoding.toNat z b : ℤ) (splitQuotient (ASize x) a (RegEncoding.toNat x b) + a * (RegEncoding.toNat high b : ℤ)))
        (RegEncoding.writeNat x (splitRemainder (ASize x) a (RegEncoding.toNat x b)) b)) := by
  unfold splitTransferWithHigh
  split
  · rename_i h0
    have hk := RegEncoding.toNat_lt_ASize high b
    have hread : RegEncoding.toNat high b = 0 := by
      simp [ASize, h0] at hk
      omega
    simp only [hread, Int.natCast_zero, mul_zero, Int.add_zero]
    exact splitTransfer_basis qs middle code hmiddle a ha x z hdis xstable zstable b hb
  · exact splitTransfer_nonempty_high_basis qs middle code hmiddle a ha x high z hdis hdisHigh
      xstable zstable b hb

#print axioms splitTransferWithHigh_basis

end Hybrid

