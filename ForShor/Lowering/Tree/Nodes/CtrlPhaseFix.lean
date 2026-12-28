import ForShor.Lowering.Tree

/-!
# The controlled load-free leaf's phase fix

A load-free leaf applies its phase word on the control-one branch up to the
constant factor `e^{-iπ/2} = -i`: the branch is correct as a state, but the
relative factor between the control-zero and the control-one branch is wrong,
so the *controlled* leaf is not the controlled target gate.

The fix is one `S = diag(1, i)` on the control wire. In this library a rotation
is `LowGate.Phase q a` with `a : Shor.Angle = ℚ` in units of `π`
(`Framework/AbstractMachine/Angle.lean`), so

* `S  = diag(1, i)   = Phase c (1/2)`,
* `S† = diag(1, -i)  = Phase c (-1/2)`,
* `T  = diag(1, e^{iπ/4}) = Phase c (1/4)`.

`sFix` below is `Phase c (1/2)`, and `evalL_sFix_ket_true` discharges that it
really is `diag(1, i)` in every `LowerGateClass` semantics, so the encoding is
checked and not assumed.

The fix is free: `S` is a Clifford phase, it names only the control wire, and it
is not a Toffoli, so it adds no Toffoli, no qubit, and no T under any pricing
environment that prices a Clifford angle at zero (`sFix_peak_eq`,
`sFix_toffoli`, `sFix_tExact`).

The negative is `s_adj_does_not_cancel`: `S†` leaves the factor `-1` on the
control-one branch, so the controlled form is still wrong.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- `S = diag(1, i)` on the wire `c`: a phase of `1/2` in units of `π`. -/
def sFix (c : ℕ) : LowGate := LowGate.Phase c (1 / 2)

/-- `S† = diag(1, -i)` on the wire `c`. -/
def sFixAdj (c : ℕ) : LowGate := LowGate.Phase c (-1 / 2)

section Semantics

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- `e^{iπ/2} = i`, in the library's angle encoding. -/
theorem exp_toReal_half : Complex.exp (((Angle.toReal (1 / 2 : Angle) : ℝ) : ℂ) * Complex.I)
    = Complex.I := by
  have h : ((Angle.toReal (1 / 2 : Angle) : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
    simp only [Angle.toReal]
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- `e^{-iπ/2} = -i`, in the library's angle encoding. -/
theorem exp_toReal_neg_half : Complex.exp (((Angle.toReal (-1 / 2 : Angle) : ℝ) : ℂ) * Complex.I)
    = -Complex.I := by
  have h : ((Angle.toReal (-1 / 2 : Angle) : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) := by
    simp only [Angle.toReal]
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [show ((-(Real.pi / 2) : ℝ)) = -(Real.pi / 2) from rfl, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- **`sFix` is `S = diag(1, i)`**: on a basis state whose `c` bit is set it
multiplies by `i`. -/
theorem evalL_sFix_ket_true (c : ℕ) (b : qs.Basis) (h : RegEncoding.bit c b = true) :
    LowerGateClass.evalL (sFix c) (qs.ket b) = Complex.I • qs.ket b := by
  rw [sFix, LowerGateClass.evalL_Phase_ket, if_pos h, exp_toReal_half]

/-- On a basis state whose `c` bit is clear, `S` does nothing. -/
theorem evalL_sFix_ket_false (c : ℕ) (b : qs.Basis) (h : RegEncoding.bit c b = false) :
    LowerGateClass.evalL (sFix c) (qs.ket b) = qs.ket b := by
  rw [sFix, LowerGateClass.evalL_Phase_ket, if_neg (by simp [h])]

/-- `sFixAdj` is `S† = diag(1, -i)`. -/
theorem evalL_sFixAdj_ket_true (c : ℕ) (b : qs.Basis) (h : RegEncoding.bit c b = true) :
    LowerGateClass.evalL (sFixAdj c) (qs.ket b) = (-Complex.I) • qs.ket b := by
  rw [sFixAdj, LowerGateClass.evalL_Phase_ket, if_pos h, exp_toReal_neg_half]

/-- The control-zero branch of the load-free leaf: the leaf and its target act
alike and act trivially there. -/
def CtrlZeroTrivial (c : ℕ) (gmi g : LowGate) (qs : QSemantics) [RegEncoding qs.Basis]
    [LowerGateClass qs] : Prop :=
  ∀ b : qs.Basis, RegEncoding.bit c b = false →
    LowerGateClass.evalL gmi (qs.ket b) = qs.ket b ∧
      LowerGateClass.evalL g (qs.ket b) = qs.ket b

/-- The control-one branch: the leaf `gmi` is the target `g` times `-i`, and `g`
keeps the branch (it sends a control-one basis ket to a multiple of a
control-one basis ket, which every phase-word leaf does). -/
def CtrlOneMinusI (c : ℕ) (gmi g : LowGate) (qs : QSemantics) [RegEncoding qs.Basis]
    [LowerGateClass qs] : Prop :=
  ∀ b : qs.Basis, RegEncoding.bit c b = true →
    ∃ (z : ℂ) (b' : qs.Basis), RegEncoding.bit c b' = true ∧
      LowerGateClass.evalL g (qs.ket b) = z • qs.ket b' ∧
      LowerGateClass.evalL gmi (qs.ket b) = (-Complex.I * z) • qs.ket b'

/-- **The load-free control fix.** If `gmi` is the controlled target `g` up to
the factor `e^{-iπ/2}` on the control-one branch, then `gmi` followed by
`S = diag(1, i)` on the control wire is exactly `g`. -/
theorem ctrl_minus_i_then_s_eq_ctrl (c : ℕ) (gmi g : LowGate)
    (hzero : CtrlZeroTrivial c gmi g qs) (hone : CtrlOneMinusI c gmi g qs) (b : qs.Basis) :
    LowerGateClass.evalL (gmi ;; sFix c) (qs.ket b) = LowerGateClass.evalL g (qs.ket b) := by
  rw [LowerGateClass.evalL_seq]
  cases hb : RegEncoding.bit c b with
  | false =>
      obtain ⟨hmi, hg⟩ := hzero b hb
      rw [hmi, evalL_sFix_ket_false c b hb, hg]
  | true =>
      obtain ⟨z, b', hb', hg, hmi⟩ := hone b hb
      rw [hmi, LowerGateClass.evalL_smul, evalL_sFix_ket_true c b' hb', hg, smul_smul]
      congr 1
      ring_nf
      rw [Complex.I_mul_I]
      ring

/-- **The negative: `S†` does not cancel `-i`.** Under the same hypotheses, the
leaf followed by `S†` is the target times `-1` on the control-one branch, so it
is not the controlled target. -/
theorem s_adj_does_not_cancel (c : ℕ) (gmi g : LowGate)
    (hone : CtrlOneMinusI c gmi g qs) (b : qs.Basis) (hb : RegEncoding.bit c b = true) :
    LowerGateClass.evalL (gmi ;; sFixAdj c) (qs.ket b)
      = (-1 : ℂ) • LowerGateClass.evalL g (qs.ket b) := by
  rw [LowerGateClass.evalL_seq]
  obtain ⟨z, b', hb', hg, hmi⟩ := hone b hb
  rw [hmi, LowerGateClass.evalL_smul, evalL_sFixAdj_ket_true c b' hb', hg, smul_smul, smul_smul]
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `S†` therefore differs from the controlled target wherever the target's
image is nonzero. -/
theorem s_adj_ne_ctrl (c : ℕ) (gmi g : LowGate) (hone : CtrlOneMinusI c gmi g qs)
    (b : qs.Basis) (hb : RegEncoding.bit c b = true)
    (hne : LowerGateClass.evalL g (qs.ket b) ≠ 0) :
    LowerGateClass.evalL (gmi ;; sFixAdj c) (qs.ket b) ≠ LowerGateClass.evalL g (qs.ket b) := by
  rw [s_adj_does_not_cancel c gmi g hone b hb]
  intro h
  apply hne
  have : ((-1 : ℂ) - 1) • LowerGateClass.evalL g (qs.ket b) = 0 := by
    rw [sub_smul, h, one_smul, sub_self]
  have h2 : ((-1 : ℂ) - 1) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp this).resolve_left h2

end Semantics

/-! ## The fix is free

`S` is a Clifford phase on a wire that is already live, so it adds no Toffoli,
no qubit, and (under any environment that prices a Clifford angle at zero) no T.
-/

/-- The fix is not a Toffoli. -/
@[simp] theorem sFix_toffoli (m : NegationMethod) (c : ℕ) :
    toffoliCount m (.unitary (sFix c)) = 0 := rfl

/-- The fix charges exactly one rotation, of angle `1/2`. -/
@[simp] theorem sFix_rotationAngles (c : ℕ) :
    rotationAnglesM (.unitary (sFix c)) = ({1 / 2} : Multiset ℚ) := rfl

/-- The exact T of the fix is the price of the Clifford angle `1/2`. -/
theorem sFix_tExact (E : CostEnv) (c : ℕ) :
    E.tOfToffoli * (toffoliCount E.negation (.unitary (sFix c)) : ℚ)
        + ((rotationAnglesM (.unitary (sFix c))).map E.tOfAngle).sum
      = E.tOfAngle (1 / 2) := by
  simp

/-- An environment that prices Clifford angles at zero charges the fix no T. -/
theorem sFix_tExact_zero (E : CostEnv) (c : ℕ) (hC : E.tOfAngle (1 / 2) = 0) :
    E.tOfToffoli * (toffoliCount E.negation (.unitary (sFix c)) : ℚ)
        + ((rotationAnglesM (.unitary (sFix c))).map E.tOfAngle).sum = 0 := by
  rw [sFix_tExact E c, hC]

/-- The fix adds no qubit: appended to a construction that leaves the control
wire live, the peak is unchanged. -/
theorem sFix_peak_eq (m : NegationMethod) (c : ℕ) (g : MLowGate) (L : Finset ℕ)
    (hc : c ∈ MLowGate.after g L) :
    MLowGate.peakQubitsFor m (.seq g (.unitary (sFix c))) L
      = MLowGate.peakQubitsFor m g L := by
  have hsub : LowGate.usedQubits (sFix c) ⊆ MLowGate.after g L := by
    intro x hx
    simp only [sFix, LowGate.usedQubits, Finset.mem_singleton] at hx
    exact hx ▸ hc
  have hstep : MLowGate.peakQubitsFor m (.unitary (sFix c)) (MLowGate.after g L)
      = (MLowGate.after g L).card := by
    show QubitCount.peak (QubitCount.scratchFor m) (sFix c) true (MLowGate.after g L) = _
    show ((MLowGate.after g L) ∪ LowGate.usedQubits (sFix c)).card
        + QubitCount.scratchFor m (sFix c) = _
    rw [Finset.union_eq_left.mpr hsub]
    rfl
  rw [peak_seq, hstep]
  exact max_eq_left (card_le_peak_pair m g L).2

/-- The fix leaves the live set alone. -/
theorem sFix_after (c : ℕ) (L : Finset ℕ) (hc : c ∈ L) :
    MLowGate.after (.unitary (sFix c)) L = L := by
  show QubitCount.after (sFix c) true L = L
  show L ∪ LowGate.usedQubits (sFix c) = L
  exact Finset.union_eq_left.mpr (by
    intro x hx
    simp only [sFix, LowGate.usedQubits, Finset.mem_singleton] at hx
    exact hx ▸ hc)

/-- The fix is measurement-free, so it is controllable and adjointable. -/
@[simp] theorem sFix_coherent (c : ℕ) : coherentM (.unitary (sFix c)) = true := rfl

/-- The qubit walk of the fix is well formed from any live set holding the
control wire. -/
theorem sFix_wfM (c : ℕ) (L : Finset ℕ) (hc : c ∈ L) : wfM (.unitary (sFix c)) L := by
  show LowGate.usedQubits (sFix c) ⊆ L
  intro x hx
  simp only [sFix, LowGate.usedQubits, Finset.mem_singleton] at hx
  exact hx ▸ hc

end ForShor.Lowering.Tree
