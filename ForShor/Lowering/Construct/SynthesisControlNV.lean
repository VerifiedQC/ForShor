import ForShor.Lowering.Construct.SynthesisSites
import ForShor.Lowering.Tree.NonVacuity

/-!
# Rotation synthesis: a controlled global phase is relative

A synthesised word meets the certifier's bound only up to a global phase
(`Tree.OpNormErrUpToPhase`). That is sound for an UNCONTROLLED gate, where the phase cancels in
every outcome probability, and it is the bound each word of a controlled site carries. It is
unsound for the controlled gate: a phase that is global for the word is the phase of the
`c = 1` branch only once the word sits under a control `c`.

`Tree.phaseWord_upToPhase` shows the uncontrolled word `X P X P` is the identity up to phase.
`controlled_globalPhase_not_upToPhase` shows its controlled form — a phase `P(a)` on the control
wire — is NOT the identity up to phase, so no up-to-phase bound may be put on a controlled site as
a whole.
-/

namespace ForShor.Lowering.Construct.Synthesis

open Shor ForShor.Lowering.Tree ForShor.Lowering.Construct.DirtyToffoli

/-- **Negative control.** Putting the global phase `e^{iπ/8}` of a word under a control turns it
into a phase on the control wire, which is not the identity even up to a global phase. -/
theorem controlled_globalPhase_not_upToPhase :
    ¬ OpNormErrUpToPhase Model.qs 0 (LowGate.Phase 0 (1 / 8)) LowGate.id := by
  rintro ⟨z, hz, h⟩
  have hk : ∀ b : Model.qs.Basis, (Model.qs.ket b) ≠ 0 := fun b e => by
    have := ket_norm_one Model.qs b
    rw [e] at this
    simp at this
  set b1 : Model.qs.Basis := wset 0 true RegEncoding.zero with hb1
  have h0 := h (Model.qs.ket RegEncoding.zero)
  have h1 := h (Model.qs.ket b1)
  have hbit0 : RegEncoding.bit 0 (RegEncoding.zero : Model.qs.Basis) = false := by
    exact RegEncoding.bit_zero _
  have hbit1 : RegEncoding.bit 0 b1 = true := by
    rw [hb1, bit_wset_self]
  rw [LowerGateClass.evalL_Phase_ket, ite_eq_right (by simp [hbit0]), LowerGateClass.evalL_id] at h0
  rw [LowerGateClass.evalL_Phase_ket, ite_eq_left hbit1, LowerGateClass.evalL_id] at h1
  have hz1 : z = 1 := by
    have h0' : ‖Model.qs.ket RegEncoding.zero - z • Model.qs.ket RegEncoding.zero‖ = 0 := by
      have := norm_nonneg (Model.qs.ket RegEncoding.zero - z • Model.qs.ket RegEncoding.zero)
      push_cast at h0
      linarith
    rw [norm_eq_zero] at h0'
    have h2 : (1 - z) • Model.qs.ket RegEncoding.zero = 0 := by rw [sub_smul, one_smul]; exact h0'
    rcases smul_eq_zero.mp h2 with e | e
    · exact (sub_eq_zero.mp e).symm
    · exact absurd e (hk _)
  have hp : om (1 / 8) = z := by
    have h1' : ‖om (1 / 8) • Model.qs.ket b1 - z • Model.qs.ket b1‖ = 0 := by
      have := norm_nonneg (om (1 / 8) • Model.qs.ket b1 - z • Model.qs.ket b1)
      have e : Complex.exp (((Angle.toReal (1 / 8) : ℝ) : ℂ) * Complex.I) = om (1 / 8) := rfl
      rw [e] at h1
      push_cast at h1
      linarith
    rw [norm_eq_zero] at h1'
    have h2 : (om (1 / 8) - z) • Model.qs.ket b1 = 0 := by rw [sub_smul]; exact h1'
    rcases smul_eq_zero.mp h2 with e | e
    · exact sub_eq_zero.mp e
    · exact absurd e (hk _)
  rw [hz1] at hp
  unfold om at hp
  rw [Complex.exp_eq_one_iff] at hp
  obtain ⟨n, hn⟩ := hp
  have hre : (Angle.toReal (1 / 8) : ℝ) = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa [Complex.mul_im, Complex.ofReal_im, Complex.I_im, mul_comm, mul_left_comm,
      mul_assoc] using this
  unfold Angle.toReal at hre
  have hpi := Real.pi_pos
  have h8 : ((1 / 8 : ℚ) : ℝ) = 2 * n := by
    field_simp at hre ⊢
    nlinarith [hre]
  have hq : ((1 / 8 : ℚ) : ℝ) = (1 / 8 : ℝ) := by norm_num
  rw [hq] at h8
  have h16 : (16 : ℝ) * n = 1 := by linarith
  have h16' : (16 : ℤ) * n = 1 := by exact_mod_cast h16
  omega

end ForShor.Lowering.Construct.Synthesis
