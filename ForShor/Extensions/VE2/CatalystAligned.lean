/- VE-2 V5c, by hand. Phase-insensitive version of CatalystLifetime for the
obstruction in VE-words/WordPrep.scalar_gap. The scalar ledger is not a ket bound. -/
import ForShor.Extensions.VE2.CatalystLifetime

namespace Shor.VE2.Catalyst

open Compose Grad

variable {qs : QSemantics} {z : ℂ}

/-- Common-phase case of `Readout.PhaseEquiv.recordProb_eq` at any state universe. -/
theorem recordProb_unit_smul (hz : ‖z‖ = 1) (ψ : MState qs) :
    recordProb (z • ψ) = recordProb ψ := by
  funext r
  simp only [recordProb, Pi.smul_apply, norm_smul, hz, one_mul]

variable [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs]

/-- Homogeneity for all five `MGateX` constructors, including record-controlled lows. -/
theorem eval_smul (P : MGateX) (z : ℂ) (ψ : MState qs) : P.eval (z • ψ) = z • P.eval ψ := by
  induction P generalizing ψ with
  | unitary g => exact funext fun r => qs.eval_smul g z (ψ r)
  | seq a b ha hb => rw [eval_seq, ha, hb, eval_seq]
  | measureReset q =>
    funext r
    simp only [MGateX.eval, Pi.smul_apply]
    split
    · exact (smul_zero z).symm
    · exact measureResetBranch_smul q _ z _
  | ffPhase q j => exact funext fun r => LowerGateClass.evalL_smul _ z (ψ r)
  | ffLow f => exact funext fun r => LowerGateClass.evalL_smul (f r) z (ψ r)

theorem runSteps_smul (l : List MGateX) (z : ℂ) (ψ : MState qs) :
    runSteps qs l (z • ψ) = z • runSteps qs l ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih => rw [runSteps, eval_smul, ih, runSteps]

/-- Equality on the entire record, without requiring isometry or unit input mass. -/
theorem runSteps_records (l : List MGateX) (hz : ‖z‖ = 1) (ψ : MState qs) :
    recordProb (runSteps qs l (z • ψ)) = recordProb (runSteps qs l ψ) := by
  rw [runSteps_smul, recordProb_unit_smul hz]

/-- Exact agreement up to phase on just the input suffices, including each
preparation's own terminal inverse and any common measured body. -/
theorem lifetime_records_of_phase {L P : LowGate} (hL : (step L).Isom qs) (hP : (step P).Isom qs)
    (body : List MGateX) (ψ : qs.State) (hz : ‖z‖ = 1)
    (heq : LowerGateClass.evalL L ψ = z • LowerGateClass.evalL P ψ) :
    recordProb (lifetime L body ψ) = recordProb (lifetime P body ψ) := by
  have h : (step L).eval (MState.init ψ) = z • (step P).eval (MState.init ψ) := by
    funext r
    by_cases hr : r = [] <;> simp [step, MState.init, hr, heq]
  unfold lifetime
  rw [cleanup_records hL, cleanup_records hP, runSteps, runSteps, h, runSteps_records body hz]

/-- Compare on the original ideal trajectory. Transport the aligned input difference
through the actual suffix; rephase both ends of the remaining body comparison. -/
theorem aligned_runSteps {ideal actual : List MGateX} {u v : MState qs}
    (hI : ∀ g ∈ ideal, g.Isom qs) (hA : ∀ g ∈ actual, g.Isom qs)
    (hu : HasSum (recordProb u) 1) (hv : HasSum (recordProb v) 1) (hz : ‖z‖ = 1) :
    lawDist qs (runSteps qs actual u) (runSteps qs ideal v) / 2 ≤
      mnorm qs (runSteps qs actual v - runSteps qs ideal v) + mnorm qs (u - z • v) := by
  have hvz : HasSum (recordProb (z • v)) 1 := by rwa [recordProb_unit_smul hz]
  have hx := sf_hasSum_runSteps qs actual hA hu
  have hy := sf_hasSum_runSteps qs ideal hI hvz
  have hw := sf_hasSum_runSteps qs actual hA hvz
  have hd := Reference.ve_p12_lawdist qs _ _ hx hy
  have hc := sf_contract_list qs actual hA u (z • v) (sf_mass_sub qs hu.summable hvz.summable)
  have ht := (sf_mass_add qs hc.1 (sf_mass_sub qs hw.summable hy.summable)).2
  rw [sub_add_sub_cancel, hc.2, runSteps_smul actual, runSteps_smul ideal,
    ← smul_sub] at ht
  have hn (ψ : MState qs) : mnorm qs (z • ψ) = mnorm qs ψ := by
    simp only [mnorm, Pi.smul_apply, norm_smul, hz, one_mul]
  rw [hn] at ht
  have hl : lawDist qs (runSteps qs actual u) (runSteps qs ideal (z • v)) =
      lawDist qs (runSteps qs actual u) (runSteps qs ideal v) := by
    unfold lawDist
    rw [runSteps_records ideal hz]
  rw [hl, runSteps_smul] at hd
  linarith only [hd, ht]

private theorem prep_distance (L P : LowGate) (ψ : qs.State) (z : ℂ) :
    mnorm qs ((step L).eval (MState.init ψ) - z • (step P).eval (MState.init ψ)) =
      ‖LowerGateClass.evalL L ψ - z • LowerGateClass.evalL P ψ‖ := by
  have h : (step L).eval (MState.init ψ) - z • (step P).eval (MState.init ψ) =
      MState.init (LowerGateClass.evalL L ψ - z • LowerGateClass.evalL P ψ) := by
    funext r
    by_cases hr : r = [] <;> simp [step, MState.init, hr]
  rw [h, mnorm]
  have hm := (MGate.hasSum_recordProb_init (qs := qs)
    (LowerGateClass.evalL L ψ - z • LowerGateClass.evalL P ψ)).tsum_eq
  unfold recordProb at hm
  rw [hm, Real.sqrt_sq (norm_nonneg _)]

/-- Selected31 with one phase witness for the prepared ket. The actual and ideal
programs in the conclusion are the original ones. No rephasing gate is needed. -/
theorem lifetime_selected31_aligned (cat : {R : Reg // R.width = 33})
    {b : qs.Basis} {L : LowGate} {ideal actual : List MGateX} {ε : ℕ → ℝ} {Ecat : ℝ}
    (hclean : RegEncoding.toNat cat.val b = 0) (hL : (step L).Isom qs)
    (body : BodyBound qs cat.val b ideal actual ε)
    (H_syn_aligned : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖LowerGateClass.evalL L (qs.ket b) -
      z • LowerGateClass.evalL (prepGrad cat.val) (qs.ket b)‖ ≤ Ecat)
    (H_syn_catalyst : Ecat ≤ 8.6e-12) :
    lawDist qs (lifetime L actual (qs.ket b)) (lifetime (prepGrad cat.val) ideal (qs.ket b)) / 2 ≤
      (∑ k ∈ Finset.range ideal.length, ε k) + 8.6e-12 := by
  obtain ⟨z, hz, hprep⟩ := H_syn_aligned
  have h0 : HasSum (recordProb (MState.init (qs.ket b))) 1 := by
    simpa [ket_norm_one] using MGate.hasSum_recordProb_init (qs := qs) (qs.ket b)
  have hu := hasSum_recordProb_eval _ hL h0
  have hv := hasSum_recordProb_eval _ (prep_isom cat.val) h0
  have h := aligned_runSteps body.ideal_isom body.actual_isom hu hv hz
  rw [prep_distance] at h
  refine le_trans ?_ (h.trans (add_le_add ?_ (hprep.trans H_syn_catalyst)))
  · unfold lifetime lawDist
    rw [cleanup_records hL, cleanup_records (prep_isom cat.val)]
    exact le_rfl
  · rw [prep_init cat.val b hclean] at hv ⊢
    exact Reference.ve_p12_telescope qs ideal actual ε _ body.length_eq hv.summable
      body.ideal_isom body.actual_isom body.error

end Shor.VE2.Catalyst
