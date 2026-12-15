/-
VE-2 V5c, by hand. IF PR:34 (one lifetime), OB:122 (boundary allowance),
streamed_full:48–49,62 (one preparation, terminal inverse, retained register).
-/
import ForShor.Extensions.VE2.Proofs.Compose
import ForShor.Extensions.VE2.Proofs.Grad
import ForShor.Extensions.VE2.Proofs.GradQFT
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowLocality

/-!
# One catalyst lifetime, conditional on the measured body and H_syn

VE-P8 identifies the ideal prefix on a clean ket. VE-P12 charges the actual preparation
at index zero, followed by any number of measured steps. An inverse after the last
measurement has no effect on records. This is not an output cleanliness assertion.
-/

namespace Shor.VE2.Catalyst

open Shor Shor.VE2.Compose Shor.VE2.Grad

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsCore qs]
  [LowerGateClass qs] [MeasureClass qs]

/-- A record-independent low gate as one step of the measured program. -/
def step (L : LowGate) : MGateX := .ffLow fun _ => L

omit [GateSemanticsCore qs] [MeasureClass qs] in
theorem prep_isom (B : Reg) : (step (prepGrad B)).Isom qs := by
  have frag : ∀ j, sf_IsoFrag (sf_pre B j) := by
    intro j
    induction j with
    | zero => exact .id
    | succ j ih =>
      rw [sf_pre_succ]
      exact .seq ih (.seq (.h _) (.phase _ _))
  exact fun _ ψ => sf_norm_evalL_IsoFrag (frag B.width) ψ

private theorem step_init (L : LowGate) (ψ : qs.State) :
    (step L).eval (MState.init ψ) = MState.init (LowerGateClass.evalL L ψ) := by
  funext r
  by_cases hr : r = [] <;> simp [step, MState.init, hr]

theorem prep_init (B : Reg) (b : qs.Basis) (hclean : RegEncoding.toNat B b = 0) :
    (step (prepGrad B)).eval (MState.init (qs.ket b)) = MState.init (gradState B b) := by
  rw [step_init, Reference.ve_p8_prep qs B b hclean]

omit [RegEncoding qs.Basis] [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs] in
private theorem init_dist (ψ φ : qs.State) :
    mnorm qs (MState.init ψ - MState.init φ) = ‖ψ - φ‖ := by
  have sub : MState.init ψ - MState.init φ = MState.init (qs := qs) (ψ - φ) := by
    funext r
    by_cases hr : r = [] <;> simp [MState.init, hr]
  rw [sub]
  have h := (MGate.hasSum_recordProb_init (qs := qs) (ψ - φ)).tsum_eq
  unfold recordProb at h
  rw [mnorm, h, Real.sqrt_sq (norm_nonneg _)]

/-- Only body obligations. The ideal prefixes start with the *exact* gradient,
never with a fresh preparation between uses. -/
structure BodyBound (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs]
    [LowerGateClass qs] [MeasureClass qs] (B : Reg) (b : qs.Basis)
    (ideal actual : List MGateX) (ε : ℕ → ℝ) : Prop where
  length_eq : ideal.length = actual.length
  ideal_isom : ∀ a ∈ ideal, a.Isom qs
  actual_isom : ∀ a ∈ actual, a.Isom qs
  error : ∀ k, k < ideal.length →
    let ψ := prefixState qs ideal (MState.init (gradState B b)) k
    mnorm qs ((actual.getD k (.unitary Gate.id)).eval ψ -
      (ideal.getD k (.unitary Gate.id)).eval ψ) ≤ ε k

variable {B : Reg} {b : qs.Basis} {ideal actual : List MGateX} {ε : ℕ → ℝ} {L : LowGate}

private theorem run_prep (hclean : RegEncoding.toNat B b = 0) (body : List MGateX) :
    runSteps qs (step (prepGrad B) :: body) (MState.init (qs.ket b)) =
      runSteps qs body (MState.init (gradState B b)) := by
  rw [runSteps, prep_init B b hclean]

/-- V5c before cleanup. The preparation's actual ket error occurs exactly once,
outside the sum, including for an empty body. -/
theorem prep_telescope (hclean : RegEncoding.toNat B b = 0) (hL : (step L).Isom qs)
    (body : BodyBound qs B b ideal actual ε) :
    mnorm qs (runSteps qs (step L :: actual) (MState.init (qs.ket b)) -
      runSteps qs ideal (MState.init (gradState B b))) ≤
      (∑ k ∈ Finset.range ideal.length, ε k) + ‖LowerGateClass.evalL L (qs.ket b) - gradState B b‖ := by
  let charge : ℕ → ℝ
    | 0 => ‖LowerGateClass.evalL L (qs.ket b) - gradState B b‖
    | k + 1 => ε k
  have hI : ∀ a ∈ step (prepGrad B) :: ideal, a.Isom qs :=
    List.forall_mem_cons.mpr ⟨prep_isom B, body.ideal_isom⟩
  have hA : ∀ a ∈ step L :: actual, a.Isom qs :=
    List.forall_mem_cons.mpr ⟨hL, body.actual_isom⟩
  have h := Reference.ve_p12_telescope qs (step (prepGrad B) :: ideal) (step L :: actual)
    charge (MState.init (qs.ket b))
    (congrArg Nat.succ body.length_eq) (MGate.hasSum_recordProb_init (qs := qs) (qs.ket b)).summable
    hI hA (by
      intro k hk
      cases k with
      | zero =>
        rw [List.getD_cons_zero, List.getD_cons_zero, sf_prefixState_zero, prep_init B b hclean]
        simp only [step_init, init_dist, charge, le_refl]
      | succ k =>
        rw [sf_getD_succ, sf_getD_succ, sf_prefixState_succ, prep_init B b hclean]
        exact body.error k (Nat.lt_of_succ_lt_succ hk))
  rw [run_prep hclean, List.length_cons, Finset.sum_range_succ'] at h
  exact h

/-- One preparation and one final inverse. No register is assumed clean at exit. -/
noncomputable def lifetime (L : LowGate) (body : List MGateX) (ψ : qs.State) : MState qs :=
  (step (LowGate.adj L)).eval (runSteps qs (step L :: body) (MState.init ψ))

/-- Terminal unpreparation is invisible on every record, even with residual entanglement. -/
theorem cleanup_records (hL : (step L).Isom qs) (ψ : MState qs) :
    recordProb ((step (LowGate.adj L)).eval ψ) = recordProb ψ := by
  funext r
  have h := hL r (LowerGateClass.evalL (LowGate.adj L) (ψ r))
  change ‖LowerGateClass.evalL L (LowerGateClass.evalL (LowGate.adj L) (ψ r))‖ = _ at h
  rw [Readout.evalL_apply_adj] at h
  exact congrArg (fun x : ℝ => x ^ 2) h.symm

/-- Selected31: `Ecat` is the *combined* prep/inverse allowance in `Budget.total_e_Hsyn`.
Only its coverage of the initial ket error is needed for records. `lawDist` is twice TV. -/
theorem lifetime_selected31 (cat : {R : Reg // R.width = 33})
    (hclean : RegEncoding.toNat cat.val b = 0) (hL : (step L).Isom qs)
    (body : BodyBound qs cat.val b ideal actual ε) {Ecat : ℝ}
    (H_syn_prep : ‖LowerGateClass.evalL L (qs.ket b) -
      LowerGateClass.evalL (prepGrad cat.val) (qs.ket b)‖ ≤ Ecat)
    (H_syn_catalyst : Ecat ≤ 8.6e-12) :
    lawDist qs (lifetime L actual (qs.ket b)) (lifetime (prepGrad cat.val) ideal (qs.ket b)) / 2 ≤
      (∑ k ∈ Finset.range ideal.length, ε k) + 8.6e-12 := by
  have h0 : HasSum (recordProb (MState.init (qs.ket b))) 1 := by
    simpa [ket_norm_one] using MGate.hasSum_recordProb_init (qs := qs) (qs.ket b)
  have hA := sf_hasSum_runSteps qs (step L :: actual)
    (List.forall_mem_cons.mpr ⟨hL, body.actual_isom⟩) h0
  have hI := sf_hasSum_runSteps qs ideal body.ideal_isom
    (hasSum_recordProb_eval _ (prep_isom cat.val) h0)
  rw [prep_init cat.val b hclean] at hI
  have hdist := Reference.ve_p12_lawdist qs _ _ hA hI
  have htel := prep_telescope hclean hL body
  rw [Reference.ve_p8_prep qs cat.val b hclean] at H_syn_prep
  unfold lifetime lawDist
  rw [cleanup_records hL, cleanup_records (prep_isom cat.val), run_prep hclean]
  unfold lawDist at hdist
  linarith only [hdist, htel, H_syn_prep, H_syn_catalyst]

end Shor.VE2.Catalyst
