/- VE-2 V5c / Q1. Replace preparation at the entrance to the raw measured
native circuit, before projecting any auxiliary outcomes. -/
import ForShor.Extensions.VE2.NativeIsometry
import ForShor.Extensions.VE2.CatalystAligned
import ForShor.Extensions.VE2.WordNative
import ForShor.Extensions.VE2.WordPrep
import ForShor.Extensions.VE2.WordFeedback

namespace Shor.VE2.Native

open Words GradQFT Compose

/-- `NWindow.toX` with the negative classical readout rotations replayed as IF pulses.
The native measurement slots, arithmetic and QFTs are those of the counted window. -/
def NWindow.pulseX (w : NWindow) : MLowGateX := .seq w.bodyX (replay w.readout)

def NRun.pulseBody (r : NRun) : MLowGateX :=
  (r.windows.map NWindow.pulseX).foldr MLowGateX.seq (.unitary LowGate.id)

namespace RunLayout

/-- Bare IF preparation pulses, all raw native windows, then the inverse pulses. -/
def nativePulses (R : RunLayout) : MLowGateX :=
  let g := substitutePrep R.run.prep
  .seq (.unitary g) (.seq R.run.pulseBody (.unitary (LowGate.adj g)))

/-- Q1 simulation target. Only the entrance is idealized. Cleanup is discarded
on records, not replaced by an assertion that the output register is zero. -/
def exactEntry (R : RunLayout) : MLowGateX := .seq R.run.prep.toX R.run.pulseBody

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- Only the three abstract D4 sites need separate norm evidence. -/
def SiteIso (R : RunLayout) (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ i < R.sched.length, sf_Iso qs (R.site1 i) ∧ sf_Iso qs (R.site2 i) ∧ sf_Iso qs (R.site5 i)

private theorem replay_iso (p : NProg) : Cat.Iso qs (replay p) := by
  have hop (o : NOp) : Cat.Iso qs (replayOp o) := by
    unfold replayOp
    split
    · intro r ψ
      dsimp only
      split
      · exact word_isom _ _ ψ
      · exact congrArg norm (LowerGateClass.evalL_id ψ)
    · exact Cat.op_iso _
  induction p with
  | nil => exact fun _ => sf_Iso_Frag .id
  | cons o p ih => exact ⟨hop o, ih⟩

variable {R : RunLayout}

theorem pulseBody_iso (sites : R.SiteIso qs) : Cat.Iso qs R.run.pulseBody := by
  apply Cat.fold_iso NWindow.pulseX R.run.windows
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  obtain ⟨s1, s2, s5⟩ := sites i (List.mem_range.mp hi)
  refine ⟨⟨Cat.program_iso _, Cat.fold_iso NComp.toX (R.window i).comps ?_, Cat.program_iso _⟩,
    replay_iso _⟩
  intro c hc
  simp only [window, comps, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Cat.program_iso _
  · exact fun _ => s1
  · exact Cat.program_iso _
  · exact Cat.program_iso _
  · exact fun _ => s2
  · exact Cat.program_iso _
  · exact Cat.program_iso _
  · exact Cat.program_iso _
  · exact Cat.program_iso _
  · exact fun _ => s5
  · exact Cat.program_iso _

theorem pulses_iso (R : RunLayout) : (Catalyst.step (substitutePrep R.run.prep)).Isom qs := by
  intro _ ψ
  change ‖LowerGateClass.evalL (substitutePrep R.run.prep) ψ‖ = ‖ψ‖
  rw [native_assignment, actualPrep_isom (qs := qs) R.cat ψ]

variable [GateSemanticsFacts qs] [MeasureClass qs] {L : PhaseProductLowerer}

theorem pulseBody_contract (hL : L.policy.Admissible) (sites : R.SiteIso qs)
    (ψ φ : MState qs) (hm : Mass qs (ψ - φ)) :
    Mass qs (R.run.pulseBody.eval ψ - R.run.pulseBody.eval φ) ∧
    mnorm qs (R.run.pulseBody.eval ψ - R.run.pulseBody.eval φ) = mnorm qs (ψ - φ) :=
  Cat.contract hL (pulseBody_iso sites) ψ φ hm

omit [GateSemanticsFacts qs] in
theorem exactEntry_eval (R : RunLayout) (b : qs.Basis) (hc : RegEncoding.toNat R.cat b = 0) :
    R.exactEntry.eval (MState.init (qs.ket b)) =
      R.run.pulseBody.eval (MState.init (Grad.gradState R.cat b)) := by
  apply congrArg R.run.pulseBody.eval
  funext r
  rw [prep_measured]
  by_cases hr : r = [] <;> simp [MState.init, hr, Reference.ve_p8_prep qs R.cat b hc]

/-- Cleanup is invisible even on raw records containing AND outcomes. -/
theorem native_cleanup (R : RunLayout) (ψ : MState qs) :
    recordProb (R.nativePulses.eval ψ) =
      recordProb (R.run.pulseBody.eval ((Catalyst.step (substitutePrep R.run.prep)).eval ψ)) :=
  Catalyst.cleanup_records (pulses_iso R) _

/-- One aligned preparation comparison on the full, unprojected record. The same
native pulse body acts on both inputs. No law for QFT on an approximate catalyst
or idealization of any readout pulse is used. -/
theorem native_transfer (hL : L.policy.Admissible) (sites : R.SiteIso qs)
    (H_syn : WordAccuracy qs) (hw : R.cat.width = 33) (b : qs.Basis)
    (hc : RegEncoding.toNat R.cat b = 0) :
    lawDist qs (R.nativePulses.eval (MState.init (qs.ket b)))
      (R.exactEntry.eval (MState.init (qs.ket b))) / 2 ≤ prepError := by
  obtain ⟨z, hz, he⟩ := native_aligned H_syn R hw b hc
  let u := (Catalyst.step (substitutePrep R.run.prep)).eval (MState.init (qs.ket b))
  let v := MState.init (qs := qs) (Grad.gradState R.cat b)
  have h0 : HasSum (recordProb (MState.init (qs.ket b))) 1 := by
    simpa [ket_norm_one] using MGate.hasSum_recordProb_init (qs := qs) (qs.ket b)
  have hu : HasSum (recordProb u) 1 := hasSum_recordProb_eval _ (pulses_iso R) h0
  have hv : HasSum (recordProb v) 1 := by
    rw [show v = _ from (Catalyst.prep_init R.cat b hc).symm]
    exact hasSum_recordProb_eval _ (Catalyst.prep_isom R.cat) h0
  have iso : ∀ g ∈ [Cat.asMeasured R.run.pulseBody], g.Isom qs := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact pulseBody_iso sites
  have bound := Catalyst.aligned_runSteps iso iso hu hv hz
  simp only [runSteps, Cat.eval_asMeasured hL, sub_self, sf_mnorm_zero, zero_add] at bound
  have hd : u - z • v = MState.init (LowerGateClass.evalL (substitutePrep R.run.prep) (qs.ket b) -
      z • Grad.gradState R.cat b) := by
    funext r
    by_cases hr : r = [] <;> simp [u, v, Catalyst.step, MState.init, hr]
  have hm := (MGate.hasSum_recordProb_init (qs := qs)
    (LowerGateClass.evalL (substitutePrep R.run.prep) (qs.ket b) - z • Grad.gradState R.cat b)).tsum_eq
  unfold recordProb at hm
  rw [hd, mnorm, hm, Real.sqrt_sq (norm_nonneg _)] at bound
  rw [exactEntry_eval R b hc]
  unfold lawDist
  rw [native_cleanup]
  exact bound.trans he

end RunLayout
end Shor.VE2.Native
