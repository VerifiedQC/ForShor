import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.KickProofs
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.KickCensus

/-! Specialize the conditional PTP peak theorem to the layout actually printed by the pilot.
The width chooser and its census need not be verified to prove this bound. -/

namespace Shor.PTP.AF.PTPKick

open Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickDoc Shor.SF17

/-- Check the entire allocation, including the fresh transient, before citing the bound. -/
def coversBoard (k : PPKick) : Bool :=
  match k.p with
  | none => false
  | some p =>
    let l := layout 2048 (p.W - 3) (p.W - 3)
    decide (k.form = .b2u ∧ k.mstar = none ∧ 4 ≤ p.W ∧ p.g = 0 ∧
      k.lay.cat = l.cat ∧ k.lay.car = l.car ∧ k.lay.t = l.t ∧ k.lay.tFresh = true ∧
      k.Q = 6145 + 2 * (p.W - 3))

private abbrev X := Reg.interval 0 2048
private abbrev Y := Reg.interval 2048 2048
private abbrev Z := Reg.interval 4096 2048

private theorem board_hyps (k : PPKick) (hk : coversBoard k = true) :
    let p := k.p.getD default
    LayoutFits k.form p k.lay ∧ PTPHyps (k.form.config p k.lay.t) X Y Z ∧ ApartPTP k.lay X Y Z ∧
    k.form ≠ .b3 ∧ X.width + Y.width + Z.width + 1 + k.lay.cat.width + k.lay.car.width = k.Q := by
  cases hp : k.p with
  | none => simp [coversBoard, hp] at hk
  | some p =>
    simp only [coversBoard, hp, decide_eq_true_eq] at hk
    obtain ⟨hf, _, hw, _, hcat, hcar, ht, _, hQ⟩ := hk
    have hfit : LayoutFits k.form p k.lay := by
      rw [hf]
      refine ⟨hw, ?_, ?_⟩
      · simp only [Shor.Disjoint, List.disjoint_left, hcat, hcar, layout, KLayout.above, sf_mem_interval]
        intros; omega
      · simp [hcat, hcar, layout, KLayout.above, sf_width_interval]
    have hxyz : PTPHyps (k.form.config p k.lay.t) X Y Z := by
      simp only [PTPHyps, Operands, Shor.Disjoint, List.disjoint_left, Form.config, ht, layout,
        KLayout.above, Option.getD_none, X, Y, Z, sf_mem_interval]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> intros <;> omega
    have hapart : ApartPTP k.lay X Y Z := by
      simp only [ApartPTP, hcat, hcar, ht, layout, KLayout.above, Option.getD_none, X, Y, Z, sf_mem_interval]
      intros; constructor <;> omega
    refine ⟨hfit, hxyz, hapart, by rw [hf]; decide, ?_⟩
    simp only [X, Y, Z, hcat, hcar, layout, KLayout.above, sf_width_interval, hQ]
    omega

/-- For every accepted policy, the realisation of `lowerK` with the printed parameters peaks
at most at the printed board Q. The catalyst is resident and the transient is fresh. -/
theorem board_peak (Pt : PTPPolicy) (hPt : Pt.check = true) (k : PPKick) (hk : coversBoard k = true)
    (φ : Angle) :
    let p := k.p.getD default
    (circuitK (k.form.realisation p k.lay) Pt PolicySubmission.Policies.AfPp2048.policy.policy
        (k.form.config p k.lay.t) φ X Y Z).peakQubitsFor PolicySubmission.Policies.AfPp2048.policy.policy.negation
        (regQubitSet X ∪ regQubitSet Y ∪ regQubitSet Z ∪ regQubitSet k.lay.cat) ≤ k.Q := by
  obtain ⟨hfit, hxyz, hapart, hf, hQ⟩ := board_hyps k hk
  exact (ptpKick_peak Shor.AF.pp_kick_peak Pt _ k.form _ k.lay φ X Y Z hPt
    PolicySubmission.Policies.AfPp2048.admissible hf hfit (board2048_b2uWidths _) hxyz hapart).trans hQ.le

/-- `ptpKick_diag` on exactly that layout. Clean inputs remain preconditions; the error
is the allowance of the realized stream, not a claim about the separately printed census. -/
theorem board_diag (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (Pt : PTPPolicy) (hPt : Pt.check = true) (k : PPKick) (hk : coversBoard k = true)
    (φ : Angle) (b : qs.Basis) :
    type_of% (ptpKick_diag qs Pt _ k.form (k.p.getD default) k.lay k.lay.t φ X Y Z b hPt
      PolicySubmission.Policies.AfPp2048.admissible (board_hyps k hk).1 (board2048_b2uWidths _)
      (board_hyps k hk).2.1 (board_hyps k hk).2.2.1) := by
  obtain ⟨hfit, hxyz, hapart, _, _⟩ := board_hyps k hk
  exact ptpKick_diag qs Pt _ k.form _ k.lay k.lay.t φ X Y Z b hPt
    PolicySubmission.Policies.AfPp2048.admissible hfit (board2048_b2uWidths _) hxyz hapart

end Shor.PTP.AF.PTPKick
