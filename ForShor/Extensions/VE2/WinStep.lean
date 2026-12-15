/-
Handoff (lane ve, uncommitted): VE-P26 skeleton by hand. Intended path: ForShor/Extensions/VE2/WinStep.lean.
`WinStepClaim` from `WinCoherentClaim` and `MeasuredToCoherentClaim` (the measured window is the coherent window
followed by the ideal auxiliary slots, on valid-branched states). The latter is where `U4StepAllClaim`
(`u4StepAll`, proved), `EraseStepClaim` (VE-P19, promoted) and the site support (`SiteOff`) enter.
-/
import ForShor.Extensions.VE2.WinFromParts
import ForShor.Extensions.VE2.Proofs.Compose

open Shor Shor.W1 Shor.VE2.Leaf

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η)
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- **The measured window is the coherent window followed by the ideal auxiliary slots**, on branching states
whose branches lie in the valid span, given the window hypotheses (sites, signed-U4 law, site support). -/
def MeasuredToCoherentClaim : Prop :=
  U4Inst s → ∀ (_η1 _η2 _η5 : ℚ) (D1 D2 D5 : DiagPhase qs),
    (∀ ψ, LowerGateClass.evalL s.site1 ψ = D1.op ψ) → (∀ ψ, LowerGateClass.evalL s.site2 ψ = D2.op ψ) →
    (∀ ψ, LowerGateClass.evalL s.site5 ψ = D5.op ψ) →
    U4.SignedU4Spec qs s.sU4 s.w.env.N (regSize s.w.env.work.active) s.g (s.w.env.data.grow 1) s.w.env.work
      s.w.flag (s.U4Clean qs) →
    (∀ site ∈ [s.site1, s.site2, s.site5], Compose.SiteOff qs site
      (s.w.flag :: s.fq :: (s.bank.qubits.drop s.Wd ++ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits))) →
    ∀ (k : ℕ) (ψ : MState qs), (∀ r : Record, r.length ≠ k → ψ r = 0) → (∀ r, ψ r ∈ s.ValidSpan qs) →
      (s.winX).eval ψ = (MGateX.seq s.winC (MGateX.seq (auxFlag s.w.flag) (auxBank s.bank))).eval ψ

/-- `winC` acts branch by branch (it has no measurement and only record-independent `ffLow`s). -/
theorem winC_pointwise (ψ : MState qs) (r : Record) :
    (s.winC).eval ψ r = (s.winC).eval (MState.init (ψ r)) [] := by
  simp [winC, MGateX.eval, lowX, MState.init]

theorem unitary_pointwise (G : Gate) (ψ : MState qs) (r : Record) :
    (MGateX.unitary G).eval ψ r = qs.eval G (ψ r) := rfl

omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem isom_aux : (MGateX.seq (auxFlag s.w.flag) (auxBank s.bank)).Isom qs := by
  have hl : ∀ l : List ℕ, (measureList l).Isom qs := by
    intro l; induction l with
    | nil => trivial
    | cons q l ih => exact ⟨trivial, ih⟩
  exact ⟨⟨trivial, trivial⟩, trivial, hl _⟩

theorem winBudget_nonneg {ε : ℝ} (hε : Sharp.WinOK ε s.w.env.data.active s.w.env.work.active) {η1 η2 η5 : ℚ}
    (h0 : 0 ≤ η1 + η2 + η5) : 0 ≤ s.winBudget ε η1 η2 η5 := by
  unfold winBudget
  have h1 := Sharp.winErr_nonneg hε
  have h2 : (0 : ℝ) ≤ ((η1 + η2 + η5 : ℚ) : ℝ) := by exact_mod_cast h0
  have h3 : 0 ≤ GradQFT.census s.workQ.length s.p := by
    unfold GradQFT.census; exact_mod_cast Budget.qftCensus_nonneg _ _
  have h4 : 0 ≤ GradQFT.census s.dcQ.length s.p := by
    unfold GradQFT.census; exact_mod_cast Budget.qftCensus_nonneg _ _
  have := Real.pi_pos
  positivity

omit [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
/-- A branchwise operator bound gives an `mnorm` bound. -/
theorem mnorm_le_of_branch {ψ d : MState qs} {β : ℝ} (hβ : 0 ≤ β) (hψ : Compose.Mass qs ψ)
    (hd : ∀ r, ‖d r‖ ≤ β * ‖ψ r‖) : Compose.mnorm qs d ≤ β * Compose.mnorm qs ψ := by
  unfold Compose.mnorm
  have hsq : ∀ r, ‖d r‖ ^ 2 ≤ β ^ 2 * ‖ψ r‖ ^ 2 := fun r => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hd r) 2
  have hs : Summable fun r => β ^ 2 * ‖ψ r‖ ^ 2 := hψ.mul_left _
  have hsd : Summable fun r => ‖d r‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun r => by positivity) hsq hs
  have hle : ∑' r, ‖d r‖ ^ 2 ≤ β ^ 2 * ∑' r, ‖ψ r‖ ^ 2 := by
    rw [← tsum_mul_left]; exact hsd.tsum_le_tsum hsq hs
  calc Real.sqrt (∑' r, ‖d r‖ ^ 2) ≤ Real.sqrt (β ^ 2 * ∑' r, ‖ψ r‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = β * Real.sqrt (∑' r, ‖ψ r‖ ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hβ]

/-- **VE-P26 skeleton.** `WinCoherentClaim` and `MeasuredToCoherentClaim` give `WinStepClaim`. -/
theorem winStep_of (u : U4Inst s) (hC : s.WinCoherentClaim qs) (hM : s.MeasuredToCoherentClaim qs) :
    s.WinStepClaim qs := by
  intro ε hε η1 η2 η5 D1 D2 D5 h1 h2 h5 w1 w2 w5 hspec hN hg hoff k ψ hk hψ hmass
  have hβ : 0 ≤ s.winBudget ε η1 η2 η5 := by
    apply s.winBudget_nonneg hε
    have e1 : 0 ≤ η1 := le_trans (by unfold distZ; exact abs_nonneg _) (w1 (RegEncoding.zero : qs.Basis))
    have e2 : 0 ≤ η2 := le_trans (by unfold distZ; exact abs_nonneg _) (w2 (RegEncoding.zero : qs.Basis))
    have e5 : 0 ≤ η5 := le_trans (by unfold distZ; exact abs_nonneg _) (w5 (RegEncoding.zero : qs.Basis))
    linarith
  rw [hM u η1 η2 η5 D1 D2 D5 h1 h2 h5 hspec hoff k ψ hk hψ]
  set aux := MGateX.seq (auxFlag s.w.flag) (auxBank s.bank)
  have hX : (MGateX.seq s.winC aux).eval ψ = aux.eval (s.winC.eval ψ) := rfl
  have hI : (s.idealX).eval ψ = aux.eval ((MGateX.unitary s.w.idealWindow).eval ψ) := rfl
  rw [hX, hI, ← Shor.VE2.Compose.sf_evalSub qs aux]
  -- the coherent difference, branch by branch
  set d : MState qs := s.winC.eval ψ - (MGateX.unitary s.w.idealWindow).eval ψ
  have hd : ∀ r, ‖d r‖ ≤ s.winBudget ε η1 η2 η5 * ‖ψ r‖ := by
    intro r
    show ‖s.winC.eval ψ r - (MGateX.unitary s.w.idealWindow).eval ψ r‖ ≤ _
    rw [winC_pointwise, unitary_pointwise]
    exact hC ε hε η1 η2 η5 D1 D2 D5 h1 h2 h5 w1 w2 w5 hspec hN hg (ψ r) (hψ r)
  have hdm : Compose.Mass qs d := by
    have hsq : ∀ r, ‖d r‖ ^ 2 ≤ (s.winBudget ε η1 η2 η5) ^ 2 * ‖ψ r‖ ^ 2 := fun r => by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hd r) 2
    exact Summable.of_nonneg_of_le (fun r => by positivity) hsq (hmass.mul_left _)
  have hz : aux.eval (0 : MState qs) = 0 := by
    have := Shor.VE2.Compose.sf_evalSub qs aux 0 0
    simpa using this
  have hc := Shor.VE2.Compose.sf_contract qs aux (s.isom_aux qs) d 0 (by simpa using hdm)
  rw [hz, sub_zero, sub_zero] at hc
  rw [hc.2]
  exact mnorm_le_of_branch qs hβ hmass hd

end Shor.VE2.Setup
