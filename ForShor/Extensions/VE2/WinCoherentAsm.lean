/-
Handoff (lane ve, uncommitted): VE-P25, the final assembly of `WinCoherentClaim`. Intended path:
ForShor/Extensions/VE2/WinCoherentAsm.lean. It needs `IdealRev` (handoff, `revGate_fix_ideal`).
Remaining input: `CoherentToChainGClaim`, the telescope instance. That is (a)/(b)/(c) of HANDOFF.md, owned by the
VE-P25a/b/c helpers, plus `Tele.telescope` and VE-P22/P24.
-/
import ForShor.Extensions.VE2.IdealRev
import ForShor.Extensions.VE2.WinFromParts

open Shor Shor.W1 Shor.VE2.Leaf

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η)
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- The approximation part of the window budget (sites and QFTs; Efin excluded). -/
noncomputable def approxBudget (η1 η2 η5 : ℚ) : ℝ :=
  2 * Real.pi * ((η1 + η2 + η5 : ℚ) : ℝ) +
    2 * Real.pi * (GradQFT.census s.workQ.length s.p + GradQFT.census s.dcQ.length s.p)

/-- **The telescope instance.** Under `WinCoherentClaim`'s hypotheses, the coherent window is within
`approxBudget` of the exact chain `chainG` on the valid span. -/
def CoherentToChainGClaim : Prop :=
  U4Inst s → ∀ (η1 η2 η5 : ℚ) (D1 D2 D5 : DiagPhase qs),
    (∀ ψ, LowerGateClass.evalL s.site1 ψ = D1.op ψ) → (∀ ψ, LowerGateClass.evalL s.site2 ψ = D2.op ψ) →
    (∀ ψ, LowerGateClass.evalL s.site5 ψ = D5.op ψ) →
    PhaseSiteWithin D1 (ptpTurn s.w.L1 s.w.env.data.active s.workR (1 / s.w.env.N)) η1 →
    PhaseSiteWithin D2 (ppTurn s.w.env.work.active s.dcR
      (s.w.env.N / 2 ^ (regSize s.w.env.work.active + regSize s.w.env.data.active + 1))) η2 →
    PhaseSiteWithin D5 (ptpTurn (s.w.env.data.grow 1).active s.w.L5 s.workR (-1 / s.w.env.N)) η5 →
    U4.SignedU4Spec qs s.sU4 s.w.env.N (regSize s.w.env.work.active) s.g (s.w.env.data.grow 1) s.w.env.work
      s.w.flag (s.U4Clean qs) →
    ∀ ψ ∈ s.ValidSpan qs,
      ‖(s.winC).eval (MState.init ψ) [] - qs.eval s.chainG ψ‖ ≤ s.approxBudget η1 η2 η5 * ‖ψ‖

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
theorem validSpan_sub {ψ : qs.State} (hψ : ψ ∈ s.ValidSpan qs) :
    ψ ∈ Submodule.span ℂ {φ | ∃ b, s.w.Valid qs b ∧ φ = qs.ket b} := by
  refine Submodule.span_mono ?_ hψ
  rintro φ ⟨b, hb, rfl⟩
  exact ⟨b, hb.1, rfl⟩

/-- **VE-P25 assembly.** The telescope instance, the relabelling (VE-P23) and the step-4 swap at every `WinOK ε`
(VE-witness `signed_swap_uniform`, from VE-P21) give `WinCoherentClaim`. -/
theorem winCoherent_of (u : U4Inst s) (hT : s.CoherentToChainGClaim qs) (h23 : s.WinRelabelClaim qs)
    (hSwap : s.w.env.N ≤ 2 ^ 2048 → 14 ≤ s.g → ∀ ε, Sharp.WinOK ε s.w.env.data.active s.w.env.work.active →
      ∀ ψ ∈ s.ValidSpan qs,
        ‖qs.eval (s.w.WG4 s.sU4) ψ - qs.eval s.w.idealWindow ψ‖ ≤
          Sharp.winErr ε s.w.env.data.active s.w.env.work.active * ‖ψ‖) :
    s.WinCoherentClaim qs := by
  intro ε hε η1 η2 η5 D1 D2 D5 h1 h2 h5 w1 w2 w5 hspec hN hg ψ hψ
  have hW := s.validSpan_sub qs hψ
  have hA := hT u η1 η2 η5 D1 D2 D5 h1 h2 h5 w1 w2 w5 hspec ψ hψ
  have hR := h23 ψ hW
  have hS := hSwap hN hg ε hε ψ hψ
  have hfix := s.w.revGate_fix_ideal (qs := qs) hW
  set Rw := Shor.VE2.revGate s.w.env.work.active
  have hiso : ‖qs.eval Rw (qs.eval (s.w.WG4 s.sU4) ψ) - qs.eval s.w.idealWindow ψ‖ =
      ‖qs.eval (s.w.WG4 s.sU4) ψ - qs.eval s.w.idealWindow ψ‖ := by
    conv_lhs => rw [← hfix]
    have hsub : qs.eval Rw (qs.eval (s.w.WG4 s.sU4) ψ) - qs.eval Rw (qs.eval s.w.idealWindow ψ) =
        qs.eval Rw (qs.eval (s.w.WG4 s.sU4) ψ - qs.eval s.w.idealWindow ψ) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, QSemantics.eval_add, ← neg_one_smul ℂ (qs.eval s.w.idealWindow ψ),
        QSemantics.eval_smul, neg_one_smul]
    rw [hsub, norm_eval_gate]
  calc ‖(s.winC).eval (MState.init ψ) [] - qs.eval s.w.idealWindow ψ‖
      ≤ ‖(s.winC).eval (MState.init ψ) [] - qs.eval s.chainG ψ‖ +
          ‖qs.eval s.chainG ψ - qs.eval s.w.idealWindow ψ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ s.approxBudget η1 η2 η5 * ‖ψ‖ + Sharp.winErr ε s.w.env.data.active s.w.env.work.active * ‖ψ‖ := by
        refine add_le_add hA ?_
        rw [hR, hiso]
        exact hS
    _ = s.winBudget ε η1 η2 η5 * ‖ψ‖ := by unfold approxBudget winBudget; ring

end Shor.VE2.Setup

/-- info: 'Shor.VE2.Setup.winCoherent_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Setup.winCoherent_of
