import ForShor.ShorVerification.Implementation.Lowerer.Readout.Peak
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Arith
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.BalancedUL
import ForShor.ShorVerification.Implementation.Reference.Balanced.Main

/-!
# Qubit count: the band policy's budgets are the lowerer's

The budgets a lowerer's walks produce (`Rec.qftPeakOf need`, `sitePeakOf need L.need R`,
`Rec.orderFindingPeakUL`, `Rec.orderFindingPeakUSCL`, the generic `orderFindingPeakSCWith`) are, at
`PhaseProductLowerer.ofPolicy P` with `need = Rec.peakReserve P`, the budgets of the policy: the
numeral lemmas stay stated on `Rec.*` and `Policy.*` and are consumed through these equations. The
equations rest on `peakReserveD_eq`, `reserveBudgetD_eq` and `qftPeakD_eq` (`Arith.lean`).
-/

namespace Shor
namespace QubitCount

open _root_.Shor.Balanced (Rule defaultRule)

/-- `Rec.sitePeak` is `sitePeakOf` with the policy's budgets. -/
theorem Rec.sitePeak_eq_sitePeakOf (P : ShorLoweringPolicy) (R : Rule) (wx cx wz cz : ℕ) :
    Rec.sitePeak P R wx cx wz cz
      = sitePeakOf (Rec.peakReserve P) (Policy.reserveNeed P) R wx cx wz cz := by
  rw [← sitePeakD_eq, sitePeakD, peakReserveD_eq, reserveBudgetD_eq]

/-- `Rec.sitePeak P R` is `sitePeakOf` at the band instance. -/
theorem Rec.sitePeak_ofPolicy (P : ShorLoweringPolicy) (R : Rule) :
    Rec.sitePeak P R = sitePeakOf (Rec.peakReserve P) (PhaseProductLowerer.ofPolicy P).need R := by
  funext wx cx wz cz
  exact Rec.sitePeak_eq_sitePeakOf P R wx cx wz cz

/-- The balanced width-only peak through the band lowerer is upstream's. -/
theorem Rec.orderFindingPeakUL_ofPolicy (P : ShorLoweringPolicy) (xW dW wW sW : ℕ) :
    Rec.orderFindingPeakUL (PhaseProductLowerer.ofPolicy P) (Rec.peakReserve P) xW dW wW sW
      = Policy.orderFindingPeakU P defaultRule xW dW wW sW := by
  simp only [Policy.orderFindingPeakU, orderFindingPeakUD, Rec.orderFindingPeakUL,
    peakReserveD_eq, qftPeakD_eq]
  rfl

/-- The direct order-finding peak through the band lowerer is upstream's. -/
theorem Rec.orderFindingPeakL_ofPolicy (P : ShorLoweringPolicy) (xW dW wW sW : ℕ) :
    Rec.orderFindingPeakL (PhaseProductLowerer.ofPolicy P) (Rec.peakReserve P) xW dW wW sW
      = Policy.orderFindingPeak P xW dW wW sW := by
  rw [orderFindingPeak_eq]
  rfl

/-- The capacity-aware balanced peak through the band lowerer is upstream's. -/
theorem Rec.orderFindingPeakBalancedL_ofPolicy (P : ShorLoweringPolicy) (R : Rule)
    (xW dW dC wW wC sW sC : ℕ) :
    Rec.orderFindingPeakWithL (PhaseProductLowerer.ofPolicy P) (Rec.peakReserve P)
        (sitePeakOf (Rec.peakReserve P) (PhaseProductLowerer.ofPolicy P).need R)
        xW dW dC wW wC sW sC
      = Policy.orderFindingPeakBalanced P R xW dW dC wW wC sW sC := by
  rw [orderFindingPeakBalanced_eq, ← Rec.sitePeak_ofPolicy]
  rfl

/-- The semiclassical peak through the band lowerer is upstream's `Policy.orderFindingPeakSC`. -/
theorem orderFindingPeakSCWith_ofPolicy (P : ShorLoweringPolicy) (dW wW sW : ℕ) :
    orderFindingPeakSCWith (PhaseProductLowerer.ofPolicy P).policy.negation
        (fun wx _ wz _ => Rec.peakReserve P wx wz) (Rec.qftPeakOf (Rec.peakReserve P))
        dW 0 wW 0 sW 0
      = Policy.orderFindingPeakSC P dW wW sW := by
  rw [Readout.orderFindingPeakSC_eq P dW 0 wW 0 sW 0]
  rfl

/-- The balanced semiclassical peak through the band lowerer is upstream's
`Policy.orderFindingPeakBalancedSC`. -/
theorem orderFindingPeakSCWith_balanced_ofPolicy (P : ShorLoweringPolicy) (R : Rule)
    (dW dC wW wC sW sC : ℕ) :
    orderFindingPeakSCWith (PhaseProductLowerer.ofPolicy P).policy.negation
        (sitePeakOf (Rec.peakReserve P) (PhaseProductLowerer.ofPolicy P).need R)
        (Rec.qftPeakOf (Rec.peakReserve P)) dW dC wW wC sW sC
      = Policy.orderFindingPeakBalancedSC P R dW dC wW wC sW sC := by
  rw [Readout.orderFindingPeakBalancedSC_eq, ← Rec.sitePeak_ofPolicy]
  rfl

/-- The every-site-split semiclassical peak through the band lowerer is upstream's
`Policy.orderFindingPeakUSC`. -/
theorem Rec.orderFindingPeakUSCL_ofPolicy (P : ShorLoweringPolicy) (dW wW sW : ℕ) :
    Rec.orderFindingPeakUSCL (PhaseProductLowerer.ofPolicy P) (Rec.peakReserve P) dW wW sW
      = Policy.orderFindingPeakUSC P defaultRule dW wW sW := by
  simp only [Policy.orderFindingPeakUSC, orderFindingPeakUSCD, Rec.orderFindingPeakUSCL,
    peakReserveD_eq, qftPeakD_eq]
  rfl

end QubitCount

namespace PhaseProductLowerer

open QubitCount
open _root_.Shor.Balanced (Rule)

/-- At the policy instance the balanced lowering of a program is upstream's. -/
theorem ofPolicy_lowerMBalanced (P : ShorLoweringPolicy) (R : Rule) :
    ∀ (g : MGate) (h : MWorkspaceOK (ofPolicy P) g) (h' : MGate.WorkspaceOK P g),
      lowerMBalanced (ofPolicy P) R g h = Policy.lowerMBalanced P R g h' := by
  intro g
  induction g with
  | unitary u =>
      intro h h'
      show MLowGate.unitary _ = MLowGate.unitary _
      rw [ofPolicy_lowerGate P _ _
        ((ofPolicy_gateWorkspaceOK_iff P _).mp (PhaseProductLowerer.Balanced.balance_ok (ofPolicy P) R u h))]
      exact congrArg MLowGate.unitary
        (_root_.Shor.Balanced.lowerGate_congr P (PhaseProductLowerer.Balanced.balance_ofPolicy P R u) _ _)
  | seq a b iha ihb =>
      intro h h'
      simp only [lowerMBalanced, Policy.lowerMBalanced, Policy.lowerMWith]
      rw [iha h.1 h'.1, ihb h.2 h'.2]
      all_goals rfl
  | measureReset q => intro _ _; rfl
  | ffPhase q j => intro _ _; rfl

/-- At the policy instance with `need = Rec.peakReserve P`, `semiclassical_peak_eq_balanced` is the
balanced counterpart of upstream's `Readout.semiclassical_peak_eq`: the balanced lowered circuit
returns to the base set and peaks at its size plus `Policy.orderFindingPeakBalancedSC`. -/
theorem ofPolicy_semiclassical_peak_eq_balanced (P : ShorLoweringPolicy) (hP : P.Admissible)
    (R : Rule) (a N c m : ℕ) (y work scratch : ExtReg) (flag : ℕ)
    (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MGate.WorkspaceOK P (orderFindingSemiclassical a N c m y work scratch flag hw hs4))
    (hlay : SemiclassicalLayout c y work scratch flag) :
    MLowGate.after
        (_root_.Shor.orderFindingSemiclassicalLowBalanced P R a N c m y work scratch flag hw hs4 hws)
        (orderFindingBaseSetSC c y work scratch flag)
      = orderFindingBaseSetSC c y work scratch flag ∧
    (_root_.Shor.orderFindingSemiclassicalLowBalanced P R a N c m y work scratch flag hw hs4
        hws).peakQubitsFor P.negation (orderFindingBaseSetSC c y work scratch flag)
      = (orderFindingBaseSetSC c y work scratch flag).card
        + if m = 0 then 0 else
            Policy.orderFindingPeakBalancedSC P R y.width y.capacity work.width work.capacity
              scratch.width scratch.capacity := by
  have hws' := (ofPolicy_mWorkspaceOK_iff P _).mpr hws
  have := semiclassical_peak_eq_balanced (ofPolicy P) (Rec.peakReserve P) (ofPolicy_walk P)
    (ofPolicy_cwalk P) hP R a N c m y work scratch flag hw hs4 hws' hlay
  unfold orderFindingSemiclassicalLowBalanced at this
  rw [ofPolicy_lowerMBalanced P R _ hws' hws] at this
  refine ⟨this.1, this.2.trans ?_⟩
  rw [orderFindingPeakSCWith_balanced_ofPolicy]

end PhaseProductLowerer

end Shor
