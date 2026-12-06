import ForShor.ShorVerification.Implementation.Reference.Balanced.Proofs.Workspace

/-!
# Balanced phase products: the lowered pass

The pass without the fit check is the guarded pass wherever every site's plan fits (`balanceU_eq`),
so it keeps the workspace (`balanceU_ok`); `lowerGate_congr` (equal gates lower to equal circuits); and the order-finding circuit lowered after each pass
(`orderFindingApproxLowBalanced`, `orderFindingApproxLowBalancedU`). These need `balance_ok` and
nothing of the Shor correctness chain, so `QubitCount.Statement` imports this file and not
`Main.lean`. Moved from `Proofs/Fits.lean` and `Main.lean`; the names are unchanged.
-/

namespace Shor
namespace Balanced

/-! ## The pass without the fit check is the guarded pass -/

theorem siteGateU_eq {P : ShorLoweringPolicy} {R : Rule} (c : Ctl) (φ : Angle) {x z : ExtReg}
    (h : SiteFits P R x z) : siteGateU R c φ x z = siteGate P R c φ x z := by
  unfold siteGateU siteGate SiteFits at *
  split_ifs at h ⊢ with h1 h2
  · cases hp : R.plan x.width z.width with
    | none => rfl
    | some p => simp [h p hp]
  · cases hp : R.plan z.width x.width with
    | none => rfl
    | some p => simp [h p hp]
  · rfl

theorem balanceU_eq {P : ShorLoweringPolicy} {R : Rule} :
    ∀ G : Gate, Fits P R G → balanceU R G = balance P R G
  | .seq U V, h => by
      simp only [balanceU, balance]
      rw [balanceU_eq U h.1, balanceU_eq V h.2]
  | .adj U, h => by
      simp only [balanceU, balance]
      rw [balanceU_eq U h]
  | .SignedPhaseProd φ x z, h => siteGateU_eq .none φ h
  | .CSignedPhaseProd q φ x z, h => siteGateU_eq (.ctrl q) φ h
  | .id, _ | .H _, _ | .X _, _ | .CNOT _ _, _ | .Toffoli _ _ _, _ | .QFT _, _
  | .RadixReverse _ _, _ | .CmpGeConst _ _ _ _, _ | .CSubConst _ _ _ _, _ | .ShiftL _ _, _
  | .ShiftR _ _, _ | .Negate _, _ | .AddScaled _ _ _ _, _ | .zeroExtend _ _, _
  | .signExtend _ _, _ | .zeroDealloc _ _, _ | .signDealloc _ _, _
  | .idealCtrlModMul _ _ _ _, _ => rfl

theorem balanceU_ok (P : ShorLoweringPolicy) (R : Rule) (G : Gate)
    (hw : Policy.GateWorkspaceOK P G) (hf : Fits P R G) :
    Policy.GateWorkspaceOK P (balanceU R G) := by
  rw [balanceU_eq G hf]
  exact balance_ok P R G hw

theorem lowerGate_congr (P : ShorLoweringPolicy) {g g' : Gate} (e : g = g')
    (hg : Policy.GateWorkspaceOK P g) (hg' : Policy.GateWorkspaceOK P g') :
    Policy.lowerGate P g hg = Policy.lowerGate P g' hg' := by
  subst e
  rfl

/-! ## The order-finding circuit after each pass -/

/-- Lowered approximate order finding with balanced phase-product sites. -/
def orderFindingApproxLowBalanced
    (P : ShorLoweringPolicy) (R : Rule)
    (a N : ℕ) (x y work scratch : ExtReg) (flag : ℕ)
    (hmodWorkspace : ModMulCircuitWorkspaceOK y work)
    (hstep4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hLowerWorkspace : Policy.GateWorkspaceOK P
      (orderFindingApprox a N x y work scratch flag hmodWorkspace hstep4)) : LowGate :=
  Policy.lowerGate P
    (balance P R (orderFindingApprox a N x y work scratch flag hmodWorkspace hstep4))
    (balance_ok P R _ hLowerWorkspace)

/-- Lowered approximate order finding with every phase-product site split. -/
def orderFindingApproxLowBalancedU (P : ShorLoweringPolicy) (R : Rule)
    (a N : ℕ) (x y work scratch : ExtReg) (flag : ℕ)
    (hmod : ModMulCircuitWorkspaceOK y work)
    (hstep4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : Policy.GateWorkspaceOK P (orderFindingApprox a N x y work scratch flag hmod hstep4))
    (hf : Fits P R (orderFindingApprox a N x y work scratch flag hmod hstep4)) : LowGate :=
  Policy.lowerGate P (balanceU R (orderFindingApprox a N x y work scratch flag hmod hstep4))
    (balanceU_ok P R _ hws hf)

end Balanced
end Shor
