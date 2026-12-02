import ForShor.ShorVerification.Implementation.ModularExponentiation.Statement

namespace ArithmeticAQFT

open Shor

/-- Active register used by an explicit arithmetic QFT call. -/
inductive Role
  | work
  | dataCarry
  | scratch
  deriving DecidableEq, BEq, Repr

inductive Direction
  | forward
  | inverse
  deriving DecidableEq, BEq, Repr

def Direction.flip : Direction → Direction
  | .forward => .inverse
  | .inverse => .forward

/-- Individual QFT occurrences in the five-step modular-multiplication core. -/
inductive Site
  | step1
  | step2Enter
  | step2Exit
  | step4ComputeEnter
  | step4ComputeExit
  | step4UncomputeEnter
  | step4UncomputeExit
  | step5
  deriving DecidableEq, BEq, Repr

def siteRole : Site → Role
  | .step1 | .step5 => .work
  | .step2Enter | .step2Exit => .dataCarry
  | .step4ComputeEnter | .step4ComputeExit | .step4UncomputeEnter | .step4UncomputeExit =>
      .scratch

/-- Direction in the executed core, after accounting for enclosing adjoints. -/
def siteDirection : Site → Direction
  | .step1 | .step2Exit | .step4ComputeExit | .step4UncomputeExit => .inverse
  | .step2Enter | .step4ComputeEnter | .step4UncomputeEnter | .step5 => .forward

/-- The arguments and workspace proofs required to construct ForShor's core. -/
structure ArithmeticContext where
  c : ℕ
  N : ℕ
  ctrl : ℕ
  data : ExtReg
  work : ExtReg
  scratch : ExtReg
  flag : ℕ
  hworkspace : ModMulCircuitWorkspaceOK data work
  hstep4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag

def ArithmeticContext.coreGate (ctx : ArithmeticContext) : Gate :=
  CmodMulInPlaceCore ctx.c ctx.N ctx.ctrl ctx.data ctx.work ctx.scratch ctx.flag
    ctx.hworkspace ctx.hstep4

/-- The exact Fourier register view at each site, including its upstream reserve. -/
def siteRegister (ctx : ArithmeticContext) : Site → ExtReg
  | .step1 => ctx.hworkspace.step1Workspace.zExt
  | .step2Enter | .step2Exit => ctx.hworkspace.step2Workspace.zExt
  | .step4ComputeEnter | .step4ComputeExit | .step4UncomputeEnter | .step4UncomputeExit =>
      ctx.hstep4.mulWorkspace.zExt
  | .step5 => ctx.hworkspace.step5Workspace.zExt

/-- Count active bits of the arithmetic register views. -/
def roleWidth (ctx : ArithmeticContext) : Role → ℕ
  | .work => ctx.work.width
  | .dataCarry => (ctx.data.grow 1).width
  | .scratch => ctx.scratch.width

theorem siteRegister_width (ctx : ArithmeticContext) (site : Site) :
    (siteRegister ctx site).width = roleWidth ctx (siteRole site) := by
  cases site <;> rfl

/-- Width formulas given the natural-number precision extension. -/
def widthFormula (d N extra : ℕ) : Role → ℕ
  | .work => d + extra
  | .dataCarry => d + 1
  | .scratch => 2 + max ((d + 1) + (d + extra)) (Nat.log2 (N + 1) + 1 + (d + extra))

/-- An integer witness for sizing. The precision theorem can tie it to a real `η`. -/
structure WorkWidthCertificate (ctx : ArithmeticContext) where
  extra : ℕ
  work_width : ctx.work.width = ctx.data.width + extra

/-- Any certified extra width coincides with the required precision extension. -/
theorem WorkWidthCertificate.extra_eq (ctx : ArithmeticContext) (η : ℝ)
    (cert : WorkWidthCertificate ctx) (hprecision : Algorithm1Precision η ctx.data.active ctx.work.active) :
    cert.extra = algorithm1ExtraBits η :=
  Nat.add_left_cancel (cert.work_width.symm.trans hprecision.2.2)

theorem roleWidth_eq_formula (ctx : ArithmeticContext) (cert : WorkWidthCertificate ctx)
    (role : Role) : roleWidth ctx role = widthFormula ctx.data.width ctx.N cert.extra role := by
  have hreserve : 1 ≤ ctx.data.reserve.width :=
    Nat.le_trans (by decide : 1 ≤ 2) ctx.hworkspace.1
  have hcarry : (ctx.data.grow 1).width = ctx.data.width + 1 := by
    simp [ExtReg.width, ExtReg.grow, ExtReg.newBits, Reg.append, Reg.take, regSize, Reg.width,
      Nat.min_eq_left (show 1 ≤ ctx.data.reserve.qubits.length from hreserve)]
  cases role with
  | work => exact cert.work_width
  | dataCarry => exact hcarry
  | scratch =>
    change ctx.scratch.width = 2 + max ((ctx.data.width + 1) + (ctx.data.width + cert.extra))
      (Nat.log2 (ctx.N + 1) + 1 + (ctx.data.width + cert.extra))
    rw [show ctx.scratch.width = cmpLtNWWidth ctx.N (ctx.data.grow 1).active ctx.work.active from
      ctx.hstep4.scratch_width]
    change 2 + max ((ctx.data.grow 1).width + ctx.work.width)
      (Nat.log2 (ctx.N + 1) + 1 + ctx.work.width) = _
    rw [hcarry, cert.work_width]

theorem roleWidth_eq_precision_formula (ctx : ArithmeticContext) (η : ℝ)
    (hprecision : Algorithm1Precision η ctx.data.active ctx.work.active) (role : Role) :
    roleWidth ctx role = widthFormula ctx.data.width ctx.N (algorithm1ExtraBits η) role :=
  roleWidth_eq_formula ctx ⟨algorithm1ExtraBits η, hprecision.2.2⟩ role

end ArithmeticAQFT
