import ApproxQFT.Integration.CoreValidity

namespace ArithmeticAQFT.ValidCoreChecks
open Shor

def P : ShorLoweringPolicy := { bands := [], sorted := by simp }
theorem hP : P.Admissible := by simp [ShorLoweringPolicy.Admissible, P]

/-- The fixture's policy as a lowerer. -/
abbrev lowerer : PhaseProductLowerer := PhaseProductLowerer.ofPolicy P

private def reg (bits : List ℕ) (h : bits.Nodup := by decide) : Reg := ⟨bits, h⟩
local instance (e : ExtReg) (n : ℕ) : Decidable (e.CanGrow n) :=
  inferInstanceAs (Decidable (n ≤ e.capacity))
local instance (a b : ExtReg) : Decidable (a.OwnedDisjoint b) :=
  decidable_of_iff (∀ q ∈ a.ownedQubits, q ∉ b.ownedQubits) List.disjoint_left.symm

private def data := ExtReg.withReserve (reg [0,1]) (reg [2,3,4]) (by simp [Shor.Disjoint, reg])
private def work := ExtReg.withReserve (reg [5,6,7,8,9,10]) (reg [11,12]) (by simp [Shor.Disjoint, reg])
private def scratch := ExtReg.withReserve (reg [13,14,15,16,17,18,19,20,21,22,23]) (reg [24,25])
  (by simp [Shor.Disjoint, reg])

private theorem precision : Algorithm1Precision (1/4 : ℝ) data.active work.active := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have he : (2 + 1 / (2 * (1/4 : ℝ))) = (2 : ℝ)^2 := by norm_num
  change 6 = 2 + algorithm1ExtraBits _
  rw [algorithm1ExtraBits, he, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
  norm_num

def cfg : ModMulConfig (1/4 : ℝ) where
  env := { N := 3, data := data, work := work, scratch := scratch,
           modulus_gt_one := by decide, data_capacity := by decide, precision := precision,
           circuit_workspace := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ }
  c := 2
  ctrl := 26
  flag := 27
  coprime := by decide
  layout := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  step4_workspace := {
    data_can_grow := by decide +kernel
    mulWorkspace := Gate.PhaseProdWorkspace.ofExtRegs work scratch
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    mul_xReserve_eq := rfl
    mul_zReserve_eq := rfl
    data_work_disjoint := by decide +kernel
    data_scratch_disjoint := by decide +kernel
    work_scratch_disjoint := by decide +kernel
    flag_not_data := by decide +kernel
    flag_not_work := by decide +kernel
    flag_not_scratch := by decide +kernel
    scratch_width := by decide +kernel }

/-- Keep the real precision in proof fields of this executable layout. -/
def ctx : ArithmeticContext :=
  ⟨2, 3, 26, data, work, scratch, 27, cfg.env.circuit_workspace, cfg.step4_workspace⟩

example : ctx = configContext cfg := rfl
def mixed : ArithmeticPolicy := ⟨lowerer, fun
  | .work => .classic 5
  | .dataCarry => .directCT 2
  | .scratch => .arithmeticCT 5⟩

theorem iso : FullControlIsolated ctx := fullControl_of_config cfg (by decide +kernel)

set_option maxRecDepth 8192 in
theorem capacity : lowerer.GateWorkspaceOK ctx.coreGate := by
  dsimp only [ArithmeticContext.coreGate, CmodMulInPlaceCore, step1, step2, step3, step4, step5,
    cmpLtNW, cmpLtNWDifference, fastConstMulInto, IQFT, Gate.PhaseProdUsing, Gate.CPhaseProdUsing,
    H_reg, regQubits, ctx, configContext, cfg, work, reg, ExtReg.withReserve, List.foldl, PhaseProductLowerer.GateWorkspaceOK]
  all_goals repeat' first | decide +kernel | constructor

theorem fits (s : Site) : (mixed.choice (siteRole s)).Fits lowerer (siteRegister ctx s) := by
  cases s <;> constructor <;>
    first | exact Nat.succ_le_succ (Nat.zero_le _) | exact True.intro | exact ⟨by decide +kernel⟩

end ArithmeticAQFT.ValidCoreChecks
