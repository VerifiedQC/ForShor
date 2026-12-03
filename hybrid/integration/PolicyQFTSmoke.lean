import PolicyQFTCore

/-! Lemma 10 smoke checks. Kept in a leaf module because it derives a global `DecidableEq LowGate`;
nothing in the library imports this file. -/

namespace Hybrid

open Shor ArithmeticAQFT

attribute [local instance] decDisjoint

/-! ## Smoke checks (kernel-decided on the circuits themselves) -/

namespace PolicyQFTFixture

deriving instance DecidableEq for LowGate

def r4 : Reg := ⟨[0, 1, 2, 3], by decide⟩
def r5 : Reg := ⟨[0, 1, 2, 3, 4], by decide⟩
def X2 : Reg := ⟨[10, 11], by decide⟩
def Z2 : Reg := ⟨[20, 21], by decide⟩
def pl2 : PolicyPools := ⟨X2, Z2, by decide⟩

theorem ok4_P₀ : P₀Lowerer.QFTWorkspaceOK r4 X2 Z2 :=
  ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩
theorem ok5_P₀ : P₀Lowerer.QFTWorkspaceOK r5 X2 Z2 :=
  ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩
theorem ok4_std : standardLowerer.QFTWorkspaceOK r4 X2 Z2 :=
  ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩
theorem ok5_std : standardLowerer.QFTWorkspaceOK r5 X2 Z2 :=
  ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩

theorem smoke4_P₀ :
    scaledCT (policyMiddle P₀Lowerer pl2) 1 r4 = lowerQFTPlan (P₀Lowerer.qftPlan r4 X2 Z2 ok4_P₀) := by
  decide +kernel
theorem smoke5_P₀ :
    scaledCT (policyMiddle P₀Lowerer pl2) 1 r5 = lowerQFTPlan (P₀Lowerer.qftPlan r5 X2 Z2 ok5_P₀) := by
  decide +kernel
theorem smoke4_std :
    scaledCT (policyMiddle standardLowerer pl2) 1 r4 =
      lowerQFTPlan (standardLowerer.qftPlan r4 X2 Z2 ok4_std) := by
  decide +kernel
theorem smoke5_std :
    scaledCT (policyMiddle standardLowerer pl2) 1 r5 =
      lowerQFTPlan (standardLowerer.qftPlan r5 X2 Z2 ok5_std) := by
  decide +kernel

/-- ForShor's own pools: an `ExtReg` of width 4 with a 2-qubit reserve. -/
def e4 : ExtReg := ⟨r4, ⟨[10, 11], by decide⟩, by decide⟩
theorem e4_ok : P₀Lowerer.QFTReserveOK e4 := (qftReserveOK_P₀_iff e4).mpr fun _ => by decide

theorem smoke4_lowerQFT :
    scaledCT (policyMiddle P₀Lowerer (qftPools P₀Lowerer e4 e4_ok)) 1 e4.active = P₀Lowerer.lowerQFT e4 e4_ok := by
  decide +kernel

/-- The fixture is not vacuous: the split middle lowers to a real policy product, not `.id`. -/
theorem smoke4_not_id : scaledCT (policyMiddle P₀Lowerer pl2) 1 r4 ≠ scaledCT (fun _ _ _ => .id) 1 r4 := by
  decide +kernel

#print axioms smoke4_P₀
#print axioms smoke5_P₀
#print axioms smoke4_std
#print axioms smoke5_std
#print axioms smoke4_lowerQFT
#print axioms smoke4_not_id

end PolicyQFTFixture

end Hybrid
