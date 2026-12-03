import ApproxQFT.Submission.Template
import ApproxQFT.Submission.FixtureLayout

namespace ArithmeticAQFT.Submission.Fixtures
open Shor ValidCoreChecks

private def retag {η η' : ℝ} (h : η = η') (c : ModMulConfig η) : ModMulConfig η' := h ▸ c

private theorem retag_context {η η' : ℝ} (h : η = η') (c : ModMulConfig η) :
    configContext (retag h c) = configContext c := by subst η'; rfl

def mixedTemplate : Template := ⟨ctx, mixed, 1/4, 517/896, 29, 29 + 517/896, "ValidCoreChecks.P.emptyBands"⟩
def exactTemplate : Template := ⟨ctx, .baseline lowerer, 1/4, 0, 29, 29, "ValidCoreChecks.P.emptyBands"⟩

private theorem etaCast : (1/4 : ℝ) = ((1/4 : ℚ) : ℝ) := by norm_num

noncomputable def mixedAdmission : Admission mixedTemplate where
  cfg := retag etaCast cfg
  sameContext := retag_context etaCast cfg
  admissible := hP
  isolated := iso
  fits := fits
  capacity := capacity
  budget := by decide +kernel

noncomputable def exactAdmission : Admission exactTemplate where
  cfg := retag etaCast cfg
  sameContext := retag_context etaCast cfg
  admissible := hP
  isolated := iso
  fits := fun _ => ⟨trivial, trivial⟩
  capacity := capacity
  budget := by decide +kernel

def mixedFixture : Registered := ⟨mixedTemplate, capacity, ⟨mixedAdmission⟩⟩
def exactFixture : Registered := ⟨exactTemplate, capacity, ⟨exactAdmission⟩⟩

end ArithmeticAQFT.Submission.Fixtures
