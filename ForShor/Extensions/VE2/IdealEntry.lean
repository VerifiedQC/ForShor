import ForShor.Extensions.VE2.LoweredInputs
import ForShor.Extensions.VE2.IdealPrefix
import ForShor.Extensions.VE2.Proofs.U4Circuit
import ForShor.Extensions.W1.Proofs.RunSharpE

/-! Apply the window estimate at the actual entry state. The window theorem
itself belongs to P25/26. No telescope or readout error is used here. -/
namespace Shor.VE2.Native.RunLayout
open W1.RunSharp Compose

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {inst : ShorOrderFindingInstance}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  [MeasureClass qs] {b : qs.Basis} {i : ℕ}

theorem Inputs.round_ready (h : R.Inputs S inst qs b) (hi : i < R.sched.length) :
    R.RoundReady S qs b i := h.instanceFit.linked.round_ready h.initial hi

theorem ComparisonInputs.round_ready (h : R.ComparisonInputs S qs b) (hi : i < R.sched.length) :
    R.RoundReady S qs b i := h.route.round_ready h.initial hi

theorem ComparisonInputs.prefix_step (h : R.ComparisonInputs S qs b) (hi : i < R.sched.length)
    (step : (S i).WinStepClaim qs) :
    mnorm qs (((Run.pre S false i).eval (R.idealPrefix S qs b i)) -
      ((Run.pre S true i).eval (R.idealPrefix S qs b i))) ≤
      (S i).winBudget εe (allowanceFor 1) (allowanceFor 2) (allowanceFor 5) := by
  have l := h.route
  have w := l.link.window i hi
  have ready := h.round_ready hi
  have pad : regSize (S i).w.env.work.active = regSize (S i).w.env.data.active + 58 := by
    rw [← w.work, ← w.data, regSize, regSize, show R.work.width = 2106 from l.fixed.work,
      show R.data.width = 2048 from l.fixed.data]
  have signed : U4.SignedU4Spec qs (S i).sU4 (S i).w.env.N (regSize (S i).w.env.work.active)
      (S i).g ((S i).w.env.data.grow 1) (S i).w.env.work (S i).w.flag ((S i).U4Clean qs) := by
    obtain ⟨u⟩ := w.signed
    rw [u.sU4_eq]
    exact Reference.ve_p13_main qs _ u.n _ _ (S i).w.env.work.active ((S i).w.env.data.grow 1).active
      (S i).acc (S i).pad (S i).car _ u.N_lt rfl u.dc_width u.acc_width u.pad_width u.car_width u.nodup u.flag_out
  have bound := l.step hi (h.phases i hi) step (winOK_e pad) signed (Run.flag S i)
    (R.idealEntry S qs b i) ready.support ready.valid ready.mass.summable
  rw [ready.norm_one, mul_one] at bound
  exact bound

theorem Inputs.prefix_step (h : R.Inputs S inst qs b) (hi : i < R.sched.length)
    (step : (S i).WinStepClaim qs) :
    mnorm qs (((Run.pre S false i).eval (R.idealPrefix S qs b i)) -
      ((Run.pre S true i).eval (R.idealPrefix S qs b i))) ≤
      (S i).winBudget εe (allowanceFor 1) (allowanceFor 2) (allowanceFor 5) :=
  h.comparison.prefix_step hi step

#print axioms Inputs.round_ready
#print axioms Inputs.prefix_step
end Shor.VE2.Native.RunLayout
