import ApproxQFT.Submission.Adapter
import ApproxQFT.Submission.FixtureLayout
import ForShor.ShorVerification.Submission.Audit

namespace ArithmeticAQFT.Tests.LargeRegistered
open Shor Submission ValidCoreChecks

-- Keep the large inverse witness (2^30) out of every executable path in this smoke.
private def modulus : ℕ := 2^31 - 1
private def span (start width : ℕ) : Reg :=
  ⟨List.range' start width, List.nodup_range'⟩

private def block (start width reserve : ℕ) : ExtReg :=
  ExtReg.withReserve (span start width) (span (start + width) reserve) (by
    apply List.disjoint_left.mpr
    intro q h₁ h₂
    simp [span, List.mem_range'_1] at h₁ h₂
    omega)

private def data := block 0 31 3
private def work := block 34 35 2
private def scratch := block 71 69 2
private abbrev eta : ℚ := 1/4

local instance (e : ExtReg) (n : ℕ) : Decidable (e.CanGrow n) :=
  inferInstanceAs (Decidable (n ≤ e.capacity))
local instance (a b : ExtReg) : Decidable (a.OwnedDisjoint b) :=
  decidable_of_iff (∀ q ∈ a.ownedQubits, q ∉ b.ownedQubits) List.disjoint_left.symm

private theorem precision : Algorithm1Precision (eta : ℝ) data.active work.active := by
  have h : (eta : ℝ) = 1/4 := by norm_num [eta]
  rw [h]
  refine ⟨by norm_num, by norm_num, ?_⟩
  change 35 = 31 + algorithm1ExtraBits _
  have he : (2 + 1 / (2 * (1/4 : ℝ))) = (2 : ℝ)^2 := by norm_num
  rw [algorithm1ExtraBits, he, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
  norm_num

set_option maxRecDepth 8192 in
private def cfg : ModMulConfig (eta : ℝ) where
  env := { N := modulus, data := data, work := work, scratch := scratch,
           modulus_gt_one := by decide +kernel, data_capacity := by decide +kernel,
           precision := precision,
           circuit_workspace := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ }
  c := 2
  ctrl := 142
  flag := 143
  coprime := by decide +kernel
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

private def template := Template.ofConfig cfg (.baseline lowerer) 0 29 29 "ValidCoreChecks.P.emptyBands"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem capacity : lowerer.GateWorkspaceOK (configContext cfg).coreGate := by
  dsimp only [ArithmeticContext.coreGate, CmodMulInPlaceCore, step1, step2, step3, step4, step5,
    cmpLtNW, cmpLtNWDifference, fastConstMulInto, IQFT, Gate.PhaseProdUsing, Gate.CPhaseProdUsing,
    H_reg, regQubits, configContext, cfg, work, block, span, ExtReg.withReserve, List.foldl,
    PhaseProductLowerer.GateWorkspaceOK]
  all_goals repeat' first | decide +kernel | constructor

private def registration : Registered := ⟨template, capacity, ⟨{
  cfg := cfg
  sameContext := rfl
  admissible := hP
  fits := fun _ => ⟨trivial, trivial⟩
  isolated := fullControl_of_config cfg (by decide +kernel)
  capacity := capacity
  budget := by decide +kernel }⟩⟩

#assert_axioms registration

/-- Force the registered tree and price every emitted leaf under the fixture's compiler model. -/
private def run (r : Registered) : IO Unit := do
  let start ← IO.monoMsNow
  let count := LowGate.gateCount (upstreamAbstractModel P).toCostModel r.circuit
  unless count == 141705 do throw (IO.userError s!"unexpected registered gate count {count}")
  let elapsed := (← IO.monoMsNow) - start
  IO.println s!"large registered core: N={modulus}, c=2, data=31, work=35, carry=32, scratch=69, gates={count}, elapsed={elapsed} ms"

#eval run registration

end ArithmeticAQFT.Tests.LargeRegistered
