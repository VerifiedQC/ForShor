import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreePlainEligible
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickCells
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5TreeKickBand
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5BandWork35
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybQ

/-! # Tree J5 measured work band: actual circuit, supplied gradient, and a single family charge -/

namespace Hybrid.J5Aqft.KickCert.TreeWorkBand

open Shor Shor.Readout Shor.QubitCount ArithmeticAQFT ArithmeticAQFT.Submission PhaseProductLowerer
open Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.KickCert Shor.AF.SF16
open TreePilot TreeKickWalk BandMerge

def driver : AqftDriver := { scratch := .directCT 40 }
def combined : AqftDriver := { work := .arithmeticCT 35, scratch := .directCT 40 }
def cuts : Cuts := [("work", 35)]
def gradient : KParams := ⟨47, 0⟩

theorem merge_eq : merged (AFSym.Driver.roleChoice driver) cuts = AFSym.Driver.roleChoice combined := by
  funext r
  cases r <;> rfl

section Run

variable {P : ShorLoweringPolicy} {t : ShorLoweringTree} {inst : ShorOrderFindingInstance} {m : ℕ}
  (b : Board P t inst m) (σ : KScopes) (p : KParams)

def rounds := regSize b.rl.x.active

noncomputable def core (mode : KMode) (j : ℕ) : LowGate :=
  let e := rounds b - 1 - j
  j5AqftTreeCoreRKB P t ((j5Run σ p b.rl).withMode mode) (j5Classifier b.rl)
    (AFSym.Driver.roleChoice driver) cuts (configContext (b.cfg e b.first)) (b.workspace e b.first)

noncomputable def run (mode : KMode) : MLowGate :=
  measuredCircuit b.rl.data.active (core b σ p mode) b.first (rounds b)

/-- Work only. The identity holds before evaluation, for gadget and ledger alike. -/
theorem core_eq (mode : KMode) (j : ℕ) :
    let e := rounds b - 1 - j
    core b σ p mode j = j5AqftTreeCoreRK P t ((j5Run σ p b.rl).withMode mode) (j5Classifier b.rl)
      (AFSym.Driver.roleChoice combined) (configContext (b.cfg e b.first)) (b.workspace e b.first) := by
  rw [← merge_eq]
  exact tree_work_gates P t _ _ _ 35 _ _

theorem count (mode : KMode) : (run b σ p mode).measureCount = rounds b := by
  suffices h : ∀ n, (lowRounds (core b σ p mode) b.first n).measureCount = n by
    simpa only [run, measuredCircuit, MLowGate.measureCount, zero_add] using h (rounds b)
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [lowRounds_succ, lowRound, MLowGate.measureCount, ih]

noncomputable def input := runState Model.qs (j5Run σ p b.rl) RegEncoding.zero

theorem init_attached (hs : ScopesOK σ p) :
    Model.qs.eval (initY1 b.rl.data.active) (input b σ p) = att (j5Run σ p b.rl) b.start := by
  let k := j5Run σ p b.rl
  have hfit : LayoutFits (sf_catForm σ) p k.lay := sf16r2_catForm_fits σ p hs _ _
  have hzero : input b σ p = att k zeroKet := by
    unfold input
    rw [sf16r2_runState_eq]
    exact (sf16r2_Att_ket _ _ _ hfit _ (fun q _ => RegEncoding.bit_zero q)).symm
  have apart : ∀ q ∈ sf16r2_catSet k.lay, q ∉ (initY1Low b.rl.data.active).lowFootprint := by
    intro q hq hy
    have hlo := (sf_runLayout_ge σ p (layoutTop b.rl) (some (scratchHost b.rl))).1 q
      (List.mem_append_left _ hq)
    exact (not_lt_of_ge hlo) (sf_layoutTop_gt b.rl q
      (Or.inr (Or.inl (List.mem_append_left _ (sf_initY1Low_foot _ q hy)))))
  rw [hzero, ← evalL_initY1Low, ← measured_start b]
  exact sf_AttK_comm k _ apart zeroKet

/-- No initialization or readout surcharge: the sum is exactly the actual RKB run's ledger. -/
theorem ledger :
    epsOf p (ledgerUnitsM (run b σ p .ledger)) =
      ∑ j ∈ Finset.range (rounds b), kickEpsT P t σ p b.rl (AFSym.Driver.roleChoice combined)
        (configContext (b.cfg (rounds b - 1 - j) b.first)) (b.workspace (rounds b - 1 - j) b.first) := by
  rw [run, sf17_ledger_meas, sf17_epsOf_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [core_eq]
  rfl

noncomputable def distance : ℝ :=
  let actual := (run b σ p .gadget).eval (MState.init (input b σ p))
  let ideal := (semiclassicalIdeal inst.a inst.N (rounds b) b.rl.data.active b.first).eval
    (MState.init (att (j5Run σ p b.rl) b.start))
  ∑ w : List.Vector Bool (rounds b), |recordProb actual w.1 - recordProb ideal w.1|

private theorem work_charge (hw : b.rl.work.width ≤ 2347) (hr : rounds b ≤ 4096) :
    (rounds b : ℝ) * ((2 * ctBound b.rl.work.width 35 + 4 * ctBound b.rl.scratch.width 40 : ℚ) : ℝ) ≤
      (rounds b : ℝ) * ((4 * ctBound b.rl.scratch.width 40 : ℚ) : ℝ) + ((1 / 4000 : ℚ) : ℝ) := by
  let ctx := configContext (b.cfg 0 b.first)
  have h := (work_family (ofTreeShaved P t) (AFSym.Driver.roleChoice driver) rfl ctx 35 (rounds b)).trans_le
    (add_le_add_right (work35 hw hr).2 _)
  rw [show merged (AFSym.Driver.roleChoice driver) [("work", 35)] = _ from merge_eq] at h
  change (rounds b : ℚ) * (2 * ctBound b.rl.work.width 35 + 2 * 0 + 4 * ctBound b.rl.scratch.width 40) ≤
    (rounds b : ℚ) * (2 * 0 + 2 * 0 + 4 * ctBound b.rl.scratch.width 40) + 1 / 4000 at h
  simp only [mul_zero, add_zero, zero_add] at h
  exact_mod_cast h

def Estimate : Prop :=
  distance b σ p ≤ 2 * (epsOf p (ledgerUnitsM (run b σ p .ledger)) +
    (rounds b : ℝ) * ((4 * ctBound b.rl.scratch.width 40 : ℚ) +
      stepErr 1600 (Shor.Reference.referencePrecision m)) + ((1 / 4000 : ℚ) : ℝ))

private theorem accounting (k n total original step allowance : ℝ) (h : n * total ≤ n * original + allowance) :
    k + n * total + n * step ≤ k + n * (original + step) + allowance := by
  rw [mul_add]
  linarith

theorem estimate (hs : ScopesOK σ p) (hw : b.rl.work.width ≤ 2347) (hr : rounds b ≤ 4096)
    (base : b.Measured σ p (AFSym.Driver.roleChoice combined)) : Estimate b σ p := by
  let idx := fun j => rounds b - 1 - j
  have budget (j : ℕ) : coreQFTBudget ⟨ofTreeShaved P t, AFSym.Driver.roleChoice combined⟩
      (configContext (b.cfg (idx j) b.first)) =
      2 * ctBound b.rl.work.width 35 + 4 * ctBound b.rl.scratch.width 40 := by
    change 2 * ctBound b.rl.work.width 35 + 2 * 0 + 4 * ctBound b.rl.scratch.width 40 = _
    rw [mul_zero, add_zero]
  have actual : core b σ p .gadget =
      fun j => b.gate σ p (AFSym.Driver.roleChoice combined) (idx j) b.first :=
    funext fun j => core_eq b σ p .gadget j
  unfold Estimate distance
  rw [ledger, run, measuredCircuit_eval, init_attached b σ p hs, actual]
  refine base.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  change (∑ j ∈ Finset.range (rounds b), b.error σ p (AFSym.Driver.roleChoice combined) (idx j) b.first) ≤ _
  simp only [Board.error, budget, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact accounting _ _ _ _ _ _ (work_charge b hw hr)

end Run

local notation "lvl" => Shor.Reference.m2048

/-- The syntax used in the error theorem is exactly the syntax walked in TreeMenu. -/
theorem run_eq (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (σ : KScopes) (p : KParams) :
    let b := scBoard P t hP inst lvl (size2048 inst hN)
    run b σ p .gadget = j5AqftTreeSemiclassicalK P t σ p (AFSym.Driver.roleChoice combined)
      inst lvl (TreeMenu.sc_workspace P t hP inst hN) := by
  intro b
  apply congrArg (fun U => measuredCircuit b.rl.data.active U b.first (rounds b))
  funext j
  rw [core_eq]
  have congr_core {x y : ArithmeticContext} {hx : (ofTreeShaved P t).GateWorkspaceOK x.coreGate}
      {hy : (ofTreeShaved P t).GateWorkspaceOK y.coreGate} (e : x = y) :
      j5AqftTreeCoreRK P t (j5Run σ p b.rl) (j5Classifier b.rl) (AFSym.Driver.roleChoice combined) x hx =
      j5AqftTreeCoreRK P t (j5Run σ p b.rl) (j5Classifier b.rl) (AFSym.Driver.roleChoice combined) y hy := by
    subst y
    rfl
  exact congr_core (TreeMenu.sc_context P t hP inst hN j)

end Hybrid.J5Aqft.KickCert.TreeWorkBand
