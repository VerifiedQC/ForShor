import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickMenu
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5BandCorrect
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5BandWork35
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybQ

/-! # PP-19bk: measured J5 from a supplied gradient, with the work band charged once

The circuit and its ledger both use the banded lowering. The arithmetic-CT replacement
identifies the corresponding unbanded driver, but its work budget must not be added again.
-/

namespace Hybrid.J5Aqft.KickCert.PolicyFit.WorkBand

open Shor Shor.Readout Shor.QubitCount ArithmeticAQFT ArithmeticAQFT.Submission PhaseProductLowerer
open Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.KickCert Shor.AF.SF16 BandMerge

variable {P : ShorLoweringPolicy} {inst : ShorOrderFindingInstance} {m : ℕ}
  (b : Board P inst m) (σ : KScopes) (p : KParams)

def choice := AFSym.Driver.roleChoice { work := .arithmeticCT 35, scratch := .directCT 40 }

def rounds := regSize b.rl.x.active

noncomputable def core (mode : KMode) (j : ℕ) : LowGate :=
  let e := rounds b - 1 - j
  j5AqftCoreRKB P ((j5Run σ p b.rl).withMode mode) (j5Classifier b.rl) pilot [("work", 35)]
    (configContext (b.cfg e b.first)) (b.workspace e b.first)

noncomputable def run (mode : KMode) : MLowGate :=
  measuredCircuit b.rl.data.active (core b σ p mode) b.first (rounds b)

/-- In every mode, including ledger mode, the two choices give the same gate syntax. -/
theorem core_merged (mode : KMode) (j : ℕ) :
    let e := rounds b - 1 - j
    core b σ p mode j = j5AqftCoreRK P ((j5Run σ p b.rl).withMode mode) (j5Classifier b.rl)
      choice (configContext (b.cfg e b.first)) (b.workspace e b.first) :=
  pilot_gates P _ _ 35 _ _

theorem count (mode : KMode) : (run b σ p mode).measureCount = rounds b := by
  suffices h : ∀ n, (lowRounds (core b σ p mode) b.first n).measureCount = n by
    simpa only [run, measuredCircuit, MLowGate.measureCount, zero_add] using h (rounds b)
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [lowRounds_succ, lowRound, MLowGate.measureCount, ih]

noncomputable def input := runState Model.qs (j5Run σ p b.rl) RegEncoding.zero

/-- The data-one initialization commutes with attachment because it only acts below the catalyst. -/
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

/-- Rounding is read from the entire ledger-mode circuit, not an unbanded site count. -/
theorem ledger :
    epsOf p (ledgerUnitsM (run b σ p .ledger)) =
      ∑ j ∈ Finset.range (rounds b), kickEpsB P σ p b.rl pilot [("work", 35)]
        (configContext (b.cfg (rounds b - 1 - j) b.first)) (b.workspace (rounds b - 1 - j) b.first) := by
  rw [run, sf17_ledger_meas, sf17_epsOf_sum]
  rfl

/-- Record ℓ¹ distance to ideal semiclassical multiplication on the same attached data-one state. -/
noncomputable def distance : ℝ :=
  let actual := (run b σ p .gadget).eval (MState.init (input b σ p))
  let ideal := (semiclassicalIdeal inst.a inst.N (rounds b) b.rl.data.active b.first).eval
    (MState.init (att (j5Run σ p b.rl) b.start))
  ∑ w : List.Vector Bool (rounds b), |recordProb actual w.1 - recordProb ideal w.1|

def Estimate : Prop :=
  distance b σ p ≤ 2 * (epsOf p (ledgerUnitsM (run b σ p .ledger)) +
    (rounds b : ℝ) * ((4 * ctBound b.rl.scratch.width 40 : ℚ) +
      stepErr 1600 (Shor.Reference.referencePrecision m)) + ((1 / 4000 : ℚ) : ℝ))

theorem estimate (hP : P.Admissible) (hs : ScopesOK σ p) (hw : b.rl.work.width ≤ 2347)
    (hr : rounds b ≤ 4096) : Estimate b σ p := by
  let idx := fun j => rounds b - 1 - j
  have hn : 1 < inst.N := by have := inst.range; omega
  have h := pilot_measured (j5AqftK_measured P) hP σ p b.rl inst.a inst.N (rounds b)
    b.rl.data.active b.first b.side hn b.capacity inst.coprime b.first_out b.write_ctrl b.write_data
    (b.clean σ p) b.start b.start_range b.start_unit (fun j => b.cfg (idx j) b.first)
    (fun j => b.layout hs _ _) (fun j => b.iso _ _) (fun j => b.workspace _ _)
    (fun _ _ => ⟨rfl, rfl, rfl, b.control_eq b.mem⟩) (fun j _ => b.entry _ _)
    (1 / 4000) 35 (work35 hw hr)
  have budget (j : ℕ) : coreQFTBudget ⟨ofPolicyShaved P, pilot⟩ (configContext (b.cfg (idx j) b.first)) =
      4 * ctBound b.rl.scratch.width 40 := by
    change 2 * 0 + 2 * 0 + 4 * ctBound b.rl.scratch.width 40 = _
    rw [mul_zero, zero_add, zero_add]
  simp only [budget, add_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  unfold Estimate distance
  rw [run, measuredCircuit_eval, init_attached b σ p hs, ledger]
  simp only [mul_add, add_assoc] at h ⊢
  exact h

local notation "lvl" => Shor.Reference.m2048

/-- Agreement with the canonical J5 contexts for both execution and the ledger. -/
theorem run_eq (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) (σ : KScopes) (p : KParams) (mode : KMode) :
    let b := scBoard P hP inst lvl (size2048 inst hN)
    run b σ p mode = measuredCircuit b.rl.data.active
      (fun j => j5AqftCoreRKB P ((j5Run σ p b.rl).withMode mode) (j5Classifier b.rl) pilot [("work", 35)]
        (scCtx P inst lvl j) (sc_workspace P hP inst hN j)) b.first (rounds b) := by
  intro b
  apply congrArg (fun U => measuredCircuit b.rl.data.active U b.first (rounds b))
  funext j
  have congr_core {x y : ArithmeticContext} {hx : (ofPolicyShaved P).GateWorkspaceOK x.coreGate}
      {hy : (ofPolicyShaved P).GateWorkspaceOK y.coreGate} (h : x = y) :
      j5AqftCoreRKB P ((j5Run σ p b.rl).withMode mode) (j5Classifier b.rl) pilot [("work", 35)] x hx =
      j5AqftCoreRKB P ((j5Run σ p b.rl).withMode mode) (j5Classifier b.rl) pilot [("work", 35)] y hy := by
    subst y
    rfl
  exact congr_core (sc_context P hP inst hN j)

/-- Any admissible policy on the reference measured board at 2048 bits, both possible round counts. -/
theorem measured (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) (σ : KScopes) (p : KParams) (hs : ScopesOK σ p) :
    Estimate (scBoard P hP inst lvl (size2048 inst hN)) σ p := by
  obtain ⟨_, hw, _, hx⟩ := reference_widths_2048 hN
  apply estimate _ _ _ hP hs
  · exact ((PhaseProductLowerer.Reference.allocateReferenceLayout_work_width (ofPolicyShaved P) inst lvl).trans hw).le
  · have h : Shor.Reference.referenceXWidth inst ≤ 4096 := by omega
    exact (PhaseProductLowerer.Reference.allocateReferenceLayout_x_width (ofPolicyShaved P) inst lvl).trans_le h

end Hybrid.J5Aqft.KickCert.PolicyFit.WorkBand
