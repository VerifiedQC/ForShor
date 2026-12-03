import ForShor.ShorVerification.Implementation.Shor.Proofs.Correctness
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Workspace
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Dynamic

/-!
# `Shor.Proofs.Correctness` over an abstract phase-product lowerer

The policy-parameterized declarations of `Shor/Proofs/Correctness.lean`, with
`L : PhaseProductLowerer` in place of the policy. Declarations of that file that
do not mention the policy are used from it as they are; its private helpers
that the ported proofs need are repeated here, unchanged.
-/

namespace Shor

namespace PhaseProductLowerer
open Gate
open Operations
open Classical

variable {qs : QSemantics}
variable [RegEncoding qs.Basis]
variable [MeasureClass qs]

lemma probability_of_success_lowerGate_eq
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (L : PhaseProductLowerer)
    (hP : L.policy.Admissible)
    (T : ℕ → ℕ)
    (verify : ℕ → Bool)
    (x : Reg)
    (r Q : ℕ)
    (G : Gate)
    (hworkspace : GateWorkspaceOK L G)
    (ψ : qs.State)
    (hclean : GateWorkspaceCleanState qs L G hworkspace ψ) :
    probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs))
        (T := T) (verify := verify) (x := x) (r := r) (Q := Q)
        (C := lowerGate L G hworkspace) (ψ := ψ)
      =
    probability_of_success (qs := qs) (evalC := qs.eval)
        (T := T) (verify := verify) (x := x) (r := r) (Q := Q)
        (C := G) (ψ := ψ) := by
  have hEval :
      LowerGateClass.evalL
          (qs := qs)
          (lowerGate L G hworkspace)
          ψ
        =
      qs.eval G ψ :=
    lowerGate_correct
      qs
      L
      hP
      G
      hworkspace
      ψ
      hclean

  unfold probability_of_success MeasureClass.probMeas
  apply Finset.sum_congr rfl
  intro o ho
  rw [hEval]

/--
Whole-program lowering introduces no additional success-probability error.

This compares the low-level lowering of `orderFindingApprox` with the same
high-level approximate circuit. It does not compare the approximate circuit
with `orderFindingIdeal`.
-/
theorem orderFindingApproxLow_probability_eq
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (L : PhaseProductLowerer)
    (hP : L.policy.Admissible)
    (T : ℕ → ℕ)
    (verify : ℕ → Bool)
    (a N : ℕ)
    (x y work scratch : ExtReg)
    (flag : ℕ)
    (hmodWorkspace : ModMulCircuitWorkspaceOK y work)
    (hstep4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hLowerWorkspace : GateWorkspaceOK L
      (orderFindingApprox a N x y work scratch flag hmodWorkspace hstep4))
    (ψ : qs.State)
    (hclean : GateWorkspaceCleanState qs L
        (orderFindingApprox a N x y work scratch flag hmodWorkspace hstep4)
        hLowerWorkspace ψ)
    (r Q : ℕ) :
    probability_of_success
        (qs := qs)  (evalC := LowerGateClass.evalL (qs := qs))
        (T := T) (verify := verify) (x := x.active) (r := r)
        (Q := Q)
        (C := orderFindingApproxLow
            L a N x y work scratch flag
            hmodWorkspace hstep4 hLowerWorkspace)
        (ψ := ψ)
      =
    probability_of_success
        (qs := qs) (evalC := qs.eval)
        (T := T) (verify := verify) (x := x.active) (r := r)
        (Q := Q)
        (C := orderFindingApprox a N x y work scratch flag
          hmodWorkspace hstep4)
        (ψ := ψ) := by
  simpa only [orderFindingApproxLow] using
    (probability_of_success_lowerGate_eq
      (qs := qs)
      (L := L)
      hP
      (T := T)
      (verify := verify)
      (x := x.active)
      (r := r)
      (Q := Q)
      (G :=
        orderFindingApprox a N x y work scratch flag hmodWorkspace hstep4)
      (hworkspace := hLowerWorkspace)
      (ψ := ψ)
      (hclean := hclean))

theorem Shor_correct_approx_lowered_of_modExp_bound
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (K : ℝ)
    (hmodExp :
      ∀ (η : ℝ) (cfg : ModExpConfig η) (ψ : qs.State),
        ModExpConfig.ValidUnitState qs cfg ψ →
        ‖qs.eval (ModExpConfig.approxGate cfg) ψ -
            qs.eval (ModExpConfig.idealGate qs cfg) ψ‖
          ≤ (regSize cfg.x : ℝ) * stepErr K η)
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance)
    (L : PhaseProductLowerer)
    (hP : L.policy.Admissible)
    (x y work scratch : ExtReg) (flag : ℕ)
    (b0 : qs.Basis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N^2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (η : ℝ)
    (hready : LoweredShorReady
      qs L η inst.a inst.N x y work scratch flag b0) :
    probability_of_success
        (qs := qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := x.active)
        (r := ord inst.a inst.N inst.coprime)
        (Q := ASize x.active)
        (evalC := LowerGateClass.evalL (qs := qs))
        (C := orderFindingApproxLow L
          inst.a inst.N x y work scratch flag
          hready.toShorApproxSetup.circuit_workspace
          hready.toShorApproxSetup.step4_workspace
          hready.workspace)
        (ψ := qs.ket b0)
      ≥
    κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
      2 * (regSize x.active : ℝ) * Real.sqrt (2 * (K * η)) := by
  calc
    probability_of_success
        (qs := qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := x.active)
        (r := ord inst.a inst.N inst.coprime)
        (Q := ASize x.active)
        (evalC := LowerGateClass.evalL (qs := qs))
        (C := orderFindingApproxLow L
          inst.a inst.N x y work scratch flag
          hready.toShorApproxSetup.circuit_workspace
          hready.toShorApproxSetup.step4_workspace
          hready.workspace)
        (ψ := qs.ket b0)
      =
    probability_of_success
        (qs := qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := x.active)
        (r := ord inst.a inst.N inst.coprime)
        (Q := ASize x.active)
        (evalC := qs.eval)
        (C := orderFindingApprox inst.a inst.N x y work scratch flag
          hready.toShorApproxSetup.circuit_workspace
          hready.toShorApproxSetup.step4_workspace)
        (ψ := qs.ket b0) := by
      exact orderFindingApproxLow_probability_eq
        (qs := qs)
        (L := L)
        hP
        (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (a := inst.a) (N := inst.N)
        (x := x) (y := y) (work := work) (scratch := scratch) (flag := flag)
        (hmodWorkspace :=
          hready.toShorApproxSetup.circuit_workspace)
        (hstep4 :=
          hready.toShorApproxSetup.step4_workspace)
        (hLowerWorkspace := hready.workspace)
        (ψ := qs.ket b0)
        (hclean := hready.workspace_clean hP)
        (r := ord inst.a inst.N inst.coprime)
        (Q := ASize x.active)

    _ ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
        2 * (regSize x.active : ℝ) * Real.sqrt (2 * (K * η)) := by
      exact Shor_correct_approx_uniform_of_modExp_bound
        (qs := qs) K hmodExp T hT
        inst x y work scratch flag b0 hm hn η
        hready.toShorApproxSetup

/-- At any `η ≤ shorPrecision N x` the lowered approximate circuit keeps at
least half of the ideal success bound. `Main.lean` exports this as
`Shor_correct_approx_lowered`. -/
theorem Shor_correct_approx_lowered_at_shorPrecision
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) :
    ShorCorrectApproxLowered T hT := by
  intro inst P hP x y work scratch flag b0 hm hn η hη hready _hws
  have hmain :=
    Shor_correct_approx_lowered_of_modExp_bound (qs := qs) 1600
      (modExpApprox_valid_dist_1600 (qs := qs)) T hT
      inst P hP x y work scratch flag b0 hm hn η hready
  have hN : 2 ≤ inst.N := by
    have := inst.range
    omega
  have hlogNat : 0 < Nat.log2 inst.N := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_pos Nat.one_lt_two hN
  have hx : 1 ≤ regSize x.active := by
    rw [hm, Nat.log2_eq_log_two]
    exact Nat.log_pos Nat.one_lt_two (by nlinarith)
  have hloss := lowering_loss_le_half η inst.N hN x.active hx hη
  -- `linarith` sees `κ / log(L+1)` and `κ / (2 log(L+1))` as unrelated atoms, so relate them.
  have hLpos : (0 : ℝ) < (Nat.log2 inst.N : ℝ) := by exact_mod_cast hlogNat
  have hhalf :
      κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) - κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1))
        = κ / (2 * Real.log ((Nat.log2 inst.N : ℝ) + 1)) := by
    field_simp
    ring
  exact le_trans (by linarith [hloss, hhalf]) hmain

/-- End-to-end factoring with the lowered approximate circuit: at least half
of the bases are good, and for a good base the lowered circuit at any
`η ≤ shorPrecision N x` finds the order with probability at least
`κ / (2 · log(log₂ N + 1))`, from which a nontrivial factor follows. -/
def ShorEndToEndFactoringApproxLowered [GateSemanticsFacts qs] [LowerGateClass qs] (T : ℕ → ℕ)
    (_hT : ContinuedFractionSearchComplete T) (fact : ShorFactoringInstance) : Prop :=
  (2 * (successful_choices fact.N).card ≥ (valid_choices fact.N).card) ∧
  (∀ a ∈ successful_choices fact.N, ∃ (hgcd : Nat.gcd a fact.N = 1),
    (∀ (L : PhaseProductLowerer) (_hP : L.policy.Admissible) (x y work scratch : ExtReg) (flag : ℕ)
      (b0 : qs.Basis) (_hm : regSize x.active = Nat.log2 (2 * fact.N^2))
      (_hn : regSize y.active = Nat.log2 (2 * fact.N)) (η : ℝ)
      (_hη : η ≤ shorPrecision fact.N x.active)
      (hready : LoweredShorReady qs L η a fact.N x y work scratch flag b0)
      (hws : GateWorkspaceOK L hready.circuit),
      probability_of_success (qs := qs) (T := T)
        (verify := fun d => decide ((a ^ d) % fact.N = 1))
        (x := x.active) (r := ord a fact.N hgcd) (Q := ASize x.active)
        (evalC := LowerGateClass.evalL (qs := qs)) (C := lowerGate L hready.circuit hws)
        (ψ := qs.ket b0)
      ≥ κ / (2 * Real.log ((Nat.log2 fact.N : ℝ) + 1))) ∧
    (is_nontrivial_factor (Nat.gcd ((a ^ (ord a fact.N hgcd / 2)) - 1) fact.N) fact.N ∨
     is_nontrivial_factor (Nat.gcd ((a ^ (ord a fact.N hgcd / 2)) + 1) fact.N) fact.N))

/-- End-to-end factoring with the lowered approximate circuit: the classical
reduction (`shors_probability_bound`, `shors_classical_reduction`) with
`Shor_correct_approx_lowered_at_shorPrecision` as the quantum step. -/
theorem Shor_end_to_end_factoring_approx_lowered
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (fact : ShorFactoringInstance) :
    ShorEndToEndFactoringApproxLowered T hT fact := by
  have h_N : fact.N > 2 := fact.gt_two
  refine ⟨shors_probability_bound fact.N fact.odd (by omega) fact.not_prime_power, ?_⟩
  intro a ha
  obtain ⟨⟨ha1, ha2⟩, hgcd⟩ := success_eq_conditions a fact.N ha
  have h_succ : shor_success_conditions a (ord a fact.N hgcd) fact.N := by
    have h_a_is_succ : is_successful_choice a fact.N := by
      unfold successful_choices at ha
      simp_all
    unfold is_successful_choice is_period at h_a_is_succ
    obtain ⟨r, h_per, h_cond⟩ := h_a_is_succ
    have h_r_eq : r = ord a fact.N hgcd := by
      have h_bridge := is_period_ord a fact.N hgcd
      subst h_per
      simpa
    rwa [h_r_eq] at h_cond
  let inst : ShorOrderFindingInstance :=
    { a := a, N := fact.N, range := ⟨by omega, ha2⟩, coprime := hgcd }
  refine ⟨hgcd, ?_, shors_classical_reduction a (ord a fact.N hgcd) fact.N h_N ⟨ha1, ha2⟩ hgcd
    (is_period_ord a fact.N hgcd) h_succ⟩
  intro P hP x y work scratch flag b0 hm hn η hη hready hws
  exact Shor_correct_approx_lowered_at_shorPrecision (qs := qs) T hT inst P hP x y work scratch flag b0 hm hn η hη
    hready hws

/-- **The success probability of the lowered circuit, at any precision**, for
every phase-product lowerer whose policy is admissible: the proof of upstream's
`Shor_correct_approx_lowered_uniform` (`Shor/Main.lean`), which uses no gate
count. -/
theorem Shor_correct_approx_lowered_uniform
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) :
    ShorCorrectApproxLoweredUniform (qs := qs) T hT := by
  refine ⟨1600, by norm_num, le_refl _, ?_⟩
  intro inst L hP x y work scratch flag b0 hm hn η hready _hws
  exact Shor_correct_approx_lowered_of_modExp_bound (qs := qs) 1600
    (modExpApprox_valid_dist_1600 (qs := qs)) T hT
    inst L hP x y work scratch flag b0 hm hn η hready

/-- **The success probability of the lowered circuit at a precision chosen
from `N`**, for every phase-product lowerer whose policy is admissible. -/
theorem Shor_correct_approx_lowered
    [GateSemanticsFacts qs]
    [LowerGateClass qs]
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) :
    ShorCorrectApproxLowered (qs := qs) T hT :=
  Shor_correct_approx_lowered_at_shorPrecision T hT
