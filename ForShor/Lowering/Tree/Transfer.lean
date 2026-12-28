import ForShor.ShorVerification.Implementation.Shor.Proofs.Correctness

/-!
# Factor-one transfer from state error to success probability

`probability_of_success_eval_dist` (`Shor/Proofs/Correctness.lean`) bounds the
loss of success probability by `2ε` for a state error `ε`. The weights of
`probability_of_success` lie in `[0,1]` and both outcome distributions sum to
`1`, so centring the weights at `1/2` halves the `ℓ¹` bound: the loss is at most
`ε`. Consequently an error pool `ε < δ` is enough for a success loss below `δ`
(`probability_of_success_pool_delta`), with no `δ/2` split.

* `probMeas_weighted_dist_one`: the state-level transfer.
* `probability_of_success_eval_dist_one`: the gate-level transfer.
* `probability_of_success_pool_delta`: the pool form.
* `Shor_correct_approx_uniform_of_modExp_bound_one`: the approximate Shor
  headline at factor one.

The factor is sharp: `probMeas_weighted_dist_one_sharp`
(`Tree/TransferSharp.lean`) shows no constant below `1` works, at the standard
model.
-/

namespace Shor
open Gate
open Operations
open Classical

section
variable {qs : QSemantics} [RegEncoding qs.Basis]


/-- The outcome probabilities of a unit state on `r` sum to `1` over any range
`Q ≥ 2 ^ regSize r` (outcomes past the register's range have probability `0`). -/
theorem sum_probMeas_eq_one_of_le [MeasureClass qs]
    (r : Reg) (Q : ℕ) (ψ : qs.State) (hψ : ‖ψ‖ = 1) (hQ : 2 ^ regSize r ≤ Q) :
    ∑ o : Fin Q, MeasureClass.probMeas (qs := qs) r o.1 ψ = 1 := by
  have h1 : ∀ n : ℕ, ∑ o : Fin n, MeasureClass.probMeas (qs := qs) r o.1 ψ
      = ∑ o ∈ Finset.range n, MeasureClass.probMeas (qs := qs) r o ψ := fun n =>
    Fin.sum_univ_eq_sum_range (fun o => MeasureClass.probMeas (qs := qs) r o ψ) n
  rw [h1 Q, ← Finset.sum_subset (Finset.range_subset_range.2 hQ), ← h1]
  · simp only [MeasureClass.probMeas]
    rw [measProj_full_norm_sq_sum r ψ, hψ, one_pow]
  · intro o ho hno
    rw [Finset.mem_range, not_lt] at hno
    simp [MeasureClass.probMeas, MeasureClass.measProj_zero_outOfRange (qs := qs) r o ψ hno]

/-- Centring: for a zero-sum vector `d` and weights in `[0,1]`,
`|Σ w d| ≤ (Σ |d|) / 2`. -/
theorem abs_weighted_sum_le_half_l1 {Q : ℕ} (d w : Fin Q → ℝ) (hd : ∑ o, d o = 0)
    (hw : ∀ o, 0 ≤ w o ∧ w o ≤ 1) :
    |∑ o, w o * d o| ≤ (∑ o, |d o|) / 2 := by
  have h : ∑ o, w o * d o = ∑ o, (w o - 1/2) * d o := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hd]; ring
  rw [h]
  calc |∑ o, (w o - 1/2) * d o| ≤ ∑ o, |(w o - 1/2) * d o| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ o, (1/2) * |d o| := by
        apply Finset.sum_le_sum
        intro o _
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        rw [abs_le]; have := hw o; constructor <;> linarith
    _ = (∑ o, |d o|) / 2 := by rw [← Finset.mul_sum]; ring

/-- **Factor-one transfer.** For unit `ψ`, `φ`, weights in `[0,1]` and
`2 ^ regSize r ≤ Q`, the weighted outcome probabilities differ by at most
`‖ψ - φ‖` (the factor `2` of `probMeas_weighted_dist` is not needed). -/
theorem probMeas_weighted_dist_one [MeasureClass qs] :
    ∀ (r : Reg) (Q : ℕ) (w : Fin Q → ℝ) (ψ φ : qs.State),
      (∀ o, 0 ≤ w o ∧ w o ≤ 1) →
      ‖ψ‖ = 1 →
      ‖φ‖ = 1 →
      2 ^ regSize r ≤ Q →
      |(∑ o : Fin Q, w o * MeasureClass.probMeas (qs := qs) r o.1 ψ)
        -
        (∑ o : Fin Q, w o * MeasureClass.probMeas (qs := qs) r o.1 φ)|
      ≤ ‖ψ - φ‖ := by
  intro r Q w ψ φ hw hψ hφ hQ
  have hd : ∑ o : Fin Q, (MeasureClass.probMeas (qs := qs) r o.1 ψ - MeasureClass.probMeas (qs := qs) r o.1 φ) = 0 := by
    rw [Finset.sum_sub_distrib, sum_probMeas_eq_one_of_le r Q ψ hψ hQ, sum_probMeas_eq_one_of_le r Q φ hφ hQ]; ring
  have h2 := abs_weighted_sum_le_half_l1 _ w hd hw
  have h3 := MeasureClass.probMeas_l1_dist (qs := qs) r Q ψ φ hψ hφ
  have h4 : (∑ o : Fin Q, w o * MeasureClass.probMeas (qs := qs) r o.1 ψ) - (∑ o : Fin Q, w o * MeasureClass.probMeas (qs := qs) r o.1 φ) = ∑ o : Fin Q, w o * (MeasureClass.probMeas (qs := qs) r o.1 ψ - MeasureClass.probMeas (qs := qs) r o.1 φ) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h4]; linarith


/-- **Gate-level factor-one transfer.** If the approximate and ideal circuits
send a unit input to states within `ε`, the success probability drops by at
most `ε` (not `2ε`). -/
theorem probability_of_success_eval_dist_one [MeasureClass qs] [GateSemanticsCore qs]
    (T : ℕ → ℕ) (verify : ℕ → Bool) (x : Reg) (r Q : ℕ)
    (Gapprox Gideal : Gate) (ψ : qs.State) (ε : ℝ)
    (hψ : ‖ψ‖ = 1)
    (hQ : 2 ^ regSize x ≤ Q)
    (hdist : ‖qs.eval Gapprox ψ - qs.eval Gideal ψ‖ ≤ ε) :
    probability_of_success (qs := qs) (T := T) (verify := verify)
        (x := x) (r := r) (Q := Q) (evalC := qs.eval) (C := Gapprox) (ψ := ψ)
      ≥
    probability_of_success (qs := qs) (T := T) (verify := verify)
        (x := x) (r := r) (Q := Q) (evalC := qs.eval) (C := Gideal) (ψ := ψ)
      - ε := by
  let ψA : qs.State := qs.eval Gapprox ψ
  let ψI : qs.State := qs.eval Gideal ψ
  have hψA : ‖ψA‖ = 1 := by
    dsimp [ψA]
    simpa [hψ] using (eval_norm_preserved (qs := qs) Gapprox ψ)
  have hψI : ‖ψI‖ = 1 := by
    dsimp [ψI]
    simpa [hψ] using (eval_norm_preserved (qs := qs) Gideal ψ)
  let w : Fin Q → ℝ := fun o => r_found (T := T) verify o.1 Q r
  have hw : ∀ o, 0 ≤ w o ∧ w o ≤ 1 := by
    intro o
    dsimp [w, r_found]
    by_cases h : OF_post (T := T) verify o.1 Q = r
    · simp [h]
    · simp [h]
  have hprob_dist :
      |probability_of_success (qs := qs) (T := T) (verify := verify)
          (x := x) (r := r) (Q := Q) (evalC := qs.eval) (C := Gapprox) (ψ := ψ)
        -
        probability_of_success (qs := qs) (T := T) (verify := verify)
          (x := x) (r := r) (Q := Q) (evalC := qs.eval) (C := Gideal) (ψ := ψ)|
      ≤ ‖qs.eval Gapprox ψ - qs.eval Gideal ψ‖ := by
    have hmain := probMeas_weighted_dist_one (qs := qs) x Q w ψA ψI hw hψA hψI hQ
    simpa [probability_of_success, MeasureClass.probMeas, ψA, ψI, w] using hmain
  exact lower_bound_of_abs_sub_le (le_trans hprob_dist hdist)


/-- **The pool is `δ`.** A state error `ε < δ` costs strictly less than `δ` of
success probability. -/
theorem probability_of_success_pool_delta [MeasureClass qs] [GateSemanticsCore qs]
    (T : ℕ → ℕ) (verify : ℕ → Bool) (x : Reg) (r Q : ℕ)
    (Gapprox Gideal : Gate) (ψ : qs.State) (ε δ : ℝ)
    (hψ : ‖ψ‖ = 1) (hQ : 2 ^ regSize x ≤ Q)
    (hdist : ‖qs.eval Gapprox ψ - qs.eval Gideal ψ‖ ≤ ε) (hpool : ε < δ) :
    probability_of_success (qs := qs) (T := T) (verify := verify)
        (x := x) (r := r) (Q := Q) (evalC := qs.eval) (C := Gapprox) (ψ := ψ)
      >
    probability_of_success (qs := qs) (T := T) (verify := verify)
        (x := x) (r := r) (Q := Q) (evalC := qs.eval) (C := Gideal) (ψ := ψ)
      - δ := by
  have h := probability_of_success_eval_dist_one (qs := qs) T verify x r Q Gapprox Gideal ψ ε hψ hQ hdist
  linarith



section C4
variable [MeasureClass qs]

/-- **Approximate Shor at factor one.** `Shor_correct_approx_uniform_of_modExp_bound`
with the transfer of `probability_of_success_eval_dist_one`: the success bound
loses `regSize x · √(2Kη)`, not twice that. -/
theorem Shor_correct_approx_uniform_of_modExp_bound_one
    [GateSemanticsFacts qs]
    (K : ℝ)
    (hmodExp :
      ∀ (η : ℝ) (cfg : ModExpConfig η) (ψ : qs.State),
        ModExpConfig.ValidUnitState qs cfg ψ →
        ‖qs.eval (ModExpConfig.approxGate cfg) ψ -
            qs.eval (ModExpConfig.idealGate qs cfg) ψ‖
          ≤ (regSize cfg.x : ℝ) * stepErr K η)
    (T : ℕ → ℕ)
    (hT : ContinuedFractionSearchComplete T) :
    ∀ (inst : ShorOrderFindingInstance)
      (x y w scratch : ExtReg) (flag : ℕ)
      (b0 : qs.Basis)
      (_hm : regSize x.active = Nat.log2 (2 * inst.N^2))
      (_hn : regSize y.active = Nat.log2 (2 * inst.N))
      (η : ℝ)
      (hsetup : ShorApproxSetup qs η inst.N x y w scratch flag b0),
      probability_of_success
          (qs := qs) (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := x.active)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize x.active)
          (evalC := qs.eval)
          (C := orderFindingApprox inst.a inst.N x y w scratch flag
            hsetup.circuit_workspace hsetup.step4_workspace)
          (ψ := qs.ket b0)
        ≥
      κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) -
        (regSize x.active : ℝ) * Real.sqrt (2 * (K * η)) := by
  intro inst x y w scratch flag b0 hm hn η hsetup
  let a := inst.a
  let N := inst.N
  have ha : 0 < a ∧ a < N := inst.range
  have hgcd : Nat.gcd a N = 1 := inst.coprime
  let cfg : ModExpConfig η := ShorApproxSetup.toModExpConfig ha hgcd hn hsetup

  let ψpre : qs.State :=
    qs.eval (initY1 y.active) (qs.eval (H_reg x.active) (qs.ket b0))

  have hxpos : 0 < regSize x.active := by
    have harg_ne : 2 * N ^ 2 ≠ 0 := by
      have hNpos : 0 < N := by
        omega
      positivity

    have hle_log : 1 ≤ Nat.log2 (2 * N ^ 2) := by
      rw [Nat.le_log2 harg_ne]
      have hNsq_pos : 0 < N ^ 2 := by
        have hNpos : 0 < N := by
          omega
        positivity
      exact Nat.mul_le_mul_left 2 hNsq_pos

    rw [hm]; unfold N at *
    omega

  have hpreValid :
      ψpre ∈ ValidAlgorithm1State qs N y w scratch flag := by
    simpa [ψpre] using
      (ShorApproxSetup.prepared_state_valid
        (qs := qs)
        ha
        hxpos
        hn
        hsetup)

  have hpreUnit : ‖ψpre‖ = 1 := by
    dsimp [ψpre]
    calc
      ‖qs.eval (initY1 y.active) (qs.eval (H_reg x.active) (qs.ket b0))‖
          =
          ‖qs.eval (H_reg x.active) (qs.ket b0)‖ := by
            simpa using
              (eval_norm_preserved qs
                (initY1 y.active)
                (qs.eval (H_reg x.active) (qs.ket b0)))
      _ = ‖qs.ket b0‖ := by
            simpa using
              (eval_norm_preserved qs (H_reg x.active) (qs.ket b0))
      _ = 1 := ket_norm_one qs b0

  have hpre :
      ModExpConfig.ValidUnitState qs cfg ψpre := by
    simpa [
      ModExpConfig.ValidUnitState,
      cfg,
      ShorApproxSetup.toModExpConfig
    ] using
      (And.intro hpreValid hpreUnit)

  let ε : ℝ := (regSize x.active : ℝ) * stepErr K η

  have hmid :
      ‖qs.eval
          (modExpApproxValid
            a N x.active y w scratch flag
            hsetup.circuit_workspace hsetup.step4_workspace)
          ψpre
        -
        qs.eval (modExpIdeal' (qs := qs) a N x.active y.active) ψpre‖
      ≤ ε := by
    simpa [
      ε,
      cfg,
      ShorApproxSetup.toModExpConfig,
      ModExpConfig.approxGate,
      ModExpConfig.idealGate
    ] using
      (hmodExp η cfg ψpre hpre)

  have hpost :
      ‖qs.eval (IQFT x)
          (qs.eval
            (modExpApproxValid
              a N x.active y w scratch flag
              hsetup.circuit_workspace hsetup.step4_workspace)
            ψpre)
        -
        qs.eval (IQFT x)
          (qs.eval (modExpIdeal' (qs := qs) a N x.active y.active) ψpre)‖
      ≤ ε := by
    exact dist_eval_common_suffix_le
      (qs := qs)
      (IQFT x)
      (modExpApproxValid
        a N x.active y w scratch flag
        hsetup.circuit_workspace hsetup.step4_workspace)
      (modExpIdeal' (qs := qs) a N x.active y.active)
      ψpre
      hmid

  have hdist_full :
      ‖qs.eval
          (orderFindingApprox a N x y w scratch flag
            hsetup.circuit_workspace hsetup.step4_workspace)
          (qs.ket b0)
        -
        qs.eval
          (orderFindingIdeal (qs := qs) a N x y)
          (qs.ket b0)‖
      ≤ ε := by
    simpa [
      orderFindingApprox,
      orderFindingIdeal,
      ψpre,
      qs.eval_seq
    ] using hpost

  let verify : ℕ → Bool :=
    fun d => decide ((a ^ d) % N = 1)

  let r : ℕ := ord a N hgcd
  let Q : ℕ := ASize x.active

  have htransfer :
      probability_of_success (qs := qs) (T := T)
        (verify := verify)
        (x := x.active) (r := r) (Q := Q)
        (evalC := qs.eval)
        (C := orderFindingApprox a N x y w scratch flag
          hsetup.circuit_workspace hsetup.step4_workspace)
        (ψ := qs.ket b0)
      ≥
      probability_of_success (qs := qs) (T := T)
        (verify := verify)
        (x := x.active) (r := r) (Q := Q)
        (evalC := qs.eval)
        (C := orderFindingIdeal (qs := qs) a N x y)
        (ψ := qs.ket b0)
      - ε := by
    exact probability_of_success_eval_dist_one
      (qs := qs)
      T
      verify
      x.active
      r
      Q
      (orderFindingApprox a N x y w scratch flag
        hsetup.circuit_workspace hsetup.step4_workspace)
      (orderFindingIdeal (qs := qs) a N x y)
      (qs.ket b0)
      ε
      (ket_norm_one qs b0)
      le_rfl
      hdist_full

  have hIdealInput :
      IdealOrderFindingInput qs x y b0 :=
    hsetup.toIdealOrderFindingInput

  have hideal :
      probability_of_success (qs := qs) (T := T)
        (verify := verify)
        (x := x.active) (r := r) (Q := Q)
        (evalC := qs.eval)
        (C := orderFindingIdeal (qs := qs) a N x y)
        (ψ := qs.ket b0)
      ≥ κ / Real.log ((Nat.log2 N : ℝ) + 1) := by
    simpa [verify, r, Q, a, N] using!
      (Shor_correct (qs := qs) T hT inst x y b0 hm hn hIdealInput)

  calc
    probability_of_success (qs := qs) (T := T)
        (verify := fun d => decide ((a ^ d) % N = 1))
        (x := x.active)
        (r := ord a N hgcd)
        (Q := ASize x.active)
        (evalC := qs.eval)
        (C := orderFindingApprox a N x y w scratch flag
          hsetup.circuit_workspace hsetup.step4_workspace)
        (ψ := qs.ket b0)
      ≥
        probability_of_success (qs := qs) (T := T)
          (verify := verify)
          (x := x.active)
          (r := r)
          (Q := Q)
          (evalC := qs.eval)
          (C := orderFindingIdeal (qs := qs) a N x y)
          (ψ := qs.ket b0)
        - ε := by
          simpa [verify, r, Q] using htransfer
    _ ≥
        κ / Real.log ((Nat.log2 N : ℝ) + 1) - ε := by
          exact sub_le_sub_right hideal ε
    _ =
        κ / Real.log ((Nat.log2 N : ℝ) + 1)
          - (regSize x.active : ℝ) *
              Real.sqrt (2 * (K * η)) := by
          simp [ε, stepErr]

end C4

end


end Shor
