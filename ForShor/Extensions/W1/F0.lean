/-
Provenance (W1 task T0): port of `repos/IntegerFactorization_Benchmark_Repo/lean/sc23/KMYSuccess/F0.lean`
(Benchmark repository file commit 74a5bf4, written against ForShor 9992c394 as the `FastMultiplication` root) to
ForShor 7cbf0752d. Mechanical changes only:
* import root `FastMultiplication.` → `ForShor.`; namespace `KMYSuccess` → `Shor.W1.F0`;
* `tbits` (gone) → `regSize` (the two `unfold tbits;` steps dropped);
* `modExpApprox_valid_dist_2048` → `modExpApprox_valid_dist_1600`, and the constant `2048` → `1600` wherever it is
  ForShor's `K` (`stepErr`, `Real.sqrt (2 * (K * η))`, `Shor_correct_approx_uniform_of_modExp_bound K`);
* `OrderVerifier` (gone) → `ℕ → Bool`.
No statement or proof was otherwise changed. The family (e) record `FamilyEHyps` is kept verbatim for reference;
W1 does NOT instantiate it (its fields are named after IF's error terms): W1 uses its own record
`Shor.W1.W1RunHyps` (`W1/Statement.lean`).
-/
import ForShor.ShorVerification.Implementation.Shor.Main

/-!
# KMY_Pareto SC23 / S2 — target F0: per-run and per-factoring success composition

This file is the F0 deliverable of SC23 stage S2 (`results/sc23/SCOPING.json`, Q3_formal.targets F0).
It composes the per-run success probability of the two circuit families of KMY_Pareto

* family (a): ForShor PhaseProduct order finding (`src/kmy_pareto/sites/a_success.py`), and
* family (e): IntegerFactorization windowed PhaseTripleProduct (`src/kmy_pareto/sites/e_success.py`),

on top of what ForShor (HEAD 9992c394, sources byte-identical to `ForShor_variants/ForShor-pr`) already
proves, which is imported and USED, never re-assumed:

* `Shor.Shor_correct_approx_uniform_of_modExp_bound` (Proofs/Correctness.lean:621) at `K = 1600`, fed by
  `Shor.modExpApprox_valid_dist_1600` (ModExp.lean:497), which is built on
  `Shor.modMul_approx_valid_dist_uniform` (FinalModMul.lean:102);
* `Shor.probability_of_success_eval_dist` (Correctness.lean:98) and its state-level core
  `Shor.probMeas_weighted_dist` (Shared/Measurement.lean:475): the norm-to-probability transfer with
  ForShor's factor 2 (`|ΔP| ≤ 2‖ψ - φ‖`). Factor 1 (SC23 target F6) is NOT assumed anywhere here;
* `Shor.measProbAfter_orderFindingIdeal_eq_paper_formula` (NaiveShor/PhaseEstimation.lean:1164) and
  `Shor.shorPaperOutcomeProb` (OrderFindingAnalysis.lean:251): the ideal outcome distribution;
* `shors_probability_bound` (Factoring_Reduction/ProbabilityBound.lean:967) and
  `shors_classical_reduction` (Reduction.lean:83): the factoring step with its factor 1/2.

Every ingredient NOT proved in ForShor enters as an explicitly named hypothesis — a structure field or a
`Prop`-valued definition used as an explicit premise — never as an `axiom`:

| name          | content                                                        | source                       |
|---------------|----------------------------------------------------------------|------------------------------|
| `H_Thm3`      | `EkeraThm3`: Ekerå 2024 Thm 3 on `shorPaperOutcomeProb`        | arXiv:2201.07791 Thm 3       |
| `H_Thm1`      | `EkeraThm1`: Ekerå factoring-completely Thm 1                  | arXiv:2007.10044 Thm 1       |
| `H_Carm`      | `r < 2^m` etc. (Ekerå 2024 Claim 2 / Cor 3.3 side conditions)  | arXiv:2201.07791 Cor 3.3     |
| `H_sc`        | semiclassical readout = measurement of the coherent circuit    | Griffiths–Niu 1996           |
| `H_syn`       | R synthesized rotations, each ε in norm: total `R ε` (= δ/2)   | Ross–Selinger + hybrid arg.  |
| `H_stream`    | streaming Step-4 FourierGuardCompare norm error `E_step4`      | results/p3 certificates      |
| `H_ro`        | readout-rotation cutoff omission, norm                         | a_success.readout_rotations  |
| `H_IF`        | family (e) circuit terms, total variation                      | IF PROOF.2026-10-11 / of_budget |

Label after this file: both families FORMAL-CONDITIONAL.
-/

namespace Shor.W1.F0

open Shor
open Classical

/-! ## 0. Success functionals and the factor-2 transfer -/

section Generic

variable {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]

/-- Success probability of a classical post-processing with per-outcome success weight `w`
against an outcome distribution `p` on `Fin Q` (`p o` = probability of measuring `o`). -/
noncomputable def weightedSuccess (Q : ℕ) (w : ℕ → ℝ) (p : ℕ → ℝ) : ℝ :=
  ∑ o : Fin Q, w o.1 * p o.1

/-- Indicator weight: the post-processing `post` (outcome ↦ candidate order) returns exactly `r`. -/
noncomputable def hitWeight (post : ℕ → ℕ) (r : ℕ) : ℕ → ℝ :=
  fun o => if post o = r then 1 else 0

lemma hitWeight_mem (post : ℕ → ℕ) (r o : ℕ) : 0 ≤ hitWeight post r o ∧ hitWeight post r o ≤ 1 := by
  unfold hitWeight; split_ifs <;> norm_num

lemma r_found_mem (T : ℕ → ℕ) (verify : ℕ → Bool) (o Q r : ℕ) :
    0 ≤ r_found (T := T) verify o Q r ∧ r_found (T := T) verify o Q r ≤ 1 := by
  unfold r_found; split_ifs <;> norm_num

lemma probMeas_nonneg (x : Reg) (o : ℕ) (ψ : qs.State) :
    0 ≤ MeasureClass.probMeas (qs := qs) x o ψ := by
  rw [MeasureClass.probMeas_born]; positivity

/-- ForShor's `probability_of_success` is `weightedSuccess` with the `r_found` weight. -/
lemma probability_of_success_eq_weighted
    {Circuit : Type} (evalC : Circuit → qs.State → qs.State) (T : ℕ → ℕ) (verify : ℕ → Bool)
    (x : Reg) (r Q : ℕ) (C : Circuit) (ψ : qs.State) :
    probability_of_success (qs := qs) evalC T verify x r Q C ψ =
      weightedSuccess Q (fun o => r_found (T := T) verify o Q r)
        (fun o => MeasureClass.probMeas (qs := qs) x o (evalC C ψ)) := rfl

/-- **Factor-2 transfer (state level).** For unit states and weights in `[0,1]`,
`S(ψ) ≥ S(φ) - 2 ε` when `‖ψ - φ‖ ≤ ε`. This is ForShor's `probMeas_weighted_dist`
(Shared/Measurement.lean:475), the same inequality that `probability_of_success_eval_dist` uses;
the factor 2 is ForShor's, not the optimal 1 (F6, out of scope). -/
theorem transfer_factor2 (x : Reg) (Q : ℕ) (w : ℕ → ℝ) (hw : ∀ o, 0 ≤ w o ∧ w o ≤ 1)
    (ψ φ : qs.State) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {ε : ℝ} (h : ‖ψ - φ‖ ≤ ε) :
    weightedSuccess Q w (fun o => MeasureClass.probMeas (qs := qs) x o ψ) ≥
      weightedSuccess Q w (fun o => MeasureClass.probMeas (qs := qs) x o φ) - 2 * ε := by
  have hmain := probMeas_weighted_dist (qs := qs) x Q (fun o => w o.1) ψ φ (fun o => hw o.1) hψ hφ
  have hab := (abs_le.mp hmain).1
  unfold weightedSuccess
  linarith

/-- Physical outcome distribution → coherent state (H_sc rewriting). -/
lemma weightedSuccess_congr (Q : ℕ) (w p p' : ℕ → ℝ) (h : ∀ o, o < Q → p o = p' o) :
    weightedSuccess Q w p = weightedSuccess Q w p' := by
  unfold weightedSuccess
  exact Finset.sum_congr rfl (fun o _ => by rw [h o.1 o.2])

lemma weightedSuccess_nonneg (Q : ℕ) (w p : ℕ → ℝ) (hw : ∀ o, 0 ≤ w o) (hp : ∀ o, o < Q → 0 ≤ p o) :
    0 ≤ weightedSuccess Q w p := by
  unfold weightedSuccess
  exact Finset.sum_nonneg (fun o _ => mul_nonneg (hw o.1) (hp o.1 o.2))

/-- Indicator weights turn a weighted success into the mass of an event. -/
lemma weightedSuccess_hit_eq_event (Q : ℕ) (post : ℕ → ℕ) (r : ℕ) (p : ℕ → ℝ) :
    weightedSuccess Q (hitWeight post r) p =
      ∑ o ∈ (Finset.univ.filter (fun o : Fin Q => post o.1 = r)), p o.1 := by
  unfold weightedSuccess hitWeight
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl (fun o _ => by split_ifs <;> simp)

omit [RegEncoding qs.Basis] [MeasureClass qs] in
lemma norm_sub_le_three [RegEncoding qs.Basis] [MeasureClass qs] (a b c d : qs.State) :
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := by
  calc ‖a - d‖ ≤ ‖a - c‖ + ‖c - d‖ := norm_sub_le_norm_sub_add_norm_sub a c d
    _ ≤ (‖a - b‖ + ‖b - c‖) + ‖c - d‖ := by
        gcongr; exact norm_sub_le_norm_sub_add_norm_sub a b c

end Generic

/-! ## 1. Ekerå's theorems as named hypotheses (H_Thm3, H_Thm1) -/

/-- The single-run lower bound of Ekerå 2024 (arXiv:2201.07791) Thm 3, eq. (main-theorem-probability):
`(1 - (2/B + 1/B² + 1/(3B³))/π² - π² r (2B+1)/2^(m+ℓ)) · (1 - 1/(c log₂(c m)))`.
(Ekerå's `log` is base 2.) -/
noncomputable def ekeraThm3Bound (m ℓ B : ℕ) (c : ℝ) (r : ℕ) : ℝ :=
  (1 - (1 / Real.pi ^ 2) * (2 / (B : ℝ) + 1 / (B : ℝ) ^ 2 + 1 / (3 * (B : ℝ) ^ 3))
      - Real.pi ^ 2 * (r : ℝ) * (2 * (B : ℝ) + 1) / (2 : ℝ) ^ (m + ℓ))
    * (1 - 1 / (c * Real.logb 2 (c * (m : ℝ))))

/-- The `r`-free form used in Ekerå 2024 Cor 3.3 (`r / 2^(m+ℓ) < 1/√(2^(m+ℓ))`). -/
noncomputable def ekeraCorBound (m ℓ B : ℕ) (c : ℝ) : ℝ :=
  (1 - (1 / Real.pi ^ 2) * (2 / (B : ℝ) + 1 / (B : ℝ) ^ 2 + 1 / (3 * (B : ℝ) ^ 3))
      - Real.pi ^ 2 * (2 * (B : ℝ) + 1) / Real.sqrt ((2 : ℝ) ^ (m + ℓ)))
    * (1 - 1 / (c * Real.logb 2 (c * (m : ℝ))))

/-- **H_Thm3 (named hypothesis; Ekerå 2024, arXiv:2201.07791, Thm 3 "main theorem").**
For the order `r` of the instance and the classical post-processing `post m ℓ B c : outcome ↦ candidate`
(offsets `j-B..j+B`, continued fractions with denominator `< 2^m`, `cm`-smooth completion, minimum
verified candidate; IF `recovery.py:209-223 ekera_recover`), the ideal QPE outcome distribution on an
`(m+ℓ)`-bit exponent register recovers `r` with probability at least `ekeraThm3Bound`, for
`m, ℓ > 0` with `2^m > r`, `2^(m+ℓ) > r²`, `c ≥ 1` and `B ∈ [1, B_max)`,
`B_max = (2^(m+ℓ)/r - 1)/2` (equivalently `(2B+1) r < 2^(m+ℓ)`).

The ideal distribution is ForShor's `shorPaperOutcomeProb Q r` (Shor 1997 eq. (5.5)–(5.7) with ForShor's
IQFT sign convention), which `measProbAfter_orderFindingIdeal_eq_paper_formula` proves equal to the
ideal circuit's outcome law. Transcribing Ekerå's `P(j)` to `shorPaperOutcomeProb` (sign `j ↦ -j`,
which Ekerå's symmetric `±B` search is invariant under) is part of this hypothesis. Discharging it is
SC23 target F2. -/
def EkeraThm3 (r : ℕ) (post : ℕ → ℕ → ℕ → ℝ → ℕ → ℕ) : Prop :=
  ∀ (Q m ℓ B : ℕ) (c : ℝ), Q = 2 ^ (m + ℓ) → 0 < m → 0 < ℓ →
    r < 2 ^ m → r ^ 2 < 2 ^ (m + ℓ) → 1 ≤ B → (2 * B + 1) * r < 2 ^ (m + ℓ) → 1 ≤ c →
    ekeraThm3Bound m ℓ B c r ≤
      weightedSuccess Q (hitWeight (post m ℓ B c) r) (fun o => shorPaperOutcomeProb Q r o)

/-- The tail of Ekerå 2007.10044 Thm 1 (as used in Ekerå 2024 Cor 3.3):
`1 - 2^(-k) C(n,2) - 1/(2 σ² log₂²(σ l))`, `n` distinct prime factors, `l` the bit length of `N`,
`k` classical iterations, `σ ≥ 1` free (called `c` in 2007.10044). -/
noncomputable def ekeraThm1Tail (k nPrimes : ℕ) (σ : ℝ) (l : ℕ) : ℝ :=
  1 - (nPrimes.choose 2 : ℝ) / (2 : ℝ) ^ k - 1 / (2 * σ ^ 2 * (Real.logb 2 (σ * (l : ℝ))) ^ 2)

/-- `ℤ_N^*` as a finite set of representatives. -/
noncomputable def unitChoices (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun g => Nat.gcd g N = 1)

lemma one_mem_unitChoices {N : ℕ} (hN : 1 < N) : 1 ∈ unitChoices N := by
  simp [unitChoices, hN]

/-- **H_Thm1 (named hypothesis; Ekerå, "On completely factoring any integer efficiently in a single run of
an order-finding algorithm", arXiv:2007.10044, Thm 1).** `F g ∈ [0,1]` is the probability (over the
classical algorithm's own randomness) that the classical algorithm of 2007.10044, given `g` and its order,
returns the complete factorization of `N`; for `g` uniform on `ℤ_N^*` it succeeds except with probability
at most `2^(-k) C(n,2) + 1/(2σ² log²(σ l))`, i.e. the average of `F` is at least `tail`. Discharging it
(semiprime specialisation) is SC23 target F3. -/
structure EkeraThm1 (N : ℕ) (F : ℕ → ℝ) (tail : ℝ) : Prop where
  F_nonneg : ∀ g ∈ unitChoices N, 0 ≤ F g
  F_le_one : ∀ g ∈ unitChoices N, F g ≤ 1
  thm1 : tail ≤ (∑ g ∈ unitChoices N, F g) / (unitChoices N).card

/-- Factoring success of "draw `g` uniformly from `ℤ_N^*`, one quantum run + recovery (success
probability `pRec g`), then the classical algorithm of 2007.10044 (success probability `F g`,
independent randomness)". The product is a lower bound on the probability of complete factorization
(the event "order recovered and classical step succeeds"). -/
noncomputable def ekeraFactoringSuccess (N : ℕ) (pRec F : ℕ → ℝ) : ℝ :=
  (∑ g ∈ unitChoices N, pRec g * F g) / (unitChoices N).card

/-- **Ekerå factoring composition (proved).** A per-run recovery bound `pRec g ≥ P - E` that is uniform in
`g`, composed with `H_Thm1`, gives `p_fact ≥ P · tail - E`. -/
theorem ekera_factoring_compose {N : ℕ} (hN : 1 < N) {F pRec : ℕ → ℝ} {tail P E : ℝ}
    (H_Thm1 : EkeraThm1 N F tail) (htail : 0 ≤ tail) (hE : 0 ≤ E)
    (hrec : ∀ g ∈ unitChoices N, 0 ≤ pRec g ∧ P - E ≤ pRec g) :
    ekeraFactoringSuccess N pRec F ≥ P * tail - E := by
  set G := unitChoices N with hG
  have hcard : (0 : ℝ) < G.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, one_mem_unitChoices hN⟩
  set SF := ∑ g ∈ G, F g with hSF
  have hSF0 : 0 ≤ SF := Finset.sum_nonneg H_Thm1.F_nonneg
  have hSF1 : SF ≤ G.card := by
    calc SF ≤ ∑ _g ∈ G, (1 : ℝ) := Finset.sum_le_sum H_Thm1.F_le_one
      _ = G.card := by simp
  have havg : tail * G.card ≤ SF := by
    have := H_Thm1.thm1
    rw [le_div_iff₀ hcard] at this
    simpa [hSF] using this
  have htail1 : tail ≤ 1 := by nlinarith
  -- lower bound on the numerator
  have hnum_ge : (P - E) * SF ≤ ∑ g ∈ G, pRec g * F g := by
    rw [hSF, Finset.mul_sum]
    exact Finset.sum_le_sum (fun g hg => mul_le_mul_of_nonneg_right (hrec g hg).2 (H_Thm1.F_nonneg g hg))
  have hnum_nonneg : 0 ≤ ∑ g ∈ G, pRec g * F g :=
    Finset.sum_nonneg (fun g hg => mul_nonneg (hrec g hg).1 (H_Thm1.F_nonneg g hg))
  have key : (P * tail - E) * G.card ≤ ∑ g ∈ G, pRec g * F g := by
    by_cases hPE : 0 ≤ P - E
    · have h1 : (P - E) * (tail * G.card) ≤ (P - E) * SF := mul_le_mul_of_nonneg_left havg hPE
      nlinarith
    · by_cases hP : 0 ≤ P
      · have h1 : (P - E) * G.card ≤ (P - E) * SF := by
          exact mul_le_mul_of_nonpos_left hSF1 (by linarith)
        nlinarith
      · have : (P * tail - E) * G.card ≤ 0 := by
          apply mul_nonpos_of_nonpos_of_nonneg _ hcard.le
          nlinarith
        linarith
  unfold ekeraFactoringSuccess
  rw [← hG, ge_iff_le, le_div_iff₀ hcard]
  exact key

/-- Cor 3.3 step (proved): when `r² < 2^(m+ℓ)` and the smoothness factor is nonnegative, the `r`-free
bound is below Thm 3's bound. -/
theorem ekeraCorBound_le_thm3 (m ℓ B : ℕ) (c : ℝ) (r : ℕ) (hr2 : r ^ 2 < 2 ^ (m + ℓ))
    (hsmooth : 0 ≤ 1 - 1 / (c * Real.logb 2 (c * (m : ℝ)))) :
    ekeraCorBound m ℓ B c ≤ ekeraThm3Bound m ℓ B c r := by
  unfold ekeraCorBound ekeraThm3Bound
  apply mul_le_mul_of_nonneg_right _ hsmooth
  set Qr : ℝ := (2 : ℝ) ^ (m + ℓ) with hQr
  have hQ : 0 < Qr := by positivity
  have hsq : 0 < Real.sqrt Qr := Real.sqrt_pos.mpr hQ
  have hr_lt : (r : ℝ) < Real.sqrt Qr := by
    rw [Real.lt_sqrt (by positivity)]
    have : ((r ^ 2 : ℕ) : ℝ) < ((2 ^ (m + ℓ) : ℕ) : ℝ) := by exact_mod_cast hr2
    simpa [hQr] using this
  have hss : Real.sqrt Qr * Real.sqrt Qr = Qr := Real.mul_self_sqrt hQ.le
  -- r / Q ≤ 1 / √Q
  have hfrac : (r : ℝ) / Qr ≤ 1 / Real.sqrt Qr := by
    rw [div_le_div_iff₀ hQ hsq]
    nlinarith
  have hB : 0 ≤ Real.pi ^ 2 * (2 * (B : ℝ) + 1) := by positivity
  have : Real.pi ^ 2 * (r : ℝ) * (2 * (B : ℝ) + 1) / Qr ≤ Real.pi ^ 2 * (2 * (B : ℝ) + 1) / Real.sqrt Qr := by
    have e1 : Real.pi ^ 2 * (r : ℝ) * (2 * (B : ℝ) + 1) / Qr = (Real.pi ^ 2 * (2 * (B : ℝ) + 1)) * ((r : ℝ) / Qr) := by
      ring
    have e2 : Real.pi ^ 2 * (2 * (B : ℝ) + 1) / Real.sqrt Qr = (Real.pi ^ 2 * (2 * (B : ℝ) + 1)) * (1 / Real.sqrt Qr) := by
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hfrac hB
  linarith

/-! ## 2. Family (a): named non-Lean hypotheses on top of ForShor's approximate circuit -/

section FamilyA

variable (qs : QSemantics) [RegEncoding qs.Basis] [MeasureClass qs]

/-- **Named hypotheses for one run of a family (a) circuit** (KMY ForShor-PhaseProduct order finding,
`src/kmy_pareto/sites/a_success.py`), relative to the state `ψref` that ForShor's approximate circuit
`orderFindingApprox` prepares (η-approximate modular multiplication, Steps 3/4 exact, full IQFT, exact
gates). Lowering to PhaseProduct adds nothing (ForShor `orderFindingApproxLow_probability_eq`).
The coherent chain is `ψref →(H_stream) ψstream →(H_ro) ψcut →(H_syn) ψsyn`, and the physical run's
outcome law is `pPhys`. All norms are on ForShor's `qs.State`. -/
structure FamilyAHyps (ψref : qs.State) (x : Reg) (Q : ℕ) (εstep4 εro : ℝ) (R : ℕ) (εrot : ℝ) where
  /-- Outcome distribution of the physical (semiclassical, synthesized, streamed) run. -/
  pPhys : ℕ → ℝ
  /-- Coherent state with streaming Step 4 (FourierGuardCompare), exact rotations, full IQFT. -/
  ψstream : qs.State
  /-- Same with the readout-rotation cutoff applied. -/
  ψcut : qs.State
  /-- Same with every non-Clifford rotation replaced by its Clifford+T word: the coherent counterpart of
  the physical circuit. -/
  ψsyn : qs.State
  /-- The synthesized circuit is unitary (Clifford+T words are exactly unitary). -/
  unit_syn : ‖ψsyn‖ = 1
  /-- **H_stream** (KMY streaming Step 4): replacing ForShor's materialized `cmpLtNW` Step 4 by the
  streaming FourierGuardCompare moves the final state by at most `E_step4 = (2n-1) eps_op(g)` in norm
  (`a_success.errors` "step4_stream"; `forshor_a_stream.eps_op`, certified in results/p3; 0 when
  `g ≥ m` or materialized). Not in ForShor's Lean. -/
  H_stream : ‖ψstream - ψref‖ ≤ εstep4
  /-- **H_ro** (readout cutoff): dropping the semiclassical-readout correction rotations below the cutoff
  moves the state by at most `2π Σ_{k>cutoff} (L-k+1) 2^-k` (`a_success.readout_rotations`, IF
  `of_budget.py:54-56`); `0` for the default 'combined' full-precision readout. -/
  H_ro : ‖ψcut - ψstream‖ ≤ εro
  /-- **H_syn** (rotation synthesis, the δ/2 term): the `R` non-Clifford rotations are each replaced by a
  Ross–Selinger Clifford+T word within `ε` in operator norm; by the hybrid argument (Bernstein–Vazirani;
  Nielsen–Chuang eq. (4.63)) the final state moves by at most `R ε`; the project sets `ε = δ/(2R)`
  (CONVENTIONS §4; `a_success.T_run`), so `R ε = δ/2`. -/
  H_syn : ‖ψsyn - ψcut‖ ≤ (R : ℝ) * εrot
  /-- **H_sc** (semiclassical readout; Griffiths–Niu, PRL 76, 3228 (1996)): the one-control-qubit,
  feed-forward readout yields the same outcome distribution as measuring the exponent register `x` of
  the coherent circuit after the full IQFT. Not in ForShor's Lean (no mid-circuit measurement). -/
  H_sc : ∀ o, o < Q → pPhys o = MeasureClass.probMeas (qs := qs) x o ψsyn

variable {qs}

/-- The reference state of family (a): ForShor's approximate order-finding circuit on `|b0⟩`. -/
noncomputable abbrev forshorRef [GateSemanticsCore qs] (inst : ShorOrderFindingInstance) (x y w scratch : ExtReg) (flag : ℕ)
    (b0 : qs.Basis) {η : ℝ} (hsetup : ShorApproxSetup qs η inst.N x y w scratch flag b0) : qs.State :=
  qs.eval (orderFindingApprox inst.a inst.N x y w scratch flag
    hsetup.circuit_workspace hsetup.step4_workspace) (qs.ket b0)

omit [MeasureClass qs] in
lemma forshorRef_unit [MeasureClass qs]
    [GateSemanticsFacts qs] (inst : ShorOrderFindingInstance) (x y w scratch : ExtReg)
    (flag : ℕ) (b0 : qs.Basis) {η : ℝ} (hsetup : ShorApproxSetup qs η inst.N x y w scratch flag b0) :
    ‖forshorRef inst x y w scratch flag b0 hsetup‖ = 1 := by
  unfold forshorRef
  rw [eval_norm_preserved qs, ket_norm_one qs b0]

lemma FamilyAHyps.dist_le {ψref : qs.State} {x : Reg} {Q : ℕ} {εstep4 εro : ℝ} {R : ℕ} {εrot : ℝ}
    (H : FamilyAHyps qs ψref x Q εstep4 εro R εrot) :
    ‖H.ψsyn - ψref‖ ≤ εstep4 + εro + (R : ℝ) * εrot := by
  have := norm_sub_le_three H.ψsyn H.ψcut H.ψstream ψref
  linarith [H.H_stream, H.H_ro, H.H_syn]

/-- **Family (a), law (i), one run — FORMAL-CONDITIONAL (H_stream, H_ro, H_syn, H_sc).**
ForShor's continued-fraction post-processing (`OF_post`, success = `r_found`) on the physical run:

`p_OF ≥ κ / ln(log₂N + 1) - 2·regSize·√(2·1600·η) - 2·(E_step4 + E_ro + R ε)`.

The first two terms are ForShor's theorem `Shor_correct_approx_uniform_of_modExp_bound` at `K = 1600`
(`modExpApprox_valid_dist_1600`, from `modMul_approx_valid_dist_uniform`), used, not assumed; the factor
2 on the added terms is ForShor's `probMeas_weighted_dist`. -/
theorem familyA_lawI_run [GateSemanticsFacts qs]
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (x y w scratch : ExtReg) (flag : ℕ) (b0 : qs.Basis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (η : ℝ) (hsetup : ShorApproxSetup qs η inst.N x y w scratch flag b0)
    {εstep4 εro εrot : ℝ} {R : ℕ}
    (H : FamilyAHyps qs (forshorRef inst x y w scratch flag b0 hsetup) x.active (ASize x.active)
      εstep4 εro R εrot) :
    weightedSuccess (ASize x.active)
        (fun o => r_found (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o (ASize x.active)
          (ord inst.a inst.N inst.coprime))
        H.pPhys
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
          - 2 * (regSize x.active : ℝ) * Real.sqrt (2 * (1600 * η))
          - 2 * (εstep4 + εro + (R : ℝ) * εrot) := by
  -- ForShor's proved approximate-circuit bound, K = 1600.
  have hFS :=
    Shor_correct_approx_uniform_of_modExp_bound (qs := qs) 1600 (modExpApprox_valid_dist_1600 qs)
      T hT inst x y w scratch flag b0 hm hn η hsetup
  rw [probability_of_success_eq_weighted] at hFS
  -- H_sc: the physical law is the coherent law of ψsyn.
  rw [weightedSuccess_congr _ _ H.pPhys (fun o => MeasureClass.probMeas (qs := qs) x.active o H.ψsyn) H.H_sc]
  -- factor-2 transfer from ψsyn to ForShor's reference state.
  have htr := transfer_factor2 (qs := qs) x.active (ASize x.active)
    (fun o => r_found (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o (ASize x.active)
      (ord inst.a inst.N inst.coprime))
    (fun o => r_found_mem _ _ _ _ _) H.ψsyn (forshorRef inst x y w scratch flag b0 hsetup)
    H.unit_syn (forshorRef_unit inst x y w scratch flag b0 hsetup) H.dist_le
  unfold forshorRef at htr
  linarith

/-- **Family (a), law (i), one run, at rotation budget δ.** With `R > 0` rotations each synthesized to
`ε = δ/(2R)` (project convention), the synthesis term is `2 · δ/2 = δ`. -/
theorem familyA_lawI_run_delta [GateSemanticsFacts qs]
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (x y w scratch : ExtReg) (flag : ℕ) (b0 : qs.Basis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (η : ℝ) (hsetup : ShorApproxSetup qs η inst.N x y w scratch flag b0)
    {εstep4 εro δ : ℝ} {R : ℕ} (hR : 0 < R)
    (H : FamilyAHyps qs (forshorRef inst x y w scratch flag b0 hsetup) x.active (ASize x.active)
      εstep4 εro R (δ / (2 * R))) :
    weightedSuccess (ASize x.active)
        (fun o => r_found (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o (ASize x.active)
          (ord inst.a inst.N inst.coprime))
        H.pPhys
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
          - 2 * (regSize x.active : ℝ) * Real.sqrt (2 * (1600 * η))
          - 2 * (εstep4 + εro) - δ := by
  have h := familyA_lawI_run T hT inst x y w scratch flag b0 hm hn η hsetup H
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hRe : (R : ℝ) * (δ / (2 * R)) = δ / 2 := by field_simp
  rw [hRe] at h
  linarith

/-- **Gate-level form of the (a) transfer**, using ForShor's `probability_of_success_eval_dist` directly:
any ForShor `Gate` within `ε` (in norm, on `|b0⟩`) of `orderFindingApprox` succeeds with probability at
least ForShor's bound minus `2 ε`. (The KMY Clifford+T circuit itself is not a ForShor `Gate` — the gate
set has no `T`/`Rz` — which is why `familyA_lawI_run` works at the state level.) -/
theorem familyA_lawI_gate [GateSemanticsFacts qs]
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    (inst : ShorOrderFindingInstance) (x y w scratch : ExtReg) (flag : ℕ) (b0 : qs.Basis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (η : ℝ) (hsetup : ShorApproxSetup qs η inst.N x y w scratch flag b0)
    (G : Gate) (ε : ℝ)
    (hdist : ‖qs.eval G (qs.ket b0) - forshorRef inst x y w scratch flag b0 hsetup‖ ≤ ε) :
    probability_of_success (qs := qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := x.active) (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
        (evalC := qs.eval) (C := G) (ψ := qs.ket b0)
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)
          - 2 * (regSize x.active : ℝ) * Real.sqrt (2 * (1600 * η)) - 2 * ε := by
  unfold forshorRef at hdist
  have hFS :=
    Shor_correct_approx_uniform_of_modExp_bound (qs := qs) 1600 (modExpApprox_valid_dist_1600 qs)
      T hT inst x y w scratch flag b0 hm hn η hsetup
  have htr := probability_of_success_eval_dist (qs := qs) T
    (fun d => decide ((inst.a ^ d) % inst.N = 1)) x.active (ord inst.a inst.N inst.coprime)
    (ASize x.active) G
    (orderFindingApprox inst.a inst.N x y w scratch flag hsetup.circuit_workspace hsetup.step4_workspace)
    (qs.ket b0) ε (ket_norm_one qs b0) hdist
  linarith

omit [MeasureClass qs] in
/-- ForShor's approximate circuit is within `regSize · stepErr 1600 η` of the ideal circuit, in norm.
This is the distance step inside ForShor's proof of `Shor_correct_approx_uniform_of_modExp_bound`
(Correctness.lean:621-777), re-derived here from ForShor's public lemmas
(`modExpApprox_valid_dist_1600`, `ShorApproxSetup.prepared_state_valid`, `dist_eval_common_suffix_le`)
because ForShor exports it only at the probability level. -/
theorem orderFindingApprox_dist_ideal [MeasureClass qs] [GateSemanticsFacts qs]
    (inst : ShorOrderFindingInstance) (x y w scratch : ExtReg) (flag : ℕ) (b0 : qs.Basis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (η : ℝ) (hsetup : ShorApproxSetup qs η inst.N x y w scratch flag b0) :
    ‖forshorRef inst x y w scratch flag b0 hsetup
        - qs.eval (orderFindingIdeal (qs := qs) inst.a inst.N x y) (qs.ket b0)‖
      ≤ (regSize x.active : ℝ) * stepErr 1600 η := by
  let a := inst.a
  let N := inst.N
  have ha : 0 < a ∧ a < N := inst.range
  have hgcd : Nat.gcd a N = 1 := inst.coprime
  let cfg : ModExpConfig η := ShorApproxSetup.toModExpConfig ha hgcd hn hsetup
  let ψpre : qs.State :=
    qs.eval (initY1 y.active) (qs.eval (H_reg x.active) (qs.ket b0))
  have hxpos : 0 < regSize x.active := by
    have harg_ne : 2 * N ^ 2 ≠ 0 := by
      have hNpos : 0 < N := by omega
      positivity
    have hle_log : 1 ≤ Nat.log2 (2 * N ^ 2) := by
      rw [Nat.le_log2 harg_ne]
      have hNsq_pos : 0 < N ^ 2 := by
        have hNpos : 0 < N := by omega
        positivity
      exact Nat.mul_le_mul_left 2 hNsq_pos
    rw [hm]; unfold N at *
    omega
  have hpreValid : ψpre ∈ ValidAlgorithm1State qs N y w scratch flag := by
    simpa [ψpre] using
      (ShorApproxSetup.prepared_state_valid (qs := qs) ha hxpos hn hsetup)
  have hpreUnit : ‖ψpre‖ = 1 := by
    dsimp [ψpre]
    rw [eval_norm_preserved qs, eval_norm_preserved qs, ket_norm_one qs b0]
  have hpre : ModExpConfig.ValidUnitState qs cfg ψpre := by
    simpa [ModExpConfig.ValidUnitState, cfg, ShorApproxSetup.toModExpConfig] using
      (And.intro hpreValid hpreUnit)
  let ε : ℝ := (regSize x.active : ℝ) * stepErr 1600 η
  have hmid :
      ‖qs.eval (modExpApproxValid a N x.active y w scratch flag
            hsetup.circuit_workspace hsetup.step4_workspace) ψpre
        - qs.eval (modExpIdeal' (qs := qs) a N x.active y.active) ψpre‖ ≤ ε := by
    simpa [ε, cfg, ShorApproxSetup.toModExpConfig, ModExpConfig.approxGate,
      ModExpConfig.idealGate] using (modExpApprox_valid_dist_1600 qs η cfg ψpre hpre)
  have hpost :
      ‖qs.eval (IQFT x) (qs.eval (modExpApproxValid a N x.active y w scratch flag
            hsetup.circuit_workspace hsetup.step4_workspace) ψpre)
        - qs.eval (IQFT x) (qs.eval (modExpIdeal' (qs := qs) a N x.active y.active) ψpre)‖ ≤ ε :=
    dist_eval_common_suffix_le (qs := qs) (IQFT x)
      (modExpApproxValid a N x.active y w scratch flag hsetup.circuit_workspace hsetup.step4_workspace)
      (modExpIdeal' (qs := qs) a N x.active y.active) ψpre hmid
  unfold forshorRef
  simpa [orderFindingApprox, orderFindingIdeal, ψpre, qs.eval_seq] using hpost

/-- **Family (a), law (ii), one run — FORMAL-CONDITIONAL (H_Thm3, H_stream, H_ro, H_syn, H_sc).**
Same physical circuit, Ekerå's post-processing `post m ℓ B c` instead of ForShor's `OF_post`
(`a_success.success(recovery='ekera')`). The register split is `regSize x = m + ℓ` (ForShor's
`log₂(2N²)`, 4095 at the fixture). The ideal law is ForShor's (`measProbAfter_orderFindingIdeal_eq_paper_formula`);
the η term is ForShor's (`orderFindingApprox_dist_ideal`). -/
theorem familyA_lawII_run [GateSemanticsFacts qs]
    (inst : ShorOrderFindingInstance) (x y w scratch : ExtReg) (flag : ℕ) (b0 : qs.Basis)
    (hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2))
    (hn : regSize y.active = Nat.log2 (2 * inst.N))
    (η : ℝ) (hsetup : ShorApproxSetup qs η inst.N x y w scratch flag b0)
    (post : ℕ → ℕ → ℕ → ℝ → ℕ → ℕ)
    (H_Thm3 : EkeraThm3 (ord inst.a inst.N inst.coprime) post)
    (m ℓ B : ℕ) (c : ℝ) (hml : regSize x.active = m + ℓ) (hm0 : 0 < m) (hℓ0 : 0 < ℓ)
    (H_Carm : ord inst.a inst.N inst.coprime < 2 ^ m)
    (hB : 1 ≤ B) (hBmax : (2 * B + 1) * ord inst.a inst.N inst.coprime < 2 ^ (m + ℓ)) (hc : 1 ≤ c)
    {εstep4 εro εrot : ℝ} {R : ℕ}
    (H : FamilyAHyps qs (forshorRef inst x y w scratch flag b0 hsetup) x.active (ASize x.active)
      εstep4 εro R εrot) :
    weightedSuccess (ASize x.active) (hitWeight (post m ℓ B c) (ord inst.a inst.N inst.coprime)) H.pPhys
      ≥ ekeraThm3Bound m ℓ B c (ord inst.a inst.N inst.coprime)
          - 2 * ((regSize x.active : ℝ) * stepErr 1600 η)
          - 2 * (εstep4 + εro + (R : ℝ) * εrot) := by
  set r := ord inst.a inst.N inst.coprime with hr
  have hsetting : BasicSetting inst.a r inst.N (regSize x.active) (regSize y.active) :=
    basicSetting_of_shor_instance inst _ _ hm hn
  have hinput : IdealOrderFindingInput qs x y b0 := hsetup.toIdealOrderFindingInput
  have hpre := eval_orderFindingIdeal_prefix (qs := qs) inst x y b0 hsetting hinput
  -- r² < Q from ForShor's BasicSetting (N² < 2^m', r < N).
  have hr2 : r ^ 2 < 2 ^ (m + ℓ) := by
    rw [← hml]
    have hrN : r < inst.N := (shor_order_parameter_bounds hsetting).2.1
    have hN2 : inst.N ^ 2 < 2 ^ regSize x.active := hsetting.2.2.2.1
    calc r ^ 2 < inst.N ^ 2 := Nat.pow_lt_pow_left hrN (by norm_num)
      _ < 2 ^ regSize x.active := hN2
  have hQ : ASize x.active = 2 ^ (m + ℓ) := by simp [ASize, hml]
  -- ideal success = Ekerå's sum over shorPaperOutcomeProb
  have hideal_eq :
      weightedSuccess (ASize x.active) (hitWeight (post m ℓ B c) r)
          (fun o => MeasureClass.probMeas (qs := qs) x.active o
            (qs.eval (orderFindingIdeal (qs := qs) inst.a inst.N x y) (qs.ket b0)))
        = weightedSuccess (ASize x.active) (hitWeight (post m ℓ B c) r)
            (fun o => shorPaperOutcomeProb (ASize x.active) r o) := by
    unfold weightedSuccess
    refine Finset.sum_congr rfl (fun o _ => ?_)
    dsimp only
    rw [measProbAfter_orderFindingIdeal_eq_paper_formula (qs := qs) inst x y b0 hsetting hinput hpre o]
  have hThm3 := H_Thm3 (ASize x.active) m ℓ B c hQ hm0 hℓ0 H_Carm hr2 hB hBmax hc
  -- distances
  have hdist : ‖H.ψsyn - qs.eval (orderFindingIdeal (qs := qs) inst.a inst.N x y) (qs.ket b0)‖
      ≤ (regSize x.active : ℝ) * stepErr 1600 η + (εstep4 + εro + (R : ℝ) * εrot) := by
    have h1 := H.dist_le
    have h2 := orderFindingApprox_dist_ideal inst x y w scratch flag b0 hm hn η hsetup
    calc _ ≤ ‖H.ψsyn - forshorRef inst x y w scratch flag b0 hsetup‖
          + ‖forshorRef inst x y w scratch flag b0 hsetup
              - qs.eval (orderFindingIdeal (qs := qs) inst.a inst.N x y) (qs.ket b0)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith
  have hunitI : ‖qs.eval (orderFindingIdeal (qs := qs) inst.a inst.N x y) (qs.ket b0)‖ = 1 := by
    rw [eval_norm_preserved qs, ket_norm_one qs b0]
  rw [weightedSuccess_congr _ _ H.pPhys (fun o => MeasureClass.probMeas (qs := qs) x.active o H.ψsyn) H.H_sc]
  have htr := transfer_factor2 (qs := qs) x.active (ASize x.active) (hitWeight (post m ℓ B c) r)
    (fun o => hitWeight_mem _ _ _) H.ψsyn _ H.unit_syn hunitI hdist
  linarith

end FamilyA

/-! ## 3. Family (e): IF circuit terms as a total-variation hypothesis -/

section FamilyE

variable (qs : QSemantics) [RegEncoding qs.Basis] [MeasureClass qs]

/-- **Named hypotheses for one run of a family (e) circuit** (IntegerFactorization windowed
PhaseTripleProduct, `src/kmy_pareto/sites/e_success.py`) with an `L`-bit windowed exponent
(`L = 2n = 4096`, `Q = 2^L`) and order `r`. The (e) circuit is not formalised (SC23 F5, out of reach);
its coherent output with exact rotations is an abstract unit state `ψexact`, and its synthesized version
`ψsyn`. -/
structure FamilyEHyps (x : Reg) (Q r : ℕ) (Efin Ephase Eqft Eom : ℝ) (R : ℕ) (εrot : ℝ) where
  /-- Outcome distribution of the physical (semiclassical windowed readout, synthesized) run. -/
  pPhys : ℕ → ℝ
  /-- Coherent output of the (e) circuit with exact rotations. -/
  ψexact : qs.State
  /-- Coherent output with every rotation replaced by its Clifford+T word. -/
  ψsyn : qs.State
  unit_exact : ‖ψexact‖ = 1
  unit_syn : ‖ψsyn‖ = 1
  /-- **H_IF** (IF circuit error terms; IF `PROOF.2026-10-11T094000.md` §"Composable output metric",
  `of_budget.py`; values in `e_success.success` "terms"): the exponent-register outcome law of `ψexact`
  is within total variation `E_other = finite + deterministic_phase + internal_QFT + readout_omission` of
  the ideal law `shorPaperOutcomeProb Q r` (stated as the sup over events). Its side conditions
  (signed-U4 margin `1 - 2^-e - #NAF·2^-g > 0`, catalyst precision `B ≥ max(p, row_b+1)`) are IF's and
  make the remaining terms exact (0). -/
  H_IF : ∀ S : Finset (Fin Q),
    |∑ o ∈ S, MeasureClass.probMeas (qs := qs) x o.1 ψexact - ∑ o ∈ S, shorPaperOutcomeProb Q r o.1|
      ≤ Efin + Ephase + Eqft + Eom
  /-- **H_syn** (rotation synthesis, the δ/2 term): `R` rotations, each within `ε` in operator norm
  (Ross–Selinger), hybrid argument: `‖ψsyn - ψexact‖ ≤ R ε`, `ε = δ/(2R)`. -/
  H_syn : ‖ψsyn - ψexact‖ ≤ (R : ℝ) * εrot
  /-- **H_sc** (semiclassical windowed readout = coherent measurement; Griffiths–Niu 1996, IF
  `ReadoutReset`). -/
  H_sc : ∀ o, o < Q → pPhys o = MeasureClass.probMeas (qs := qs) x o ψsyn

variable {qs}

/-- **Family (e), one run — FORMAL-CONDITIONAL (H_Thm3, H_IF, H_syn, H_sc).**

`p_run ≥ ekeraThm3Bound - 2 R ε - (E_fin + E_phase + E_QFT + E_om)`;

with `ε = δ/(2R)` the synthesis term is `δ` (factor 2 of ForShor's transfer; the IF TV terms enter
with factor 1 because H_IF is already a total-variation statement). -/
theorem familyE_run (x : Reg) (Q m ℓ B : ℕ) (c : ℝ) (r : ℕ)
    (post : ℕ → ℕ → ℕ → ℝ → ℕ → ℕ) (H_Thm3 : EkeraThm3 r post)
    (hQ : Q = 2 ^ (m + ℓ)) (hm0 : 0 < m) (hℓ0 : 0 < ℓ)
    (H_Carm : r < 2 ^ m) (hr2 : r ^ 2 < 2 ^ (m + ℓ)) (hB : 1 ≤ B)
    (hBmax : (2 * B + 1) * r < 2 ^ (m + ℓ)) (hc : 1 ≤ c)
    {Efin Ephase Eqft Eom εrot : ℝ} {R : ℕ}
    (H : FamilyEHyps qs x Q r Efin Ephase Eqft Eom R εrot) :
    weightedSuccess Q (hitWeight (post m ℓ B c) r) H.pPhys
      ≥ ekeraThm3Bound m ℓ B c r - 2 * ((R : ℝ) * εrot) - (Efin + Ephase + Eqft + Eom) := by
  have hThm3 := H_Thm3 Q m ℓ B c hQ hm0 hℓ0 H_Carm hr2 hB hBmax hc
  rw [weightedSuccess_congr _ _ H.pPhys (fun o => MeasureClass.probMeas (qs := qs) x o H.ψsyn) H.H_sc]
  have htr := transfer_factor2 (qs := qs) x Q (hitWeight (post m ℓ B c) r)
    (fun o => hitWeight_mem _ _ _) H.ψsyn H.ψexact H.unit_syn H.unit_exact H.H_syn
  have hev := H.H_IF (Finset.univ.filter (fun o : Fin Q => post m ℓ B c o.1 = r))
  have e1 : weightedSuccess Q (hitWeight (post m ℓ B c) r) (fun o => MeasureClass.probMeas (qs := qs) x o H.ψexact)
      = ∑ o ∈ Finset.univ.filter (fun o : Fin Q => post m ℓ B c o.1 = r),
          MeasureClass.probMeas (qs := qs) x o.1 H.ψexact :=
    weightedSuccess_hit_eq_event Q _ r _
  have e2 : weightedSuccess Q (hitWeight (post m ℓ B c) r) (fun o => shorPaperOutcomeProb Q r o)
      = ∑ o ∈ Finset.univ.filter (fun o : Fin Q => post m ℓ B c o.1 = r), shorPaperOutcomeProb Q r o.1 :=
    weightedSuccess_hit_eq_event Q _ r _
  have hlow := (abs_le.mp hev).1
  linarith

end FamilyE

/-! ## 4. Factoring step for family (a), law (i): ForShor's factor 1/2 -/

/-- Factoring success of Shor's reduction with base `a` uniform on `valid_choices N` (`1 < a < N`,
coprime): the run must return `r = ord a` and `a` must be a successful choice (`r` even,
`a^(r/2) ≠ -1`), in which case `shors_classical_reduction` gives a nontrivial factor
(`successful_choice_yields_factor`). -/
noncomputable def shorFactoringSuccess (N : ℕ) (pOF : ℕ → ℝ) : ℝ :=
  (∑ a ∈ successful_choices N, pOF a) / (valid_choices N).card

/-- Every successful choice yields a nontrivial factor from its order (ForShor's
`shors_classical_reduction`, as in `Shor_end_to_end_factoring`). -/
theorem successful_choice_yields_factor {N : ℕ} (hN : N > 2) {a : ℕ} (ha : a ∈ successful_choices N) :
    ∃ hgcd : Nat.gcd a N = 1,
      is_nontrivial_factor (Nat.gcd ((a ^ (ord a N hgcd / 2)) - 1) N) N ∨
      is_nontrivial_factor (Nat.gcd ((a ^ (ord a N hgcd / 2)) + 1) N) N := by
  obtain ⟨⟨ha1, ha2⟩, hgcd⟩ := success_eq_conditions a N ha
  refine ⟨hgcd, ?_⟩
  have h_a_is_succ : is_successful_choice a N := by
    unfold successful_choices at ha; simp_all
  unfold is_successful_choice is_period at h_a_is_succ
  obtain ⟨r, h_per, h_cond⟩ := h_a_is_succ
  have h_r_eq : r = ord a N hgcd := by
    have h_bridge := is_period_ord a N hgcd
    subst h_per
    simpa
  rw [h_r_eq] at h_cond
  exact shors_classical_reduction a (ord a N hgcd) N hN ⟨ha1, ha2⟩ hgcd (is_period_ord a N hgcd) h_cond

/-- **Factoring with factor 1/2 (proved from `shors_probability_bound`).** If every valid base has
order-finding success at least `L` (and at least 0), the factoring success is at least `L/2`. -/
theorem shor_factoring_half {N : ℕ} (h_odd : Odd N) (h_gt_one : N > 1)
    (h_npp : ∀ (p k : ℕ), Nat.Prime p → N ≠ p ^ k) {pOF : ℕ → ℝ} {L : ℝ}
    (hOF : ∀ a ∈ valid_choices N, 0 ≤ pOF a ∧ L ≤ pOF a) :
    shorFactoringSuccess N pOF ≥ L / 2 := by
  have hhalf := shors_probability_bound N h_odd h_gt_one h_npp
  have hN3 : 2 < N := by obtain ⟨k, hk⟩ := h_odd; omega
  have h2mem : 2 ∈ valid_choices N := by
    simp only [valid_choices, Finset.mem_filter, Finset.mem_range]
    refine ⟨hN3, by norm_num, ?_⟩
    have : ¬ 2 ∣ N := by rintro ⟨k, hk⟩; obtain ⟨j, hj⟩ := h_odd; omega
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr this
  have hV : (0 : ℝ) < (valid_choices N).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨2, h2mem⟩
  have hsub : successful_choices N ⊆ valid_choices N := Finset.filter_subset _ _
  have hcardR : ((valid_choices N).card : ℝ) ≤ 2 * (successful_choices N).card := by exact_mod_cast hhalf
  have hsum_nonneg : 0 ≤ ∑ a ∈ successful_choices N, pOF a :=
    Finset.sum_nonneg (fun a ha => (hOF a (hsub ha)).1)
  have hsum_ge : (successful_choices N).card * L ≤ ∑ a ∈ successful_choices N, pOF a := by
    have := Finset.card_nsmul_le_sum (successful_choices N) pOF L (fun a ha => (hOF a (hsub ha)).2)
    simpa [nsmul_eq_mul] using this
  unfold shorFactoringSuccess
  rw [ge_iff_le, le_div_iff₀ hV]
  by_cases hL : 0 ≤ L
  · nlinarith
  · nlinarith

/-! ## 5. End-to-end statements (per factoring) -/

section EndToEnd

variable (qs : QSemantics) [RegEncoding qs.Basis] [MeasureClass qs]

/-- One family (a) run on base `a` of modulus `N`: ForShor's setup data plus the named hypotheses. -/
structure FamilyARun [GateSemanticsFacts qs] (N a : ℕ) (η εstep4 εro : ℝ) (R : ℕ) (εrot : ℝ) where
  inst : ShorOrderFindingInstance
  inst_a : inst.a = a
  inst_N : inst.N = N
  x : ExtReg
  y : ExtReg
  w : ExtReg
  scratch : ExtReg
  flag : ℕ
  b0 : qs.Basis
  hm : regSize x.active = Nat.log2 (2 * inst.N ^ 2)
  hn : regSize y.active = Nat.log2 (2 * inst.N)
  setup : ShorApproxSetup qs η inst.N x y w scratch flag b0
  hyps : FamilyAHyps qs (forshorRef inst x y w scratch flag b0 setup) x.active (ASize x.active)
    εstep4 εro R εrot

/-- One family (e) run on base `g` (order `r = ord g N`) with its Ekerå post-processing. -/
structure FamilyERun (N g : ℕ) (hg : Nat.gcd g N = 1) (x : Reg) (Q : ℕ)
    (Efin Ephase Eqft Eom : ℝ) (R : ℕ) (εrot : ℝ) where
  post : ℕ → ℕ → ℕ → ℝ → ℕ → ℕ
  H_Thm3 : EkeraThm3 (ord g N hg) post
  hyps : FamilyEHyps qs x Q (ord g N hg) Efin Ephase Eqft Eom R εrot

variable {qs}

/-- ForShor-post-processing success of a family (a) run. -/
noncomputable def FamilyARun.pOF [GateSemanticsFacts qs] {N a : ℕ} {η εstep4 εro : ℝ} {R : ℕ} {εrot : ℝ}
    (T : ℕ → ℕ) (run : FamilyARun qs N a η εstep4 εro R εrot) : ℝ :=
  weightedSuccess (ASize run.x.active)
    (fun o => r_found (T := T) (fun d => decide ((run.inst.a ^ d) % run.inst.N = 1)) o
      (ASize run.x.active) (ord run.inst.a run.inst.N run.inst.coprime))
    run.hyps.pPhys

lemma FamilyARun.pOF_nonneg [GateSemanticsFacts qs] {N a : ℕ} {η εstep4 εro : ℝ} {R : ℕ} {εrot : ℝ}
    (T : ℕ → ℕ) (run : FamilyARun qs N a η εstep4 εro R εrot) : 0 ≤ run.pOF T := by
  unfold FamilyARun.pOF
  apply weightedSuccess_nonneg
  · exact fun o => (r_found_mem _ _ _ _ _).1
  · intro o ho; rw [run.hyps.H_sc o ho]; exact probMeas_nonneg _ _ _

/-- **Family (a), law (i), per factoring — FORMAL-CONDITIONAL (H_stream, H_ro, H_syn, H_sc).**
For odd `N > 1` that is not a prime power and a family (a) run for every valid base, with uniform
precision `η`, Step-4 error, cutoff error and `R` rotations at `ε`:

`p_fact ≥ ½ · (κ/ln(log₂N + 1) - 2·log₂(2N²)·√(2·1600·η) - 2·(E_step4 + E_ro + R ε))`.

Every factor of this law except the four named hypotheses is ForShor's theorem. -/
theorem familyA_lawI_factoring [GateSemanticsFacts qs]
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T)
    {N : ℕ} (h_odd : Odd N) (h_gt_one : N > 1) (h_npp : ∀ (p k : ℕ), Nat.Prime p → N ≠ p ^ k)
    {η εstep4 εro εrot : ℝ} {R : ℕ}
    (run : ∀ a ∈ valid_choices N, FamilyARun qs N a η εstep4 εro R εrot) :
    shorFactoringSuccess N (fun a => if h : a ∈ valid_choices N then (run a h).pOF T else 0)
      ≥ (κ / Real.log ((Nat.log2 N : ℝ) + 1)
          - 2 * (Nat.log2 (2 * N ^ 2) : ℝ) * Real.sqrt (2 * (1600 * η))
          - 2 * (εstep4 + εro + (R : ℝ) * εrot)) / 2 := by
  apply shor_factoring_half h_odd h_gt_one h_npp
  intro a ha
  rw [dite_eq_left ha]
  refine ⟨(run a ha).pOF_nonneg T, ?_⟩
  set ρ := run a ha
  have h := familyA_lawI_run T hT ρ.inst ρ.x ρ.y ρ.w ρ.scratch ρ.flag ρ.b0 ρ.hm ρ.hn η ρ.setup ρ.hyps
  have htb : (regSize ρ.x.active : ℝ) = (Nat.log2 (2 * N ^ 2) : ℝ) := by
    rw [ρ.hm, ρ.inst_N]
  have hlog : ((Nat.log2 ρ.inst.N : ℕ) : ℝ) = (Nat.log2 N : ℝ) := by rw [ρ.inst_N]
  rw [htb, hlog] at h
  unfold FamilyARun.pOF
  linarith

lemma mem_unitChoices_gcd {N g : ℕ} (h : g ∈ unitChoices N) : Nat.gcd g N = 1 := by
  simp only [unitChoices, Finset.mem_filter] at h; exact h.2

/-- **Family (e), per factoring — FORMAL-CONDITIONAL (H_Thm3, H_Thm1, H_Carm, H_IF, H_syn, H_sc).**
`g` uniform on `ℤ_N^*`, one (e) run, Ekerå recovery, then the 2007.10044 classical algorithm:

`p_fact ≥ ekeraCorBound(m,ℓ,B,c) · tail - 2 R ε - E_other`

(`E_other = E_fin + E_phase + E_QFT + E_om`; `ε = δ/(2R)` gives `δ` for the synthesis term). -/
theorem familyE_factoring {N : ℕ} (hN : 1 < N) (x : Reg) (Q m ℓ B : ℕ) (c : ℝ)
    (hQ : Q = 2 ^ (m + ℓ)) (hm0 : 0 < m) (hℓ0 : 0 < ℓ) (hB : 1 ≤ B) (hc : 1 ≤ c)
    (hsmooth : 0 ≤ 1 - 1 / (c * Real.logb 2 (c * (m : ℝ))))
    (H_Carm : ∀ g (hg : g ∈ unitChoices N), ord g N (mem_unitChoices_gcd hg) < 2 ^ m ∧
      ord g N (mem_unitChoices_gcd hg) ^ 2 < 2 ^ (m + ℓ) ∧
      (2 * B + 1) * ord g N (mem_unitChoices_gcd hg) < 2 ^ (m + ℓ))
    {Efin Ephase Eqft Eom εrot : ℝ} {R : ℕ}
    (hE : 0 ≤ Efin + Ephase + Eqft + Eom) (hε : 0 ≤ εrot)
    (run : ∀ g (hg : g ∈ unitChoices N),
      FamilyERun qs N g (mem_unitChoices_gcd hg) x Q Efin Ephase Eqft Eom R εrot)
    {F : ℕ → ℝ} {tail : ℝ} (H_Thm1 : EkeraThm1 N F tail) (htail : 0 ≤ tail) :
    ekeraFactoringSuccess N
        (fun g => if hg : g ∈ unitChoices N then
          weightedSuccess Q (hitWeight ((run g hg).post m ℓ B c) (ord g N (mem_unitChoices_gcd hg)))
            (run g hg).hyps.pPhys else 0) F
      ≥ ekeraCorBound m ℓ B c * tail - (2 * ((R : ℝ) * εrot) + (Efin + Ephase + Eqft + Eom)) := by
  apply ekera_factoring_compose hN H_Thm1 htail (by positivity)
  intro g hg
  rw [dite_eq_left hg]
  set ρ := run g hg
  obtain ⟨hC1, hC2, hC3⟩ := H_Carm g hg
  refine ⟨?_, ?_⟩
  · apply weightedSuccess_nonneg
    · exact fun o => (hitWeight_mem _ _ _).1
    · intro o ho; rw [ρ.hyps.H_sc o ho]; exact probMeas_nonneg _ _ _
  · have h := familyE_run x Q m ℓ B c _ ρ.post ρ.H_Thm3 hQ hm0 hℓ0 hC1 hC2 hB hC3 hc ρ.hyps
    have hcor := ekeraCorBound_le_thm3 m ℓ B c _ hC2 hsmooth
    linarith

/-- **Family (a), law (ii), per factoring — FORMAL-CONDITIONAL (H_Thm3, H_Thm1, H_Carm, H_stream,
H_ro, H_syn, H_sc).** Family (a) circuit with Ekerå post-processing and the 2007.10044 classical step,
`g` uniform on `ℤ_N^*`; one run per `g` (`FamilyARun`, whose instance carries `g`):

`p_fact ≥ ekeraCorBound · tail - 2·log₂(2N²)·stepErr 1600 η - 2·(E_step4 + E_ro + R ε)`. -/
theorem familyA_lawII_factoring [GateSemanticsFacts qs] {N : ℕ} (hN : 1 < N) (m ℓ B : ℕ) (c : ℝ)
    (hml : Nat.log2 (2 * N ^ 2) = m + ℓ) (hm0 : 0 < m) (hℓ0 : 0 < ℓ) (hB : 1 ≤ B) (hc : 1 ≤ c)
    (hsmooth : 0 ≤ 1 - 1 / (c * Real.logb 2 (c * (m : ℝ))))
    {η εstep4 εro εrot : ℝ} {R : ℕ} (_hη : 0 ≤ η)
    (h4 : 0 ≤ εstep4) (hro : 0 ≤ εro) (hε : 0 ≤ εrot)
    (run : ∀ g ∈ unitChoices N, FamilyARun qs N g η εstep4 εro R εrot)
    (post : ℕ → ℕ → ℕ → ℕ → ℝ → ℕ → ℕ)
    (H_Thm3 : ∀ g (hg : g ∈ unitChoices N),
      EkeraThm3 (ord (run g hg).inst.a (run g hg).inst.N (run g hg).inst.coprime) (post g))
    (H_Carm : ∀ g (hg : g ∈ unitChoices N),
      ord (run g hg).inst.a (run g hg).inst.N (run g hg).inst.coprime < 2 ^ m ∧
      (2 * B + 1) * ord (run g hg).inst.a (run g hg).inst.N (run g hg).inst.coprime < 2 ^ (m + ℓ))
    {F : ℕ → ℝ} {tail : ℝ} (H_Thm1 : EkeraThm1 N F tail) (htail : 0 ≤ tail) :
    ekeraFactoringSuccess N
        (fun g => if hg : g ∈ unitChoices N then
          weightedSuccess (ASize (run g hg).x.active)
            (hitWeight (post g m ℓ B c) (ord (run g hg).inst.a (run g hg).inst.N (run g hg).inst.coprime))
            (run g hg).hyps.pPhys else 0) F
      ≥ ekeraCorBound m ℓ B c * tail
          - (2 * ((Nat.log2 (2 * N ^ 2) : ℝ) * stepErr 1600 η) + 2 * (εstep4 + εro + (R : ℝ) * εrot)) := by
  apply ekera_factoring_compose hN H_Thm1 htail
  · have : 0 ≤ stepErr 1600 η := Real.sqrt_nonneg _
    positivity
  intro g hg
  rw [dite_eq_left hg]
  set ρ := run g hg
  obtain ⟨hC1, hC3⟩ := H_Carm g hg
  have hml' : regSize ρ.x.active = m + ℓ := by rw [ρ.hm, ρ.inst_N, hml]
  refine ⟨?_, ?_⟩
  · apply weightedSuccess_nonneg
    · exact fun o => (hitWeight_mem _ _ _).1
    · intro o ho; rw [ρ.hyps.H_sc o ho]; exact probMeas_nonneg _ _ _
  · have h := familyA_lawII_run ρ.inst ρ.x ρ.y ρ.w ρ.scratch ρ.flag ρ.b0 ρ.hm ρ.hn η ρ.setup (post g)
      (H_Thm3 g hg) m ℓ B c hml' hm0 hℓ0 hC1 hB hC3 hc ρ.hyps
    -- r² < 2^(m+ℓ) from ForShor's setting, for the Cor 3.3 step
    have hr2 : ord ρ.inst.a ρ.inst.N ρ.inst.coprime ^ 2 < 2 ^ (m + ℓ) := by
      have hsetting := basicSetting_of_shor_instance ρ.inst _ _ ρ.hm ρ.hn
      have hrN := (shor_order_parameter_bounds hsetting).2.1
      obtain ⟨_, _, _, hN2, _⟩ := hsetting
      rw [← hml']
      calc _ < ρ.inst.N ^ 2 := Nat.pow_lt_pow_left hrN (by norm_num)
        _ < _ := hN2
    have hcor := ekeraCorBound_le_thm3 m ℓ B c _ hr2 hsmooth
    have htb : (regSize ρ.x.active : ℝ) = (Nat.log2 (2 * N ^ 2) : ℝ) := by
      rw [ρ.hm, ρ.inst_N]
    rw [htb] at h
    linarith

end EndToEnd

end Shor.W1.F0
