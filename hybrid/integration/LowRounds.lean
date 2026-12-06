import Hybrid.CoreFrame
import ApproxQFT.Model.Bridge
import ForShor.ShorVerification.Implementation.Readout.Proofs.Approx
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowerPeak
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.EvalL
import ForShor.ShorVerification.Implementation.Reference.Balanced.Main

/-!
# The measured-readout loop with `LowGate` multipliers

ForShor's measured (semiclassical) readout `readoutRounds U c m` (`Readout/Statement.lean`) takes
`Gate`-typed multipliers; its peak lemma `rounds_fact` (`Readout/Proofs/LowerPeak.lean`) needs them
lowered by `Policy.lowerMWith` with an `SFact` budget, and its distance lemma
`semiclassical_dist_le_sum_errors_finite` (`Readout/Proofs/Approx.lean`) needs a `Gate` `Ũ j`.
A substituted core such as the hybrid is a `LowGate`. This file states the loop directly in
ForShor's lowered measurement language `MLowGate`, with an arbitrary `LowGate` family as the
multipliers.

* `lowRounds U c m : MLowGate`: round `j` is
  `unitary (H c) ;; unitary (U j) ;; ffPhase c j ;; unitary (H c) ;; measureReset c`, i.e. the
  shape of `readoutRounds` with `LowGate` parts (the shape `Policy.lowerMWith` produces).

## The peak of the loop (`lowRounds_fact`)

ForShor's `MFact` (`after` and `MLowGate.peakQubitsFor P.negation`) and its combinators
`MFact.seq`, `MFact.measureReset`, `MFact.ffPhase`. If every multiplier returns to the live set `L`
and peaks `e j` above it, and the control is live, the loop returns to `L` and peaks at
`|L| + max_{j<m} e j` (`(Finset.range m).sup e`; `0` with no round). `lowRounds_fact_of_walk`
takes the multipliers' facts from their own bases `B j ⊆ L` through the frame lemma
(`WalkFact.of_superset`, the frame lemma).

## The success/distance bound (`lowRounds_dist_le_sum_errors_finite`)

`linImpl c T R m`: ForShor's implemented readout `semiclassicalImpl` with the multiplier of round
`j` an arbitrary norm-nonincreasing linear map `T j` (instead of `qs.eval (Ũ j)`). The proof of
`semiclassical_dist_le_sum_errors_finite` is re-run with `T j`: each error is evaluated on the
IDEAL-run vector, so only `‖T j φ - U j φ‖ ≤ ε j ‖φ‖` on `ValidSpan data N P` is used, and
`‖T j φ‖ ≤ ‖φ‖` replaces the isometry of a `Gate`. `lowRounds_eval` identifies the `MLowGate`
run of `lowRounds Ũ c m` with `linImpl c (lowL ∘ Ũ) exactPhase m`. At `Model.qs` every
`LowGate` is an isometry (`evalLow_norm`), so the multiplier hypothesis is exactly the
`GateErrorOn`-style bound `‖evalLowCLM (Ũ j) φ - eval (U j) φ‖ ≤ ε j ‖φ‖` on the valid span, and
the conclusion is the one of `semiclassical_dist_le_sum_errors_finite` with `ρ = 0` (the
feed-forward phases of `MLowGate` are the exact ones):
`∑_{|r| = m} |P_impl(r) - P_ideal(r)| ≤ 2 ∑_{j<m} ε j`.
-/

namespace Hybrid

open Shor Shor.Readout ArithmeticAQFT MeasureClass
open Shor.QubitCount

/-! ## The loop -/

/-- One round of the measured readout on control `c` with the `LowGate` multiplier `U`. -/
def lowRound (c : ℕ) (U : LowGate) (j : ℕ) : MLowGate :=
  .seq (.unitary (.H c)) (.seq (.unitary U)
    (.seq (.ffPhase c j) (.seq (.unitary (.H c)) (.measureReset c))))

/-- `m` rounds of the measured readout on control `c`, round `j` multiplying by `U j`; the shape
of ForShor's `readoutRounds` in `MLowGate`. With `m = 0` it is the identity. -/
def lowRounds (U : ℕ → LowGate) (c : ℕ) : ℕ → MLowGate
  | 0 => .unitary .id
  | j + 1 => .seq (lowRounds U c j) (lowRound c (U j) j)

@[simp] theorem lowRounds_zero (U : ℕ → LowGate) (c : ℕ) : lowRounds U c 0 = .unitary .id := rfl

theorem lowRounds_succ (U : ℕ → LowGate) (c k : ℕ) :
    lowRounds U c (k + 1) = .seq (lowRounds U c k) (lowRound c (U k) k) := rfl

/-! ## The peak -/

section Peak

variable {P : ShorLoweringPolicy}

/-- A `LowGate` walk fact is an `MFact` of its unitary part. -/
theorem MFact.of_walk {g : LowGate} {L : Finset ℕ} {e : ℕ}
    (h : WalkFact (scratchFor P.negation) L g e) : MFact P (.unitary g) L L (L.card + e) :=
  ⟨(h true).1, (h true).2.1⟩

theorem MFact.H_live {c : ℕ} {L : Finset ℕ} (hc : c ∈ L) :
    MFact P (.unitary (.H c)) L L (L.card + 0) :=
  MFact.of_walk (WalkFact.H P.negation hc)

/-- **One round.** With the control live and the multiplier returning to `L` `e` above it, the
round returns to `L` and peaks `e` above it. -/
theorem lowRound_fact {U : LowGate} {c j : ℕ} {L : Finset ℕ} {e : ℕ} (hc : c ∈ L)
    (hU : MFact P (.unitary U) L L (L.card + e)) :
    MFact P (lowRound c U j) L L (L.card + e) := by
  have := MFact.seq (MFact.H_live (P := P) hc) (MFact.seq hU (MFact.seq
    (MFact.ffPhase (P := P) (j := j) hc) (MFact.seq (MFact.H_live (P := P) hc)
      (MFact.measureReset (P := P) hc))))
  refine this.congr_peak ?_
  simp

/-- **The loop peak: the rounds.** With the control live and multiplier `j` returning to `L` and peaking
`e j` above it for every `j < m`, the `m` rounds return to `L` and peak at
`|L| + max_{j<m} e j`. -/
theorem lowRounds_fact (U : ℕ → LowGate) (e : ℕ → ℕ) {c : ℕ} {L : Finset ℕ} (hc : c ∈ L) :
    ∀ m : ℕ, (∀ j < m, MFact P (.unitary (U j)) L L (L.card + e j)) →
      MFact P (lowRounds U c m) L L (L.card + (Finset.range m).sup e) := by
  intro m
  induction m with
  | zero =>
      intro _
      exact (MFact.of_walk (P := P) (WalkFact.id (anc := scratchFor P.negation) (L := L))).congr_peak
        (by simp)
  | succ k ih =>
      intro hU
      have := MFact.seq (ih fun j hj => hU j (by omega))
        (lowRound_fact (j := k) hc (hU k (by omega)))
      refine this.congr_peak ?_
      congr 1
      rw [Finset.range_add_one, Finset.sup_insert]
      exact max_comm _ _

/-- The constant-term form, as ForShor's `rounds_fact`: `|L| + (if m = 0 then 0 else e)`. -/
theorem lowRounds_fact_const (U : ℕ → LowGate) {c : ℕ} {L : Finset ℕ} {e : ℕ} (hc : c ∈ L)
    (m : ℕ) (hU : ∀ j < m, MFact P (.unitary (U j)) L L (L.card + e)) :
    MFact P (lowRounds U c m) L L (L.card + if m = 0 then 0 else e) := by
  refine (lowRounds_fact U (fun _ => e) hc m hU).congr_peak ?_
  congr 1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · simp only [Nat.pos_iff_ne_zero.mp hm, ite_false]
    exact Finset.sup_const (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hm)) e

/-- **The peak from the multipliers' own bases (with the frame lemma).** If multiplier `j` has a walk fact from a base
`B j ⊆ L` with term `e j`, and the live qubits outside `B j` are not reached by it, then with the
control live the loop returns to `L` and peaks at `|L| + max_{j<m} e j`. -/
theorem lowRounds_fact_of_walk (U : ℕ → LowGate) (B : ℕ → Finset ℕ) (e : ℕ → ℕ) {c : ℕ}
    {L : Finset ℕ} (hc : c ∈ L) (m : ℕ)
    (hU : ∀ j < m, WalkFact (scratchFor P.negation) (B j) (U j) (e j))
    (hB : ∀ j < m, B j ⊆ L) (hR : ∀ j < m, _root_.Disjoint (L \ B j) (reach (U j))) :
    MFact P (lowRounds U c m) L L (L.card + (Finset.range m).sup e) :=
  lowRounds_fact U e hc m fun j hj =>
    MFact.of_walk ((hU j hj).of_superset (hB j hj) (hR j hj))

end Peak

/-! ## The implemented loop on linear maps -/

section Impl

variable {qs : QSemantics} [RegEncoding qs.Basis]
  [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs]

/-- One implemented round with the multiplier a linear map `T` and the feed-forward rotation `R r`
on the branch at record `r`: `H c`, `T`, `R r`, then `H c ;; measureReset c`. -/
noncomputable def linRound (c : ℕ) (T : qs.State →ₗ[ℂ] qs.State)
    (R : Record → qs.State →ₗ[ℂ] qs.State) (ψ : MState qs) : MState qs :=
  (roundTail c).eval (fun r => R r (T (qs.eval (Gate.H c) (ψ r))))

/-- `m` implemented rounds (ForShor's `semiclassicalImpl` with linear-map multipliers). -/
noncomputable def linImpl (c : ℕ) (T : ℕ → qs.State →ₗ[ℂ] qs.State)
    (R : ℕ → Record → qs.State →ₗ[ℂ] qs.State) : ℕ → MState qs → MState qs
  | 0, ψ => ψ
  | j + 1, ψ => linRound c (T j) (R j) (linImpl c T R j ψ)

/-- A round with norm-nonincreasing multiplier and rotations does not increase `l2`. -/
theorem l2_linRound_le (c k : ℕ) (T : qs.State →ₗ[ℂ] qs.State)
    (R : Record → qs.State →ₗ[ℂ] qs.State) (hT : ∀ φ, ‖T φ‖ ≤ ‖φ‖)
    (hR : ∀ r : Record, r.length = k → ∀ φ, ‖R r φ‖ ≤ ‖φ‖) (ψ : MState qs) :
    l2 (k + 1) (linRound c T R ψ) ≤ l2 k ψ := by
  rw [linRound, l2_roundTail]
  simpa using l2_le_of_branch_le k _ ψ 1 fun r hr => by
    rw [one_mul]
    refine (hR r hr _).trans ((hT _).trans ?_)
    rw [norm_eval_gate]

theorem linRound_support (c k : ℕ) (T : qs.State →ₗ[ℂ] qs.State)
    (R : Record → qs.State →ₗ[ℂ] qs.State) (ψ : MState qs)
    (h : ∀ r : Record, r.length ≠ k → ψ r = 0) :
    ∀ r : Record, r.length ≠ k + 1 → linRound c T R ψ r = 0 := by
  intro r hr
  refine MGate.eval_support (roundTail c) (k := k) (fun r' hr' => ?_) r (by simpa [roundTail,
    MGate.numMeas] using hr)
  simp [h r' hr']

theorem linImpl_support (c : ℕ) (T : ℕ → qs.State →ₗ[ℂ] qs.State)
    (R : ℕ → Record → qs.State →ₗ[ℂ] qs.State) (ψ₀ : qs.State) (m : ℕ) :
    ∀ r : Record, r.length ≠ m → linImpl c T R m (MState.init ψ₀) r = 0 := by
  induction m with
  | zero =>
    intro r hr
    have : r ≠ [] := fun h => hr (by simp [h])
    simp [linImpl, MState.init, this]
  | succ k ih => exact linRound_support c k (T k) (R k) _ ih

/-- **One round, implemented versus ideal** (`l2_round_sub_le` with a linear-map multiplier). -/
theorem l2_linRound_sub_le (c k : ℕ) (T : qs.State →ₗ[ℂ] qs.State) (U : Gate)
    (R : Record → qs.State →ₗ[ℂ] qs.State) (S : Submodule ℂ qs.State) (ε ρ : ℝ) (u v : MState qs)
    (hT : ∀ φ, ‖T φ‖ ≤ ‖φ‖)
    (hv : ∀ r : Record, r.length = k → qs.eval (Gate.H c) (v r) ∈ S)
    (hU : ∀ φ ∈ S, ‖T φ - qs.eval U φ‖ ≤ ε * ‖φ‖)
    (hR : ∀ r : Record, r.length = k → ∀ φ : qs.State,
      ‖R r φ - LowerGateClass.evalL (LowGate.Phase c (ffAngle k r)) φ‖ ≤ ρ * ‖φ‖)
    (hRc : ∀ r : Record, r.length = k → ∀ φ : qs.State, ‖R r φ‖ ≤ ‖φ‖) :
    l2 (k + 1) (linRound c T R u - (readoutRound c U k).eval v)
      ≤ l2 k (u - v) + (ε + ρ) * l2 k v := by
  rw [readoutRound_eval_eq_implRound, linRound, implRound, ← MGate_eval_sub, l2_roundTail]
  set A : MState qs := fun r => R r (T (qs.eval (Gate.H c) ((u - v) r))) with hA
  set B : MState qs := fun r => R r (T (qs.eval (Gate.H c) (v r))
    - qs.eval U (qs.eval (Gate.H c) (v r))) with hB
  set C : MState qs := fun r => R r (qs.eval U (qs.eval (Gate.H c) (v r)))
    - LowerGateClass.evalL (LowGate.Phase c (ffAngle k r)) (qs.eval U (qs.eval (Gate.H c) (v r)))
    with hC
  have hsplit : (fun r => R r (T (qs.eval (Gate.H c) (u r))))
      - (fun r => exactPhase c k r (qs.eval U (qs.eval (Gate.H c) (v r)))) = A + B + C := by
    funext r
    simp only [hA, hB, hC, Pi.sub_apply, Pi.add_apply, gate_eval_sub, map_sub, exactPhase,
      lowL_apply]
    abel
  rw [hsplit]
  have hAle : l2 k A ≤ 1 * l2 k (u - v) := l2_le_of_branch_le k _ _ 1 fun r hr => by
    refine (hRc r hr _).trans ((hT _).trans ?_)
    rw [norm_eval_gate, one_mul]
  have hBle : l2 k B ≤ ε * l2 k v := l2_le_of_branch_le k _ _ ε fun r hr => by
    refine (hRc r hr _).trans ?_
    refine (hU _ (hv r hr)).trans ?_
    rw [norm_eval_gate]
  have hCle : l2 k C ≤ ρ * l2 k v := l2_le_of_branch_le k _ _ ρ fun r hr => by
    refine (hR r hr _).trans ?_
    rw [norm_eval_gate, norm_eval_gate]
  calc l2 k (A + B + C) ≤ l2 k A + l2 k B + l2 k C :=
        (l2_add_le k _ _).trans (by linarith [l2_add_le k A B])
    _ ≤ 1 * l2 k (u - v) + ε * l2 k v + ρ * l2 k v := by linarith
    _ = l2 k (u - v) + (ε + ρ) * l2 k v := by ring

theorem l2_linImpl_le (c : ℕ) (T : ℕ → qs.State →ₗ[ℂ] qs.State)
    (R : ℕ → Record → qs.State →ₗ[ℂ] qs.State) (ψ₀ : qs.State) (m : ℕ)
    (hT : ∀ j < m, ∀ φ, ‖T j φ‖ ≤ ‖φ‖)
    (hRc : ∀ j < m, ∀ r : Record, r.length = j → ∀ φ : qs.State, ‖R j r φ‖ ≤ ‖φ‖) :
    l2 m (linImpl c T R m (MState.init ψ₀)) ≤ ‖ψ₀‖ := by
  induction m with
  | zero => exact (l2_init ψ₀).le
  | succ k ih =>
    exact (l2_linRound_le c k (T k) (R k) (hT k (by omega)) (hRc k (by omega)) _).trans
      (ih (fun j hj => hT j (by omega)) fun j hj => hRc j (by omega))

/-- **Telescoping over rounds** (`l2_readout_sub_le` with linear-map multipliers). -/
theorem l2_linImpl_sub_le (c : ℕ) (U : ℕ → Gate) (T : ℕ → qs.State →ₗ[ℂ] qs.State)
    (R : ℕ → Record → qs.State →ₗ[ℂ] qs.State)
    (S : Submodule ℂ qs.State) (ε ρ : ℕ → ℝ) (ψ₀ : qs.State) (m : ℕ)
    (hT : ∀ j < m, ∀ φ, ‖T j φ‖ ≤ ‖φ‖)
    (hv : ∀ j < m, ∀ r : Record, r.length = j →
      qs.eval (Gate.H c) ((readoutRounds U c j).eval (MState.init ψ₀) r) ∈ S)
    (hU : ∀ j < m, ∀ φ ∈ S, ‖T j φ - qs.eval (U j) φ‖ ≤ ε j * ‖φ‖)
    (hR : ∀ j < m, ∀ r : Record, r.length = j → ∀ φ : qs.State,
      ‖R j r φ - LowerGateClass.evalL (LowGate.Phase c (ffAngle j r)) φ‖ ≤ ρ j * ‖φ‖)
    (hRc : ∀ j < m, ∀ r : Record, r.length = j → ∀ φ : qs.State, ‖R j r φ‖ ≤ ‖φ‖) :
    l2 m (linImpl c T R m (MState.init ψ₀) - (readoutRounds U c m).eval (MState.init ψ₀))
      ≤ (∑ j ∈ Finset.range m, (ε j + ρ j)) * ‖ψ₀‖ := by
  induction m with
  | zero =>
    have := l2_le_of_branch_le 0
      (linImpl c T R 0 (MState.init ψ₀) - (readoutRounds U c 0).eval (MState.init ψ₀))
      (MState.init ψ₀) 0 fun r _ => by
        simp [linImpl, readoutRounds, GateSemanticsCore.eval_id]
    simpa using this
  | succ k ih =>
    have ih' := ih (fun j hj => hT j (by omega)) (fun j hj => hv j (by omega))
      (fun j hj => hU j (by omega)) (fun j hj => hR j (by omega)) (fun j hj => hRc j (by omega))
    have hstep := l2_linRound_sub_le c k (T k) (U k) (R k) S (ε k) (ρ k)
      (linImpl c T R k (MState.init ψ₀)) ((readoutRounds U c k).eval (MState.init ψ₀))
      (hT k (by omega)) (hv k (by omega)) (hU k (by omega)) (hR k (by omega)) (hRc k (by omega))
    rw [l2_readoutRounds] at hstep
    rw [linImpl, readoutRounds_succ_eval, Finset.sum_range_succ]
    linarith

end Impl

/-! ## The `MLowGate` loop is the implemented loop -/

section Bridge

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsCore qs] [HadamardSemantics qs]
  [PauliXSemantics qs] [LowerGateClass qs] [MeasureClass qs]

omit [HadamardSemantics qs] in
theorem measureResetBranchL_eq_branch (q : ℕ) (b : Bool) (φ : qs.State) :
    measureResetBranchL q b φ = measureResetBranch q b φ := by
  cases b
  · rfl
  · simp only [measureResetBranchL, measureResetBranch, ite_true]
    exact LowerGateClass.evalL_X q _

/-- One `MLowGate` round is the implemented round with the exact feed-forward phase. -/
theorem lowRound_eval (c j : ℕ) (U : LowGate) (ψ : MState qs) :
    (lowRound c U j).eval ψ = linRound c (lowL U) (exactPhase c j) ψ := by
  funext r
  simp only [lowRound, MLowGate.eval, linRound, roundTail, MGate.eval, exactPhase, lowL_apply]
  split
  · rfl
  · rw [measureResetBranchL_eq_branch, LowerGateClass.evalL_H, LowerGateClass.evalL_H]

/-- **The `MLowGate` run of `lowRounds`** is `linImpl` with the multipliers' `LowGate` maps and
the exact feed-forward phases. -/
theorem lowRounds_eval (U : ℕ → LowGate) (c m : ℕ) (ψ : MState qs) :
    (lowRounds U c m).eval ψ = linImpl c (fun j => lowL (U j)) (fun j => exactPhase c j) m ψ := by
  induction m with
  | zero =>
    funext r
    simp [lowRounds, MLowGate.eval, linImpl, LowerGateClass.evalL_id]
  | succ k ih =>
    show (lowRound c (U k) k).eval ((lowRounds U c k).eval ψ) = _
    rw [ih, lowRound_eval]
    rfl

end Bridge

/-! ## The bound -/

section Bound

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis]
  [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs]
  [HadamardSemantics qs] [PauliXSemantics qs] [IdealCtrlModMulExactSemantics qs]

/-- **Distance bound, linear-map multipliers.** The hypotheses of ForShor's
`semiclassical_dist_le_sum_errors_finite` with round `j`'s multiplier an arbitrary linear map
`T j` that does not increase norms and is `ε j`-close to the ideal multiplier on
`ValidSpan data N P`. -/
theorem linImpl_dist_le_sum_errors_finite
    (a N m : ℕ) (data : Reg) (c : ℕ) (P : qs.Basis → Prop)
    (hN : 1 < N) (hNdata : N ≤ ASize data) (ha : Nat.Coprime a N) (hc : c ∉ data.qubits)
    (hPc : ∀ x v, P x → P (RegEncoding.writeNat (qubitReg c) v x))
    (hPdata : ∀ x v, P x → P (RegEncoding.writeNat data v x))
    (ψ₀ : qs.State) (hψ₀ : InRangeOn c data N P ψ₀) (hnorm : ‖ψ₀‖ = 1)
    (T : ℕ → qs.State →ₗ[ℂ] qs.State) (R : ℕ → Record → qs.State →ₗ[ℂ] qs.State)
    (ε ρ : ℕ → ℝ)
    (hT : ∀ j < m, ∀ φ, ‖T j φ‖ ≤ ‖φ‖)
    (hU : ∀ j < m, ∀ φ ∈ ValidSpan data N P,
      ‖T j φ - qs.eval (Gate.idealCtrlModMul ((a ^ (2 ^ (m - 1 - j))) % N) N data c) φ‖
        ≤ ε j * ‖φ‖)
    (hR : ∀ j < m, ∀ r : Record, r.length = j → ∀ φ : qs.State,
      ‖R j r φ - LowerGateClass.evalL (LowGate.Phase c (ffAngle j r)) φ‖ ≤ ρ j * ‖φ‖)
    (hRc : ∀ j < m, ∀ r : Record, r.length = j → ∀ φ : qs.State, ‖R j r φ‖ ≤ ‖φ‖) :
    ∑ w : List.Vector Bool m, |recordProb (linImpl c T R m (MState.init ψ₀)) w.1
        - recordProb ((semiclassicalIdeal a N m data c).eval (MState.init ψ₀)) w.1|
      ≤ 2 * ∑ j ∈ Finset.range m, (ε j + ρ j) := by
  have hvS : ∀ j < m, ∀ r : Record, r.length = j →
      qs.eval (Gate.H c) ((readoutRounds (schedule a N m data c) c j).eval (MState.init ψ₀) r)
        ∈ ValidSpan data N P := fun j _ r _ =>
    H_mem_validSpan c data N P hc hPc _
      (inRangeOn_semiclassicalIdeal_rounds a N m data c P hN hNdata ha hc hPdata ψ₀ hψ₀ j r)
  have hd := l2_linImpl_sub_le c (schedule a N m data c) T R (ValidSpan data N P) ε ρ ψ₀ m hT
    hvS (fun j hj φ hφ => hU j hj φ hφ) hR hRc
  have hu := l2_linImpl_le c T R ψ₀ m hT hRc
  have hv := l2_readoutRounds (schedule a N m data c) c ψ₀ m
  rw [hnorm, mul_one] at hd
  rw [hnorm] at hu hv
  rw [semiclassicalIdeal_eq]
  refine (sum_abs_recordProb_sub_le m _ _).trans ?_
  have hD := l2_nonneg m (linImpl c T R m (MState.init ψ₀)
    - (readoutRounds (schedule a N m data c) c m).eval (MState.init ψ₀))
  calc _ ≤ 2 * l2 m (linImpl c T R m (MState.init ψ₀)
          - (readoutRounds (schedule a N m data c) c m).eval (MState.init ψ₀)) :=
        mul_le_mul_of_nonneg_right (by linarith) hD
    _ ≤ _ := by linarith

end Bound

/-! ## The bound at `Model.qs` for `LowGate` rounds -/

section ModelBound

/-- **The measured loop with `LowGate` multipliers, at `Model.qs`.** Ideal readout:
`semiclassicalIdeal a N m data c`. Implemented readout: the `MLowGate` loop `lowRounds Ũ c m`
(exact Hadamards, exact feed-forward phases, exact measure-and-reset). If for every round `j < m`
`‖evalLowCLM (Ũ j) φ - eval (idealCtrlModMul (a^(2^(m-1-j)) mod N) N data c) φ‖ ≤ ε j ‖φ‖` on
`ValidSpan data N P` (the hypotheses on `N`, `a`, `c`, `P`, `ψ₀` of
`semiclassical_dist_le_sum_errors_finite`), then the `ℓ¹` distance of the record distributions over
the records of length `m` is at most `2 ∑_{j<m} ε j`. -/
theorem lowRounds_dist_le_sum_errors_finite
    (a N m : ℕ) (data : Reg) (c : ℕ) (P : Model.qs.Basis → Prop)
    (hN : 1 < N) (hNdata : N ≤ ASize data) (ha : Nat.Coprime a N) (hc : c ∉ data.qubits)
    (hPc : ∀ x v, P x → P (RegEncoding.writeNat (qubitReg c) v x))
    (hPdata : ∀ x v, P x → P (RegEncoding.writeNat data v x))
    (ψ₀ : Model.qs.State) (hψ₀ : InRangeOn c data N P ψ₀) (hnorm : ‖ψ₀‖ = 1)
    (Ũ : ℕ → LowGate) (ε : ℕ → ℝ)
    (hU : ∀ j < m, ∀ φ ∈ ValidSpan data N P,
      ‖evalLowCLM (Ũ j) φ
          - Model.qs.eval (Gate.idealCtrlModMul ((a ^ (2 ^ (m - 1 - j))) % N) N data c) φ‖
        ≤ ε j * ‖φ‖) :
    ∑ w : List.Vector Bool m, |recordProb ((lowRounds Ũ c m).eval (MState.init ψ₀)) w.1
        - recordProb ((semiclassicalIdeal a N m data c).eval (MState.init ψ₀)) w.1|
      ≤ 2 * ∑ j ∈ Finset.range m, ε j := by
  rw [lowRounds_eval]
  have h := linImpl_dist_le_sum_errors_finite a N m data c P hN hNdata ha hc hPc hPdata ψ₀ hψ₀
    hnorm (fun j => lowL (Ũ j)) (fun j => exactPhase c j) ε (fun _ => 0)
    (fun j _ φ => (evalLow_norm (Ũ j) φ).le) (fun j hj φ hφ => hU j hj φ hφ)
    (fun j _ r _ φ => by simp only [exactPhase, lowL_apply, sub_self, norm_zero, zero_mul, le_refl])
    (fun j _ r _ φ => by simp only [exactPhase, lowL_apply]; exact (norm_evalL_phase _ _ _).le)
  simpa using h

/-- The same over all records (only records of length `m` carry probability), as
`semiclassical_dist_le_sum_errors`. -/
theorem lowRounds_dist_le_sum_errors
    (a N m : ℕ) (data : Reg) (c : ℕ) (P : Model.qs.Basis → Prop)
    (hN : 1 < N) (hNdata : N ≤ ASize data) (ha : Nat.Coprime a N) (hc : c ∉ data.qubits)
    (hPc : ∀ x v, P x → P (RegEncoding.writeNat (qubitReg c) v x))
    (hPdata : ∀ x v, P x → P (RegEncoding.writeNat data v x))
    (ψ₀ : Model.qs.State) (hψ₀ : InRangeOn c data N P ψ₀) (hnorm : ‖ψ₀‖ = 1)
    (Ũ : ℕ → LowGate) (ε : ℕ → ℝ)
    (hU : ∀ j < m, ∀ φ ∈ ValidSpan data N P,
      ‖evalLowCLM (Ũ j) φ
          - Model.qs.eval (Gate.idealCtrlModMul ((a ^ (2 ^ (m - 1 - j))) % N) N data c) φ‖
        ≤ ε j * ‖φ‖) :
    ∑' r : Record, |recordProb ((lowRounds Ũ c m).eval (MState.init ψ₀)) r
        - recordProb ((semiclassicalIdeal a N m data c).eval (MState.init ψ₀)) r|
      ≤ 2 * ∑ j ∈ Finset.range m, ε j := by
  rw [tsum_eq_sum_vector m _ fun r hr => by
    have h1 : (lowRounds Ũ c m).eval (MState.init ψ₀) r = 0 := by
      rw [lowRounds_eval]; exact linImpl_support c _ _ ψ₀ m r hr
    have h2 : (semiclassicalIdeal a N m data c).eval (MState.init ψ₀) r = 0 := by
      have := (semiclassical_dist_summand_eq_zero (qs := Model.qs) a N m data c
        (fun _ => Gate.id) (fun j => exactPhase c j) ψ₀ r hr).2
      simpa [recordProb] using this
    simp [recordProb, h1, h2]]
  exact lowRounds_dist_le_sum_errors_finite a N m data c P hN hNdata ha hc hPc hPdata ψ₀ hψ₀
    hnorm Ũ ε hU

/-- **Zero error, equal distributions**: exact `LowGate` multipliers on the valid span give the
ideal record distribution. -/
theorem lowRounds_recordProb_eq
    (a N m : ℕ) (data : Reg) (c : ℕ) (P : Model.qs.Basis → Prop)
    (hN : 1 < N) (hNdata : N ≤ ASize data) (ha : Nat.Coprime a N) (hc : c ∉ data.qubits)
    (hPc : ∀ x v, P x → P (RegEncoding.writeNat (qubitReg c) v x))
    (hPdata : ∀ x v, P x → P (RegEncoding.writeNat data v x))
    (ψ₀ : Model.qs.State) (hψ₀ : InRangeOn c data N P ψ₀) (hnorm : ‖ψ₀‖ = 1)
    (Ũ : ℕ → LowGate)
    (hU : ∀ j < m, ∀ φ ∈ ValidSpan data N P,
      evalLowCLM (Ũ j) φ
        = Model.qs.eval (Gate.idealCtrlModMul ((a ^ (2 ^ (m - 1 - j))) % N) N data c) φ)
    (r : Record) :
    recordProb ((lowRounds Ũ c m).eval (MState.init ψ₀)) r
      = recordProb ((semiclassicalIdeal a N m data c).eval (MState.init ψ₀)) r := by
  by_cases hr : r.length = m
  · have hfin := lowRounds_dist_le_sum_errors_finite a N m data c P hN hNdata ha hc hPc hPdata
      ψ₀ hψ₀ hnorm Ũ (fun _ => 0) (fun j hj φ hφ => by rw [hU j hj φ hφ]; simp)
    simp only [Finset.sum_const_zero, mul_zero] at hfin
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun w : List.Vector Bool m =>
        |recordProb ((lowRounds Ũ c m).eval (MState.init ψ₀)) w.1
          - recordProb ((semiclassicalIdeal a N m data c).eval (MState.init ψ₀)) w.1|)
      (fun w _ => abs_nonneg _) (Finset.mem_univ ⟨r, hr⟩)
    have h0 : |recordProb ((lowRounds Ũ c m).eval (MState.init ψ₀)) r
        - recordProb ((semiclassicalIdeal a N m data c).eval (MState.init ψ₀)) r| = 0 :=
      le_antisymm (by simp only at hle; linarith) (abs_nonneg _)
    exact sub_eq_zero.1 (abs_eq_zero.1 h0)
  · have h1 : (lowRounds Ũ c m).eval (MState.init ψ₀) r = 0 := by
      rw [lowRounds_eval]; exact linImpl_support c _ _ ψ₀ m r hr
    have h2 := (semiclassical_dist_summand_eq_zero (qs := Model.qs) a N m data c
      (fun _ => Gate.id) (fun j => exactPhase c j) ψ₀ r hr).2
    rw [h2]
    simp [recordProb, h1]

end ModelBound

#print axioms lowRounds_fact
#print axioms lowRounds_fact_const
#print axioms lowRounds_fact_of_walk
#print axioms lowRounds_eval
#print axioms linImpl_dist_le_sum_errors_finite
#print axioms lowRounds_dist_le_sum_errors_finite
#print axioms lowRounds_dist_le_sum_errors
#print axioms lowRounds_recordProb_eq

end Hybrid
