import Hybrid.CoreFrame
import ApproxQFT.Model.Bridge
import ForShor.ShorVerification.Implementation.ModularExponentiation.Proofs.ModExp

/-!
# The coherent controlled-power chain with `LowGate` multipliers

ForShor's coherent modular exponentiation `modExpApproxStepsValid a N … e ctrls` is one
`CmodMulInPlaceCore` per exponent control, and its error telescoping
`modExpApproxSteps_valid_dist_uniform` (`ModularExponentiation/Proofs/ModExp.lean`) and its peak
walk `modExpSteps_fact` (`QubitCount/Proofs/OrderFinding.lean`) are stated for that concrete core.
Here the per-control multiplier is an arbitrary `LowGate` family `A e ctrl` (exponent position
`e`, control `ctrl`), at `Model.qs`.

* `lowSteps A e ctrls`: `A e c₀ ;; A (e+1) c₁ ;; …` (the shape of `modExpApproxStepsValid`);
  `highSteps I e ctrls` the same for a `Gate` family, and `highSteps_ideal`: ForShor's ideal chain
  `modExpIdealSteps` is `highSteps` of the ideal controlled multipliers.
* **Telescoping** (`lowSteps_dist_le`): on a code `S` that every ideal step maps into itself, if
  step `i` is `ε (e+i)`-close to its ideal on `S`, the chain is `∑_i ε (e+i)`-close to the ideal
  chain on `S`. Each step's discrepancy is carried isometrically by the rest of the implemented
  chain (`evalLow_norm`: every `LowGate` is an isometry at `Model.qs`; this is the `evalL`
  isometry the compatibility audit asked for). `lowSteps_dist_le_uniform` is the constant form
  `len · ε` (ForShor's `ctrls.length * stepErr K η`).
* `lowSteps_valid_dist`: the form of `modExpApproxSteps_valid_dist_uniform`, on ForShor's
  `ValidAlgorithm1State` with ForShor's layout and arithmetic premises (the ideal step preserves
  the valid span by ForShor's `ideal_preserves_valid`).
* **Peak** (`lowSteps_walk`, `lowSteps_walk_of_base`): walk facts of the steps from one live set
  `L` (or from their own bases `B ⊆ L` through the frame lemma) give the chain's walk fact with
  the largest term (ForShor's `modExpSteps_fact`).
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

/-! ## The chains -/

/-- The implemented chain: control `ctrl` at exponent position `e` runs `A e ctrl`. -/
def lowSteps (A : ℕ → ℕ → LowGate) : ℕ → List ℕ → LowGate
  | _, [] => .id
  | e, ctrl :: ctrls => A e ctrl ;; lowSteps A (e + 1) ctrls

/-- The reference chain for a `Gate` family. -/
def highSteps (I : ℕ → ℕ → Gate) : ℕ → List ℕ → Gate
  | _, [] => Gate.id
  | e, ctrl :: ctrls => I e ctrl ;; highSteps I (e + 1) ctrls

@[simp] theorem lowSteps_nil (A : ℕ → ℕ → LowGate) (e : ℕ) : lowSteps A e [] = .id := rfl

theorem lowSteps_cons (A : ℕ → ℕ → LowGate) (e ctrl : ℕ) (ctrls : List ℕ) :
    lowSteps A e (ctrl :: ctrls) = (A e ctrl ;; lowSteps A (e + 1) ctrls) := rfl

/-- ForShor's ideal chain is `highSteps` of the ideal controlled multipliers. -/
theorem highSteps_ideal (qs : QSemantics) [RegEncoding qs.Basis] (a N : ℕ) (data : Reg) :
    ∀ (e : ℕ) (ctrls : List ℕ), modExpIdealSteps qs a N data e ctrls =
      highSteps (fun e ctrl => Gate.idealCtrlModMul ((a ^ (2 ^ e)) % N) N data ctrl) e ctrls
  | _, [] => rfl
  | e, ctrl :: ctrls => by
    rw [modExpIdealSteps, highSteps, highSteps_ideal qs a N data (e + 1) ctrls]

/-! ## Telescoping -/

private theorem shift_succ {n : ℕ} (e : ℕ) (i : Fin n) : e + 1 + i.1 = e + i.succ.1 := by
  rw [Fin.val_succ]
  omega

private theorem sup_range_succ_shift (f : ℕ → ℕ) (n : ℕ) :
    (Finset.range (n + 1)).sup f = max (f 0) ((Finset.range n).sup fun i => f (i + 1)) := by
  rw [Finset.range_add_one', Finset.sup_insert, Finset.sup_map]
  rfl

private theorem evalLow_seq (U V : LowGate) (ψ : Model.State) :
    evalLowCLM (U ;; V) ψ = evalLowCLM V (evalLowCLM U ψ) := by
  simp only [evalLowCLM_apply]
  exact LowerGateClass.evalL_seq (qs := Model.qs) U V ψ

private theorem evalHigh_seq (U V : Gate) (ψ : Model.State) :
    evalHighCLM (U ;; V) ψ = evalHighCLM V (evalHighCLM U ψ) := by
  simp only [evalHighCLM_apply]
  exact Model.qs.eval_seq U V ψ

/-- **Telescoping of the coherent chain.** Let `S` be a code, and for every step `i` of the
chain let the ideal step `I (e+i) ctrls[i]` map `S` into `S` and let the implemented step
`A (e+i) ctrls[i]` be `ε (e+i)`-close to it on `S`. Then on `S` the implemented chain is
`∑_{i < |ctrls|} ε (e+i)`-close to the ideal chain. -/
theorem lowSteps_dist_le (S : Submodule ℂ Model.State) (A : ℕ → ℕ → LowGate)
    (I : ℕ → ℕ → Gate) (ε : ℕ → ℝ) :
    ∀ (ctrls : List ℕ) (e : ℕ),
      (∀ i : Fin ctrls.length, ∀ ψ ∈ S,
        ‖evalLowCLM (A (e + i.1) (ctrls.get i)) ψ - evalHighCLM (I (e + i.1) (ctrls.get i)) ψ‖
          ≤ ε (e + i.1) * ‖ψ‖) →
      (∀ i : Fin ctrls.length, ∀ ψ ∈ S, evalHighCLM (I (e + i.1) (ctrls.get i)) ψ ∈ S) →
      ∀ ψ ∈ S, ‖evalLowCLM (lowSteps A e ctrls) ψ - evalHighCLM (highSteps I e ctrls) ψ‖
        ≤ (∑ i ∈ Finset.range ctrls.length, ε (e + i)) * ‖ψ‖ := by
  intro ctrls
  induction ctrls with
  | nil =>
    intro e _ _ ψ _
    simp [lowSteps, highSteps, evalLowCLM_apply, evalHighCLM_apply, LowerGateClass.evalL_id,
      Model.qs.eval_id]
  | cons ctrl ctrls ih =>
    intro e hA hI ψ hψ
    have hA0 := hA ⟨0, by simp⟩ ψ hψ
    have hI0 := hI ⟨0, by simp⟩ ψ hψ
    simp only [Nat.add_zero, List.get_eq_getElem, List.getElem_cons_zero] at hA0 hI0
    have hA' : ∀ i : Fin ctrls.length, ∀ φ ∈ S,
        ‖evalLowCLM (A (e + 1 + i.1) (ctrls.get i)) φ
          - evalHighCLM (I (e + 1 + i.1) (ctrls.get i)) φ‖ ≤ ε (e + 1 + i.1) * ‖φ‖ := by
      intro i φ hφ
      rw [shift_succ e i]
      exact hA i.succ φ hφ
    have hI' : ∀ i : Fin ctrls.length, ∀ φ ∈ S,
        evalHighCLM (I (e + 1 + i.1) (ctrls.get i)) φ ∈ S := by
      intro i φ hφ
      rw [shift_succ e i]
      exact hI i.succ φ hφ
    set ψA := evalLowCLM (A e ctrl) ψ
    set ψI := evalHighCLM (I e ctrl) ψ
    have hTail := ih (e + 1) hA' hI' ψI hI0
    have hIso : ‖evalLowCLM (lowSteps A (e + 1) ctrls) ψA
        - evalLowCLM (lowSteps A (e + 1) ctrls) ψI‖ = ‖ψA - ψI‖ := by
      rw [← map_sub, evalLow_norm]
    have hnI : ‖ψI‖ = ‖ψ‖ := evalHigh_norm _ _
    rw [lowSteps, highSteps, evalLow_seq, evalHigh_seq]
    calc ‖evalLowCLM (lowSteps A (e + 1) ctrls) ψA - evalHighCLM (highSteps I (e + 1) ctrls) ψI‖
        ≤ ‖evalLowCLM (lowSteps A (e + 1) ctrls) ψA - evalLowCLM (lowSteps A (e + 1) ctrls) ψI‖
          + ‖evalLowCLM (lowSteps A (e + 1) ctrls) ψI
            - evalHighCLM (highSteps I (e + 1) ctrls) ψI‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε e * ‖ψ‖ + (∑ i ∈ Finset.range ctrls.length, ε (e + 1 + i)) * ‖ψ‖ := by
          rw [hIso]
          rw [hnI] at hTail
          exact add_le_add hA0 hTail
      _ = (∑ i ∈ Finset.range (ctrl :: ctrls).length, ε (e + i)) * ‖ψ‖ := by
          have hs : ∑ i ∈ Finset.range ctrls.length, ε (e + 1 + i) =
              ∑ i ∈ Finset.range ctrls.length, ε (e + (i + 1)) :=
            Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc, Nat.add_comm 1 i]
          rw [List.length_cons, Finset.sum_range_succ', hs, Nat.add_zero]
          ring

/-- The uniform form: every step `ε`-close gives `|ctrls| · ε` (ForShor's
`ctrls.length * stepErr K η`). -/
theorem lowSteps_dist_le_uniform (S : Submodule ℂ Model.State) (A : ℕ → ℕ → LowGate)
    (I : ℕ → ℕ → Gate) (ε : ℝ) (ctrls : List ℕ) (e : ℕ)
    (hA : ∀ i : Fin ctrls.length, ∀ ψ ∈ S,
      ‖evalLowCLM (A (e + i.1) (ctrls.get i)) ψ - evalHighCLM (I (e + i.1) (ctrls.get i)) ψ‖
        ≤ ε * ‖ψ‖)
    (hI : ∀ i : Fin ctrls.length, ∀ ψ ∈ S, evalHighCLM (I (e + i.1) (ctrls.get i)) ψ ∈ S)
    (ψ : Model.State) (hψ : ψ ∈ S) :
    ‖evalLowCLM (lowSteps A e ctrls) ψ - evalHighCLM (highSteps I e ctrls) ψ‖
      ≤ (ctrls.length : ℝ) * ε * ‖ψ‖ := by
  have := lowSteps_dist_le S A I (fun _ => ε) ctrls e hA hI ψ hψ
  simpa using this

/-! ## The mirror of `modExpApproxSteps_valid_dist_uniform` -/

/-- The ideal controlled multiplier preserves ForShor's valid span (`ideal_preserves_valid`, with
the configuration assembled from the layout and arithmetic premises as in ForShor's proof). -/
theorem ideal_preserves_validAlgorithm1 {η : ℝ} (c N ctrl : ℕ) (data work scratch : ExtReg)
    (flag : ℕ) (hworkspace : ModMulCircuitWorkspaceOK data work)
    (hstep4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) (hN : 1 < N)
    (hsize : N ≤ ASize data.active) (hprecision : Algorithm1Precision η data.active work.active)
    (hlay : ModMulCoreLayout data work flag ctrl) (hc : Nat.Coprime c N) (ψ : Model.State)
    (hψ : ψ ∈ ValidAlgorithm1State Model.qs N data work scratch flag) :
    evalHighCLM (Gate.idealCtrlModMul c N data.active ctrl) ψ ∈
      ValidAlgorithm1State Model.qs N data work scratch flag := by
  let env : Algorithm1Env η :=
    { N := N, data := data, work := work, scratch := scratch, modulus_gt_one := hN,
      data_capacity := hsize, precision := hprecision, circuit_workspace := hworkspace }
  let cfg : ModMulConfig η :=
    { env := env, c := c, flag := flag, ctrl := ctrl, coprime := hc, layout := hlay,
      step4_workspace := hstep4 }
  exact ideal_preserves_valid Model.qs cfg ψ hψ

/-- **The coherent chain, ForShor's form** (`modExpApproxSteps_valid_dist_uniform` for an abstract `LowGate`
multiplier family): with ForShor's premises (workspace, Step-4 workspace, modulus, precision,
`ModExpTailLayout`, `ModExpTailArithmeticOK`), if step `i` is `ε (e+i)`-close to the ideal
controlled multiplier by `a^(2^(e+i)) mod N` on the valid span, the chain is
`∑_i ε (e+i)`-close to ForShor's ideal chain `modExpIdealSteps` there. -/
theorem lowSteps_valid_dist {η : ℝ} (a N : ℕ) (data work scratch : ExtReg) (flag : ℕ)
    (hworkspace : ModMulCircuitWorkspaceOK data work)
    (hstep4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) (hN : 1 < N)
    (hsize : N ≤ ASize data.active) (hprecision : Algorithm1Precision η data.active work.active)
    (A : ℕ → ℕ → LowGate) (ε : ℕ → ℝ) (e : ℕ) (ctrls : List ℕ)
    (hLayout : ModExpTailLayout data work flag ctrls)
    (hArithmetic : ModExpTailArithmeticOK a N e ctrls)
    (hA : ∀ i : Fin ctrls.length, ∀ ψ ∈ ValidAlgorithm1State Model.qs N data work scratch flag,
      ‖evalLowCLM (A (e + i.1) (ctrls.get i)) ψ
        - evalHighCLM (Gate.idealCtrlModMul ((a ^ (2 ^ (e + i.1))) % N) N data.active
            (ctrls.get i)) ψ‖ ≤ ε (e + i.1) * ‖ψ‖)
    (ψ : Model.State) (hψ : ψ ∈ ValidAlgorithm1State Model.qs N data work scratch flag) :
    ‖evalLowCLM (lowSteps A e ctrls) ψ
        - evalHighCLM (modExpIdealSteps Model.qs a N data.active e ctrls) ψ‖
      ≤ (∑ i ∈ Finset.range ctrls.length, ε (e + i)) * ‖ψ‖ := by
  rw [highSteps_ideal]
  refine lowSteps_dist_le _ A
    (fun e ctrl => Gate.idealCtrlModMul ((a ^ (2 ^ e)) % N) N data.active ctrl) ε ctrls e hA
    (fun i φ hφ => ?_) ψ hψ
  exact ideal_preserves_validAlgorithm1 ((a ^ (2 ^ (e + i.1))) % N) N (ctrls.get i) data work
    scratch flag hworkspace hstep4 hN hsize hprecision (hLayout i) (hArithmetic i) φ hφ

/-! ## Peak -/

section Peak

variable {anc : LowGate → ℕ}

/-- **The coherent chain's peak.** If every step returns to `L` with term `t (e+i)`, the chain returns to `L` with
the largest term (`0` for no step); ForShor's `modExpSteps_fact`. -/
theorem lowSteps_walk (A : ℕ → ℕ → LowGate) (t : ℕ → ℕ) {L : Finset ℕ} :
    ∀ (ctrls : List ℕ) (e : ℕ),
      (∀ i : Fin ctrls.length, WalkFact anc L (A (e + i.1) (ctrls.get i)) (t (e + i.1))) →
      WalkFact anc L (lowSteps A e ctrls)
        ((Finset.range ctrls.length).sup fun i => t (e + i)) := by
  intro ctrls
  induction ctrls with
  | nil => intro e _; simpa using WalkFact.id (anc := anc) (L := L)
  | cons ctrl ctrls ih =>
    intro e h
    have h0 := h ⟨0, by simp⟩
    simp only [Nat.add_zero, List.get_eq_getElem, List.getElem_cons_zero] at h0
    have h' : ∀ i : Fin ctrls.length, WalkFact anc L (A (e + 1 + i.1) (ctrls.get i))
        (t (e + 1 + i.1)) := by
      intro i
      rw [shift_succ e i]
      exact h i.succ
    refine (h0.seq (ih (e + 1) h')).congr ?_
    rw [List.length_cons, sup_range_succ_shift]
    congr 1
    exact Finset.sup_congr rfl fun i _ => by rw [Nat.add_assoc, Nat.add_comm 1 i]

/-- **The coherent chain's peak from the steps' own bases (with the frame).** Step `i` has a walk fact from a base
`B (e+i) ⊆ L` whose complement in `L` it does not reach. -/
theorem lowSteps_walk_of_base (A : ℕ → ℕ → LowGate) (B : ℕ → Finset ℕ) (t : ℕ → ℕ)
    {L : Finset ℕ} (ctrls : List ℕ) (e : ℕ)
    (h : ∀ i : Fin ctrls.length, WalkFact anc (B (e + i.1)) (A (e + i.1) (ctrls.get i))
      (t (e + i.1)))
    (hB : ∀ i : Fin ctrls.length, B (e + i.1) ⊆ L)
    (hR : ∀ i : Fin ctrls.length,
      _root_.Disjoint (L \ B (e + i.1)) (reach (A (e + i.1) (ctrls.get i)))) :
    WalkFact anc L (lowSteps A e ctrls) ((Finset.range ctrls.length).sup fun i => t (e + i)) :=
  lowSteps_walk A t ctrls e fun i => (h i).of_superset (hB i) (hR i)

end Peak

#print axioms highSteps_ideal
#print axioms lowSteps_dist_le
#print axioms lowSteps_dist_le_uniform
#print axioms ideal_preserves_validAlgorithm1
#print axioms lowSteps_valid_dist
#print axioms lowSteps_walk
#print axioms lowSteps_walk_of_base

end Hybrid
