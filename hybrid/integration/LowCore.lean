import LowRounds
import LowTelescope
import PolicyPeakCore
import ApproxPolicyCore

/-!
# The substitution interface for a `LowGate` core, and the hybrid as an instance

A core substituted into ForShor's whole circuits must provide its gate, its code, its error and its walk.
`LowCoreSpec` / `LowCore` bundle exactly that, so that the whole-circuit theorems (coherent and measured readout)
take a family of cores and plug them into the generic bridges (`LowTelescope.lean`, `CoreFrame.lean`, `LowRounds.lean`).

* `LowCoreSpec`: the gate, the reference `Gate` it implements, the input code, and the
  homogeneous error on the code (`‖evalLowCLM gate ψ - eval ideal ψ‖ ≤ err ‖ψ‖`, the
  `GateErrorOn` form of `Hybrid/ApproxPolicyCT.lean` against a `Gate`).
* `LowCore P`: a spec plus the walk fact in ForShor's model (`WalkFact (scratchFor P.negation)
  base gate term`) and a support bound `reach gate ⊆ foot`. `LowCore.walk_from`: the walk fact from
  every live set `L ⊇ base` whose qubits in `foot` are in `base` (the frame lemma).
* Plug-ins: `lowRounds_dist_of_specs`, `lowRounds_fact_of_cores`, `lowSteps_dist_of_specs`
  and `lowSteps_walk_of_cores`.

## The hybrid (check instances)

* `hybridCoreWith_ownedFoot` / `hybridCoreWith_reach`: the policy core's `ownedFoot` (hence its walk
  reach, deallocation bits included) lies in `coreOwned` (the `ownedFoot` form of lemma 9).
* `HybridSpace ctx L` (the analogue of ForShor's `MulSpace`): `hybridBase ctx ⊆ L` and every live
  qubit of `coreOwned ctx` (control, flag, data and work registers with their reserves) is in
  `hybridBase ctx`. `hybridCoreWith_walk_frame`: from every such `L` the policy core returns to
  `L` and peaks at `|L| + max (hybridPhasePeaks …)` (`hybridCoreWith_peak_frame`).
* `EntryZeroed ctx` (the readout's side condition `P`: every `entryZero` qubit zero),
  `validSpan_entryZeroed_le` (`ValidSpan data N EntryZeroed ⊆ coreInputCode`), and the stability
  premises `hPc`/`hPdata` (`entryZeroed_write_ctrl`, `entryZeroed_write_reg`,
  `ctrl_not_mem_entryZero`, `data_not_mem_entryZero`).
* `hybridLowCore`: `hybridCoreWith` against `cfg.idealGate` on `coreInputCode` (inside ForShor's
  valid span, `coreInput_valid`)
  with `err = stepErr K η` for a uniform arithmetic constant `K` (`ArithConst K`, which exists with
  `K ≤ 1600`: `arithConst_exists`), base `hybridBase`, foot `coreOwned`.
  `hybridLowCoreExact`: against `cfg.approxGate` on `coreInputCode` with `err = 0`.
  Premises: those of `hybridCoreWith_eval` and `hybridCoreWith_walk` only.
* `approxHybridLowSpec`: `approxHybridCoreWith` against `cfg.idealGate`, `err = stepErr K η + ctBound w t1
  + 2 ctBound (d+1) t2 + ctBound w t5` (lemma 8). Spec only: the approximate core has no walk fact
  yet.
-/

namespace Hybrid

open Shor Shor.Readout ArithmeticAQFT
open Shor.QubitCount

/-! ## The interface -/

/-- The error contract of a `LowGate` core against a reference `Gate`, at `Model.qs`. -/
structure LowCoreSpec where
  /-- The emitted circuit. -/
  gate : LowGate
  /-- The reference gate it stands for. -/
  ideal : Gate
  /-- The input code on which the contract holds. -/
  code : Submodule ℂ Model.State
  /-- The homogeneous error. -/
  err : ℝ
  error : ∀ ψ ∈ code, ‖evalLowCLM gate ψ - evalHighCLM ideal ψ‖ ≤ err * ‖ψ‖

/-- A substitutable `LowGate` core: its error contract, its walk fact in ForShor's qubit model
(scratch `P.negation`) from a base set, and a bound on every qubit its walk can make live. -/
structure LowCore (P : ShorLoweringPolicy) extends LowCoreSpec where
  /-- The live set the walk starts from and returns to. -/
  base : Finset ℕ
  /-- The peak above the base. -/
  term : ℕ
  walk : WalkFact (scratchFor P.negation) base gate term
  /-- Every qubit the walk can make live. -/
  foot : Finset ℕ
  reach_sub : reach gate ⊆ foot

namespace LowCore

variable {P : ShorLoweringPolicy} (core : LowCore P)

/-- **The frame.** From every live set `L ⊇ base` whose qubits in `foot` are in `base`, the
core returns to `L` and peaks at `|L| + term`. -/
theorem walk_from {L : Finset ℕ} (hB : core.base ⊆ L) (hL : ∀ q ∈ L, q ∈ core.foot → q ∈ core.base) :
    WalkFact (scratchFor P.negation) L core.gate core.term :=
  core.walk.of_superset_of_reach hB core.reach_sub hL

theorem mfact_from {L : Finset ℕ} (hB : core.base ⊆ L)
    (hL : ∀ q ∈ L, q ∈ core.foot → q ∈ core.base) :
    MFact P (.unitary core.gate) L L (L.card + core.term) :=
  MFact.of_walk (core.walk_from hB hL)

theorem peak_from {L : Finset ℕ} (hB : core.base ⊆ L)
    (hL : ∀ q ∈ L, q ∈ core.foot → q ∈ core.base) :
    core.gate.peakQubitsFor P.negation L = L.card + core.term :=
  ((core.walk_from hB hL) true).2.1

end LowCore

/-! ## Plug-ins -/

/-- **The measured bound with cores.** Round `j` runs a core whose reference is the ideal multiplier of round `j`
and whose code contains `ValidSpan data N Pb`: the record distribution of `lowRounds` is within
`2 ∑_{j<m} err j` (ℓ¹) of the ideal readout's. -/
theorem lowRounds_dist_of_specs (a N m : ℕ) (data : Reg) (c : ℕ) (Pb : Model.qs.Basis → Prop)
    (hN : 1 < N) (hNdata : N ≤ ASize data) (ha : Nat.Coprime a N) (hc : c ∉ data.qubits)
    (hPc : ∀ x v, Pb x → Pb (RegEncoding.writeNat (qubitReg c) v x))
    (hPdata : ∀ x v, Pb x → Pb (RegEncoding.writeNat data v x))
    (ψ₀ : Model.qs.State) (hψ₀ : InRangeOn c data N Pb ψ₀) (hnorm : ‖ψ₀‖ = 1)
    (core : ℕ → LowCoreSpec)
    (hideal : ∀ j < m, (core j).ideal = Gate.idealCtrlModMul ((a ^ (2 ^ (m - 1 - j))) % N) N data c)
    (hcode : ∀ j < m, ∀ φ ∈ ValidSpan data N Pb, φ ∈ (core j).code) :
    ∑ w : List.Vector Bool m,
        |recordProb ((lowRounds (fun j => (core j).gate) c m).eval (MState.init ψ₀)) w.1
          - recordProb ((semiclassicalIdeal a N m data c).eval (MState.init ψ₀)) w.1|
      ≤ 2 * ∑ j ∈ Finset.range m, (core j).err := by
  refine lowRounds_dist_le_sum_errors_finite a N m data c Pb hN hNdata ha hc hPc hPdata ψ₀ hψ₀
    hnorm _ _ fun j hj φ hφ => ?_
  have h := (core j).error φ (hcode j hj φ hφ)
  rw [hideal j hj] at h
  exact h

/-- **The loop peak with cores (and the frame).** Every round's core has its base in `L`, and the live qubits of its
foot are in its base; the control is live. The loop returns to `L` and peaks at
`|L| + max_{j<m} term j`. -/
theorem lowRounds_fact_of_cores {P : ShorLoweringPolicy} (core : ℕ → LowCore P) {c : ℕ}
    {L : Finset ℕ} (hc : c ∈ L) (m : ℕ) (hB : ∀ j < m, (core j).base ⊆ L)
    (hL : ∀ j < m, ∀ q ∈ L, q ∈ (core j).foot → q ∈ (core j).base) :
    MFact P (lowRounds (fun j => (core j).gate) c m) L L
      (L.card + (Finset.range m).sup fun j => (core j).term) :=
  lowRounds_fact _ _ hc m fun j hj => (core j).mfact_from (hB j hj) (hL j hj)

/-- **The coherent chain with cores.** Step `i` of the coherent chain runs a core whose reference is the ideal step
and whose code contains `S`; the ideal steps map `S` into itself. -/
theorem lowSteps_dist_of_specs (S : Submodule ℂ Model.State) (core : ℕ → ℕ → LowCoreSpec)
    (I : ℕ → ℕ → Gate) (ctrls : List ℕ) (e : ℕ)
    (hideal : ∀ i : Fin ctrls.length, (core (e + i.1) (ctrls.get i)).ideal = I (e + i.1) (ctrls.get i))
    (hcode : ∀ i : Fin ctrls.length, ∀ ψ ∈ S, ψ ∈ (core (e + i.1) (ctrls.get i)).code)
    (hI : ∀ i : Fin ctrls.length, ∀ ψ ∈ S, evalHighCLM (I (e + i.1) (ctrls.get i)) ψ ∈ S)
    (ψ : Model.State) (hψ : ψ ∈ S) :
    ‖evalLowCLM (lowSteps (fun e ctrl => (core e ctrl).gate) e ctrls) ψ
        - evalHighCLM (highSteps I e ctrls) ψ‖
      ≤ (∑ i ∈ Finset.range ctrls.length, ((core (e + i) (ctrls.getD i 0)).err)) * ‖ψ‖ := by
  have h := lowSteps_dist_le S (fun e ctrl => (core e ctrl).gate) I
    (fun k => (core k (ctrls.getD (k - e) 0)).err) ctrls e (fun i φ hφ => ?_) hI ψ hψ
  · simpa using h
  · have h := (core (e + i.1) (ctrls.get i)).error φ (hcode i φ hφ)
    rw [hideal i] at h
    simpa [List.getD_eq_getElem _ _ i.2] using h

/-- **The coherent chain's peak with cores (and the frame).** -/
theorem lowSteps_walk_of_cores {P : ShorLoweringPolicy} (core : ℕ → ℕ → LowCore P)
    {L : Finset ℕ} (ctrls : List ℕ) (e : ℕ)
    (hB : ∀ i : Fin ctrls.length, (core (e + i.1) (ctrls.get i)).base ⊆ L)
    (hL : ∀ i : Fin ctrls.length, ∀ q ∈ L, q ∈ (core (e + i.1) (ctrls.get i)).foot →
      q ∈ (core (e + i.1) (ctrls.get i)).base) :
    WalkFact (scratchFor P.negation) L (lowSteps (fun e ctrl => (core e ctrl).gate) e ctrls)
      ((Finset.range ctrls.length).sup fun i => (core (e + i) (ctrls.getD i 0)).term) := by
  have h := lowSteps_walk (anc := scratchFor P.negation) (L := L)
    (fun e ctrl => (core e ctrl).gate) (fun k => (core k (ctrls.getD (k - e) 0)).term) ctrls e
    fun i => by
      have := (core (e + i.1) (ctrls.get i)).walk_from (hB i) (hL i)
      simpa [List.getD_eq_getElem _ _ i.2] using this
  simpa using h

/-! ## The hybrid: `ownedFoot` and reach -/

section Foot
variable {ctx : ArithmeticContext} {pl : PolicyPools}

private theorem mem_coreOwned_dataCarry' {q : Nat} (h : q ∈ (ctx.data.grow 1).active.qubits) :
    q ∈ coreOwned ctx := by
  have hh : q ∈ (ctx.data.grow 1).ownedQubits := List.mem_append_left _ h
  rw [Gate.ExtReg.ownedQubits_grow] at hh
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hh))

private theorem mem_coreOwned_dataOwned' {q : Nat} (h : q ∈ ctx.data.ownedQubits) :
    q ∈ coreOwned ctx :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))

private theorem mem_coreOwned_workOwned' {q : Nat} (h : q ∈ ctx.work.ownedQubits) :
    q ∈ coreOwned ctx :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))

private theorem mem_coreOwned_data' {q : Nat} (h : q ∈ ctx.data.active.qubits) :
    q ∈ coreOwned ctx := mem_coreOwned_dataOwned' (List.mem_append_left _ h)

private theorem mem_coreOwned_work' {q : Nat} (h : q ∈ ctx.work.active.qubits) :
    q ∈ coreOwned ctx := mem_coreOwned_workOwned' (List.mem_append_left _ h)

private theorem step4_ownedFoot (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) (hpl : CorePools ctx pl) :
    (streamedComparator (policyMiddle L pl) (coreLayout ctx) (oddPart ctx)).ownedFoot ⊆
      (coreOwned ctx).toFinset := by
  let l := coreLayout ctx
  refine (streamedComparator_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) l _).trans ?_
  have hw (q : ℕ) (h : q ∈ l.work.qubits) : q ∈ coreOwned ctx := by
    rw [show l.work = ctx.work.active from coreLayout_work ctx] at h
    exact mem_coreOwned_work' h
  intro q hq
  simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with (((h | h) | h) | (h | h | h)) | h
  · exact List.mem_toFinset.mpr (hw q (List.mem_append_left _ h))
  · exact List.mem_toFinset.mpr (hw q (List.mem_append_right _ h))
  · change q ∈ l.data.qubits ++ [l.helper] at h
    apply List.mem_toFinset.mpr
    rcases List.mem_append.mp h with h | h
    · exact mem_coreOwned_data' h
    · rw [List.mem_singleton.mp h]
      exact mem_coreOwned_workOwned' (List.mem_append_right _ (step4Helper_mem ctx))
  · subst h
    exact List.mem_toFinset.mpr (mem_coreOwned_dataOwned' (List.mem_append_right _ (dataTop_mem ctx)))
  · subst h
    exact List.mem_toFinset.mpr
      (mem_coreOwned_workOwned' (List.mem_append_right _ (step4Helper_mem ctx)))
  · subst h
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact hpl.wires_subset h

/-- The `ownedFoot` form of lemma 9, any context. -/
theorem hybridCoreWithFor_ownedFoot (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    (pl : PolicyPools) (r : PolicyPhases L ctx pl) (hpl : CorePools ctx pl)
    (h3 : step3Helper ctx ∈ ctx.work.active.qubits) :
    (hybridCoreWithFor L ctx s pl r).ownedFoot ⊆ (coreOwned ctx).toFinset := by
  have hW := hpl.wires_subset
  have hc : ctx.ctrl ∈ (coreOwned ctx).toFinset := List.mem_toFinset.mpr (List.mem_cons_self ..)
  have hf : ctx.flag ∈ coreOwned ctx := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have s1 := policyStep1_ownedFoot F (Lw := L) (pl := pl) ctx.c ctx.N ctx.ctrl ctx.data ctx.work
    ctx.hworkspace r.load
  have s2 := policyStep2_ownedFoot F (Lw := L) (pl := pl) ctx.N ctx.data ctx.work ctx.hworkspace
    r.subtract
  have s3 := step3_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) s ctx.N
  have s5 := policyStep5_ownedFoot F (Lw := L) (pl := pl) (coreK5 ctx) ctx.N ctx.ctrl ctx.data
    ctx.work ctx.hworkspace r.unload
  simp only [hybridCoreWithFor, LowGate.ownedFoot, Finset.union_subset_iff]
  refine ⟨?_, ?_, ?_, step4_ownedFoot L F hpl, ?_⟩
  · refine s1.trans ?_
    simp only [Finset.union_subset_iff, Finset.singleton_subset_iff]
    refine ⟨⟨⟨fun q h => List.mem_toFinset.mpr (mem_coreOwned_data' (List.mem_toFinset.mp h)),
      fun q h => List.mem_toFinset.mpr (mem_coreOwned_work' (List.mem_toFinset.mp h))⟩, hW⟩, hc⟩
  · refine s2.trans ?_
    simp only [Finset.union_subset_iff]
    exact ⟨⟨fun q h => List.mem_toFinset.mpr (mem_coreOwned_work' (List.mem_toFinset.mp h)),
      fun q h => List.mem_toFinset.mpr (mem_coreOwned_dataCarry' (List.mem_toFinset.mp h))⟩, hW⟩
  · refine s3.trans (Finset.union_subset ?_ hW)
    intro q hq
    have hm : q ∈ (ctx.data.grow 1).active.qubits ++ [step3Helper ctx, ctx.flag] :=
      List.mem_toFinset.mp hq
    apply List.mem_toFinset.mpr
    rcases List.mem_append.mp hm with h | h
    · exact mem_coreOwned_dataCarry' h
    · have hh : q = step3Helper ctx ∨ q = ctx.flag := by simpa using h
      rcases hh with rfl | rfl
      · exact mem_coreOwned_work' h3
      · exact hf
  · refine s5.trans ?_
    simp only [Finset.union_subset_iff, Finset.singleton_subset_iff]
    refine ⟨⟨⟨fun q h => List.mem_toFinset.mpr (mem_coreOwned_dataCarry' (List.mem_toFinset.mp h)),
      fun q h => List.mem_toFinset.mpr (mem_coreOwned_work' (List.mem_toFinset.mp h))⟩, hW⟩, hc⟩

end Foot

section Hybrid
variable {L : PhaseProductLowerer} (F : PhaseProductLowerer.Facts L) {η : ℝ} (cfg : ModMulConfig η)
  (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (r : PolicyPhases L (configContext cfg) pl)
include F

/-- The policy core's `ownedFoot` lies in `coreOwned`. -/
theorem hybridCoreWith_ownedFoot (hpl : CorePools (configContext cfg) pl) :
    (hybridCoreWith L cfg profile pl r).ownedFoot ⊆ (coreOwned (configContext cfg)).toFinset :=
  hybridCoreWithFor_ownedFoot L F _ _ pl r hpl (step3Helper_mem cfg profile)

/-- **Reach of the policy core**: every qubit its walk can make live (deallocation bits included)
is in `coreOwned`. -/
theorem hybridCoreWith_reach (hpl : CorePools (configContext cfg) pl) :
    reach (hybridCoreWith L cfg profile pl r) ⊆ (coreOwned (configContext cfg)).toFinset :=
  (LowGate.reach_subset_ownedFoot _).trans (hybridCoreWith_ownedFoot F cfg profile pl r hpl)

end Hybrid

/-- The live sets the policy core can run from (the analogue of ForShor's `MulSpace`): the base is
live, and every live qubit of the core's owned registers (control, flag, data and work with their
reserves, pools included) is a base qubit. -/
structure HybridSpace (ctx : ArithmeticContext) (L : Finset ℕ) : Prop where
  base_sub : hybridBase ctx ⊆ L
  owned_live : ∀ q ∈ L, q ∈ coreOwned ctx → q ∈ hybridBase ctx

theorem hybridSpace_base (ctx : ArithmeticContext) : HybridSpace ctx (hybridBase ctx) :=
  ⟨subset_rfl, fun _ h _ => h⟩

/-- Adding live qubits outside the owned registers keeps a `HybridSpace`. -/
theorem HybridSpace.union {ctx : ArithmeticContext} {L F : Finset ℕ} (h : HybridSpace ctx L)
    (hF : ∀ q ∈ F, q ∉ coreOwned ctx) : HybridSpace ctx (L ∪ F) := by
  refine ⟨h.base_sub.trans Finset.subset_union_left, fun q hq ho => ?_⟩
  rcases Finset.mem_union.mp hq with hq | hq
  · exact h.owned_live q hq ho
  · exact absurd ho (hF q hq)

section HybridWalk
variable {L : PhaseProductLowerer} {η : ℝ} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (cfg : ModMulConfig η)
  (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
  (r : PolicyPhases L (configContext cfg) pl)
include hP F hpl hfit

/-- **The frame for the policy core.** From every `HybridSpace` live set `L`, in either direction, the
policy core returns to `L`, peaks at `|L| + max (hybridPhasePeaks …)` and is well formed. -/
theorem hybridCoreWith_walk_frame {Ls : Finset ℕ} (hL : HybridSpace (configContext cfg) Ls) :
    WalkFact (scratchFor L.policy.negation) Ls (hybridCoreWith L cfg profile pl r)
      ((hybridPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
        (valuation (configContext cfg))).foldr max 0) :=
  (hybridCoreWith_walk hP F cfg profile pl hpl hfit r).of_superset_of_reach hL.base_sub
    (hybridCoreWith_reach F cfg profile pl r hpl) fun q hq ho =>
      hL.owned_live q hq (List.mem_toFinset.mp ho)

/-- The peak from a `HybridSpace` live set. -/
theorem hybridCoreWith_peak_frame {Ls : Finset ℕ} (hL : HybridSpace (configContext cfg) Ls) :
    (hybridCoreWith L cfg profile pl r).peakQubitsFor L.policy.negation Ls =
      Ls.card + (hybridPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
        (valuation (configContext cfg))).foldr max 0 :=
  ((hybridCoreWith_walk_frame hP F cfg profile pl hpl hfit r hL) true).2.1

end HybridWalk

/-! ## The hybrid as a `LowCore` -/

/-- A uniform constant for ForShor's arithmetic error of one multiplication on the valid span
(homogeneous form). -/
def ArithConst (K : ℝ) : Prop :=
  ∀ η (cfg : ModMulConfig η) (ψ : Model.State), cfg.ValidState Model.qs ψ →
    ‖Model.evalG cfg.approxGate ψ - Model.evalG cfg.idealGate ψ‖ ≤ stepErr K η * ‖ψ‖

/-- ForShor's constant (`modMul_approx_valid_dist_uniform`, via `arithmetic_error_homogeneous`). -/
theorem arithConst_exists : ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧ ArithConst K :=
  arithmetic_error_homogeneous

/-! ## The valid span of the measured readout lies in the core input code -/

/-- The side condition `P` of the readout's `ValidSpan` for the hybrid: every `entryZero` qubit
(data reserve, work and scratch registers with reserves, flag) is zero. -/
def EntryZeroed (ctx : ArithmeticContext) (b : Model.qs.Basis) : Prop :=
  ∀ q ∈ entryZero ctx, RegEncoding.bit q b = false

/-- **`ValidSpan ⊆ coreInputCode`** (a substituted core's input condition): with `P := EntryZeroed`, the
span on which the readout lemma asks for the multiplier error is inside the core input code. -/
theorem validSpan_entryZeroed_le (ctx : ArithmeticContext) :
    ValidSpan (qs := Model.qs) ctx.data.active ctx.N (EntryZeroed ctx) ≤ coreInputCode ctx := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, ⟨hlt, hz⟩, rfl⟩
  exact coreInput_ket ⟨hlt, hz⟩

/-- `EntryZeroed` is unchanged by writing a control outside `entryZero` (`hPc`). -/
theorem entryZeroed_write_ctrl (ctx : ArithmeticContext) {c : ℕ} (hc : c ∉ entryZero ctx) :
    ∀ x v, EntryZeroed ctx x → EntryZeroed ctx (RegEncoding.writeNat (qubitReg c) v x) := by
  intro x v hx q hq
  rw [RegEncoding.bit_writeNat_out _ _ _ _ (by rw [mem_qubitReg]; rintro rfl; exact hc hq)]
  exact hx q hq

/-- `EntryZeroed` is unchanged by writing a register outside `entryZero` (`hPdata`). -/
theorem entryZeroed_write_reg (ctx : ArithmeticContext) {r : Reg}
    (hr : ∀ q ∈ r.qubits, q ∉ entryZero ctx) :
    ∀ x v, EntryZeroed ctx x → EntryZeroed ctx (RegEncoding.writeNat r v x) := by
  intro x v hx q hq
  rw [RegEncoding.bit_writeNat_out _ _ _ _ (fun h => hr q h hq)]
  exact hx q hq

/-- The active data register is outside `entryZero`. -/
theorem data_not_mem_entryZero {η : ℝ} (cfg : ModMulConfig η) :
    ∀ q ∈ (configContext cfg).data.active.qubits, q ∉ entryZero (configContext cfg) := by
  intro q hq he
  simp only [entryZero, List.mem_append, List.mem_singleton] at he
  have hown : q ∈ cfg.env.data.ownedQubits := List.mem_append_left _ hq
  rcases he with ((hr | hw) | hs) | hf
  · exact cfg.env.data.active_reserve_disjoint hq hr
  · exact List.disjoint_left.mp cfg.layout.1 hown hw
  · have h' : q ∈ (cfg.env.data.grow 1).ownedQubits := by
      rw [Gate.ExtReg.ownedQubits_grow]; exact hown
    exact List.disjoint_left.mp cfg.step4_workspace.data_scratch_disjoint h' hs
  · have hq' : q = cfg.flag := hf
    subst hq'
    exact cfg.layout.2.1 hown

/-- The control is outside `entryZero`. -/
theorem ctrl_not_mem_entryZero {ctx : ArithmeticContext} (iso : FullControlIsolated ctx) :
    ctx.ctrl ∉ entryZero ctx := by
  intro he
  simp only [entryZero, List.mem_append, List.mem_singleton] at he
  rcases he with ((hr | hw) | hs) | hf
  · exact iso.1 (List.mem_append_right _ hr)
  · exact iso.2.1 hw
  · exact iso.2.2.1 hs
  · exact iso.2.2.2 hf

section Instances
variable {L : PhaseProductLowerer} {η : ℝ} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (cfg : ModMulConfig η)
  (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
  (r : PolicyPhases L (configContext cfg) pl)
  (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))
include hP F hpl hfit iso hcap

/-- **The policy core as a `LowCore`** against ForShor's ideal multiplier, error `stepErr K η`. -/
noncomputable def hybridLowCore {K : ℝ} (hK : ArithConst K) : LowCore L.policy where
  gate := hybridCoreWith L cfg profile pl r
  ideal := cfg.idealGate
  code := coreInputCode (configContext cfg)
  err := stepErr K η
  error := fun ψ hψ => by
    have he : evalLowCLM (hybridCoreWith L cfg profile pl r) ψ = Model.qs.eval cfg.approxGate ψ :=
      hybridCoreWith_eval L hP cfg profile pl hpl hfit r iso hcap hψ
    rw [he]
    exact hK η cfg ψ (coreInput_valid cfg hψ)
  base := hybridBase (configContext cfg)
  term := (hybridPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
    (valuation (configContext cfg))).foldr max 0
  walk := hybridCoreWith_walk hP F cfg profile pl hpl hfit r
  foot := (coreOwned (configContext cfg)).toFinset
  reach_sub := hybridCoreWith_reach F cfg profile pl r hpl

/-- **Exactness form**: the policy core as a `LowCore` against `cfg.approxGate` on the core input
code, error `0` (lemma 7). -/
noncomputable def hybridLowCoreExact : LowCore L.policy where
  gate := hybridCoreWith L cfg profile pl r
  ideal := cfg.approxGate
  code := coreInputCode (configContext cfg)
  err := 0
  error := fun ψ hψ => by
    have he : evalLowCLM (hybridCoreWith L cfg profile pl r) ψ = Model.qs.eval cfg.approxGate ψ :=
      hybridCoreWith_eval L hP cfg profile pl hpl hfit r iso hcap hψ
    rw [he]
    simp
  base := hybridBase (configContext cfg)
  term := (hybridPhasePeaksOf F.peak.need (configContext cfg).data.width (configContext cfg).work.width
    (valuation (configContext cfg))).foldr max 0
  walk := hybridCoreWith_walk hP F cfg profile pl hpl hfit r
  foot := (coreOwned (configContext cfg)).toFinset
  reach_sub := hybridCoreWith_reach F cfg profile pl r hpl

/-- **The approximate policy core as a `LowCoreSpec`** (lemma 8) against ForShor's ideal
multiplier. Spec only: no walk fact for the approximate core yet. -/
noncomputable def approxHybridLowSpec {t1 t2 t5 : ℕ}
    (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5) {K : ℝ} (hK : ArithConst K) :
    LowCoreSpec where
  gate := approxHybridCoreWith L cfg profile pl r t1 t2 t5
  ideal := cfg.idealGate
  code := coreInputCode (configContext cfg)
  err := stepErr K η + (ctBound (regSize (configContext cfg).work.active) t1 : ℝ) +
    2 * (ctBound (regSize ((configContext cfg).data.grow 1).active) t2 : ℝ) +
    (ctBound (regSize (configContext cfg).work.active) t5 : ℝ)
  error := fun ψ hψ => by
    have hcode := hψ
    have hvalid := coreInput_valid cfg hψ
    have hS : ψ ∈ retainedCode pl.code :=
      (reached_pool_codes cfg iso (gateWorkspaceOK_P₀ cfg hcap) pl hpl.poolsInReserves hcode).1
    have ha := approxHybridCoreWith_error_exact L hP cfg profile pl hpl hfit hafit r ψ hS
    have he : evalLowCLM (hybridCoreWith L cfg profile pl r) ψ = Model.qs.eval cfg.approxGate ψ :=
      hybridCoreWith_eval L hP cfg profile pl hpl hfit r iso hcap hcode
    rw [he] at ha
    have hb := hK η cfg ψ hvalid
    change ‖Model.qs.eval cfg.approxGate ψ - Model.qs.eval cfg.idealGate ψ‖ ≤ _ at hb
    change ‖evalLowCLM _ ψ - Model.qs.eval cfg.idealGate ψ‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Model.qs.eval cfg.approxGate ψ) _).trans ?_
    push_cast at ha
    nlinarith

@[simp] theorem hybridLowCore_gate {K : ℝ} (hK : ArithConst K) :
    (hybridLowCore hP F cfg profile pl hpl hfit r iso hcap hK).gate =
      hybridCoreWith L cfg profile pl r := rfl

@[simp] theorem hybridLowCore_ideal {K : ℝ} (hK : ArithConst K) :
    (hybridLowCore hP F cfg profile pl hpl hfit r iso hcap hK).ideal = cfg.idealGate := rfl

end Instances

#print axioms LowCore.walk_from
#print axioms lowRounds_dist_of_specs
#print axioms lowRounds_fact_of_cores
#print axioms lowSteps_dist_of_specs
#print axioms lowSteps_walk_of_cores
#print axioms hybridCoreWithFor_ownedFoot
#print axioms hybridCoreWith_reach
#print axioms hybridCoreWith_walk_frame
#print axioms hybridCoreWith_peak_frame
#print axioms arithConst_exists
#print axioms validSpan_entryZeroed_le
#print axioms entryZeroed_write_ctrl
#print axioms entryZeroed_write_reg
#print axioms data_not_mem_entryZero
#print axioms ctrl_not_mem_entryZero
#print axioms hybridLowCore
#print axioms hybridLowCoreExact
#print axioms approxHybridLowSpec

end Hybrid
