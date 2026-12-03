import AqftReferencePeak

/-!
# The coherent-readout seams of the approximate-QFT driver

The module judgments are the readout-independent ones (`aqftHybridLowCore`, `aqftLowSpec` with
`AqftPeak.aqftCore_fact`); this file adds the seams (S1) into ForShor's coherent chain of controlled
multiplications (`lowSteps`, `LowTelescope.lean`), as `AqftDriver.lean` does for the measured loop:

* `lowSteps_dist_of_cfgCores`: a chain of cores whose code is their configuration's `coreInputCode` and
  whose reference is the configuration's `idealGate` plugs into the coherent telescope, given a subspace
  `S` inside every core's input code that the ideal steps preserve;
* `aqftCoherent_dist` (reference) and `aqftHybridCoherent_dist` (hybrid): the distance of the whole chain;
* `aqftHybridCoherent_walk` (hybrid): the chain's walk from every live set holding each core's base;
* `lowSteps_forward` and `aqftCoherent_fact` (reference): the chain's forward walk from a `MulSpace` live
  set (the reference core's peak is forward-only in ForShor's model: Step 3 leaves the scratch unit qubit
  live for the Step 4 QFT to release).
-/

namespace Hybrid

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission
open Shor.QubitCount

/-- **The coherent seam for cores on configurations.** -/
theorem lowSteps_dist_of_cfgCores {η : ℝ} (S : Submodule ℂ Model.State) (cfgOf : ℕ → ℕ → ModMulConfig η)
    (core : ℕ → ℕ → LowCoreSpec) (I : ℕ → ℕ → Gate) (ctrls : List ℕ) (e : ℕ)
    (hcodeEq : ∀ i : Fin ctrls.length, (core (e + i.1) (ctrls.get i)).code =
      coreInputCode (configContext (cfgOf (e + i.1) (ctrls.get i))))
    (hidealEq : ∀ i : Fin ctrls.length, (core (e + i.1) (ctrls.get i)).ideal = (cfgOf (e + i.1) (ctrls.get i)).idealGate)
    (hideal : ∀ i : Fin ctrls.length, (cfgOf (e + i.1) (ctrls.get i)).idealGate = I (e + i.1) (ctrls.get i))
    (hS : ∀ i : Fin ctrls.length, S ≤ coreInputCode (configContext (cfgOf (e + i.1) (ctrls.get i))))
    (hI : ∀ i : Fin ctrls.length, ∀ ψ ∈ S, evalHighCLM (I (e + i.1) (ctrls.get i)) ψ ∈ S)
    (ψ : Model.State) (hψ : ψ ∈ S) :
    ‖evalLowCLM (lowSteps (fun e ctrl => (core e ctrl).gate) e ctrls) ψ - evalHighCLM (highSteps I e ctrls) ψ‖
      ≤ (∑ i ∈ Finset.range ctrls.length, ((core (e + i) (ctrls.getD i 0)).err)) * ‖ψ‖ :=
  lowSteps_dist_of_specs S core I ctrls e (fun i => (hidealEq i).trans (hideal i))
    (fun i φ hφ => by rw [hcodeEq i]; exact hS i hφ) hI ψ hψ

/-- **The reference's coherent chain with the driver** (distance): within
`∑_i (coreQFTBudget + stepErr 1600 η)` of ForShor's ideal chain. -/
theorem aqftCoherent_dist {η : ℝ} (S : Submodule ℂ Model.State) (cfgOf : ℕ → ℕ → ModMulConfig η)
    (A : ArithmeticPolicy) (hp : A.compiler.policy.Admissible)
    (iso : ∀ e c, FullControlIsolated (configContext (cfgOf e c)))
    (fits : ∀ e c s, (A.choice (siteRole s)).Fits A.compiler (siteRegister (configContext (cfgOf e c)) s))
    (hw : ∀ e c, A.compiler.GateWorkspaceOK (configContext (cfgOf e c)).coreGate)
    (I : ℕ → ℕ → Gate) (ctrls : List ℕ) (e : ℕ)
    (hideal : ∀ i : Fin ctrls.length, (cfgOf (e + i.1) (ctrls.get i)).idealGate = I (e + i.1) (ctrls.get i))
    (hS : ∀ i : Fin ctrls.length, S ≤ coreInputCode (configContext (cfgOf (e + i.1) (ctrls.get i))))
    (hI : ∀ i : Fin ctrls.length, ∀ ψ ∈ S, evalHighCLM (I (e + i.1) (ctrls.get i)) ψ ∈ S)
    (ψ : Model.State) (hψ : ψ ∈ S) :
    ‖evalLowCLM (lowSteps (fun e c => buildCore A (configContext (cfgOf e c)) (hw e c)) e ctrls) ψ
        - evalHighCLM (highSteps I e ctrls) ψ‖
      ≤ (∑ i ∈ Finset.range ctrls.length, ((coreQFTBudget A (configContext (cfgOf (e + i) (ctrls.getD i 0))) : ℝ)
          + stepErr 1600 η)) * ‖ψ‖ :=
  lowSteps_dist_of_cfgCores S cfgOf (fun e c => aqftLowSpec (cfgOf e c) A hp (iso e c) (fits e c) (hw e c)) I ctrls e
    (fun _ => rfl) (fun _ => rfl) hideal hS hI ψ hψ

section HybridCoherent
variable (S : ℕ → ℕ → SiteProvider) (L : PhaseProductLowerer) (hP : L.policy.Admissible)
  (F : PhaseProductLowerer.Facts L) {η : ℝ}
  (cfgOf : ℕ → ℕ → ModMulConfig η) (profile : ∀ e c, FactoringProfile (configContext (cfgOf e c)))
  (pl : PolicyPools) (hpl : ∀ e c, CorePools (configContext (cfgOf e c)) pl)
  (hfit : ∀ e c, CoreSitesFit L (configContext (cfgOf e c)) pl)
  (hS : ∀ e c, (S e c).Exact (configContext (cfgOf e c)) pl) (t : ℕ → ℕ → CoreTerms)
  (hW : ∀ e c, (S e c).Walks (configContext (cfgOf e c)) L.policy.negation (t e c))
  (hF : ∀ e c, (S e c).Foot (configContext (cfgOf e c)) pl.wires)
  (iso : ∀ e c, FullControlIsolated (configContext (cfgOf e c)))
  (hcap : ∀ e c, P₀Capacity (configContext (cfgOf e c)))
  (cw cd : FourierChoice) (hcw : ∀ e c, HybridFits L pl (configContext (cfgOf e c)).work.active cw)
  (hcd : ∀ e c, HybridFits L pl (dataCarry (configContext (cfgOf e c))) cd) {K : ℝ} (hK : ArithConst K)
include hP F hpl hfit hS hW hF iso hcap hcw hcd hK

/-- The chain's step `(e, c)`: the hybrid with the driver at configuration `cfgOf e c`. -/
noncomputable abbrev aqftHybridStep (e c : ℕ) : LowCore L.policy :=
  aqftHybridLowCore (S e c) L hP F (cfgOf e c) (profile e c) pl (hpl e c) (hfit e c) (hS e c) (t e c) (hW e c)
    (hF e c) (iso e c) (hcap e c) cw cd (hcw e c) (hcd e c) hK

/-- **The hybrid's coherent chain with the driver** (distance). -/
theorem aqftHybridCoherent_dist (V : Submodule ℂ Model.State) (I : ℕ → ℕ → Gate) (ctrls : List ℕ) (e : ℕ)
    (hideal : ∀ i : Fin ctrls.length, (cfgOf (e + i.1) (ctrls.get i)).idealGate = I (e + i.1) (ctrls.get i))
    (hV : ∀ i : Fin ctrls.length, V ≤ coreInputCode (configContext (cfgOf (e + i.1) (ctrls.get i))))
    (hI : ∀ i : Fin ctrls.length, ∀ ψ ∈ V, evalHighCLM (I (e + i.1) (ctrls.get i)) ψ ∈ V)
    (ψ : Model.State) (hψ : ψ ∈ V) :
    ‖evalLowCLM (lowSteps (fun e c => ((S e c).withFourier (policyMiddle L pl) cw cd).core (cfgOf e c) (profile e c))
        e ctrls) ψ - evalHighCLM (highSteps I e ctrls) ψ‖
      ≤ (∑ i ∈ Finset.range ctrls.length,
          (aqftHybridStep S L hP F cfgOf profile pl hpl hfit hS t hW hF iso hcap cw cd hcw hcd hK
            (e + i) (ctrls.getD i 0)).err) * ‖ψ‖ :=
  lowSteps_dist_of_cfgCores V cfgOf
    (fun e c => (aqftHybridStep S L hP F cfgOf profile pl hpl hfit hS t hW hF iso hcap cw cd hcw hcd hK e c).toLowCoreSpec)
    I ctrls e (fun _ => rfl) (fun _ => rfl) hideal hV hI ψ hψ

/-- **The hybrid's coherent chain with the driver** (walk): from every live set holding each step's base,
whose live owned qubits are base qubits. -/
theorem aqftHybridCoherent_walk {Ls : Finset ℕ} (ctrls : List ℕ) (e : ℕ)
    (hB : ∀ i : Fin ctrls.length, hybridBase (configContext (cfgOf (e + i.1) (ctrls.get i))) ⊆ Ls)
    (hL : ∀ i : Fin ctrls.length, ∀ q ∈ Ls, q ∈ (coreOwned (configContext (cfgOf (e + i.1) (ctrls.get i)))).toFinset →
      q ∈ hybridBase (configContext (cfgOf (e + i.1) (ctrls.get i)))) :
    WalkFact (scratchFor L.policy.negation) Ls
      (lowSteps (fun e c => ((S e c).withFourier (policyMiddle L pl) cw cd).core (cfgOf e c) (profile e c)) e ctrls)
      ((Finset.range ctrls.length).sup fun i =>
        ((t (e + i) (ctrls.getD i 0)).withFourier F (configContext (cfgOf (e + i) (ctrls.getD i 0))) cw cd).total
          (coreLayout (configContext (cfgOf (e + i) (ctrls.getD i 0)))).highWork) :=
  lowSteps_walk_of_cores (aqftHybridStep S L hP F cfgOf profile pl hpl hfit hS t hW hF iso hcap cw cd hcw hcd hK)
    ctrls e hB hL

end HybridCoherent

/-! ## The reference chain's forward walk -/

/-- A chain of steps, each returning to `L` and peaking `t` above it walked forwards, returns to `L` and
peaks at the largest of the terms. -/
theorem lowSteps_forward (anc : LowGate → ℕ) (A : ℕ → ℕ → LowGate) (t : ℕ → ℕ) {L : Finset ℕ} :
    ∀ (ctrls : List ℕ) (e : ℕ),
      (∀ i : Fin ctrls.length, after (A (e + i.1) (ctrls.get i)) true L = L ∧
        peak anc (A (e + i.1) (ctrls.get i)) true L = L.card + t (e + i.1)) →
      after (lowSteps A e ctrls) true L = L ∧
        peak anc (lowSteps A e ctrls) true L = L.card + (Finset.range ctrls.length).sup fun i => t (e + i) := by
  intro ctrls
  induction ctrls with
  | nil => intro e _; simp [lowSteps, after, peak]
  | cons ctrl ctrls ih =>
    intro e h
    obtain ⟨a0, p0⟩ := h ⟨0, by simp⟩
    obtain ⟨a1, p1⟩ := ih (e + 1) fun i => by
      have := h ⟨i.1 + 1, by simp⟩
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    refine ⟨?_, ?_⟩
    · show after (lowSteps A (e + 1) ctrls) true (after (A e ctrl) true L) = L
      simp only [Nat.add_zero, List.get_eq_getElem, List.getElem_cons_zero] at a0
      rw [a0, a1]
    · show max (peak anc (A e ctrl) true L) (peak anc (lowSteps A (e + 1) ctrls) true (after (A e ctrl) true L)) = _
      simp only [Nat.add_zero, List.get_eq_getElem, List.getElem_cons_zero] at a0 p0
      rw [a0, p0, p1, max_add_add_left]
      congr 1
      have shift (f : ℕ → ℕ) (n : ℕ) :
          (Finset.range (n + 1)).sup f = max (f 0) ((Finset.range n).sup fun i => f (i + 1)) := by
        rw [Finset.range_add_one', Finset.sup_insert, Finset.sup_map]
        rfl
      rw [List.length_cons, shift]
      congr 1
      exact Finset.sup_congr rfl fun i _ => by rw [Nat.add_assoc, Nat.add_comm 1 i]

/-- **The reference's coherent chain with the driver** (forward walk): from a live set that is a
`MulSpace` of every step's configuration, the chain returns to it and peaks at `|L| + max aqftModMulPeak`. -/
theorem aqftCoherent_fact (A : ArithmeticPolicy) (F : PhaseProductLowerer.Facts A.compiler) (hP : A.compiler.policy.Admissible)
    (hcw : ∀ t, A.choice .work ≠ .arithmeticCT t) (hcd : ∀ t, A.choice .dataCarry ≠ .arithmeticCT t)
    (hcs : A.choice .scratch = .exact) (ctxOf : ℕ → ℕ → ArithmeticContext)
    (hw : ∀ e c, A.compiler.GateWorkspaceOK (ctxOf e c).coreGate) {L : Finset ℕ}
    (ctrls : List ℕ) (e : ℕ)
    (hL : ∀ i : Fin ctrls.length, MulSpace (ctxOf (e + i.1) (ctrls.get i)).data (ctxOf (e + i.1) (ctrls.get i)).work
      (ctxOf (e + i.1) (ctrls.get i)).scratch (ctxOf (e + i.1) (ctrls.get i)).flag (ctxOf (e + i.1) (ctrls.get i)).ctrl L) :
    after (lowSteps (fun e c => buildCore A (ctxOf e c) (hw e c)) e ctrls) true L = L ∧
      peak (scratchFor A.compiler.policy.negation) (lowSteps (fun e c => buildCore A (ctxOf e c) (hw e c)) e ctrls) true L =
        L.card + (Finset.range ctrls.length).sup fun i => AqftPeak.aqftModMulPeak A F (ctxOf (e + i) (ctrls.getD i 0)) := by
  have h := lowSteps_forward (scratchFor A.compiler.policy.negation) (fun e c => buildCore A (ctxOf e c) (hw e c))
    (fun k => AqftPeak.aqftModMulPeak A F (ctxOf k (ctrls.getD (k - e) 0))) ctrls e fun i => by
      have := AqftPeak.aqftCore_fact (F := F) hP hcw hcd hcs (hL i) (hw _ _)
      simpa [List.getD_eq_getElem _ _ i.2] using this
  simpa using h

#print axioms lowSteps_dist_of_cfgCores
#print axioms aqftCoherent_dist
#print axioms aqftHybridCoherent_dist
#print axioms aqftHybridCoherent_walk
#print axioms lowSteps_forward
#print axioms aqftCoherent_fact

end Hybrid
