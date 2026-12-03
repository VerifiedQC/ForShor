import PolicyEval
import PolicyReduced
import Hybrid.ApproxPolicyCT
import ApproxQFT.Construction.TableCT

/-!
# Approximate CT in the policy-taking hybrid core (adapter lemma 8)

The approximate option of `hybridCoreWith`: the retained Step 1/2/5 transforms are the
leading-bit transforms `approxCTWith (policyMiddle L pl) t`, whose retained terms are the
policy's own phase products on the pools. Steps 3/4 and the three roots are those of
`hybridCoreWith`, so every phase product of the approximate core is the policy's.

* `approxCTWith_agrees_on`: with a middle exact on the pool code, `approxCTWith` is the
  reference leading plan `lowerPlan (leadingPlan r t)` on `retainedCode pl.code`.
* `approxCTWith_error_on`: the policy transform is within `ctBound (regSize r) t` of the exact
  policy transform `scaledCT (policyMiddle L pl) 1 r` on `retainedCode pl.code`. Policy products
  are exact, so the allowance is exactly the existing `ctBound`, with no new error term.
* `approxHybridCoreWith_error_exact`: the approximate policy core against the exact policy core,
  on `retainedCode pl.code`, with allowance `ctBound w t1 + 2·ctBound (d+1) t2 + ctBound w t5`.
* `approxHybridCoreWith_error`: against `cfg.idealGate` on the core input code, with the
  inherited `stepErr K η` added (the `K` of `arithmetic_error_homogeneous`, as in
  `hybridCore_error`).
* `approxHybridCoreWith_pools_clean`, `approxHybridCoreWith_support`,
  `approxHybridCoreWith_excludes_scratch`.
-/

namespace Hybrid
open Shor ArithmeticAQFT

/-! ## Local helpers -/

private theorem ket_mem (Q : Model.ModelBasis → Prop) (b : Model.ModelBasis) (h : Q b) :
    Model.ket b ∈ retainedCode Q :=
  Submodule.subset_span ⟨b, h, rfl⟩

private theorem codeEq_of_ket' {F G : Model.State →L[ℂ] Model.State} {Q : Model.ModelBasis → Prop}
    (h : ∀ b, Q b → F (Model.ket b) = G (Model.ket b)) : CodeEq F G Q := by
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem _ hm => obtain ⟨b, hb, rfl⟩ := hm; exact h b hb
  | zero => simp
  | add _ _ _ _ ih ih' => simp [ih, ih']
  | smul _ _ _ ih => simp [ih]

private theorem preserves_of_ket' {F : Model.State →L[ℂ] Model.State} {Q : Model.ModelBasis → Prop}
    (h : ∀ b, Q b → F (Model.ket b) ∈ retainedCode Q) : Preserves F Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  exact h b hb

private theorem high_split_disjoint (r : Reg) (t : Nat) :
    Shor.Disjoint (highReg (leftReg r) t) (highReg (rightReg r) t) := by
  apply List.disjoint_of_subset_left (fun _ h => List.mem_of_mem_drop h)
  apply List.disjoint_of_subset_right (fun _ h => List.mem_of_mem_drop h)
  exact List.disjoint_take_drop r.nodup (le_refl (halfSplitPoint r).1)

private theorem eval_seq' (g h : LowGate) (ψ : Model.State) :
    evalLowCLM (g ;; h) ψ = evalLowCLM h (evalLowCLM g ψ) := rfl

private theorem eval_adj_seq' (g h : LowGate) (ψ : Model.State) :
    evalLowCLM (g ;; h).adj ψ = evalLowCLM g.adj (evalLowCLM h.adj ψ) := rfl

private theorem eval_adj_adj' (g : LowGate) (ψ : Model.State) :
    evalLowCLM g.adj.adj ψ = evalLowCLM g ψ := rfl

/-- Pools off a register: the register is disjoint from the pool wires. -/
private theorem pools_writeStable (pl : PolicyPools) {r : Reg}
    (hd : r.qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits)) : WriteStable r pl.code :=
  poolCode_writeStable pl fun _ hq hr => hd hr hq

/-! ## The leading-bit transform with a middle exact on the pool code -/

section ApproxCT
variable {pl : PolicyPools} (m : Middle) (hm : MiddleExact Model.qs pl.code m)
include hm

/-- The retained middle call is the reference retained-pair phase program on clean pools. -/
theorem approxMiddleCall_ket_on (t : ℕ) (r : Reg) (b : Model.ModelBasis) (hb : pl.code b) :
    evalLowCLM (approxMiddleCall m t r) (Model.ket b) =
      evalLowCLM (phaseProgram (leadingPairs r t)) (Model.ket b) := by
  rw [eval_leadingMiddle_ket, retainedTurns_highReg]
  rw [evalLowCLM_apply]
  have h := hm (highReg (leftReg r) t) (highReg (rightReg r) t) (high_split_disjoint r t)
    (2 / (ASize (highReg (leftReg r) t) * ASize (highReg (rightReg r) t))) b hb
  change LowerGateClass.evalL (qs := Model.qs)
    (m (highReg (leftReg r) t) (highReg (rightReg r) t)
      (2 / (ASize (highReg (leftReg r) t) * ASize (highReg (rightReg r) t))))
    (Model.qs.ket b) = _
  rw [h]
  congr 2
  simp only [productTurns, ASize, regSize, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  ring

theorem approxMiddleCall_codeEq (t : ℕ) (r : Reg) :
    CodeEq (evalLowCLM (approxMiddleCall m t r)) (evalLowCLM (phaseProgram (leadingPairs r t)))
      pl.code :=
  codeEq_of_ket' fun b hb => approxMiddleCall_ket_on m hm t r b hb

theorem approxMiddleCall_preserves (t : ℕ) (r : Reg) :
    Preserves (evalLowCLM (approxMiddleCall m t r)) pl.code := by
  apply preserves_of_ket'
  intro b hb
  have h := hm (highReg (leftReg r) t) (highReg (rightReg r) t) (high_split_disjoint r t)
    (2 / (ASize (highReg (leftReg r) t) * ASize (highReg (rightReg r) t))) b hb
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) ∈ _
  rw [approxMiddleCall, h]
  exact (retainedCode pl.code).smul_mem _ (ket_mem _ b hb)

/-- On the pool code, the leading-bit transform with a middle exact there is the reference
leading plan. -/
theorem approxCTWith_agrees_on (t : ℕ) (r : Reg)
    (hd : r.qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits)) (ψ : Model.State)
    (hψ : ψ ∈ retainedCode pl.code) :
    evalLowCLM (approxCTWith m t r) ψ = evalLowCLM (lowerPlan (leadingPlan r t)) ψ := by
  unfold approxCTWith
  rw [leadingPlan]
  split
  · rfl
  split
  · rfl
  next hn0 hn1 =>
    change evalLowCLM (.RadixReverse r (regSize r / 2))
      (evalLowCLM (approxCTWith m t (leftReg r))
        (evalLowCLM (approxMiddleCall m t r)
          (evalLowCLM (approxCTWith m t (rightReg r)) ψ))) =
      evalLowCLM (.RadixReverse r (regSize r / 2))
      (evalLowCLM (lowerPlan (leadingPlan (leftReg r) t))
        (evalLowCLM (phaseProgram (leadingPairs r t))
          (evalLowCLM (lowerPlan (leadingPlan (rightReg r) t)) ψ)))
    have hdr : (rightReg r).qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits) :=
      List.disjoint_of_subset_left (fun _ h => List.mem_of_mem_drop h) hd
    have hdl : (leftReg r).qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits) :=
      List.disjoint_of_subset_left (fun _ h => List.mem_of_mem_take h) hd
    have hφ : evalLowCLM (lowerPlan (leadingPlan (rightReg r) t)) ψ ∈ retainedCode pl.code :=
      (lowerPlan_frames (leadingPlan (rightReg r) t) _ hdr).1 ψ hψ
    have hmid := approxMiddleCall_codeEq m hm t r _ hφ
    have hmem : evalLowCLM (phaseProgram (leadingPairs r t))
        (evalLowCLM (lowerPlan (leadingPlan (rightReg r) t)) ψ) ∈ retainedCode pl.code :=
      hmid ▸ approxMiddleCall_preserves m hm t r hφ
    rw [approxCTWith_agrees_on t (rightReg r) hdr ψ hψ, hmid,
      approxCTWith_agrees_on t (leftReg r) hdl _ hmem]
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

theorem approxCTWith_adj_agrees_on (t : ℕ) (r : Reg)
    (hd : r.qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits)) (ψ : Model.State)
    (hψ : ψ ∈ retainedCode pl.code) :
    evalLowCLM (approxCTWith m t r).adj ψ = evalLowCLM (lowerPlan (leadingPlan r t)).adj ψ := by
  let d := lowerPlan (leadingPlan r t)
  have hφ : evalLowCLM d.adj ψ ∈ retainedCode pl.code :=
    (lowerPlan_frames (leadingPlan r t) _ hd).2 ψ hψ
  have he := (approxCTWith_agrees_on m hm t r hd _ hφ).trans (evalLow_adj_right d ψ)
  exact (congrArg (evalLowCLM (approxCTWith m t r).adj) he).symm.trans (evalLow_adj_left _ _)

theorem approxCTWith_mem_on (t : ℕ) (r : Reg)
    (hd : r.qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits)) (ψ : Model.State)
    (hψ : ψ ∈ retainedCode pl.code) :
    evalLowCLM (approxCTWith m t r) ψ ∈ retainedCode pl.code := by
  rw [approxCTWith_agrees_on m hm t r hd ψ hψ]
  exact (lowerPlan_frames (leadingPlan r t) _ hd).1 ψ hψ

theorem approxCTWith_adj_mem_on (t : ℕ) (r : Reg)
    (hd : r.qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits)) (ψ : Model.State)
    (hψ : ψ ∈ retainedCode pl.code) :
    evalLowCLM (approxCTWith m t r).adj ψ ∈ retainedCode pl.code := by
  rw [approxCTWith_adj_agrees_on m hm t r hd ψ hψ]
  exact (lowerPlan_frames (leadingPlan r t) _ hd).2 ψ hψ

/-- The approximate transform is within `ctBound` of the exact transform with the same middle,
on the pool code. -/
theorem approxCTWith_error_on_of_exact (t : ℕ) (r : Reg)
    (hd : r.qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits)) :
    GateErrorOn (retainedCode pl.code) (approxCTWith m t r) (scaledCT m 1 r)
      (ctBound (regSize r) t) := by
  intro ψ hψ
  have hf : evalLowCLM (scaledCT m 1 r) ψ = evalHighCLM (.QFT (.ofReg r)) ψ :=
    retainedCT_forward_on m hm (ExtReg.ofReg r) (pools_writeStable pl hd) (C := pl.code)
      (fun _ h => h) ψ hψ
  rw [approxCTWith_agrees_on m hm t r hd ψ hψ, hf]
  exact ct_error r t ψ

end ApproxCT

/-! ## The policy middle: substitution and the error of one transform -/

theorem approxCTWith_policy_eq (L : PhaseProductLowerer) (pl : PolicyPools) (t : ℕ) (r : Reg)
    (hafit : ∀ p ∈ approxSplits t r, PoolFit L pl p.1 p.2) (fallback : Middle) :
    approxCTWith (policyMiddle L pl) t r = approxCTWith (fitMiddle L pl fallback) t r :=
  approxCTWith_callsOnly t r _ _ fun p hp θ => by
    rw [policyMiddle_of_fit L pl (hafit p hp), fitMiddle_of_fit L pl fallback (hafit p hp)]

theorem scaledCT_policy_eq (L : PhaseProductLowerer) (pl : PolicyPools) (a : ℤ) (r : Reg)
    (hfit : ∀ p ∈ ctSplits r, PoolFit L pl p.1 p.2) (fallback : Middle) :
    scaledCT (policyMiddle L pl) a r = scaledCT (fitMiddle L pl fallback) a r :=
  scaledCT_callsOnly a r _ _ fun p hp θ => by
    rw [policyMiddle_of_fit L pl (hfit p hp), fitMiddle_of_fit L pl fallback (hfit p hp)]

/-- **Approximate CT with the policy middle (lemma 8).** On the pool code, the leading-bit
transform whose retained terms are the policy's products is within `ctBound (regSize r) t` of the
exact policy transform. The premises: `r` off the pools, and `PoolFit` at the retained-term sites
(`approxSplits`) and at the exact transform's splits (`ctSplits`). -/
theorem approxCTWith_error_on (L : PhaseProductLowerer) (hP : L.policy.Admissible) (pl : PolicyPools)
    (t : ℕ) (r : Reg) (hd : r.qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits))
    (hafit : ∀ p ∈ approxSplits t r, PoolFit L pl p.1 p.2)
    (hfit : ∀ p ∈ ctSplits r, PoolFit L pl p.1 p.2) :
    GateErrorOn (retainedCode pl.code) (approxCTWith (policyMiddle L pl) t r)
      (scaledCT (policyMiddle L pl) 1 r) (ctBound (regSize r) t) := by
  rw [approxCTWith_policy_eq L pl t r hafit coreFallback,
    scaledCT_policy_eq L pl 1 r hfit coreFallback]
  exact approxCTWith_error_on_of_exact _
    (fitMiddle_exact L hP pl (largestSquareResolver "Core/CT").middle_exact) t r hd

/-! ## The approximate policy core -/

section Defs
variable {L : PhaseProductLowerer} {pl : PolicyPools}

/-- `policyLoad` with the leading-bit transform in place of the exact CT†. -/
def approxPolicyLoad {x z : Reg} {c : Nat} {φ : Angle} (middle : Middle) (t : Nat)
    (r : PolicyRoot L x z (some c) φ pl) : LowGate :=
  retainedHadamards z.qubits ;; r.circuit ;; (approxCTWith middle t z).adj

/-- `policyStep2` with the leading-bit transform in place of the exact CT and CT†. -/
def approxPolicyStep2 {x z : Reg} {φ : Angle} (middle : Middle) (t : Nat)
    (r : PolicyRoot L x z none φ pl) : LowGate :=
  approxCTWith middle t z ;; r.circuit ;; (approxCTWith middle t z).adj

end Defs

/-- The approximate core with its middle as a parameter. -/
def approxHybridCoreWithMid {L : PhaseProductLowerer} (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    {pl : PolicyPools} (r : PolicyPhases L ctx pl) (m : Middle) (t1 t2 t5 : Nat) : LowGate :=
  approxPolicyLoad m t1 r.load ;;
  approxPolicyStep2 m t2 r.subtract ;;
  Step3.step3 m s ctx.N ;;
  streamedComparator m (coreLayout ctx) (oddPart ctx) ;;
  (approxPolicyLoad m t5 r.unload).adj

/-- **The approximate policy core**: `hybridCoreWithFor` with the retained Step 1/2/5 transforms
replaced by leading-bit transforms with cutoffs `t1`, `t2`, `t5`. Every phase product (roots, every
exact and approximate middle) is the policy's on the pools `pl`. -/
def approxHybridCoreWithFor (L : PhaseProductLowerer) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    (pl : PolicyPools) (r : PolicyPhases L ctx pl) (t1 t2 t5 : Nat) : LowGate :=
  approxPolicyLoad (policyMiddle L pl) t1 r.load ;;
  approxPolicyStep2 (policyMiddle L pl) t2 r.subtract ;;
  Step3.step3 (policyMiddle L pl) s ctx.N ;;
  streamedComparator (policyMiddle L pl) (coreLayout ctx) (oddPart ctx) ;;
  (approxPolicyLoad (policyMiddle L pl) t5 r.unload).adj

def approxHybridCoreWith (L : PhaseProductLowerer) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (r : PolicyPhases L (configContext cfg) pl) (t1 t2 t5 : Nat) : LowGate :=
  approxHybridCoreWithFor L (configContext cfg) (coreStep3Layout cfg profile) pl r t1 t2 t5

theorem approxHybridCoreWithFor_eq_mid (L : PhaseProductLowerer) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    (pl : PolicyPools) (r : PolicyPhases L ctx pl) (t1 t2 t5 : Nat) :
    approxHybridCoreWithFor L ctx s pl r t1 t2 t5 =
      approxHybridCoreWithMid ctx s r (policyMiddle L pl) t1 t2 t5 := rfl

/-! ## Middle calls of the approximate core -/

section Calls
variable {L : PhaseProductLowerer} {pl : PolicyPools}

theorem approxPolicyLoad_callsOnly {x z : Reg} {c : Nat} {φ : Angle} (t : Nat)
    (r : PolicyRoot L x z (some c) φ pl) :
    CallsOnly (approxSplits t z) fun m => approxPolicyLoad m t r :=
  (CallsOnly.const _ (retainedHadamards z.qubits)).seq'
    ((CallsOnly.const _ r.circuit).seq' (approxCTWith_callsOnly t z).adj)

theorem approxPolicyStep2_callsOnly {x z : Reg} {φ : Angle} (t : Nat)
    (r : PolicyRoot L x z none φ pl) :
    CallsOnly (approxSplits t z) fun m => approxPolicyStep2 m t r :=
  (approxCTWith_callsOnly t z).seq'
    ((CallsOnly.const _ r.circuit).seq' (approxCTWith_callsOnly t z).adj)

/-- Every operand pair the approximate core passes to its middle: the retained terms of the
three leading-bit transforms and the Step 3/4 sites. -/
def approxCoreCalls (ctx : ArithmeticContext) (t1 t2 t5 : ℕ) : Sites :=
  approxSplits t1 ctx.work.active ++ approxSplits t2 (dataCarry ctx) ++
    step3Sites (wideOf ctx) (dataCarry ctx) ctx.flag ++ streamSites (coreLayout ctx) ++
    approxSplits t5 ctx.work.active

theorem approxHybridCoreWithMid_callsOnly (ctx : ArithmeticContext)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (r : PolicyPhases L ctx pl)
    (t1 t2 t5 : ℕ) :
    CallsOnly (approxCoreCalls ctx t1 t2 t5) fun m => approxHybridCoreWithMid ctx s r m t1 t2 t5 := by
  have h3 := step3_callsOnly s ctx.N
  rw [wide_eq_wideOf ctx s] at h3
  exact (approxPolicyLoad_callsOnly t1 r.load).seq ((approxPolicyStep2_callsOnly t2 r.subtract).seq
    (h3.seq ((streamedComparator_callsOnly (coreLayout ctx) (oddPart ctx)).seq
      (approxPolicyLoad_callsOnly t5 r.unload).adj))) |>.mono fun q hq => by
    simp only [approxCoreCalls, List.mem_append] at hq ⊢
    tauto

/-- `CoreSitesFit` and `ApproxSitesFit` cover every middle call of the approximate core. -/
theorem approxCoreCalls_fit {ctx : ArithmeticContext} {t1 t2 t5 : ℕ}
    (hfit : CoreSitesFit L ctx pl) (hafit : ApproxSitesFit L ctx pl t1 t2 t5) :
    ∀ p ∈ approxCoreCalls ctx t1 t2 t5, PoolFit L pl p.1 p.2 := by
  intro p hp
  simp only [approxCoreCalls, List.mem_append] at hp
  rcases hp with (((h | h) | h) | h) | h
  · exact hafit p (by simp only [approxRetainedSites, List.mem_append]; tauto)
  · exact hafit p (by simp only [approxRetainedSites, List.mem_append]; tauto)
  · exact hfit p (by simp only [coreSites, coreCalls, List.mem_append]; tauto)
  · exact hfit p (by simp only [coreSites, coreCalls, List.mem_append]; tauto)
  · exact hafit p (by simp only [approxRetainedSites, List.mem_append]; tauto)

end Calls

/-- Under the fits, the approximate policy core is the same circuit with `fitMiddle`. -/
theorem approxHybridCoreWith_eq_fitMiddle (L : PhaseProductLowerer) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hfit : CoreSitesFit L (configContext cfg) pl) {t1 t2 t5 : ℕ}
    (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5)
    (r : PolicyPhases L (configContext cfg) pl) :
    approxHybridCoreWith L cfg profile pl r t1 t2 t5 =
      approxHybridCoreWithMid (configContext cfg) (coreStep3Layout cfg profile) r
        (fitMiddle L pl coreFallback) t1 t2 t5 :=
  approxHybridCoreWithMid_callsOnly _ _ r t1 t2 t5 _ _ fun p hp θ => by
    have hf := approxCoreCalls_fit hfit hafit p hp
    rw [policyMiddle_of_fit L pl hf, fitMiddle_of_fit L pl _ hf]

/-! ## Errors of the approximate steps on the pool code -/

private theorem root_z_disjoint {L : PhaseProductLowerer} {pl : PolicyPools} {x z : Reg}
    {c : Option Nat} {φ : Angle} (r : PolicyRoot L x z c φ pl) :
    z.qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits) :=
  fun _ hz hq => (List.mem_append.mp hq).elim (r.z_X_disjoint hz) (r.z_pool_disjoint hz)

section StepErrors
variable {L : PhaseProductLowerer} {pl : PolicyPools} (hP : L.policy.Admissible)
  {m : Middle} (hm : MiddleExact Model.qs pl.code m)
include hP hm

theorem policyLoad_mem_on {x z : Reg} {c : Nat} {φ : Angle} (r : PolicyRoot L x z (some c) φ pl)
    (adj : Bool) (ψ : Model.State) (hψ : ψ ∈ retainedCode pl.code) :
    evalLowCLM (if adj then (policyLoad m r).adj else policyLoad m r) ψ ∈ retainedCode pl.code :=
  policyLoad_preserves_on hP m r (fun _ h => h) r.code_outside_z
    (ctOn_of_exact_on m hm (ExtReg.ofReg z) (pools_writeStable pl (root_z_disjoint r))
      (fun _ h => h) r.code_outside_z) adj hψ

theorem approxPolicyLoad_error_on (t : Nat) {x z : Reg} {c : Nat} {φ : Angle}
    (r : PolicyRoot L x z (some c) φ pl) :
    GateErrorOn (retainedCode pl.code) (approxPolicyLoad m t r) (policyLoad m r)
      (ctBound (regSize z) t) := by
  have hd := root_z_disjoint r
  have hst := pools_writeStable pl hd
  have hout : OutsideStable z.qubits pl.code := r.code_outside_z
  have hadj := (approxCTWith_error_on_of_exact m hm t z hd).adjoint_on fun ψ hψ =>
    ct_adj_preserves_on m hm (ExtReg.ofReg z) hst (fun _ h => h) hout hψ
  have hroot : ∀ ψ ∈ retainedCode pl.code, evalLowCLM r.circuit ψ ∈ retainedCode pl.code :=
    fun ψ hψ => r.preserves hP (fun _ h => h) hψ
  have hH : ∀ ψ ∈ retainedCode pl.code,
      evalLowCLM (retainedHadamards z.qubits) ψ ∈ retainedCode pl.code :=
    fun ψ hψ => hadamards_preserves z.qubits false hout hψ
  have h := (GateErrorOn.refl _ (retainedHadamards z.qubits)).seq_on
    ((GateErrorOn.refl _ r.circuit).seq_on hadj hroot) hH
  rw [zero_add, zero_add] at h
  exact h

theorem approxPolicyLoad_adj_error_on (t : Nat) {x z : Reg} {c : Nat} {φ : Angle}
    (r : PolicyRoot L x z (some c) φ pl) :
    GateErrorOn (retainedCode pl.code) (approxPolicyLoad m t r).adj (policyLoad m r).adj
      (ctBound (regSize z) t) :=
  (approxPolicyLoad_error_on hP hm t r).adjoint_on fun ψ hψ => policyLoad_mem_on hP hm r true ψ hψ

theorem approxPolicyStep2_error_on (t : Nat) {x z : Reg} {φ : Angle}
    (r : PolicyRoot L x z none φ pl) :
    GateErrorOn (retainedCode pl.code) (approxPolicyStep2 m t r)
      (scaledCT m 1 z ;; r.circuit ;; (scaledCT m 1 z).adj) (2 * ctBound (regSize z) t) := by
  have hd := root_z_disjoint r
  have hst := pools_writeStable pl hd
  have hout : OutsideStable z.qubits pl.code := r.code_outside_z
  have hct := approxCTWith_error_on_of_exact m hm t z hd
  have hadj := hct.adjoint_on fun ψ hψ =>
    ct_adj_preserves_on m hm (ExtReg.ofReg z) hst (fun _ h => h) hout hψ
  have hroot : ∀ ψ ∈ retainedCode pl.code, evalLowCLM r.circuit ψ ∈ retainedCode pl.code :=
    fun ψ hψ => r.preserves hP (fun _ h => h) hψ
  have hfwd : ∀ ψ ∈ retainedCode pl.code, evalLowCLM (scaledCT m 1 z) ψ ∈ retainedCode pl.code :=
    fun ψ hψ => ct_preserves_on m hm (ExtReg.ofReg z) hst (fun _ h => h) hout hψ
  have h := hct.seq_on ((GateErrorOn.refl _ r.circuit).seq_on hadj hroot) hfwd
  rw [zero_add, ← two_mul] at h
  exact h

end StepErrors

/-! ## Steps 3 and 4 keep the pools zero -/

theorem step3_preserves_pools {pl : PolicyPools} {m : Middle} (hm : MiddleExact Model.qs pl.code m)
    {data : Reg} {helper flag : Nat} (layout : Step3.Layout data helper flag) (N : Nat)
    (hN : N < ASize data)
    (hpools : ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ data.qubits ∧ q ≠ helper ∧ q ≠ flag) :
    Preserves (evalLowCLM (Step3.step3 m layout N)) pl.code := by
  apply preserves_of_ket'
  intro b hb
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) ∈ retainedCode _
  rw [Step3.step3_basis m pl.code hm layout N hN
    (poolCode_wide_writeStable pl layout fun q hq => ⟨(hpools q hq).1, (hpools q hq).2.1⟩)
    (poolCode_update pl fun q hq => (hpools q hq).2.2) b hb]
  apply Submodule.subset_span
  refine ⟨_, ?_, rfl⟩
  intro q hq
  rw [Step3.step3Basis_frame _ _ _ _ (hpools q hq).1 (hpools q hq).2.2]
  exact hb q hq

theorem comparator_preserves_pools {pl : PolicyPools} {m : Middle}
    (hm : MiddleExact Model.qs pl.code m) (l : Layout) {N M : Nat} (ad : StreamAdmission l N M)
    (lowStable : WriteStable l.lowWork pl.code) (accumStable : WriteStable l.accum pl.code)
    (hflag : ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ≠ l.flag) :
    Preserves (evalLowCLM (streamedComparator m l M)) pl.code := by
  apply preserves_of_ket'
  intro b hb
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) ∈ retainedCode _
  rw [streamedComparator_basis m pl.code hm l ad lowStable accumStable
    (poolCode_update pl hflag) b hb]
  apply Submodule.subset_span
  refine ⟨_, ?_, rfl⟩
  intro q hq
  rw [streamedComparatorBasis_frame _ _ _ (hflag q hq)]
  exact hb q hq

/-! ## The approximate core against the exact policy core -/

private theorem CorePools.step3_pools {ctx : ArithmeticContext} {pl : PolicyPools}
    (hpl : CorePools ctx pl) :
    ∀ q ∈ pl.X.qubits ++ pl.Z.qubits,
      q ∉ (ctx.data.grow 1).active.qubits ∧ q ≠ step3Helper ctx ∧ q ≠ ctx.flag :=
  fun q hq => ⟨hpl.not_dataCarry q hq, (hpl.2.2 q hq).2.2.1, hpl.ne_flag q hq⟩

/-- The approximate core with an exact-on-pools middle, against the exact core with the same
middle. -/
theorem approxHybridCoreWithMid_error_on (L : PhaseProductLowerer) (hP : L.policy.Admissible) {η : ℝ}
    (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (r : PolicyPhases L (configContext cfg) pl)
    {m : Middle} (hm : MiddleExact Model.qs pl.code m) (t1 t2 t5 : ℕ) :
    GateErrorOn (retainedCode pl.code)
      (approxHybridCoreWithMid (configContext cfg) (coreStep3Layout cfg profile) r m t1 t2 t5)
      (hybridCoreWithMid (configContext cfg) (coreStep3Layout cfg profile) r m)
      (ctBound (regSize (configContext cfg).work.active) t1 +
       2 * ctBound (regSize ((configContext cfg).data.grow 1).active) t2 +
       ctBound (regSize (configContext cfg).work.active) t5) := by
  let ctx := configContext cfg
  let S := retainedCode pl.code
  have h1 := approxPolicyLoad_error_on hP hm t1 r.load
  have h2 := approxPolicyStep2_error_on hP hm t2 r.subtract
  have h3 := GateErrorOn.refl S (Step3.step3 m (coreStep3Layout cfg profile) ctx.N)
  have h4 := GateErrorOn.refl S (streamedComparator m (coreLayout ctx) (oddPart ctx))
  have h5 := approxPolicyLoad_adj_error_on hP hm t5 r.unload
  have p1 : ∀ ψ ∈ S, evalLowCLM (policyLoad m r.load) ψ ∈ S :=
    fun ψ hψ => policyLoad_mem_on hP hm r.load false ψ hψ
  have p2 : ∀ ψ ∈ S, evalLowCLM (scaledCT m 1 (ctx.data.grow 1).active ;; r.subtract.circuit ;;
      (scaledCT m 1 (ctx.data.grow 1).active).adj) ψ ∈ S := by
    intro ψ hψ
    have hT := ctOn_of_exact_on m hm ctx.hworkspace.step2Workspace.zExt hpl.dataCarry_writeStable
      (C := pl.code) (fun _ h => h) r.subtract.code_outside_z
    exact policyStep2_preserves_on hP m ctx.N ctx.data ctx.work ctx.hworkspace r.subtract
      (fun _ h => h) hT hψ
  have p3 : ∀ ψ ∈ S, evalLowCLM (Step3.step3 m (coreStep3Layout cfg profile) ctx.N) ψ ∈ S :=
    fun ψ hψ => step3_preserves_pools hm (coreStep3Layout cfg profile) ctx.N
      (coreStep3_fits cfg profile) hpl.step3_pools hψ
  have p4 : ∀ ψ ∈ S, evalLowCLM (streamedComparator m (coreLayout ctx) (oddPart ctx)) ψ ∈ S :=
    fun ψ hψ => comparator_preserves_pools hm (coreLayout ctx) (coreLayout_admitted cfg profile)
      hpl.lowWork_writeStable hpl.accum_writeStable hpl.ne_flag hψ
  have h := h1.seq_on (h2.seq_on (h3.seq_on (h4.seq_on h5 p4) p3) p2) p1
  have e : ctBound (regSize ctx.work.active) t1 +
      (2 * ctBound (regSize (ctx.data.grow 1).active) t2 +
        (0 + (0 + ctBound (regSize ctx.work.active) t5))) =
      ctBound (regSize ctx.work.active) t1 + 2 * ctBound (regSize (ctx.data.grow 1).active) t2 +
        ctBound (regSize ctx.work.active) t5 := by ring
  rw [e] at h
  exact h

/-- **The approximate policy core against the exact policy core (lemma 8).** On the pool code, the
discrepancy is the existing allowance `ctBound w t1 + 2·ctBound (d+1) t2 + ctBound w t5`: the
policy's products are exact, so no further term appears. -/
theorem approxHybridCoreWith_error_exact (L : PhaseProductLowerer) (hP : L.policy.Admissible) {η : ℝ}
    (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    {t1 t2 t5 : ℕ} (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5)
    (r : PolicyPhases L (configContext cfg) pl) :
    GateErrorOn (retainedCode pl.code)
      (approxHybridCoreWith L cfg profile pl r t1 t2 t5) (hybridCoreWith L cfg profile pl r)
      (ctBound (regSize (configContext cfg).work.active) t1 +
       2 * ctBound (regSize ((configContext cfg).data.grow 1).active) t2 +
       ctBound (regSize (configContext cfg).work.active) t5) := by
  rw [approxHybridCoreWith_eq_fitMiddle L cfg profile pl hfit hafit r,
    hybridCoreWith_eq_fitMiddle L cfg profile pl hfit r]
  exact approxHybridCoreWithMid_error_on L hP cfg profile pl hpl r
    (fitMiddle_exact L hP pl (largestSquareResolver "Core/CT").middle_exact) t1 t2 t5

/-- **Error of the approximate policy core (adapter lemma 8).** For every admissible policy `L`,
with the pools placed by `CorePools`, every exact site fitting (`CoreSitesFit`), every retained
approximate-CT term fitting (`ApproxSitesFit`), and the empty-band readiness witness
(`P₀Capacity`), the approximate policy core is within the inherited arithmetic error plus the four
leading-bit QFT allowances of `cfg.idealGate` on the core input code. -/
theorem approxHybridCoreWith_error :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧
      ∀ (η : ℝ) (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
        (L : PhaseProductLowerer) (_hP : L.policy.Admissible) (pl : PolicyPools)
        (_hpl : CorePools (configContext cfg) pl) (_hfit : CoreSitesFit L (configContext cfg) pl)
        (t1 t2 t5 : ℕ) (_hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5)
        (r : PolicyPhases L (configContext cfg) pl)
        (_iso : FullControlIsolated (configContext cfg)) (_hcap : P₀Capacity (configContext cfg))
        (ψ : Model.State), ψ ∈ coreInputCode (configContext cfg) → cfg.ValidState Model.qs ψ →
        ‖evalLowCLM (approxHybridCoreWith L cfg profile pl r t1 t2 t5) ψ -
          Model.qs.eval cfg.idealGate ψ‖ ≤
          (stepErr K η + (ctBound (regSize (configContext cfg).work.active) t1 : ℝ) +
           2 * (ctBound (regSize ((configContext cfg).data.grow 1).active) t2 : ℝ) +
           (ctBound (regSize (configContext cfg).work.active) t5 : ℝ)) * ‖ψ‖ := by
  obtain ⟨K, hK, hmax, harith⟩ := arithmetic_error_homogeneous
  refine ⟨K, hK, hmax, ?_⟩
  intro η cfg profile L hP pl hpl hfit t1 t2 t5 hafit r iso hcap ψ hcode hvalid
  have hS : ψ ∈ retainedCode pl.code :=
    (reached_pool_codes cfg iso (gateWorkspaceOK_P₀ cfg hcap) pl hpl.poolsInReserves hcode).1
  have ha := approxHybridCoreWith_error_exact L hP cfg profile pl hpl hfit hafit r ψ hS
  have he : evalLowCLM (hybridCoreWith L cfg profile pl r) ψ = Model.qs.eval cfg.approxGate ψ :=
    hybridCoreWith_eval L hP cfg profile pl hpl hfit r iso hcap hcode
  rw [he] at ha
  have hb := harith η cfg ψ hvalid
  change ‖Model.qs.eval cfg.approxGate ψ - Model.qs.eval cfg.idealGate ψ‖ ≤ _ at hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Model.qs.eval cfg.approxGate ψ) _).trans ?_
  push_cast at ha
  nlinarith

/-! ## Clean pools -/

section Pools
variable {L : PhaseProductLowerer} {pl : PolicyPools} (hP : L.policy.Admissible)
  {m : Middle} (hm : MiddleExact Model.qs pl.code m)
include hP hm

theorem approxPolicyLoad_mem_on (t : Nat) {x z : Reg} {c : Nat} {φ : Angle}
    (r : PolicyRoot L x z (some c) φ pl) (adj : Bool) (ψ : Model.State)
    (hψ : ψ ∈ retainedCode pl.code) :
    evalLowCLM (if adj then (approxPolicyLoad m t r).adj else approxPolicyLoad m t r) ψ ∈
      retainedCode pl.code := by
  have hd := root_z_disjoint r
  have hout : OutsideStable z.qubits pl.code := r.code_outside_z
  cases adj
  · simp only [Bool.false_eq_true, ite_false, approxPolicyLoad, eval_seq']
    have hH : evalLowCLM (retainedHadamards z.qubits) ψ ∈ retainedCode pl.code :=
      hadamards_preserves z.qubits false hout hψ
    exact approxCTWith_adj_mem_on m hm t z hd _ (r.preserves hP (fun _ h => h) hH)
  · simp only [ite_true, approxPolicyLoad, eval_adj_seq', eval_adj_adj']
    have hr : evalLowCLM r.circuit.adj (evalLowCLM (approxCTWith m t z) ψ) ∈ retainedCode pl.code :=
      r.adj_preserves hP (fun _ h => h) (approxCTWith_mem_on m hm t z hd ψ hψ)
    exact hadamards_preserves z.qubits true hout hr

theorem approxPolicyStep2_mem_on (t : Nat) {x z : Reg} {φ : Angle}
    (r : PolicyRoot L x z none φ pl) (ψ : Model.State) (hψ : ψ ∈ retainedCode pl.code) :
    evalLowCLM (approxPolicyStep2 m t r) ψ ∈ retainedCode pl.code := by
  have hd := root_z_disjoint r
  simp only [approxPolicyStep2, eval_seq']
  exact approxCTWith_adj_mem_on m hm t z hd _
    (r.preserves hP (fun _ h => h) (approxCTWith_mem_on m hm t z hd ψ hψ))

end Pools

/-- **Clean-out.** The approximate policy core maps every state with zero pools to a state with
zero pools (no norm bound is used: every stage, approximate or exact, preserves the pool code). -/
theorem approxHybridCoreWith_preserves_pools (L : PhaseProductLowerer) (hP : L.policy.Admissible) {η : ℝ}
    (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    {t1 t2 t5 : ℕ} (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5)
    (r : PolicyPhases L (configContext cfg) pl) :
    Preserves (evalLowCLM (approxHybridCoreWith L cfg profile pl r t1 t2 t5)) pl.code := by
  let ctx := configContext cfg
  let m := fitMiddle L pl coreFallback
  have hm : MiddleExact Model.qs pl.code m :=
    fitMiddle_exact L hP pl (largestSquareResolver "Core/CT").middle_exact
  rw [approxHybridCoreWith_eq_fitMiddle L cfg profile pl hfit hafit r]
  intro ψ hψ
  change evalLowCLM _ ψ ∈ retainedCode pl.code
  have a1 := approxPolicyLoad_mem_on hP hm t1 r.load false ψ hψ
  have a2 := approxPolicyStep2_mem_on hP hm t2 r.subtract _ a1
  have a3 := step3_preserves_pools hm (coreStep3Layout cfg profile) ctx.N
    (coreStep3_fits cfg profile) hpl.step3_pools a2
  have a4 := comparator_preserves_pools hm (coreLayout ctx) (coreLayout_admitted cfg profile)
    hpl.lowWork_writeStable hpl.accum_writeStable hpl.ne_flag a3
  exact approxPolicyLoad_mem_on hP hm t5 r.unload true _ a4

/-- The pools are zero after the approximate policy core, on the core input code (the form of
`hybridCoreWith_pools_clean`). -/
theorem approxHybridCoreWith_pools_clean (L : PhaseProductLowerer) (hP : L.policy.Admissible) {η : ℝ}
    (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
    {t1 t2 t5 : ℕ} (hafit : ApproxSitesFit L (configContext cfg) pl t1 t2 t5)
    (r : PolicyPhases L (configContext cfg) pl)
    (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))
    {ψ : Model.State} (hψ : ψ ∈ coreInputCode (configContext cfg)) :
    LowerGateClass.evalL (qs := Model.qs) (approxHybridCoreWith L cfg profile pl r t1 t2 t5) ψ ∈
      retainedCode pl.code :=
  approxHybridCoreWith_preserves_pools L hP cfg profile pl hpl hfit hafit r
    (reached_pool_codes cfg iso (gateWorkspaceOK_P₀ cfg hcap) pl hpl.poolsInReserves hψ).1

/-! ## Support -/

theorem approxCTWith_support_in {S : Finset ℕ} (m : Middle) (hm : MiddleFootprintIn S m)
    (t : ℕ) (r : Reg) : (approxCTWith m t r).usedQubits ⊆ r.qubits.toFinset ∪ S := by
  unfold approxCTWith
  rw [leadingPlan]
  split
  · simp [QFTPlan.lowerWith, LowGate.usedQubits]
  split
  · simp [QFTPlan.lowerWith, LowGate.usedQubits, Reg.lowQubit]
  next hn0 hn1 =>
    simp only [QFTPlan.lowerWith, LowGate.usedQubits, Finset.union_subset_iff]
    have hl : (leftReg r).qubits.toFinset ∪ S ⊆ r.qubits.toFinset ∪ S :=
      Finset.union_subset_union (fun q hq =>
        List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hq))) le_rfl
    have hr : (rightReg r).qubits.toFinset ∪ S ⊆ r.qubits.toFinset ∪ S :=
      Finset.union_subset_union (fun q hq =>
        List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hq))) le_rfl
    have hmid : (approxMiddleCall m t r).usedQubits ⊆ r.qubits.toFinset ∪ S := by
      apply (hm _ _ _).trans
      intro q hq
      simp only [Finset.mem_union, List.mem_toFinset] at hq ⊢
      rcases hq with (h | h) | h
      · exact Or.inl (List.mem_of_mem_take (List.mem_of_mem_drop h))
      · exact Or.inl (List.mem_of_mem_drop (List.mem_of_mem_drop h))
      · exact Or.inr h
    exact ⟨(approxCTWith_support_in m hm t (rightReg r)).trans hr, hmid,
      (approxCTWith_support_in m hm t (leftReg r)).trans hl, Finset.subset_union_left⟩
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r (by omega)).1 | exact (child_widths_lt r (by omega)).2

/-- **Support.** The approximate policy core touches only `coreOwned` (as `hybridCoreWith_support`). -/
theorem approxHybridCoreWith_support (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (r : PolicyPhases L (configContext cfg) pl) (hpl : CorePools (configContext cfg) pl)
    (t1 t2 t5 : ℕ) :
    (approxHybridCoreWith L cfg profile pl r t1 t2 t5).usedQubits ⊆
      (coreOwned (configContext cfg)).toFinset := by
  let ctx := configContext cfg
  have exact := hybridCoreWith_support L F cfg profile pl r hpl
  have hW := hpl.wires_subset
  have hT (t : ℕ) (z : Reg) := approxCTWith_support_in _ (policyMiddle_footprintIn L F pl) t z
  have dataCarry {q : Nat} (h : q ∈ (ctx.data.grow 1).active.qubits) : q ∈ coreOwned ctx := by
    have hh : q ∈ (ctx.data.grow 1).ownedQubits := List.mem_append_left _ h
    rw [Gate.ExtReg.ownedQubits_grow] at hh
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hh))
  have work {q : Nat} (h : q ∈ ctx.work.active.qubits) : q ∈ coreOwned ctx :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ h)))
  have ctW : ∀ t, (approxCTWith (policyMiddle L pl) t ctx.work.active).usedQubits ⊆
      (coreOwned ctx).toFinset := fun t =>
    (hT t _).trans (Finset.union_subset
      (fun q h => List.mem_toFinset.mpr (work (List.mem_toFinset.mp h))) hW)
  have ctD : ∀ t, (approxCTWith (policyMiddle L pl) t (ctx.data.grow 1).active).usedQubits ⊆
      (coreOwned ctx).toFinset := fun t =>
    (hT t _).trans (Finset.union_subset
      (fun q h => List.mem_toFinset.mpr (dataCarry (List.mem_toFinset.mp h))) hW)
  have viaExact {q : ℕ} (h : q ∈ (hybridCoreWith L cfg profile pl r).usedQubits) :
      q ∈ (coreOwned ctx).toFinset := exact h
  simp only [approxHybridCoreWith, approxHybridCoreWithFor, approxPolicyLoad, approxPolicyStep2,
    LowGate.usedQubits, Finset.union_subset_iff]
  refine ⟨⟨fun q hq => viaExact ?_, fun q hq => viaExact ?_, ctW t1⟩,
    ⟨ctD t2, fun q hq => viaExact ?_, ctD t2⟩, fun q hq => viaExact ?_, fun q hq => viaExact ?_,
    ⟨fun q hq => viaExact ?_, fun q hq => viaExact ?_, ctW t5⟩⟩ <;>
  simp [hybridCoreWith, hybridCoreWithFor, policyStep1, policyStep2, policyStep5, policyLoad,
    LowGate.usedQubits, hq]

/-- **Scratch excluded.** For every submission policy `L`, no qubit of the scratch register (active
bits and reserve) is used by the approximate policy core. -/
theorem approxHybridCoreWith_excludes_scratch (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) {η : ℝ}
    (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
    (r : PolicyPhases L (configContext cfg) pl) (hpl : CorePools (configContext cfg) pl)
    (t1 t2 t5 : ℕ) (iso : FullControlIsolated (configContext cfg)) :
    Disjoint (approxHybridCoreWith L cfg profile pl r t1 t2 t5).usedQubits
      (configContext cfg).scratch.ownedQubits.toFinset := by
  apply Finset.disjoint_left.mpr
  intro q hq hs
  exact coreOwned_disjoint_scratch _ iso
    (List.mem_toFinset.mp (approxHybridCoreWith_support L F cfg profile pl r hpl t1 t2 t5 hq))
    (List.mem_toFinset.mp hs)

#print axioms approxCTWith_agrees_on
#print axioms approxCTWith_error_on_of_exact
#print axioms approxCTWith_error_on
#print axioms approxHybridCoreWith_eq_fitMiddle
#print axioms approxHybridCoreWithMid_error_on
#print axioms approxHybridCoreWith_error_exact
#print axioms approxHybridCoreWith_error
#print axioms approxHybridCoreWith_preserves_pools
#print axioms approxHybridCoreWith_pools_clean
#print axioms approxHybridCoreWith_support
#print axioms approxHybridCoreWith_excludes_scratch

/-! ## Smoke check at the N = 3 fixture

Empty-band `lowerer`, pools `X = [3]`, `Z = [12]`, roots `PolicyPhases.ofFit`, cutoffs `t1 = t2 = t5 = 1`
(`fixture_approxSitesFit` is decided by the kernel in `PolicyCore.lean`). -/

namespace ApproxPolicyCoreFixture

open ArithmeticAQFT.ValidCoreChecks PolicyCoreFixture PolicyReachFixture
open PolicyReducedFixture (profile phases)

set_option maxRecDepth 16384

/-- The emitted approximate policy core at the fixture. -/
def emitted : LowGate :=
  approxHybridCoreWithFor lowerer ctx (coreStep3Layout cfg profile) pools phases 1 1 1

theorem emitted_eq : emitted = approxHybridCoreWith lowerer cfg profile pools phases 1 1 1 := rfl

theorem fixture_error :
    ∃ K : ℝ, 0 ≤ K ∧ K ≤ 1600 ∧ ∀ ψ : Model.State,
      ψ ∈ coreInputCode (configContext cfg) → cfg.ValidState Model.qs ψ →
      ‖evalLowCLM emitted ψ - Model.qs.eval cfg.idealGate ψ‖ ≤
        (stepErr K (1/4) + (ctBound (regSize (configContext cfg).work.active) 1 : ℝ) +
         2 * (ctBound (regSize ((configContext cfg).data.grow 1).active) 1 : ℝ) +
         (ctBound (regSize (configContext cfg).work.active) 1 : ℝ)) * ‖ψ‖ := by
  obtain ⟨K, hK, hmax, h⟩ := approxHybridCoreWith_error
  exact ⟨K, hK, hmax, h _ cfg profile lowerer hP pools fixture_corePools fixture_coreSitesFit 1 1 1
    fixture_approxSitesFit phases iso fixture_capacity⟩

theorem fixture_error_exact :
    GateErrorOn (retainedCode pools.code) emitted (hybridCoreWith lowerer cfg profile pools phases)
      (ctBound (regSize (configContext cfg).work.active) 1 +
       2 * ctBound (regSize ((configContext cfg).data.grow 1).active) 1 +
       ctBound (regSize (configContext cfg).work.active) 1) :=
  approxHybridCoreWith_error_exact lowerer hP cfg profile pools fixture_corePools fixture_coreSitesFit
    fixture_approxSitesFit phases

theorem emitted_excludes_scratch :
    Disjoint emitted.usedQubits (configContext cfg).scratch.ownedQubits.toFinset :=
  approxHybridCoreWith_excludes_scratch lowerer (PhaseProductLowerer.ofPolicyFacts P) cfg profile pools phases fixture_corePools 1 1 1 iso

/-- At cutoff 1 the approximation engages: the retained-term operands of the Step 1 transform
on `work.active` (width 6) are not the exact transform's split operands. -/
theorem fixture_approx_engaged :
    (approxSplits 1 ctx.work.active).map (fun p => (p.1.qubits, p.2.qubits)) ≠
      (ctSplits ctx.work.active).map (fun p => (p.1.qubits, p.2.qubits)) := by
  decide +kernel

/-- The emitted gate uses the pools `3` and `12` and 14 wires, like the exact policy core. -/
theorem emitted_uses_pools :
    3 ∈ emitted.usedQubits ∧ 12 ∈ emitted.usedQubits ∧ emitted.usedQubits.card = 14 := by
  decide +kernel

theorem emitted_support_decide :
    emitted.usedQubits ⊆ (coreOwned (configContext cfg)).toFinset := by
  decide +kernel

#print axioms fixture_error
#print axioms fixture_error_exact
#print axioms emitted_excludes_scratch
#print axioms fixture_approx_engaged
#print axioms emitted_uses_pools
#print axioms emitted_support_decide

end ApproxPolicyCoreFixture

end Hybrid
