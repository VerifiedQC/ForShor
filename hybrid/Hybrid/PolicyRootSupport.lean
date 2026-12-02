import Hybrid.PolicyRoot
import Hybrid.PolicyMiddle
import Hybrid.FourierFootprint
import Hybrid.Construction

/-!
# Policy roots from a fit, and footprints with pool workspace

* `PolicyRoot.ofFit`: the policy root on `x × z` built from `PoolFit P pl x z` (and, for a
  controlled root, a control outside both operands and both pools). `PolicyRoot` is a
  subsingleton (`PolicyRoot.eq_ofFit`): with the reserves fixed to the pools, the policy alone
  determines the emitted circuit, which is ForShor's `Policy.lowerSignedPhaseProd` /
  `Policy.lowerCSignedPhaseProd` dispatcher between the macro's one-bit extensions
  (`PolicyRoot.circuit_none`, `PolicyRoot.circuit_some`).
* `MiddleFootprintIn S middle`: every middle call uses only its operands and the fixed wires `S`.
  The policy middle has this footprint for `S = pl.wires` (`policyMiddle_footprintIn`).
  The Fourier constructions of `Hybrid/FourierFootprint.lean` are re-proved with the extra `S`.
* `PolicyRoot.circuit_footprint` and `policyStep1/2/5_support`.
-/

namespace Hybrid
open Shor ArithmeticAQFT

/-! ## Pool wires -/

/-- The wires of both pools. -/
def PolicyPools.wires (pl : PolicyPools) : Finset ℕ := pl.X.qubits.toFinset ∪ pl.Z.qubits.toFinset

@[simp] theorem PolicyPools.mem_wires (pl : PolicyPools) (q : ℕ) :
    q ∈ pl.wires ↔ q ∈ pl.X.qubits ∨ q ∈ pl.Z.qubits := by
  simp [PolicyPools.wires]

/-! ## Footprint of a middle up to fixed workspace wires -/

/-- Every call of `middle` uses only its two operands and the fixed wires `S`. -/
def MiddleFootprintIn (S : Finset ℕ) (middle : Middle) : Prop :=
  ∀ x z θ, (middle x z θ).usedQubits ⊆ x.qubits.toFinset ∪ z.qubits.toFinset ∪ S

theorem MiddleFootprint.footprintIn {middle : Middle} (hm : MiddleFootprint middle)
    (S : Finset ℕ) : MiddleFootprintIn S middle :=
  fun x z θ => (hm x z θ).trans Finset.subset_union_left

/-- The policy middle uses only its operands and the two pools. -/
theorem policyMiddle_footprintIn (P : ShorLoweringPolicy) (pl : PolicyPools) :
    MiddleFootprintIn pl.wires (policyMiddle P pl) := by
  intro x z θ q hq
  have h := policyMiddle_footprint P pl x z θ hq
  simp only [Finset.mem_union, List.mem_toFinset, PolicyPools.mem_wires] at h ⊢
  tauto

section Fourier
variable {S : Finset ℕ}

theorem scaledCT_support_in (middle : Middle) (hm : MiddleFootprintIn S middle)
    (a : ℤ) (r : Reg) : (scaledCT middle a r).usedQubits ⊆ r.qubits.toFinset ∪ S := by
  rw [scaledCT]
  split
  · simp [LowGate.usedQubits]
  split
  · simp only [LowGate.usedQubits, Finset.singleton_subset_iff, Finset.mem_union, List.mem_toFinset]
    exact Or.inl (List.get_mem _ _)
  next hn0 hn1 =>
    simp only [LowGate.usedQubits, Finset.union_subset_iff]
    have hl : (leftReg r).qubits.toFinset ⊆ r.qubits.toFinset := by
      intro q hq
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hq))
    have hr : (rightReg r).qubits.toFinset ⊆ r.qubits.toFinset := by
      intro q hq
      exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hq))
    refine ⟨(scaledCT_support_in middle hm a (rightReg r)).trans
        (Finset.union_subset_union hr subset_rfl),
      (hm _ _ _).trans (Finset.union_subset_union (Finset.union_subset hl hr) subset_rfl),
      (scaledCT_support_in middle hm a (leftReg r)).trans
        (Finset.union_subset_union hl subset_rfl), ?_⟩
    exact Finset.subset_union_left
termination_by regSize r
decreasing_by
  · rw [regSize_rightReg]
    apply Nat.sub_lt (by omega)
    exact Nat.div_pos (by omega) (by decide)
  · rw [regSize_leftReg]
    exact Nat.div_lt_self (by omega) (by decide)

theorem fourierMul_support_in (middle : Middle) (hm : MiddleFootprintIn S middle)
    (a : ℤ) (r : Reg) : (fourierMul middle a r).usedQubits ⊆ r.qubits.toFinset ∪ S := by
  simp only [fourierMul, LowGate.usedQubits, Finset.union_subset_iff]
  exact ⟨scaledCT_support_in middle hm a r, scaledCT_support_in middle hm 1 r⟩

theorem splitTransferWithHigh_support_in (middle : Middle) (hm : MiddleFootprintIn S middle)
    (a : ℤ) (x high z : Reg) :
    (splitTransferWithHigh middle a x high z).usedQubits ⊆
      x.qubits.toFinset ∪ high.qubits.toFinset ∪ z.qubits.toFinset ∪ S := by
  let T := x.qubits.toFinset ∪ high.qubits.toFinset ∪ z.qubits.toFinset ∪ S
  have hx : x.qubits.toFinset ∪ S ⊆ T := by
    intro q h; simp only [T, Finset.mem_union] at h ⊢; tauto
  have hz : z.qubits.toFinset ∪ S ⊆ T := by
    intro q h; simp only [T, Finset.mem_union] at h ⊢; tauto
  have hxz (θ) : (middle x z θ).usedQubits ⊆ T := by
    refine (hm x z θ).trans ?_
    intro q h; simp only [T, Finset.mem_union] at h ⊢; tauto
  have hhz (θ) : (middle high z θ).usedQubits ⊆ T := by
    refine (hm high z θ).trans ?_
    intro q h; simp only [T, Finset.mem_union] at h ⊢; tauto
  unfold splitTransferWithHigh
  split <;> simp only [splitTransfer, splitTransferRegion, splitActions, LowGate.usedQubits,
    Finset.union_subset_iff]
  · exact ⟨(scaledCT_support_in middle hm 1 z).trans hz, hxz _,
      (fourierMul_support_in middle hm a x).trans hx, hxz _,
      (scaledCT_support_in middle hm 1 z).trans hz⟩
  · exact ⟨(scaledCT_support_in middle hm 1 z).trans hz, ⟨hhz _, hxz _⟩,
      (fourierMul_support_in middle hm a x).trans hx, hxz _,
      (scaledCT_support_in middle hm 1 z).trans hz⟩

theorem constantTranslation_support_in (middle : Middle) (hm : MiddleFootprintIn S middle)
    (r : Reg) (c : ℤ) :
    (constantTranslation middle r c).usedQubits ⊆ r.qubits.toFinset ∪ S := by
  simp only [constantTranslation, fourierTranslate, LowGate.usedQubits, Finset.union_subset_iff]
  exact ⟨scaledCT_support_in middle hm 1 r,
    (phaseGradient_support r c).trans Finset.subset_union_left, scaledCT_support_in middle hm 1 r⟩

theorem scaledTranslation_support_in (middle : Middle) (hm : MiddleFootprintIn S middle)
    (a : ℤ) (source accum : Reg) :
    (scaledTranslation middle a source accum).usedQubits ⊆
      source.qubits.toFinset ∪ accum.qubits.toFinset ∪ S := by
  have hz : accum.qubits.toFinset ∪ S ⊆ source.qubits.toFinset ∪ accum.qubits.toFinset ∪ S :=
    Finset.union_subset_union Finset.subset_union_right subset_rfl
  simp only [scaledTranslation, fourierTranslate, LowGate.usedQubits, Finset.union_subset_iff]
  exact ⟨(scaledCT_support_in middle hm 1 accum).trans hz, hm _ _ _,
    (scaledCT_support_in middle hm 1 accum).trans hz⟩

theorem step3_support_in (middle : Middle) (hm : MiddleFootprintIn S middle)
    {data : Reg} {helper flag : Nat} (layout : Step3.Layout data helper flag) (N : Nat) :
    (Step3.step3 middle layout N).usedQubits ⊆ (data.qubits ++ [helper, flag]).toFinset ∪ S := by
  let T := (data.qubits ++ [helper, flag]).toFinset ∪ S
  have hw : (Step3.wide layout).qubits.toFinset ∪ S ⊆ T := by
    refine Finset.union_subset_union ?_ subset_rfl
    simp [Step3.wide, Reg.append, qubitReg, Reg.singleton]
  have hf : flag ∈ T := by simp [T]
  have hh : helper ∈ T := by simp [T]
  have ht : (scaledTranslation middle (-(N : ℤ)) (qubitReg flag) data).usedQubits ⊆ T := by
    apply (scaledTranslation_support_in middle hm _ _ _).trans
    intro q hq
    simp only [Finset.mem_union, List.mem_toFinset, qubitReg, Reg.singleton,
      List.mem_singleton] at hq
    simp only [T, Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_cons]
    tauto
  simp only [Step3.step3, Step3.comparison, computeCopyUncompute, LowGate.usedQubits,
    Finset.union_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨⟨⟨⟨hh,hf⟩, (constantTranslation_support_in middle hm _ _).trans hw,
    ⟨hh,hf⟩, (constantTranslation_support_in middle hm _ _).trans hw⟩,hf⟩,ht⟩

/-- Footprint of the streamed comparator (Step 4) on a layout: the two work words, the
accumulator, the three single wires of the masked copy, and `S`. -/
theorem streamedComparator_support_in (middle : Middle) (hm : MiddleFootprintIn S middle)
    (l : Layout) (M : ℕ) :
    (streamedComparator middle l M).usedQubits ⊆
      l.lowWork.qubits.toFinset ∪ l.highWork.qubits.toFinset ∪ l.accum.qubits.toFinset ∪
        {l.top, l.helper, l.flag} ∪ S := by
  let T := l.lowWork.qubits.toFinset ∪ l.highWork.qubits.toFinset ∪ l.accum.qubits.toFinset ∪
    {l.top, l.helper, l.flag} ∪ S
  have hc : (maskedCopy l).usedQubits ⊆ T := by
    intro q hq
    simp only [maskedCopy, LowGate.usedQubits, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hq
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hb : (streamBody middle l M).usedQubits ⊆ T := by
    refine (splitTransferWithHigh_support_in middle hm _ _ _ _).trans ?_
    intro q hq
    simp only [Finset.mem_union] at hq
    simp only [T, Finset.mem_union]
    tauto
  simp only [streamedComparator, computeCopyUncompute, LowGate.usedQubits, Finset.union_subset_iff]
  exact ⟨hc, hb, hc, hb⟩

end Fourier

/-! ## Policy roots from a fit -/

namespace PolicyRoot
variable {P : ShorLoweringPolicy} {x z : Reg} {ctrl : Option Nat} {φ : Angle} {pl : PolicyPools}

/-- The policy root on the fixed pools, from `PoolFit` and, when controlled, a control outside
both operands and both pools. Computable; the workspace is `PoolFit.workspace`. -/
def ofFit (h : PoolFit P pl x z) (ctrl : Option ℕ)
    (hc : ∀ c ∈ ctrl, c ∉ x.qubits ++ pl.X.qubits ∧ c ∉ z.qubits ++ pl.Z.qubits) :
    PolicyRoot P x z ctrl φ pl where
  ws := h.workspace
  xReserve_eq := rfl
  zReserve_eq := rfl
  hws := by
    cases ctrl with
    | none => exact (gateWorkspaceOK_uncontrolled_iff P φ h.workspace).mpr h.workspaceOK
    | some c =>
      obtain ⟨hx, hz⟩ := hc c rfl
      exact (gateWorkspaceOK_controlled_iff P c φ h.workspace).mpr (h.cworkspaceOK hx hz)

@[simp] theorem ofFit_ws (h : PoolFit P pl x z) (ctrl : Option ℕ)
    (hc : ∀ c ∈ ctrl, c ∉ x.qubits ++ pl.X.qubits ∧ c ∉ z.qubits ++ pl.Z.qubits) :
    (ofFit (φ := φ) h ctrl hc).ws = h.workspace := rfl

/-- With both reserves fixed to the pools, the workspace is determined. -/
theorem ws_eq (r₁ r₂ : PolicyRoot P x z ctrl φ pl) : r₁.ws = r₂.ws := by
  obtain ⟨ws₁, hx₁, hz₁, _⟩ := r₁
  obtain ⟨ws₂, hx₂, hz₂, _⟩ := r₂
  cases ws₁
  cases ws₂
  simp only at hx₁ hz₁ hx₂ hz₂
  subst hx₁ hz₁ hx₂ hz₂
  rfl

theorem ws_eq_workspace (r : PolicyRoot P x z ctrl φ pl) (h : PoolFit P pl x z) :
    r.ws = h.workspace := by
  obtain ⟨ws, hx, hz, _⟩ := r
  cases ws
  simp only at hx hz
  subst hx hz
  rfl

/-- **The policy dictates the root.** There is at most one policy root for given
`P, x, z, ctrl, φ, pl`: nothing but the policy and the pools enters the emitted circuit. -/
instance : Subsingleton (PolicyRoot P x z ctrl φ pl) where
  allEq r₁ r₂ := by
    have e := ws_eq r₁ r₂
    obtain ⟨ws₁, _, _, _⟩ := r₁
    obtain ⟨ws₂, _, _, _⟩ := r₂
    simp only at e
    subst e
    rfl

theorem eq_ofFit (r : PolicyRoot P x z ctrl φ pl) (h : PoolFit P pl x z)
    (hc : ∀ c ∈ ctrl, c ∉ x.qubits ++ pl.X.qubits ∧ c ∉ z.qubits ++ pl.Z.qubits) :
    r = ofFit h ctrl hc :=
  Subsingleton.elim _ _

/-- The uncontrolled root is ForShor's policy dispatcher `Policy.lowerSignedPhaseProd` on the
grown operands, between the macro's one-bit zero extensions. -/
theorem circuit_none (r : PolicyRoot P x z none φ pl) :
    r.circuit = (LowGate.zeroExtend r.ws.xExt 1 ;; LowGate.zeroExtend r.ws.zExt 1 ;;
      Policy.lowerSignedPhaseProd P φ (r.ws.xExt.grow 1) (r.ws.zExt.grow 1) ;;
      LowGate.zeroDealloc r.ws.zExt 1 ;; LowGate.zeroDealloc r.ws.xExt 1) := rfl

/-- The controlled root is ForShor's `Policy.lowerCSignedPhaseProd` on the grown operands. -/
theorem circuit_some {c : ℕ} (r : PolicyRoot P x z (some c) φ pl) :
    r.circuit = (LowGate.zeroExtend r.ws.xExt 1 ;; LowGate.zeroExtend r.ws.zExt 1 ;;
      Policy.lowerCSignedPhaseProd P c φ (r.ws.xExt.grow 1) (r.ws.zExt.grow 1) ;;
      LowGate.zeroDealloc r.ws.zExt 1 ;; LowGate.zeroDealloc r.ws.xExt 1) := rfl

/-! ## Footprint of a policy root -/

private theorem xExt_owned (r : PolicyRoot P x z ctrl φ pl) (p : ℕ)
    (h : p ∈ r.ws.xExt.ownedQubits) : p ∈ x.qubits ∨ p ∈ pl.X.qubits := by
  rw [← r.xReserve_eq]
  simpa [Gate.PhaseProdWorkspace.xExt, ExtReg.ownedQubits] using h

private theorem zExt_owned (r : PolicyRoot P x z ctrl φ pl) (p : ℕ)
    (h : p ∈ r.ws.zExt.ownedQubits) : p ∈ z.qubits ∨ p ∈ pl.Z.qubits := by
  rw [← r.zReserve_eq]
  simpa [Gate.PhaseProdWorkspace.zExt, ExtReg.ownedQubits] using h

/-- **Footprint of a policy root.** The lowered macro touches only its operands, the two pools
and (if controlled) its control. -/
theorem circuit_footprint (r : PolicyRoot P x z ctrl φ pl) :
    r.circuit.usedQubits ⊆ x.qubits.toFinset ∪ z.qubits.toFinset ∪ pl.X.qubits.toFinset ∪
      pl.Z.qubits.toFinset ∪ ctrl.toFinset := by
  intro p hp
  have hx := r.xExt_owned
  have hz := r.zExt_owned
  have hgx : p ∈ extRegGrowQubits r.ws.xExt 1 → p ∈ x.qubits ∨ p ∈ pl.X.qubits :=
    fun h => hx p (PolicyFootprint.mem_owned_of_grow h)
  have hgz : p ∈ extRegGrowQubits r.ws.zExt 1 → p ∈ z.qubits ∨ p ∈ pl.Z.qubits :=
    fun h => hz p (PolicyFootprint.mem_owned_of_grow h)
  simp only [Finset.mem_union, List.mem_toFinset]
  cases ctrl with
  | none =>
    have hv : (Policy.signedPlan P φ (r.ws.xExt.grow 1) (r.ws.zExt.grow 1)).Valid :=
      Policy.signedPlan_valid P _ _ _ ((gateWorkspaceOK_uncontrolled_iff P φ r.ws).mp r.hws)
    rw [circuit_none] at hp
    simp only [LowGate.usedQubits, Finset.mem_union, Finset.notMem_empty, or_false] at hp
    rcases hp with h | h | h
    · have := hgx h; tauto
    · have := hgz h; tauto
    · have h' := PolicyFootprint.lowerGateRec_used _ hv p h
      simp only [PolicyFootprint.gateFoot, Set.mem_ofPred_eq, Gate.ExtReg.ownedQubits_grow] at h'
      rcases h' with h' | h'
      · have := hx p h'; tauto
      · have := hz p h'; tauto
  | some c =>
    have hv : (Policy.cSignedPlan P c φ (r.ws.xExt.grow 1) (r.ws.zExt.grow 1)).Valid :=
      Policy.cSignedPlan_valid P c _ _ _ ((gateWorkspaceOK_controlled_iff P c φ r.ws).mp r.hws)
    rw [circuit_some] at hp
    simp only [LowGate.usedQubits, Finset.mem_union, Finset.notMem_empty, or_false] at hp
    simp only [Option.mem_toFinset, Option.mem_def, Option.some.injEq]
    rcases hp with h | h | h
    · have := hgx h; tauto
    · have := hgz h; tauto
    · have h' := PolicyFootprint.lowerGateRec_used _ hv p h
      simp only [PolicyFootprint.gateFoot, Set.mem_ofPred_eq, Gate.ExtReg.ownedQubits_grow] at h'
      rcases h' with h' | h' | h'
      · exact Or.inr h'.symm
      · have := hx p h'; tauto
      · have := hz p h'; tauto

end PolicyRoot

/-! ## Steps 1, 2 and 5 with policy roots: support -/

section StepSupport
variable {P : ShorLoweringPolicy} {pl : PolicyPools}

theorem policyLoad_support_of {x z : Reg} {c : ℕ} {φ : Angle} (middle : Middle)
    (hm : MiddleFootprintIn pl.wires middle) (r : PolicyRoot P x z (some c) φ pl) :
    (policyLoad middle r).usedQubits ⊆
      x.qubits.toFinset ∪ z.qubits.toFinset ∪ pl.wires ∪ {c} := by
  have hH := hadamards_support z.qubits
  have hT := scaledCT_support_in middle hm 1 z
  have hr := r.circuit_footprint
  intro q hq
  simp only [policyLoad, LowGate.usedQubits, Finset.mem_union] at hq
  simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, PolicyPools.mem_wires]
  rcases hq with h | h | h
  · have := List.mem_toFinset.mp (hH h); tauto
  · have := hr h
    simp only [Finset.mem_union, List.mem_toFinset, Option.mem_toFinset, Option.mem_def,
      Option.some.injEq] at this
    rcases this with (((h | h) | h) | h) | h
    · tauto
    · tauto
    · tauto
    · tauto
    · exact Or.inr h.symm
  · have := hT h
    simp only [Finset.mem_union, List.mem_toFinset, PolicyPools.mem_wires] at this
    tauto

theorem policyStep1_support_of (middle : Middle) (hm : MiddleFootprintIn pl.wires middle)
    (c N ctrl : Nat) (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot P data.active work.active (some ctrl) (step1Coefficient c N) pl) :
    (policyStep1 middle c N ctrl data work hw r).usedQubits ⊆
      data.active.qubits.toFinset ∪ work.active.qubits.toFinset ∪ pl.wires ∪ {ctrl} :=
  policyLoad_support_of middle hm r

theorem policyStep2_support_of (middle : Middle) (hm : MiddleFootprintIn pl.wires middle)
    (N : Nat) (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot P work.active (data.grow 1).active none (step2Coefficient N data work) pl) :
    (policyStep2 middle N data work hw r).usedQubits ⊆
      work.active.qubits.toFinset ∪ (data.grow 1).active.qubits.toFinset ∪ pl.wires := by
  have hT := scaledCT_support_in middle hm 1 (data.grow 1).active
  have hr := r.circuit_footprint
  intro q hq
  simp only [policyStep2, LowGate.usedQubits, Finset.mem_union] at hq
  simp only [Finset.mem_union, List.mem_toFinset, PolicyPools.mem_wires]
  rcases hq with h | h | h
  · have := hT h
    simp only [Finset.mem_union, List.mem_toFinset, PolicyPools.mem_wires] at this
    tauto
  · have := hr h
    simp only [Finset.mem_union, List.mem_toFinset, Option.toFinset_none,
      Finset.notMem_empty, or_false] at this
    tauto
  · have := hT h
    simp only [Finset.mem_union, List.mem_toFinset, PolicyPools.mem_wires] at this
    tauto

theorem policyStep5_support_of (middle : Middle) (hm : MiddleFootprintIn pl.wires middle)
    (k5 N ctrl : Nat) (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot P (data.grow 1).active work.active (some ctrl) (step5Coefficient k5 N) pl) :
    (policyStep5 middle k5 N ctrl data work hw r).usedQubits ⊆
      (data.grow 1).active.qubits.toFinset ∪ work.active.qubits.toFinset ∪ pl.wires ∪ {ctrl} :=
  policyLoad_support_of middle hm r

/-- Analogue of `retainedStep1_support`, with the CT middle `policyMiddle P pl`. -/
theorem policyStep1_support (c N ctrl : Nat) (data work : ExtReg)
    (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot P data.active work.active (some ctrl) (step1Coefficient c N) pl) :
    (policyStep1 (policyMiddle P pl) c N ctrl data work hw r).usedQubits ⊆
      data.active.qubits.toFinset ∪ work.active.qubits.toFinset ∪ pl.wires ∪ {ctrl} :=
  policyStep1_support_of _ (policyMiddle_footprintIn P pl) c N ctrl data work hw r

theorem policyStep2_support (N : Nat) (data work : ExtReg)
    (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot P work.active (data.grow 1).active none (step2Coefficient N data work) pl) :
    (policyStep2 (policyMiddle P pl) N data work hw r).usedQubits ⊆
      work.active.qubits.toFinset ∪ (data.grow 1).active.qubits.toFinset ∪ pl.wires :=
  policyStep2_support_of _ (policyMiddle_footprintIn P pl) N data work hw r

theorem policyStep5_support (k5 N ctrl : Nat) (data work : ExtReg)
    (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot P (data.grow 1).active work.active (some ctrl) (step5Coefficient k5 N) pl) :
    (policyStep5 (policyMiddle P pl) k5 N ctrl data work hw r).usedQubits ⊆
      (data.grow 1).active.qubits.toFinset ∪ work.active.qubits.toFinset ∪ pl.wires ∪ {ctrl} :=
  policyStep5_support_of _ (policyMiddle_footprintIn P pl) k5 N ctrl data work hw r

end StepSupport

#print axioms policyMiddle_footprintIn
#print axioms scaledCT_support_in
#print axioms step3_support_in
#print axioms streamedComparator_support_in
#print axioms PolicyRoot.eq_ofFit
#print axioms PolicyRoot.circuit_footprint
#print axioms policyStep1_support
#print axioms policyStep2_support
#print axioms policyStep5_support

end Hybrid
