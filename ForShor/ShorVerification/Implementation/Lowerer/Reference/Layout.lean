import ForShor.ShorVerification.Implementation.Reference.Standard.Proofs.Layout
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Statement

/-!
# `Reference.Standard.Proofs.Layout` over an abstract phase-product lowerer

The policy-parameterized declarations of `Reference/Standard/Proofs/Layout.lean`, with
`L : PhaseProductLowerer` in place of the policy. Declarations of that file that
do not mention the policy are used from it as they are; its private helpers
that the ported proofs need are repeated here, unchanged.
-/

namespace Shor

namespace PhaseProductLowerer
namespace Reference

open _root_.Shor.Reference

@[simp] private theorem withReserve_active (active reserve : Reg) (h : Disjoint active reserve) :
    (ExtReg.withReserve active reserve h).active = active := rfl

variable (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ)

@[simp] theorem allocateReferenceLayout_x_active :
    (allocateReferenceLayout L inst m).x.active = referenceXActive inst := rfl

@[simp] theorem allocateReferenceLayout_x_width :
    regSize (allocateReferenceLayout L inst m).x.active = Nat.log2 (2 * inst.N^2) := by
  simp [allocateReferenceLayout, referenceX, referenceXActive, referenceXWidth]

@[simp] theorem allocateReferenceLayout_data_width :
    regSize (allocateReferenceLayout L inst m).data.active = Nat.log2 (2 * inst.N) := by
  simp [allocateReferenceLayout, referenceData, referenceDataActive, referenceDataWidth]

@[simp] theorem allocateReferenceLayout_work_width :
    regSize (allocateReferenceLayout L inst m).work.active =
      referenceDataWidth inst + algorithm1ExtraBitsNat m := by
  simp [allocateReferenceLayout, referenceWork, referenceWorkActive, referenceWorkWidth]

@[simp] theorem allocateReferenceLayout_scratch_width :
    regSize (allocateReferenceLayout L inst m).scratch.active = referenceScratchWidth inst m := by
  simp [allocateReferenceLayout, referenceScratch, referenceScratchActive]

@[simp] theorem allocateReferenceLayout_x_capacity :
    (allocateReferenceLayout L inst m).x.capacity = referenceXReserveSize L inst m := by
  simp [allocateReferenceLayout, referenceX, referenceXReserve, ExtReg.capacity]

@[simp] theorem allocateReferenceLayout_data_capacity :
    (allocateReferenceLayout L inst m).data.capacity = referenceDataReserveSize L inst m := by
  simp [allocateReferenceLayout, referenceData, referenceDataReserve, ExtReg.capacity]

@[simp] theorem allocateReferenceLayout_work_capacity :
    (allocateReferenceLayout L inst m).work.capacity = referenceWorkReserveSize L inst m := by
  simp [allocateReferenceLayout, referenceWork, referenceWorkReserve, ExtReg.capacity]

@[simp] theorem allocateReferenceLayout_scratch_capacity :
    (allocateReferenceLayout L inst m).scratch.capacity = referenceScratchReserveSize L inst m := by
  simp [allocateReferenceLayout, referenceScratch, referenceScratchReserve, ExtReg.capacity]

private lemma referenceX_owned_lt_dataStart {q : ℕ}
    (hq : q ∈ (referenceX L inst m).ownedQubits) : q < referenceDataStart L inst m := by
  simp only [referenceX, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at hq
  rcases hq with hactive | hreserve
  · have hlt := (mem_interval_bounds hactive).2
    unfold referenceXActive referenceDataStart referenceXReserveStart at *
    omega
  · have hlt := (mem_interval_bounds hreserve).2
    unfold referenceXReserve referenceDataStart referenceXReserveStart at *
    omega

private lemma referenceData_owned_ge_dataStart {q : ℕ}
    (hq : q ∈ (referenceData L inst m).ownedQubits) : referenceDataStart L inst m ≤ q := by
  simp only [referenceData, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at hq
  rcases hq with hactive | hreserve
  · exact (mem_interval_bounds hactive).1
  · have hge := (mem_interval_bounds hreserve).1
    unfold referenceDataReserveStart at hge
    omega

private lemma referenceWork_owned_ge_workStart {q : ℕ}
    (hq : q ∈ (referenceWork L inst m).ownedQubits) : referenceWorkStart L inst m ≤ q := by
  simp only [referenceWork, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at hq
  rcases hq with hactive | hreserve
  · exact (mem_interval_bounds hactive).1
  · have hge := (mem_interval_bounds hreserve).1
    unfold referenceWorkReserveStart at hge
    omega

private lemma referenceWork_owned_lt_scratchStart {q : ℕ}
    (hq : q ∈ (referenceWork L inst m).ownedQubits) : q < referenceScratchStart L inst m := by
  simp only [referenceWork, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at hq
  rcases hq with hactive | hreserve
  · have hlt := (mem_interval_bounds hactive).2
    unfold referenceScratchStart referenceWorkReserveStart
    omega
  · have hlt := (mem_interval_bounds hreserve).2
    simpa [referenceWorkReserve, referenceScratchStart] using hlt

private lemma referenceScratch_owned_ge_scratchStart {q : ℕ}
    (hq : q ∈ (referenceScratch L inst m).ownedQubits) : referenceScratchStart L inst m ≤ q := by
  simp only [referenceScratch, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at hq
  rcases hq with hactive | hreserve
  · exact (mem_interval_bounds hactive).1
  · have hge := (mem_interval_bounds hreserve).1
    unfold referenceScratchReserveStart at hge
    omega

private lemma referenceScratch_owned_lt_flag {q : ℕ}
    (hq : q ∈ (referenceScratch L inst m).ownedQubits) : q < referenceFlag L inst m := by
  simp only [referenceScratch, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at hq
  rcases hq with hactive | hreserve
  · have hlt := (mem_interval_bounds hactive).2
    unfold referenceFlag referenceScratchReserveStart
    omega
  · have hlt := (mem_interval_bounds hreserve).2
    simpa [referenceScratchReserve, referenceFlag] using hlt

private lemma referenceX_owned_lt_workStart {q : ℕ}
    (hq : q ∈ (referenceX L inst m).ownedQubits) : q < referenceWorkStart L inst m := by
  have hlt := referenceX_owned_lt_dataStart L inst m hq
  unfold referenceWorkStart referenceDataReserveStart
  omega

private lemma referenceData_owned_lt_workStart {q : ℕ}
    (hq : q ∈ (referenceData L inst m).ownedQubits) : q < referenceWorkStart L inst m := by
  simp only [referenceData, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at hq
  rcases hq with hactive | hreserve
  · have hlt := (mem_interval_bounds hactive).2
    unfold referenceDataActive referenceWorkStart referenceDataReserveStart at *
    omega
  · have hlt := (mem_interval_bounds hreserve).2
    simpa [referenceDataReserve, referenceWorkStart] using hlt

theorem reference_exponent_data_disjoint :
    ExtReg.OwnedDisjoint (referenceX L inst m) (referenceData L inst m) := by
  rw [ExtReg.OwnedDisjoint, List.disjoint_left]
  intro q hx hy
  have hlt := referenceX_owned_lt_dataStart L inst m hx
  have hge := referenceData_owned_ge_dataStart L inst m hy
  omega

theorem reference_data_work_disjoint :
    ExtReg.OwnedDisjoint (referenceData L inst m) (referenceWork L inst m) := by
  rw [ExtReg.OwnedDisjoint, List.disjoint_left]
  intro q hdata hwork
  have hlt := referenceData_owned_lt_workStart L inst m hdata
  have hge := referenceWork_owned_ge_workStart L inst m hwork
  omega

theorem reference_exponent_work_disjoint :
    ExtReg.OwnedDisjoint (referenceX L inst m) (referenceWork L inst m) := by
  rw [ExtReg.OwnedDisjoint, List.disjoint_left]
  intro q hx hwork
  have hxlt := referenceX_owned_lt_workStart L inst m hx
  have hworkge := referenceWork_owned_ge_workStart L inst m hwork
  omega

theorem reference_exponent_scratch_disjoint :
    ExtReg.OwnedDisjoint (referenceX L inst m) (referenceScratch L inst m) := by
  rw [ExtReg.OwnedDisjoint, List.disjoint_left]
  intro q hx hscratch
  have hxlt := referenceX_owned_lt_workStart L inst m hx
  have hscratchge := referenceScratch_owned_ge_scratchStart L inst m hscratch
  unfold referenceScratchStart referenceWorkReserveStart at hscratchge
  omega

theorem reference_data_scratch_disjoint :
    ExtReg.OwnedDisjoint (referenceData L inst m) (referenceScratch L inst m) := by
  rw [ExtReg.OwnedDisjoint, List.disjoint_left]
  intro q hdata hscratch
  have hdlt := referenceData_owned_lt_workStart L inst m hdata
  have hscratchge := referenceScratch_owned_ge_scratchStart L inst m hscratch
  unfold referenceScratchStart referenceWorkReserveStart at hscratchge
  omega

theorem reference_work_scratch_disjoint :
    ExtReg.OwnedDisjoint (referenceWork L inst m) (referenceScratch L inst m) := by
  rw [ExtReg.OwnedDisjoint, List.disjoint_left]
  intro q hwork hscratch
  have hlt := referenceWork_owned_lt_scratchStart L inst m hwork
  have hge := referenceScratch_owned_ge_scratchStart L inst m hscratch
  omega

theorem reference_flag_outside_exponent :
    referenceFlag L inst m ∉ (referenceX L inst m).ownedQubits := by
  intro hflag
  have hlt := referenceX_owned_lt_workStart L inst m hflag
  have hge : referenceWorkStart L inst m ≤ referenceFlag L inst m := by
    unfold referenceFlag referenceScratchReserveStart referenceScratchStart referenceWorkReserveStart
    omega
  omega

theorem reference_flag_outside_data :
    referenceFlag L inst m ∉ (referenceData L inst m).ownedQubits := by
  intro hflag
  have hlt := referenceData_owned_lt_workStart L inst m hflag
  have hge : referenceWorkStart L inst m ≤ referenceFlag L inst m := by
    unfold referenceFlag referenceScratchReserveStart referenceScratchStart referenceWorkReserveStart
    omega
  omega

theorem reference_flag_outside_work :
    referenceFlag L inst m ∉ (referenceWork L inst m).ownedQubits := by
  intro hflag
  have hlt := referenceWork_owned_lt_scratchStart L inst m hflag
  unfold referenceFlag referenceScratchReserveStart at *
  omega

theorem reference_flag_outside_scratch :
    referenceFlag L inst m ∉ (referenceScratch L inst m).ownedQubits := by
  intro hflag
  have hlt := referenceScratch_owned_lt_flag L inst m hflag
  omega

theorem reference_controls_outside_work :
    ∀ q ∈ (referenceX L inst m).active.qubits, q ∉ (referenceWork L inst m).ownedQubits := by
  intro q hq hwork
  have hxOwned : q ∈ (referenceX L inst m).ownedQubits := by
    rw [ExtReg.ownedQubits, List.mem_append]
    exact Or.inl hq
  exact reference_exponent_work_disjoint L inst m hxOwned hwork

theorem reference_flag_outside_controls :
    referenceFlag L inst m ∉ (referenceX L inst m).active.qubits := by
  intro hctrl
  apply reference_flag_outside_exponent L inst m
  rw [ExtReg.ownedQubits, List.mem_append]
  exact Or.inl hctrl

private theorem shorWorkspaceNeed_ext {a b : ShorWorkspaceNeed}
    (hexponent : a.exponent = b.exponent) (hdata : a.data = b.data)
    (hauxiliary : a.auxiliary = b.auxiliary) (hscratch : a.scratch = b.scratch) : a = b := by
  cases a with
  | mk ae ad aa as =>
      cases b with
      | mk be bd ba bs =>
          simp at hexponent hdata hauxiliary hscratch
          simp [hexponent, hdata, hauxiliary, hscratch]

/-- The allocated registers have the same width-based reserve need as the shells used
to size them. -/
theorem reference_workspaceNeed_eq :
    shorWorkspaceNeedOf (qftWorkspaceNeed L) (referenceSiteReserve L)
      (referenceX L inst m) (referenceData L inst m) (referenceWork L inst m)
      (referenceScratch L inst m)
      = referenceWorkspaceNeed L inst m := by
  apply shorWorkspaceNeed_ext <;>
    simp only [shorWorkspaceNeedOf, qftReserveNeedOf, referenceWorkspaceNeed, widthShell,
      referenceX, referenceXActive, referenceData, referenceDataActive, referenceWork,
      referenceWorkActive, referenceScratch, referenceScratchActive, referenceXWidth,
      referenceDataWidth, referenceWorkWidth, referenceScratchWidth, ExtReg.width, ExtReg.ofReg,
      withReserve_active, regSize_interval]

theorem reference_data_canGrow_two : (referenceData L inst m).CanGrow 2 := by
  simp [ExtReg.CanGrow, referenceData, referenceDataReserve, ExtReg.capacity,
    referenceDataReserveSize]

theorem reference_work_canGrow_one : (referenceWork L inst m).CanGrow 1 := by
  simp [ExtReg.CanGrow, referenceWork, referenceWorkReserve, ExtReg.capacity,
    referenceWorkReserveSize]

theorem reference_scratch_canGrow_one : (referenceScratch L inst m).CanGrow 1 := by
  simp [ExtReg.CanGrow, referenceScratch, referenceScratchReserve, ExtReg.capacity,
    referenceScratchReserveSize]

theorem reference_modMulCircuitWorkspaceOK :
    ModMulCircuitWorkspaceOK (referenceData L inst m) (referenceWork L inst m) :=
  ⟨reference_data_canGrow_two L inst m, reference_work_canGrow_one L inst m,
    reference_data_work_disjoint L inst m⟩

/-- The layout facts the circuit needs hold of every layout. -/
theorem reference_layoutOK : LayoutOK L inst m where
  modMul := reference_modMulCircuitWorkspaceOK L inst m
  scratch_canGrow := reference_scratch_canGrow_one L inst m
  work_scratch_disjoint := reference_work_scratch_disjoint L inst m
  data_scratch_disjoint := by
    simpa [ExtReg.OwnedDisjoint, Gate.ExtReg.ownedQubits_grow] using
      reference_data_scratch_disjoint L inst m
  flag_not_data := by
    simpa [Gate.ExtReg.ownedQubits_grow] using reference_flag_outside_data L inst m
  flag_not_work := reference_flag_outside_work L inst m
  flag_not_scratch := reference_flag_outside_scratch L inst m
  scratch_width := by
    have hmod := reference_modMulCircuitWorkspaceOK L inst m
    have hdataGrowWidth : ((referenceData L inst m).grow 1).width = referenceDataWidth inst + 1 := by
      rw [ExtReg.width_grow _ 1 (le_trans (by norm_num) hmod.1)]
      simp [referenceData, referenceDataActive, ExtReg.width]
    have hworkWidth : (referenceWork L inst m).width = referenceWorkWidth inst m := by
      simp [referenceWork, referenceWorkActive, ExtReg.width]
    rw [show regSize (referenceScratch L inst m).active = referenceScratchWidth inst m by
      simp [referenceScratch, referenceScratchActive]]
    unfold cmpLtNWWidth
    change referenceScratchWidth inst m =
      2 + max (((referenceData L inst m).grow 1).width + (referenceWork L inst m).width)
        (Nat.log2 (inst.N + 1) + 1 + (referenceWork L inst m).width)
    rw [hdataGrowWidth, hworkWidth]
    rfl

/-- The comparator's registers on the layout. -/
def reference_step4Workspace :
    CmpLtNWWorkspace inst.N ((referenceData L inst m).grow 1) (referenceWork L inst m)
      (referenceScratch L inst m) (referenceFlag L inst m) :=
  (reference_layoutOK L inst m).step4Workspace

/-- `referenceSiteReserve` is at least the lowerer's own need at every site. -/
private theorem shorWorkspaceNeed_le_referenceSiteReserve (x data work scratch : ExtReg) :
    (shorWorkspaceNeed L x data work scratch).exponent ≤
        (shorWorkspaceNeedOf (qftWorkspaceNeed L) (referenceSiteReserve L)
          x data work scratch).exponent ∧
      (shorWorkspaceNeed L x data work scratch).data ≤
        (shorWorkspaceNeedOf (qftWorkspaceNeed L) (referenceSiteReserve L)
          x data work scratch).data ∧
      (shorWorkspaceNeed L x data work scratch).auxiliary ≤
        (shorWorkspaceNeedOf (qftWorkspaceNeed L) (referenceSiteReserve L)
          x data work scratch).auxiliary ∧
      (shorWorkspaceNeed L x data work scratch).scratch ≤
        (shorWorkspaceNeedOf (qftWorkspaceNeed L) (referenceSiteReserve L)
          x data work scratch).scratch := by
  simp only [shorWorkspaceNeed, shorWorkspaceNeedOf, referenceSiteReserve]
  omega

/-- The reserve budget of the lowering is met by construction. -/
theorem reference_shorWorkspaceLargeEnough :
    ShorWorkspaceLargeEnough L (referenceX L inst m) (referenceData L inst m)
      (referenceWork L inst m) (referenceScratch L inst m) := by
  have hneed := reference_workspaceNeed_eq L inst m
  have hle := shorWorkspaceNeed_le_referenceSiteReserve L
    (referenceX L inst m) (referenceData L inst m) (referenceWork L inst m)
    (referenceScratch L inst m)
  rw [hneed] at hle
  obtain ⟨hx, hd, hw, hs⟩ := hle
  refine ⟨hx.trans ?_, hd.trans ?_, hw.trans ?_, hs.trans ?_⟩
  · simp [referenceX, referenceXReserve, ExtReg.capacity, referenceXReserveSize]
  · simp [referenceData, referenceDataReserve, ExtReg.capacity, referenceDataReserveSize]
  · simp [referenceWork, referenceWorkReserve, ExtReg.capacity, referenceWorkReserveSize]
  · simp [referenceScratch, referenceScratchReserve, ExtReg.capacity, referenceScratchReserveSize]

theorem reference_shorWorkspaceIsolation :
    ShorWorkspaceIsolation (referenceX L inst m) (referenceWork L inst m)
      (referenceScratch L inst m) (referenceFlag L inst m) :=
  ⟨reference_exponent_work_disjoint L inst m, reference_exponent_scratch_disjoint L inst m,
    reference_flag_outside_exponent L inst m⟩

/-- The work width meets Algorithm 1's precision equation at every level `m`. -/
theorem reference_algorithm1Precision :
    Algorithm1Precision (referencePrecision m) (referenceData L inst m).active
      (referenceWork L inst m).active := by
  refine ⟨referencePrecision_pos m, referencePrecision_lt_half m, ?_⟩
  simp [referenceData, referenceDataActive, referenceWork, referenceWorkActive,
    referenceDataWidth, referenceWorkWidth, algorithm1ExtraBits_referencePrecision]

end Reference
end PhaseProductLowerer

end Shor
