import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2Tree
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2Cells

/-!
# The tree J5 cells with partial or mixed scope maps, at their printed `(W, g)` (lane K2)

The cells are the tree versions of K2_20c's. Their scope maps are the same declarations (`k2σK2_ofDecl` and the
others), and their `(W, g)` are the printer's, locked in `lanes/K2/PREDICT_20d.md`. Every theorem holds for every
admissible policy at the one-qubit negation, every kick tree `t`, and every 2048-bit instance.

* TK2 (`step1` ↦ b2r 13; W 44, g 3): `8843 ≤ peak ≤ 8882`. This is a named upper bound, equal to the printed 8,882.
* TF8 (`qftData` ↦ b2r auto; W 45, g 4): exactly 8,886.
* TW1 (`cma` 4096, coherent; W 47, g 0): exactly `xW + 8889`, which is 12,984 at `xW = 4095`.
* TW2 (`cma` 4096, semiclassical; W 48, g 0): exactly 8,892.
* TW3 (`step1` ↦ b2r 4096; W 44, g 0): `8843 ≤ peak ≤ 8882`, a named upper bound.
* TW4 (`uniform` leaf, `step1` ↦ b2r 13, mixed; W 49, g 4): exactly 8,894.
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

variable (t : ShorLoweringTree)

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer

/-- **TK2.** `8843 ≤ peak ≤ 8882` at `W = 44, g = 3`. -/
theorem j5_tree_K2_peak (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofTreeShaved P t
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
    let p : KParams := ⟨44, 3⟩
    let Q := (j5TreeSemiclassicalK P t k2σK2 p inst Reference.m2048).peakQubitsFor P.negation
      (orderFindingBaseSetSC (PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048)
        RL.data RL.work RL.scratch RL.flag ∪ regQubitSet (j5Run k2σK2 p RL).lay.cat)
    8843 ≤ Q ∧ Q ≤ 8882 := by
  intro Lw RL p Q
  have e : (j5Run k2σK2 p RL).lay = KLayout.above (layoutTop RL) 44 42 (some (scratchHost RL)) := rfl
  have hc1 : regSize (j5Run k2σK2 p RL).lay.cat = 44 := by rw [e]; exact regSize_interval _ _
  have hc2 : (j5Run k2σK2 p RL).lay.car.width = 42 := by rw [e]; exact sf_width_interval_lk _ _
  have hσ3 : ∀ s, k2J5Scope s → k2σK2 s ≠ some .b3 := by
    intro s _ h
    unfold k2σK2 at h
    split at h <;> cases h
  obtain ⟨lo, hi⟩ := j5_tree_semiclassical_partial t P hAdm hNeg k2σK2 p (by decide) (by decide) inst hN hσ3
  have hB : (if k2qK k2σK2 then max 3 (2 + 42) else 3) = 3 := by decide
  have hT : max 3 (max (k2qT k2σK2 42) (k2sT k2σK2 42)) = 42 := by decide
  rw [hc1, hc2, hB] at lo
  rw [hc1, hc2, hT] at hi
  exact ⟨lo, hi⟩

/-- **TF8.** Exactly 8,886 at `W = 45, g = 4`. -/
theorem j5_tree_F8_peak (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofTreeShaved P t
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
    let p : KParams := ⟨45, 4⟩
    let Q := (j5TreeSemiclassicalK P t k2σF8 p inst Reference.m2048).peakQubitsFor P.negation
      (orderFindingBaseSetSC (PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048)
        RL.data RL.work RL.scratch RL.flag ∪ regQubitSet (j5Run k2σF8 p RL).lay.cat)
    Q = 8886 := by
  intro Lw RL p Q
  have e : (j5Run k2σF8 p RL).lay = KLayout.above (layoutTop RL) 45 43 (some (scratchHost RL)) := rfl
  have hc1 : regSize (j5Run k2σF8 p RL).lay.cat = 45 := by rw [e]; exact regSize_interval _ _
  have hc2 : (j5Run k2σF8 p RL).lay.car.width = 43 := by rw [e]; exact sf_width_interval_lk _ _
  have hσ3 : ∀ s, k2J5Scope s → k2σF8 s ≠ some .b3 := by
    intro s _ h
    unfold k2σF8 at h
    split at h <;> cases h
  obtain ⟨lo, hi⟩ := j5_tree_semiclassical_partial t P hAdm hNeg k2σF8 p (by decide) (by decide) inst hN hσ3
  have hB : (if k2qK k2σF8 then max 3 (2 + 43) else 3) = 45 := by decide
  have hT : max 3 (max (k2qT k2σF8 43) (k2sT k2σF8 43)) = 45 := by decide
  rw [hc1, hc2, hB] at lo
  rw [hc1, hc2, hT] at hi
  exact le_antisymm hi lo

/-- **TW2.** Exactly 8,892 at `W = 48, g = 0`. -/
theorem j5_tree_W2_peak (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofTreeShaved P t
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
    let p : KParams := ⟨48, 0⟩
    let Q := (j5TreeSemiclassicalK P t k2σW p inst Reference.m2048).peakQubitsFor P.negation
      (orderFindingBaseSetSC (PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048)
        RL.data RL.work RL.scratch RL.flag ∪ regQubitSet (j5Run k2σW p RL).lay.cat)
    Q = 8892 := by
  intro Lw RL p Q
  have e : (j5Run k2σW p RL).lay = KLayout.above (layoutTop RL) 48 46 (some (scratchHost RL)) := rfl
  have hc1 : regSize (j5Run k2σW p RL).lay.cat = 48 := by rw [e]; exact regSize_interval _ _
  have hc2 : (j5Run k2σW p RL).lay.car.width = 46 := by rw [e]; exact sf_width_interval_lk _ _
  have hσ3 : ∀ s, k2J5Scope s → k2σW s ≠ some .b3 := by
    intro s _ h
    unfold k2σW at h
    cases h
  obtain ⟨lo, hi⟩ := j5_tree_semiclassical_partial t P hAdm hNeg k2σW p (by decide) (by decide) inst hN hσ3
  have hB : (if k2qK k2σW then max 3 (2 + 46) else 3) = 48 := by decide
  have hT : max 3 (max (k2qT k2σW 46) (k2sT k2σW 46)) = 48 := by decide
  rw [hc1, hc2, hB] at lo
  rw [hc1, hc2, hT] at hi
  exact le_antisymm hi lo

/-- **TW3.** `8843 ≤ peak ≤ 8882` at `W = 44, g = 0`. -/
theorem j5_tree_W3_peak (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofTreeShaved P t
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
    let p : KParams := ⟨44, 0⟩
    let Q := (j5TreeSemiclassicalK P t k2σW3 p inst Reference.m2048).peakQubitsFor P.negation
      (orderFindingBaseSetSC (PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048)
        RL.data RL.work RL.scratch RL.flag ∪ regQubitSet (j5Run k2σW3 p RL).lay.cat)
    8843 ≤ Q ∧ Q ≤ 8882 := by
  intro Lw RL p Q
  have e : (j5Run k2σW3 p RL).lay = KLayout.above (layoutTop RL) 44 42 (some (scratchHost RL)) := rfl
  have hc1 : regSize (j5Run k2σW3 p RL).lay.cat = 44 := by rw [e]; exact regSize_interval _ _
  have hc2 : (j5Run k2σW3 p RL).lay.car.width = 42 := by rw [e]; exact sf_width_interval_lk _ _
  have hσ3 : ∀ s, k2J5Scope s → k2σW3 s ≠ some .b3 := by
    intro s _ h
    unfold k2σW3 at h
    split at h <;> cases h
  obtain ⟨lo, hi⟩ := j5_tree_semiclassical_partial t P hAdm hNeg k2σW3 p (by decide) (by decide) inst hN hσ3
  have hB : (if k2qK k2σW3 then max 3 (2 + 42) else 3) = 3 := by decide
  have hT : max 3 (max (k2qT k2σW3 42) (k2sT k2σW3 42)) = 42 := by decide
  rw [hc1, hc2, hB] at lo
  rw [hc1, hc2, hT] at hi
  exact ⟨lo, hi⟩

/-- **TW4 (mixed).** Exactly 8,894 at `W = 49, g = 4`. -/
theorem j5_tree_W4_peak (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofTreeShaved P t
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
    let p : KParams := ⟨49, 4⟩
    let Q := (j5TreeSemiclassicalK P t k2σW4 p inst Reference.m2048).peakQubitsFor P.negation
      (orderFindingBaseSetSC (PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048)
        RL.data RL.work RL.scratch RL.flag ∪ regQubitSet (j5Run k2σW4 p RL).lay.cat)
    Q = 8894 := by
  intro Lw RL p Q
  have e : (j5Run k2σW4 p RL).lay = KLayout.above (layoutTop RL) 49 47 (some (scratchHost RL)) := rfl
  have hc1 : regSize (j5Run k2σW4 p RL).lay.cat = 49 := by rw [e]; exact regSize_interval _ _
  have hc2 : (j5Run k2σW4 p RL).lay.car.width = 47 := by rw [e]; exact sf_width_interval_lk _ _
  have hσ3 : ∀ s, k2J5Scope s → k2σW4 s ≠ some .b3 := by
    intro s _ h
    unfold k2σW4 at h
    split at h <;> cases h
  obtain ⟨lo, hi⟩ := j5_tree_semiclassical_partial t P hAdm hNeg k2σW4 p (by decide) (by decide) inst hN hσ3
  have hB : (if k2qK k2σW4 then max 3 (2 + 47) else 3) = 49 := by decide
  have hT : max 3 (max (k2qT k2σW4 47) (k2sT k2σW4 47)) = 49 := by decide
  rw [hc1, hc2, hB] at lo
  rw [hc1, hc2, hT] at hi
  exact le_antisymm hi lo

/-- **TW1.** The coherent tree board at `W = 47, g = 0` peaks at exactly `xW + 8889`. -/
theorem j5_tree_W1_peak (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst Reference.m2048)
    (hws : (ofTreeShaved P t).GateWorkspaceOK h.gate) :
    (j5TreeCoherentK P t k2σW ⟨47, 0⟩ h hws).peakQubitsFor P.negation
        (ReferenceAF.baseSet (ofTreeShaved P t) inst Reference.m2048 ∪
          regQubitSet (j5TreeCoherentRun P t k2σW ⟨47, 0⟩ inst Reference.m2048).lay.cat) =
      Reference.referenceXWidth inst + 8889 := by
  set RL := ReferenceAF.allocateLayout (ofTreeShaved P t) inst Reference.m2048 with hRL
  have e : (j5TreeCoherentRun P t k2σW ⟨47, 0⟩ inst Reference.m2048).lay =
      KLayout.above (layoutTop RL) 47 45 (some (scratchHost RL)) := rfl
  have hc1 : regSize (j5TreeCoherentRun P t k2σW ⟨47, 0⟩ inst Reference.m2048).lay.cat = 47 := by
    rw [e]; exact regSize_interval _ _
  have hc2 : (j5TreeCoherentRun P t k2σW ⟨47, 0⟩ inst Reference.m2048).lay.car.width = 45 := by
    rw [e]; exact sf_width_interval_lk _ _
  have hσ3 : ∀ s, k2J5Scope s → k2σW s ≠ some .b3 := by
    intro s _ h
    unfold k2σW at h
    cases h
  obtain ⟨lo, hi⟩ := j5_tree_coherent_partial t P hAdm hNeg k2σW ⟨47, 0⟩ (by decide) (by decide) inst hN hσ3 h hws
  have hB : (if k2qKc k2σW then max 3 (2 + 45) else 3) = 47 := by decide
  have hT : max 3 (max (k2qTc k2σW 45) (k2sT k2σW 45)) = 47 := by decide
  rw [hc1, hc2, hB] at lo
  rw [hc1, hc2, hT] at hi
  omega

theorem j5_tree_W1_peak_4095 (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hx : Reference.referenceXWidth inst = 4095)
    (h : ReferenceAF.LayoutOK (ofTreeShaved P t) inst Reference.m2048)
    (hws : (ofTreeShaved P t).GateWorkspaceOK h.gate) :
    (j5TreeCoherentK P t k2σW ⟨47, 0⟩ h hws).peakQubitsFor P.negation
        (ReferenceAF.baseSet (ofTreeShaved P t) inst Reference.m2048 ∪
          regQubitSet (j5TreeCoherentRun P t k2σW ⟨47, 0⟩ inst Reference.m2048).lay.cat) = 12984 := by
  rw [j5_tree_W1_peak t P hAdm hNeg inst hN h hws, hx]

end Shor.AF.SF17p
