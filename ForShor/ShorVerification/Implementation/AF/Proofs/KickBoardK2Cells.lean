import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2Partial
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2PartialCoh

/-!
# The partially kicked J5 cells K-2 and F-8 at their printed `(W, g)` (lane K2)

The printed scope maps are the cells' declarations through `KScopes.ofDecl false` (`ShaveMenuPilot`):
* **K-2**, `shD { step1 := catalytic ceil25e5 (some 13) }`, semiclassical: `step1 ↦ b2r 13`, every other scope plain
  (the leaf is Ross–Selinger, so the default form is `none`);
* **F-8**, `shD { data := catalytic exact }`: `qftData ↦ b2r 0`, every other scope plain.

The printer's choices are `W = 44, g = 3` and `W = 45, g = 4` (`lanes/G/print`, locked in `lanes/K2/PREDICT_20c.md`).
In both cases the run's layout is AF-B2r, so `cat = W` and `car = W − 2`: 44 / 42 and 45 / 43, as printed.

* `j5_K2_peak`: `8843 ≤ peak ≤ 8882`. The printed 8,882 is a **proved upper bound**, not an equality. The site's
  reach is unproved; the proved lower bound is Step 3's window.
* `j5_F8_peak`: `peak = 8886`, **exact**, equal to the printed figure.

Both hold for every admissible policy at the one-qubit negation and every 2048-bit instance.
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer

/-- K-2's scope map. -/
def k2σK2 : KScopes := fun s => if s = .step1 then some (.b2r 13) else none

/-- F-8's scope map. -/
def k2σF8 : KScopes := fun s => if s = .qftData then some (.b2r 0) else none

theorem k2σK2_ofDecl (l : PhaseLeaf) (hl : l = .rotations) (c : ErrorCeiling) :
    KScopes.ofDecl false .rossSelinger l { step1 := some (.catalytic c (some 13)) } = k2σK2 := by
  subst hl
  funext s
  cases s <;> rfl

theorem k2σF8_ofDecl (l : PhaseLeaf) (hl : l = .rotations) :
    KScopes.ofDecl false .rossSelinger l { data := some ⟨.catalytic, .exact⟩ } = k2σF8 := by
  subst hl
  funext s
  cases s <;> rfl

/-- **K-2 at its printed `W = 44, g = 3`**: the peak lies in `[8843, 8882]`; the printed 8,882 is its upper bound. -/
theorem j5_K2_peak (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofPolicyShaved P
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
    let p : KParams := ⟨44, 3⟩
    let Q := (j5SemiclassicalK P k2σK2 p inst Reference.m2048).peakQubitsFor P.negation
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
  obtain ⟨lo, hi⟩ := j5_semiclassical_partial P hAdm hNeg k2σK2 p (by decide) (by decide) inst hN hσ3
  have hB : (if k2qK k2σK2 then max 3 (2 + 42) else 3) = 3 := by decide
  have hT : max 3 (max (k2qT k2σK2 42) (k2sT k2σK2 42)) = 42 := by decide
  rw [hc1, hc2, hB] at lo
  rw [hc1, hc2, hT] at hi
  exact ⟨lo, hi⟩

/-- **F-8 at its printed `W = 45, g = 4`**: exactly 8,886, the printed figure. -/
theorem j5_F8_peak (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofPolicyShaved P
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
    let p : KParams := ⟨45, 4⟩
    (j5SemiclassicalK P k2σF8 p inst Reference.m2048).peakQubitsFor P.negation
      (orderFindingBaseSetSC (PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048)
        RL.data RL.work RL.scratch RL.flag ∪ regQubitSet (j5Run k2σF8 p RL).lay.cat) = 8886 := by
  intro Lw RL p
  have e : (j5Run k2σF8 p RL).lay = KLayout.above (layoutTop RL) 45 43 (some (scratchHost RL)) := rfl
  have hc1 : regSize (j5Run k2σF8 p RL).lay.cat = 45 := by rw [e]; exact regSize_interval _ _
  have hc2 : (j5Run k2σF8 p RL).lay.car.width = 43 := by rw [e]; exact sf_width_interval_lk _ _
  have hσ3 : ∀ s, k2J5Scope s → k2σF8 s ≠ some .b3 := by
    intro s _ h
    unfold k2σF8 at h
    split at h <;> cases h
  obtain ⟨lo, hi⟩ := j5_semiclassical_partial P hAdm hNeg k2σF8 p (by decide) (by decide) inst hN hσ3
  have hB : (if k2qK k2σF8 then max 3 (2 + 43) else 3) = 45 := by decide
  have hT : max 3 (max (k2qT k2σF8 43) (k2sT k2σF8 43)) = 45 := by decide
  rw [hc1, hc2, hB] at lo
  rw [hc1, hc2, hT] at hi
  exact le_antisymm hi lo

/-! ## Four more scope maps (`PREDICT_20c.md` addendum; printer values from `chk/w/W1.check.log`) -/

/-- W1 / W2: a `cma` leaf at `maxLeafBits = 4096` (every scope AF-B2r 4096; no register kick at n = 2048). -/
def k2σW : KScopes := fun _ => some (.b2r 4096)

/-- W3: a catalytic Step 1 at `maxLeafBits = 4096`. -/
def k2σW3 : KScopes := fun s => if s = .step1 then some (.b2r 4096) else none

/-- W4: the `uniform` leaf (AF-B2u everywhere) with a catalytic Step 1 at 13 (a mixed board). -/
def k2σW4 : KScopes := fun s => if s = .step1 then some (.b2r 13) else some .b2u

theorem k2σW_ofDecl (c : ErrorCeiling) : KScopes.ofDecl false .rossSelinger (.cma c (some 4096)) {} = k2σW := by
  funext s
  cases s <;> rfl

theorem k2σW3_ofDecl (c : ErrorCeiling) :
    KScopes.ofDecl false .rossSelinger .rotations { step1 := some (.catalytic c (some 4096)) } = k2σW3 := by
  funext s
  cases s <;> rfl

theorem k2σW4_ofDecl (c : ErrorCeiling) :
    KScopes.ofDecl false .rossSelinger .uniform { step1 := some (.catalytic c (some 13)) } = k2σW4 := by
  funext s
  cases s <;> rfl

/-- **W2 (a disagreement witness).** At the printer's `W = 48, g = 0` the peak is exactly 8,892. The printer prints 8,891, using `W − 3` carries for an AF-B2r run with no register kick. -/
theorem j5_W2_peak (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofPolicyShaved P
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
    let p : KParams := ⟨48, 0⟩
    let Q := (j5SemiclassicalK P k2σW p inst Reference.m2048).peakQubitsFor P.negation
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
  obtain ⟨lo, hi⟩ := j5_semiclassical_partial P hAdm hNeg k2σW p (by decide) (by decide) inst hN hσ3
  have hB : (if k2qK k2σW then max 3 (2 + 46) else 3) = 48 := by decide
  have hT : max 3 (max (k2qT k2σW 46) (k2sT k2σW 46)) = 48 := by decide
  rw [hc1, hc2, hB] at lo
  rw [hc1, hc2, hT] at hi
  exact le_antisymm hi lo

/-- **W3.** At the printer's `W = 44, g = 0`: `8843 ≤ peak ≤ 8882`. The printed 8,881 lies inside this range; no disagreement is proved. -/
theorem j5_W3_peak (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofPolicyShaved P
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
    let p : KParams := ⟨44, 0⟩
    let Q := (j5SemiclassicalK P k2σW3 p inst Reference.m2048).peakQubitsFor P.negation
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
  obtain ⟨lo, hi⟩ := j5_semiclassical_partial P hAdm hNeg k2σW3 p (by decide) (by decide) inst hN hσ3
  have hB : (if k2qK k2σW3 then max 3 (2 + 42) else 3) = 3 := by decide
  have hT : max 3 (max (k2qT k2σW3 42) (k2sT k2σW3 42)) = 42 := by decide
  rw [hc1, hc2, hB] at lo
  rw [hc1, hc2, hT] at hi
  exact ⟨lo, hi⟩

/-- **W4 (mixed AF-B2u / AF-B2r).** At the printer's `W = 48, g = 4` the peak is exactly 8,892, the printed figure. -/
theorem j5_W4_peak (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    let L := ofPolicyShaved P
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048
    let p : KParams := ⟨48, 4⟩
    let Q := (j5SemiclassicalK P k2σW4 p inst Reference.m2048).peakQubitsFor P.negation
      (orderFindingBaseSetSC (PhaseProductLowerer.Reference.referenceControl L inst Reference.m2048)
        RL.data RL.work RL.scratch RL.flag ∪ regQubitSet (j5Run k2σW4 p RL).lay.cat)
    Q = 8892 := by
  intro Lw RL p Q
  have e : (j5Run k2σW4 p RL).lay = KLayout.above (layoutTop RL) 48 46 (some (scratchHost RL)) := rfl
  have hc1 : regSize (j5Run k2σW4 p RL).lay.cat = 48 := by rw [e]; exact regSize_interval _ _
  have hc2 : (j5Run k2σW4 p RL).lay.car.width = 46 := by rw [e]; exact sf_width_interval_lk _ _
  have hσ3 : ∀ s, k2J5Scope s → k2σW4 s ≠ some .b3 := by
    intro s _ h
    unfold k2σW4 at h
    split at h <;> cases h
  obtain ⟨lo, hi⟩ := j5_semiclassical_partial P hAdm hNeg k2σW4 p (by decide) (by decide) inst hN hσ3
  have hB : (if k2qK k2σW4 then max 3 (2 + 46) else 3) = 48 := by decide
  have hT : max 3 (max (k2qT k2σW4 46) (k2sT k2σW4 46)) = 48 := by decide
  rw [hc1, hc2, hB] at lo
  rw [hc1, hc2, hT] at hi
  exact le_antisymm hi lo

/-- **W1 (a disagreement witness).** For the coherent board at the printer's `W = 47, g = 0`, the peak is exactly
`xW + 8889`, which is 12,984 at the printer's exponent width 4095. The printer prints 12,983, using `W − 3` carries. -/
theorem j5_W1_peak (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst Reference.m2048)
    (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate) :
    (j5CoherentK P k2σW ⟨47, 0⟩ h hws).peakQubitsFor P.negation
        (ReferenceAF.baseSet (ofPolicyShaved P) inst Reference.m2048 ∪
          regQubitSet (j5CoherentRun P k2σW ⟨47, 0⟩ inst Reference.m2048).lay.cat) =
      Reference.referenceXWidth inst + 8889 := by
  set RL := ReferenceAF.allocateLayout (ofPolicyShaved P) inst Reference.m2048 with hRL
  have e : (j5CoherentRun P k2σW ⟨47, 0⟩ inst Reference.m2048).lay =
      KLayout.above (layoutTop RL) 47 45 (some (scratchHost RL)) := rfl
  have hc1 : regSize (j5CoherentRun P k2σW ⟨47, 0⟩ inst Reference.m2048).lay.cat = 47 := by
    rw [e]; exact regSize_interval _ _
  have hc2 : (j5CoherentRun P k2σW ⟨47, 0⟩ inst Reference.m2048).lay.car.width = 45 := by
    rw [e]; exact sf_width_interval_lk _ _
  have hσ3 : ∀ s, k2J5Scope s → k2σW s ≠ some .b3 := by
    intro s _ h
    unfold k2σW at h
    cases h
  obtain ⟨lo, hi⟩ := j5_coherent_partial P hAdm hNeg k2σW ⟨47, 0⟩ (by decide) (by decide) inst hN hσ3 h hws
  have hB : (if k2qKc k2σW then max 3 (2 + 45) else 3) = 47 := by decide
  have hT : max 3 (max (k2qTc k2σW 45) (k2sT k2σW 45)) = 47 := by decide
  rw [hc1, hc2, hB] at lo
  rw [hc1, hc2, hT] at hi
  omega

theorem j5_W1_peak_4095 (P : ShorLoweringPolicy) (hAdm : P.Admissible) (hNeg : P.negation = .oneQubit)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hx : Reference.referenceXWidth inst = 4095)
    (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst Reference.m2048)
    (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate) :
    (j5CoherentK P k2σW ⟨47, 0⟩ h hws).peakQubitsFor P.negation
        (ReferenceAF.baseSet (ofPolicyShaved P) inst Reference.m2048 ∪
          regQubitSet (j5CoherentRun P k2σW ⟨47, 0⟩ inst Reference.m2048).lay.cat) = 12984 := by
  rw [j5_W1_peak P hAdm hNeg inst hN h hws, hx]

end Shor.AF.SF17p
