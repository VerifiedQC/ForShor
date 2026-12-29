import ForShor.Lowering.Tree.B3Partition
import ForShor.ShorVerification.Submission.Policies.AfPp2048

/-!
# Non-vacuity witnesses 1-9 for `b3_sites_partition`, `b3_sites_partition_fullrun`,
`b3_scopes_eq_ofDecl` (all concrete design data; every number kernel-evaluated).

NOTE: `Shor.Model.inst2048`'s module (`ForShor.ShorVerification.Model.Standard.SemiclassicalSubmissionModel`)
is not in the built closure of the workbench, so the local stand-in `NVWitness.inst2048'`
(`a = 2`, `N = 2^2047 + 1`, the same data as `instTwoPowAddOne 2047`) is used; `m2048` is
`Shor.Reference.m2048 = 2^150 - 3` from the built closure.
-/

namespace ForShor.Lowering.Tree
open Shor Shor.AF.KickBoardQ Shor.AF.KickLower Shor.AF.KRec Shor.AF.KickForm

namespace NVWitness

/-- order-finding instance `a = 2`, `N = 2^k + 1`. Same shape as `Shor.Model.instTwoPowAddOne`. -/
def instP (k : ℕ) (hk : 2 ≤ k) : ShorOrderFindingInstance where
  a := 2
  N := 2 ^ k + 1
  range := ⟨by decide, by
    have : 2 < 2 ^ k := by
      calc 2 = 2 ^ 1 := rfl
        _ < 2 ^ k := Nat.pow_lt_pow_right (by decide) hk
    omega⟩
  coprime := Nat.coprime_two_left.mpr (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one

/-- stand-in for `Shor.Model.inst2048` (`instTwoPowAddOne 2047`). -/
def inst2048' : ShorOrderFindingInstance := instP 2047 (by decide)
def inst128 : ShorOrderFindingInstance := instP 127 (by decide)
def inst16384 : ShorOrderFindingInstance := instP 16383 (by decide)
abbrev mm : ℕ := Reference.m2048

def ceil5 : ErrorCeiling := ⟨1, 5, by decide, by decide, by decide⟩
def cat5 : PhaseBackend := .catalytic ceil5 none
def catQ : QftChoice := ⟨.catalytic, .approximate ceil5⟩

/-- Design A: steps 1/2/4/5 catalytic at 1e-5, work and scratch catalytic-approximate at 1e-5. -/
def designA : FullRunDesign :=
  { step1 := some cat5, step2 := some cat5, step4 := some cat5, step5 := some cat5,
    work := some catQ, scratch := some catQ }
def designGiven : FullRunDesign :=
  { step1 := some cat5, step2 := some cat5, step4 := some cat5, step5 := some cat5,
    data := some catQ, work := some catQ, scratch := some catQ, exponent := some catQ,
    comparator := some catQ }
def designFB : FullRunDesign := { workRotations := some .fallback }
def designRS : FullRunDesign := { work := some ⟨.rossSelinger, .approximate ceil5⟩ }
def designSyn : FullRunDesign := { designA with synthesis := some .fallback }

def pol0 : ShorLoweringPolicy := PolicySubmission.Policies.AfPp2048.policy.policy

theorem hleafD : AF.KickForm.formOf (PhaseLeaf.effectivePrimitive .adaptiveB3 PhaseLeaf.defaultLeaf)
    PhaseLeaf.defaultLeaf = some .b3 := by decide

theorem dW_instP (k : ℕ) (hk : 2 ≤ k) : Reference.referenceDataWidth (instP k hk) = k + 1 := by
  have h2k : 4 ≤ 2 ^ k := calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  show Nat.log2 (2 * (2 ^ k + 1)) = k + 1
  rw [Nat.log2_eq_iff (by positivity)]
  refine ⟨by rw [pow_succ']; omega, ?_⟩
  rw [pow_succ', pow_succ']; omega

theorem xW_instP (k : ℕ) (hk : 2 ≤ k) : Reference.referenceXWidth (instP k hk) = 2 * k + 1 := by
  have h2k : 4 ≤ 2 ^ k := calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  show Nat.log2 (2 * (2 ^ k + 1) ^ 2) = 2 * k + 1
  rw [Nat.log2_eq_iff (by positivity)]
  have hp1 : 2 ^ (2 * k + 1) = 2 * (2 ^ k) ^ 2 := by
    rw [pow_succ', mul_comm 2 k, pow_mul]
  have hp2 : 2 ^ (2 * k + 1 + 1) = 4 * (2 ^ k) ^ 2 := by
    rw [pow_succ', hp1]; ring
  rw [hp1, hp2]
  refine ⟨by nlinarith, by nlinarith⟩

theorem log2_succ_instP (k : ℕ) (hk : 2 ≤ k) : Nat.log2 ((instP k hk).N + 1) = k := by
  have h2k : 4 ≤ 2 ^ k := calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  show Nat.log2 (2 ^ k + 1 + 1) = k
  rw [Nat.log2_eq_iff (by positivity)]
  rw [pow_succ']
  omega

theorem extra_mm : Reference.algorithm1ExtraBitsNat mm = 299 := by decide +kernel

theorem runSites_instP (c : Circuit) (coh : Bool) (k : ℕ) (hk : 2 ≤ k) :
    runSites c coh (instP k hk) mm =
      match c with
      | .j5 => j5RootsW (k + 1) (k + 1 + 299) (2 * k + 304) (2 * k + 1) coh
      | .hybrid => hybridRootsW (k + 1) (k + 1 + 299) (2 * k + 1) coh := by
  unfold runSites Reference.referenceScratchWidth Reference.referenceWorkWidth
  dsimp only
  rw [dW_instP k hk, xW_instP k hk, log2_succ_instP k hk, extra_mm]
  have hmax : 2 + max (k + 1 + 1 + (k + 1 + 299)) (k + 1 + (k + 1 + 299)) = 2 * k + 304 := by
    omega
  rw [hmax]
  rfl

theorem wit2_inRange : inRange 2048 := by decide
theorem wit2_width : Reference.referenceDataWidth inst2048' = 2048 := dW_instP 2047 (by decide)

/-! ### Witness 1 : D-A fidelity (BEq equations, kernel-evaluated) -/
theorem wit1_j5_false : (runSites .j5 false inst2048' mm == j5Roots false) = true := by
  rw [inst2048', runSites_instP]; decide +kernel
theorem wit1_j5_true : (runSites .j5 true inst2048' mm == j5Roots true) = true := by
  rw [inst2048', runSites_instP]; decide +kernel
theorem wit1_hyb_false : (runSites .hybrid false inst2048' mm == hybridRoots false) = true := by
  rw [inst2048', runSites_instP]; decide +kernel
theorem wit1_hyb_true : (runSites .hybrid true inst2048' mm == hybridRoots true) = true := by
  rw [inst2048', runSites_instP]; decide +kernel

/-! ### conjunction of C1a, as a decidable proposition over `KScope.all` -/
def c1a (P : ShorLoweringPolicy) (t : ShorLoweringTree) (rs : List Root) (d : FullRunDesign)
    (a : Option AqftDriver) (l : PhaseLeaf) (c : Circuit) (readout : SubmissionReadout) (v : ℕ) : Prop :=
  b3Sites P t rs d a l c readout = v
  ∧ (KScope.all.map (fun s => nativeRot P t rs s - owned P t rs d a c readout s)).sum = v
  ∧ (∀ s ∈ KScope.all, owned P t rs d a c readout s ≤ nativeRot P t rs s)
  ∧ (∀ s ∈ KScope.all, (owned P t rs d a c readout s = 0 ∧ b3Scopes d a l c readout s = some .b3)
          ∨ (owned P t rs d a c readout s = nativeRot P t rs s ∧ b3Scopes d a l c readout s = none))

instance (P : ShorLoweringPolicy) (t : ShorLoweringTree) (rs : List Root) (d : FullRunDesign)
    (a : Option AqftDriver) (l : PhaseLeaf) (c : Circuit) (readout : SubmissionReadout) (v : ℕ) :
    Decidable (c1a P t rs d a l c readout v) := by unfold c1a; infer_instance

/-! ### Witness 2 : design A at n = 2048 -/
theorem wit2_A : c1a pol0 .bands (runSites .j5 false inst2048' mm) designA none .defaultLeaf .j5 .semiclassical
    8737763580 := by
  rw [inst2048', runSites_instP]; decide +kernel
theorem wit2_A_leaf : c1a pol0 .leaf (runSites .j5 false inst2048' mm) designA none .defaultLeaf .j5 .semiclassical
    17603602380 := by
  rw [inst2048', runSites_instP]; decide +kernel
/-- the actual theorem instantiated at the concrete design (not just the numbers). -/
example := b3_sites_partition 2048 wit2_inRange inst2048' mm wit2_width pol0 .bands .j5 .semiclassical
  designA none .defaultLeaf hleafD

/-! ### Witness 3 : the full shave walk (reference design) at n = 2048, C1b -/
def c1b (P : ShorLoweringPolicy) (t : ShorLoweringTree) (rs : List Root)
    (l : PhaseLeaf) (c : Circuit) (readout : SubmissionReadout) (v : ℕ) : Prop :=
  b3Sites P t rs FullRunDesign.reference none l c readout = v
  ∧ ((boardScopes c (isCoherent readout)).map (nativeRot P t rs)).sum = v
  ∧ (∀ s ∈ KScope.all, b3Scopes FullRunDesign.reference none l c readout s
        = if (boardScopes c (isCoherent readout)).contains s then some .b3 else none)

instance (P : ShorLoweringPolicy) (t : ShorLoweringTree) (rs : List Root)
    (l : PhaseLeaf) (c : Circuit) (readout : SubmissionReadout) (v : ℕ) :
    Decidable (c1b P t rs l c readout v) := by unfold c1b; infer_instance

theorem wit3_ref : c1b pol0 .bands (runSites .j5 false inst2048' mm) .defaultLeaf .j5 .semiclassical
    115540789455 := by
  rw [inst2048', runSites_instP]; decide +kernel
example := b3_sites_partition_fullrun 2048 wit2_inRange inst2048' mm wit2_width pol0 .bands .j5 .semiclassical
  .defaultLeaf hleafD

/-! ### Witness 4 : the ends of `inRange` (n = 128 and n = 16384), design A, j5 semiclassical -/
theorem wit4_width128 : Reference.referenceDataWidth inst128 = 128 := dW_instP 127 (by decide)
theorem wit4_width16384 : Reference.referenceDataWidth inst16384 = 16384 := dW_instP 16383 (by decide)
theorem wit4_128 : c1a pol0 .bands (runSites .j5 false inst128 mm) designA none .defaultLeaf .j5 .semiclassical
    5152020 := by
  rw [inst128, runSites_instP]; decide +kernel
example := b3_sites_partition 128 (by decide) inst128 mm wit4_width128 pol0 .bands .j5 .semiclassical
  designA none .defaultLeaf hleafD
example := b3_sites_partition 16384 (by decide) inst16384 mm wit4_width16384 pol0 .bands .j5 .semiclassical
  designA none .defaultLeaf hleafD

/-! ### Witness 5 : negative controls -/
def ownedBad (P : ShorLoweringPolicy) (t : ShorLoweringTree) (rs : List Root) (d : FullRunDesign)
    (a : Option AqftDriver) (c : Circuit) (readout : SubmissionReadout) (s : KScope) : ℕ :=
  if s = .qftData then nativeRot P t rs .qftData else owned P t rs d a c readout s

abbrev rs0 : List Root := j5RootsW 2048 2347 4398 4095 false

theorem wit5_iii_fails :
    ownedBad pol0 .bands rs0 designA none .j5 .semiclassical .qftData ≠ 0
    ∧ b3Scopes designA none .defaultLeaf .j5 .semiclassical .qftData ≠ none
    ∧ ¬ ((ownedBad pol0 .bands rs0 designA none .j5 .semiclassical .qftData = 0
            ∧ b3Scopes designA none .defaultLeaf .j5 .semiclassical .qftData = some .b3)
        ∨ (ownedBad pol0 .bands rs0 designA none .j5 .semiclassical .qftData
              = nativeRot pol0 .bands rs0 .qftData
            ∧ b3Scopes designA none .defaultLeaf .j5 .semiclassical .qftData = none)) := by
  decide +kernel

theorem wit5_i_fails :
    b3Sites pol0 .bands rs0 designA none .defaultLeaf .j5 .semiclassical
      ≠ (KScope.all.map (fun s => nativeRot pol0 .bands rs0 s
          - ownedBad pol0 .bands rs0 designA none .j5 .semiclassical s)).sum
    ∧ (KScope.all.map (fun s => nativeRot pol0 .bands rs0 s
          - ownedBad pol0 .bands rs0 designA none .j5 .semiclassical s)).sum = 0
    ∧ b3Sites pol0 .bands rs0 designA none .defaultLeaf .j5 .semiclassical
        = (KScope.all.map (fun s => nativeRot pol0 .bands rs0 s
          - ownedBad pol0 .bands rs0 designA none .j5 .semiclassical s)).sum
          + nativeRot pol0 .bands rs0 .qftData
    ∧ 0 < nativeRot pol0 .bands rs0 .qftData := by
  decide +kernel

/-- duplicate the `.qftData` roots under `.qftWork`. -/
def rsBad : List Root :=
  rs0 ++ (rs0.filter (fun r => r.scope == .qftData)).map fun r => { r with scope := .qftWork }

theorem wit5_rsBad :
    nativeRot pol0 .bands rsBad .qftData + nativeRot pol0 .bands rsBad .qftWork = 28245631050
    ∧ nativeRot pol0 .bands rs0 .qftData + nativeRot pol0 .bands rs0 .qftWork = 19507867470
    ∧ nativeRot pol0 .bands rs0 .qftData + nativeRot pol0 .bands rs0 .qftWork
        < nativeRot pol0 .bands rsBad .qftData + nativeRot pol0 .bands rsBad .qftWork := by
  decide +kernel

/-! ### Witness 6 : every scope given away: `b3Sites = 0` (pricing side refuses this row, `R:leaf-no-site`) -/
theorem wit6_given : c1a pol0 .bands rs0 designGiven none .defaultLeaf .j5 .semiclassical 0 := by
  decide +kernel

/-! ### Witness 7 : global synthesis leaves the primitive alone -/
theorem wit7_general (d : FullRunDesign) (x : Option RotationBackend) (a : Option AqftDriver) (l : PhaseLeaf)
    (c : Circuit) (r : SubmissionReadout) :
    b3Scopes { d with synthesis := x } a l c r = b3Scopes d a l c r := rfl
theorem wit7_scopes (a : Option AqftDriver) (l : PhaseLeaf) (c : Circuit) (r : SubmissionReadout) :
    b3Scopes designSyn a l c r = b3Scopes designA a l c r := wit7_general _ _ _ _ _ _
theorem wit7_sites :
    b3Sites pol0 .bands rs0 designSyn none .defaultLeaf .j5 .semiclassical
      = b3Sites pol0 .bands rs0 designA none .defaultLeaf .j5 .semiclassical := by
  unfold b3Sites; rw [wit7_scopes]

/-! ### Witness 8 : divergence, method backend -/
theorem wit8_diverge :
    KScopes.ofDecl false .adaptiveB3 .defaultLeaf designFB .qftWork = some .b3
    ∧ b3Scopes designFB none .defaultLeaf .j5 .semiclassical .qftWork = none
    ∧ (boardScopes .j5 (isCoherent .semiclassical)).contains .qftWork = true := by decide +kernel
theorem wit8_ne : ¬ (∀ s, (boardScopes .j5 (isCoherent .semiclassical)).contains s = true →
      b3Scopes designFB none .defaultLeaf .j5 .semiclassical s
        = KScopes.ofDecl false .adaptiveB3 .defaultLeaf designFB s) := by
  intro h
  have := h .qftWork (by decide +kernel)
  have h8 := wit8_diverge
  rw [h8.2.1, h8.1] at this
  exact absurd this (by simp)

/-! ### Witness 9 : divergence, approximate Ross-Selinger family at epsilon = 1e-5 -/
theorem wit9_diverge :
    KScopes.ofDecl false .adaptiveB3 .defaultLeaf designRS .qftWork = some .b3
    ∧ b3Scopes designRS none .defaultLeaf .j5 .semiclassical .qftWork = none := by decide +kernel

end NVWitness
end ForShor.Lowering.Tree
