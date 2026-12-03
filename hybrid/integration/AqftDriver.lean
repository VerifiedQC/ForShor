import ProviderInstances
import ApproxQFT.Submission.Error

/-!
# forshor_aqft's `FourierChoice` driver composed into the whole run

forshor_aqft (vendored as `ApproxQFT/`) offers a `FourierChoice` per Fourier role
(`exact | classic m | directCT t | arithmeticCT t`) and proves one core at a time
(`core_total_error_1600`); its API says whole-driver composition is missing. This module composes
it, on both multiplications, by the modular calculus: **one module judgment** per
multiplication plus **its seams**, no combination matrix.

This is *not* the hybrid's own approximate CT (`submittedHybridApproxCT`, cutoffs t1/t2/t5 and the
comparator members, already proved and priced): that is a per-slot declaration of two fixed
constructions. The driver here is ApproxQFT's per-**role** choice, the same at every occurrence of a
role (work: Steps 1 and 5; dataCarry: Step 2; scratch: Step 4), with all four of ApproxQFT's
constructions, on the reference core as well as on the hybrid.

## (A) The hybrid (roles `work`, `dataCarry`; the hybrid has no scratch role)

* Slot realisation `fourierSlot pm exact c`: `.exact` keeps the provider's own transform,
  `.classic m` is `lowerPlan (truncPlan r m)` (`classicSlot`, new), `.directCT t` is
  `lowerPlan (leadingPlan r t)` (`aqftSlot`), `.arithmeticCT t` is the leading-bit CT with the
  phase products taken from the submission's policy, `approxCTWith (policyMiddle L pl) t` (on
  the hybrid every product is the policy's; ApproxQFT's `tableCT` is the same retained
  product `x_high · z_high · 2/(2^a 2^b)` at every split, there on its own reserve pools).
* Slot judgment (per choice): `fourierSlot_qftErrorOn` (grade `c.bound (regSize r)`, the same
  `FourierChoice.bound` ApproxQFT certifies), `fourierSlot_fact` (walk term `fourierTerm`),
  `fourierSlot_ownedFoot`.
* **Module judgment** `aqftHybridLowCore`: any exact provider `S` with its `work`/`data` transforms
  replaced (`SiteProvider.withFourier`) is a `LowCore` (error *and* peak) against ForShor's ideal
  multiplier, error `stepErr K η + 2 ε_work + 2 ε_dataCarry` (`aqftHybridLowCore_err`, ApproxQFT's
  `E` without its scratch term), peak `|hybridBase| + (t.withFourier …).total`
  (`aqftHybridCore_peak`).

## (B) The reference core (ForShor's multiplication, scratch comparator)

* **Module judgment** `aqftLowSpec`: `buildCore A ctx hw` against `cfg.idealGate` on
  `coreInputCode`, grade `coreQFTBudget A ctx + stepErr 1600 η` (ApproxQFT's
  `core_total_error_1600`, all four choices on all three roles).
* Its peak is `AqftReferencePeak.lean`.

## Seams (S1)

* `lowRounds_dist_of_cfgCores`: a family of cores whose code is their configuration's
  `coreInputCode` and whose reference is the configuration's `idealGate` plugs into the measured
  loop (`lowRounds_dist_of_specs`); the side conditions are discharged once here (`validSpan_le_coreInput`), and
  every core above meets them by `rfl` (`aqftHybridLowCore_code`, `aqftLowSpec_code`, …).
* `aqftHybridMeasured_dist`, `aqftHybridMeasured_fact`: the hybrid's measured run with the driver
  (distance and peak); `aqftMeasured_dist`: the reference's measured run with the driver.
-/

namespace Hybrid

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission
open Shor.QubitCount

/-! ## (A) Slot realisations on the hybrid -/

/-- ApproxQFT's classic cutoff (keep the cross pairs of order `≤ m` at every split) as a slot. -/
def classicSlot (m : ℕ) : QFTSlot := fun r => lowerPlan (truncPlan r m)

/-- Its error certificate holds on every code (`trunc_error`, every state). -/
theorem classicSlot_qftErrorOn (code : Model.ModelBasis → Prop) (m : ℕ) (r : Reg) :
    QFTErrorOn code (classicSlot m r) r (truncBound (regSize r) m) :=
  fun ψ _ => trunc_error r m ψ

theorem classicSlot_ownedFoot (W : Finset ℕ) (m : ℕ) (r : Reg) :
    (classicSlot m r).ownedFoot ⊆ r.qubits.toFinset ∪ W :=
  (lowerPlan_ownedFoot _).trans Finset.subset_union_left

/-- With `r` live it returns to `L` with no extra qubit, in either direction. -/
theorem classicSlot_fact (nm : NegationMethod) (m : ℕ) {L : Finset ℕ} {r : Reg}
    (hr : regQubitSet r ⊆ L) : WalkFact (scratchFor nm) L (classicSlot m r) 0 :=
  lowerPlan_fact nm _ hr

/-- The realisation of a `FourierChoice` in a hybrid `work`/`data` slot whose exact transform is
`exact`. -/
def fourierSlot (pm : Middle) (exact : QFTSlot) : FourierChoice → QFTSlot
  | .exact => exact
  | .classic m => classicSlot m
  | .directCT t => aqftSlot t
  | .arithmeticCT t => approxCTWith pm t

/-- Its walk term: the exact transform's own, `0` for the direct-phase choices, the approximate
CT's `approxQftPeak` for the arithmetic one. -/
def fourierTerm {L : PhaseProductLowerer} (F : PhaseProductLowerer.Facts L) (exact n : ℕ) : FourierChoice → ℕ
  | .exact => exact
  | .classic _ => 0
  | .directCT _ => 0
  | .arithmeticCT t => approxQftPeak F t n

/-- The hybrid's capacity check of a choice: the arithmetic choice's retained products fit the
policy pools (the hybrid's `TableReserveOK`); the others need nothing. -/
def HybridFits (L : PhaseProductLowerer) (pl : PolicyPools) (r : Reg) : FourierChoice → Prop
  | .arithmeticCT t => ∀ p ∈ approxSplits t r, PoolFit L pl p.1 p.2
  | _ => True

section SlotJudgment
variable {L : PhaseProductLowerer} (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L)
  (pl : PolicyPools)
include hP

/-- **Slot judgment, error**: grade `c.bound (regSize r)` (ApproxQFT's `FourierChoice.bound`). -/
theorem fourierSlot_qftErrorOn {exact : QFTSlot} {r : Reg}
    (hlaw : ScaledLaw Model.qs pl.code (exact r) 1 r)
    (hd : r.qubits.Disjoint (pl.X.qubits ++ pl.Z.qubits))
    (hct : ∀ p ∈ ctSplits r, PoolFit L pl p.1 p.2) :
    ∀ c : FourierChoice, HybridFits L pl r c →
      QFTErrorOn pl.code (fourierSlot (policyMiddle L pl) exact c r) r (c.bound (regSize r))
  | .exact, _ => QFTErrorOn.of_law hlaw
  | .classic m, _ => classicSlot_qftErrorOn _ m r
  | .directCT t, _ => aqftSlot_qftErrorOn _ t r
  | .arithmeticCT t, h => approxCTWith_qftErrorOn hP pl t r hd h hct

/-- **Slot judgment, walk**: term `fourierTerm`. -/
theorem fourierSlot_fact {Ls : Finset ℕ}
    (hpool : _root_.Disjoint Ls (regQubitSet pl.X ∪ regQubitSet pl.Z)) {exact : QFTSlot} {r : Reg}
    {e : ℕ} (hex : WalkFact (scratchFor L.policy.negation) Ls (exact r) e) (hr : regQubitSet r ⊆ Ls) :
    ∀ c : FourierChoice, HybridFits L pl r c →
      WalkFact (scratchFor L.policy.negation) Ls (fourierSlot (policyMiddle L pl) exact c r)
        (fourierTerm F e (regSize r) c)
  | .exact, _ => hex
  | .classic m, _ => classicSlot_fact _ m hr
  | .directCT t, _ => aqftSlot_fact _ t hr
  | .arithmeticCT t, h => approxCTWith_fact hP F pl hpool t h hr

end SlotJudgment

/-- **Slot judgment, footprint**: inside the operand and the policy's wires. -/
theorem fourierSlot_ownedFoot (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L) (pl : PolicyPools) {exact : QFTSlot}
    {r : Reg} (hex : (exact r).ownedFoot ⊆ r.qubits.toFinset ∪ pl.wires) :
    ∀ c : FourierChoice,
      (fourierSlot (policyMiddle L pl) exact c r).ownedFoot ⊆ r.qubits.toFinset ∪ pl.wires
  | .exact => hex
  | .classic m => classicSlot_ownedFoot _ m r
  | .directCT t => aqftSlot_ownedFoot _ t r
  | .arithmeticCT t => leadingCTWith_ownedFoot_in _ (policyMiddle_ownedFootIn L F pl) t _ _ le_rfl

/-! ## (A) The hybrid with the driver -/

/-- The provider `S` with its `work` (Steps 1, 5) and `data` (Step 2) transforms realised by the
driver's per-role choices `cw` and `cd`. -/
def SiteProvider.withFourier (S : SiteProvider) (pm : Middle) (cw cd : FourierChoice) :
    SiteProvider :=
  S.withQFT (fourierSlot pm S.qft1 cw) (fourierSlot pm S.qft2 cd) (fourierSlot pm S.qft5 cw)

/-- The provider's terms with the driver's transform terms. -/
def CoreTerms.withFourier (t : CoreTerms) {L : PhaseProductLowerer} (F : PhaseProductLowerer.Facts L) (ctx : ArithmeticContext)
    (cw cd : FourierChoice) : CoreTerms :=
  { t with
    qft1 := fourierTerm F t.qft1 (regSize ctx.work.active) cw
    qft2 := fourierTerm F t.qft2 (regSize (dataCarry ctx)) cd
    qft5 := fourierTerm F t.qft5 (regSize ctx.work.active) cw }

section HybridDriver
variable {L : PhaseProductLowerer} {ctx : ArithmeticContext} {pl : PolicyPools}
  {S : SiteProvider} {cw cd : FourierChoice}

theorem withFourier_walks (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (hpl : CorePools ctx pl) {t : CoreTerms}
    (hW : S.Walks ctx L.policy.negation t) (hcw : HybridFits L pl ctx.work.active cw)
    (hcd : HybridFits L pl (dataCarry ctx) cd) :
    (S.withFourier (policyMiddle L pl) cw cd).Walks ctx L.policy.negation (t.withFourier F ctx cw cd) :=
  have hpool := hybridBase_pools hpl
  { hW with
    qft1 := fourierSlot_fact hP F pl hpool hW.qft1 work_sub_hybridBase cw hcw
    qft2 := fourierSlot_fact hP F pl hpool hW.qft2 dataCarry_sub_hybridBase cd hcd
    qft5 := fourierSlot_fact hP F pl hpool hW.qft5 work_sub_hybridBase cw hcw }

theorem withFourier_foot (F : PhaseProductLowerer.Facts L) (hF : S.Foot ctx pl.wires) :
    (S.withFourier (policyMiddle L pl) cw cd).Foot ctx pl.wires :=
  { hF with
    qft1 := fourierSlot_ownedFoot L F pl hF.qft1 cw
    qft2 := fourierSlot_ownedFoot L F pl hF.qft2 cd
    qft5 := fourierSlot_ownedFoot L F pl hF.qft5 cw }

theorem withFourier_error1 (hP : L.policy.Admissible) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit L ctx pl) (hS : S.Exact ctx pl) (hcw : HybridFits L pl ctx.work.active cw) :
    QFTErrorOn pl.code (fourierSlot (policyMiddle L pl) S.qft1 cw ctx.work.active) ctx.work.active
      (cw.bound (regSize ctx.work.active)) :=
  fourierSlot_qftErrorOn hP pl hS.qft1 (fun _ hw hq => hpl.not_work _ hq hw) hfit.ct_work cw hcw

theorem withFourier_error5 (hP : L.policy.Admissible) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit L ctx pl) (hS : S.Exact ctx pl) (hcw : HybridFits L pl ctx.work.active cw) :
    QFTErrorOn pl.code (fourierSlot (policyMiddle L pl) S.qft5 cw ctx.work.active) ctx.work.active
      (cw.bound (regSize ctx.work.active)) :=
  fourierSlot_qftErrorOn hP pl hS.qft5 (fun _ hw hq => hpl.not_work _ hq hw) hfit.ct_work cw hcw

theorem withFourier_error2 (hP : L.policy.Admissible) (hpl : CorePools ctx pl)
    (hfit : CoreSitesFit L ctx pl) (hS : S.Exact ctx pl) (hcd : HybridFits L pl (dataCarry ctx) cd) :
    QFTErrorOn pl.code (fourierSlot (policyMiddle L pl) S.qft2 cd (dataCarry ctx)) (dataCarry ctx)
      (cd.bound (regSize (dataCarry ctx))) :=
  fourierSlot_qftErrorOn hP pl hS.qft2 (fun _ hw hq => hpl.not_dataCarry _ hq hw) hfit.ct_carry cd
    hcd

end HybridDriver

section HybridLowCore
variable (S : SiteProvider) (L : PhaseProductLowerer) (hP : L.policy.Admissible)
  (F : PhaseProductLowerer.Facts L) {η : ℝ}
  (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg)) (pl : PolicyPools)
  (hpl : CorePools (configContext cfg) pl) (hfit : CoreSitesFit L (configContext cfg) pl)
  (hS : S.Exact (configContext cfg) pl) (t : CoreTerms)
  (hW : S.Walks (configContext cfg) L.policy.negation t) (hF : S.Foot (configContext cfg) pl.wires)
  (iso : FullControlIsolated (configContext cfg)) (hcap : P₀Capacity (configContext cfg))
  (cw cd : FourierChoice) (hcw : HybridFits L pl (configContext cfg).work.active cw)
  (hcd : HybridFits L pl (dataCarry (configContext cfg)) cd) {K : ℝ} (hK : ArithConst K)
include hP F hpl hfit hS hW hF iso hcap hcw hcd hK

/-- **Driver module judgment, hybrid.** The hybrid with the driver's `work`/`dataCarry` choices is a
`LowCore` against ForShor's ideal multiplier on the core input code: error and peak together. -/
noncomputable def aqftHybridLowCore : LowCore L.policy :=
  SiteProvider.lowCoreWithQFT S L.policy cfg profile pl hpl hS iso hcap
    (fourierSlot (policyMiddle L pl) S.qft1 cw) (fourierSlot (policyMiddle L pl) S.qft2 cd)
    (fourierSlot (policyMiddle L pl) S.qft5 cw)
    (cw.bound (regSize (configContext cfg).work.active))
    (cd.bound (regSize (dataCarry (configContext cfg))))
    (cw.bound (regSize (configContext cfg).work.active))
    (withFourier_error1 hP hpl hfit hS hcw) (withFourier_error2 hP hpl hfit hS hcd)
    (withFourier_error5 hP hpl hfit hS hcw) (t.withFourier F (configContext cfg) cw cd)
    (withFourier_walks hP F hpl hW hcw hcd) (withFourier_foot F hF) hK

theorem aqftHybridLowCore_gate :
    (aqftHybridLowCore S L hP F cfg profile pl hpl hfit hS t hW hF iso hcap cw cd hcw hcd hK).gate =
      (S.withFourier (policyMiddle L pl) cw cd).core cfg profile := rfl

theorem aqftHybridLowCore_code :
    (aqftHybridLowCore S L hP F cfg profile pl hpl hfit hS t hW hF iso hcap cw cd hcw hcd hK).code =
      coreInputCode (configContext cfg) := rfl

theorem aqftHybridLowCore_ideal :
    (aqftHybridLowCore S L hP F cfg profile pl hpl hfit hS t hW hF iso hcap cw cd hcw hcd hK).ideal =
      cfg.idealGate := rfl

/-- The grade: the arithmetic error plus ApproxQFT's Fourier allowance `2 ε_work + 2 ε_dataCarry`
(its `coreQFTBudget` without the scratch role, which the hybrid does not have). -/
theorem aqftHybridLowCore_err :
    (aqftHybridLowCore S L hP F cfg profile pl hpl hfit hS t hW hF iso hcap cw cd hcw hcd hK).err =
      stepErr K η + (2 * (cw.bound (regSize (configContext cfg).work.active) : ℝ) +
        2 * (cd.bound (regSize (dataCarry (configContext cfg))) : ℝ)) := by
  change stepErr K η + _ + 2 * _ + _ = _
  ring

theorem aqftHybridLowCore_term :
    (aqftHybridLowCore S L hP F cfg profile pl hpl hfit hS t hW hF iso hcap cw cd hcw hcd hK).term =
      (t.withFourier F (configContext cfg) cw cd).total (coreLayout (configContext cfg)).highWork :=
  rfl

theorem aqftHybridLowCore_base :
    (aqftHybridLowCore S L hP F cfg profile pl hpl hfit hS t hW hF iso hcap cw cd hcw hcd hK).base =
      hybridBase (configContext cfg) := rfl

theorem aqftHybridLowCore_foot :
    (aqftHybridLowCore S L hP F cfg profile pl hpl hfit hS t hW hF iso hcap cw cd hcw hcd hK).foot =
      (coreOwned (configContext cfg)).toFinset := rfl

/-- **The peak** of the hybrid with the driver, from its base (an equality). -/
theorem aqftHybridCore_peak :
    ((S.withFourier (policyMiddle L pl) cw cd).core cfg profile).peakQubitsFor L.policy.negation
        (hybridBase (configContext cfg)) =
      (hybridBase (configContext cfg)).card +
        (t.withFourier F (configContext cfg) cw cd).total (coreLayout (configContext cfg)).highWork :=
  (aqftHybridLowCore S L hP F cfg profile pl hpl hfit hS t hW hF iso hcap cw cd hcw hcd hK).peak_from
    subset_rfl fun _ h _ => h

end HybridLowCore

/-! ## (B) The reference core with the driver: the error judgment -/

/-- **Driver module judgment, reference core (error).** ApproxQFT's registered core with a
`FourierChoice` per role is a `LowCoreSpec` against ForShor's ideal multiplier. -/
noncomputable def aqftLowSpec {η : ℝ} (cfg : ModMulConfig η) (A : ArithmeticPolicy)
    (hp : A.compiler.policy.Admissible) (iso : FullControlIsolated (configContext cfg))
    (fits : ∀ s, (A.choice (siteRole s)).Fits A.compiler (siteRegister (configContext cfg) s))
    (hw : A.compiler.GateWorkspaceOK (configContext cfg).coreGate) : LowCoreSpec where
  gate := buildCore A (configContext cfg) hw
  ideal := cfg.idealGate
  code := coreInputCode (configContext cfg)
  err := (coreQFTBudget A (configContext cfg) : ℝ) + stepErr 1600 η
  error := fun _ hψ => core_total_error_1600 cfg A hp iso fits hw hψ

section RefSpec
variable {η : ℝ} (cfg : ModMulConfig η) (A : ArithmeticPolicy) (hp : A.compiler.policy.Admissible)
  (iso : FullControlIsolated (configContext cfg))
  (fits : ∀ s, (A.choice (siteRole s)).Fits A.compiler (siteRegister (configContext cfg) s))
  (hw : A.compiler.GateWorkspaceOK (configContext cfg).coreGate)

theorem aqftLowSpec_code : (aqftLowSpec cfg A hp iso fits hw).code = coreInputCode (configContext cfg) :=
  rfl

theorem aqftLowSpec_ideal : (aqftLowSpec cfg A hp iso fits hw).ideal = cfg.idealGate := rfl

/-- The grade, spelled out: `2 ε_work + 2 ε_dataCarry + 4 ε_scratch + stepErr 1600 η`. -/
theorem aqftLowSpec_err : (aqftLowSpec cfg A hp iso fits hw).err =
    2 * ((A.choice .work).bound (configContext cfg).work.width : ℝ) +
      2 * ((A.choice .dataCarry).bound ((configContext cfg).data.grow 1).width : ℝ) +
      4 * ((A.choice .scratch).bound (configContext cfg).scratch.width : ℝ) + stepErr 1600 η := by
  change ((coreQFTBudget A (configContext cfg) : ℚ) : ℝ) + _ = _
  simp only [coreQFTBudget, ArithmeticPolicy.roleBound, roleWidth]
  push_cast
  ring

end RefSpec

/-! ## Seams (S1): into the measured loop -/

/-- `ValidSpan` is monotone in its side condition. -/
theorem validSpan_mono (data : Reg) (N : ℕ) {Pb Qb : Model.qs.Basis → Prop}
    (h : ∀ x, Pb x → Qb x) :
    ValidSpan (qs := Model.qs) data N Pb ≤ ValidSpan (qs := Model.qs) data N Qb :=
  Submodule.span_mono (Set.image_mono fun _ hx => ⟨hx.1, h _ hx.2⟩)

/-- **The measured-loop seam, once for every core on a `ModMulConfig`.** A side condition `Pb` that forces the
configuration's `entryZero` qubits to zero puts the readout's valid span inside the configuration's
core input code. -/
theorem validSpan_le_coreInput {η : ℝ} (cfg : ModMulConfig η) {Pb : Model.qs.Basis → Prop}
    (hPb : ∀ x, Pb x → EntryZeroed (configContext cfg) x) :
    ValidSpan (qs := Model.qs) (configContext cfg).data.active (configContext cfg).N Pb ≤
      coreInputCode (configContext cfg) :=
  (validSpan_mono _ _ hPb).trans (validSpan_entryZeroed_le _)

/-- **The measured-loop seam for cores on configurations.** Round `j` runs a core whose code is
the core input code of configuration `cfgOf j` and whose reference is its `idealGate`; the rounds'
configurations carry the multiplier `a^(2^(m-1-j)) mod N` on the same data register and control.
Then the record distribution is within `2 ∑_{j<m} err j` of ForShor's ideal readout. -/
theorem lowRounds_dist_of_cfgCores (a N m : ℕ) (data : Reg) (c : ℕ) (Pb : Model.qs.Basis → Prop)
    (hN : 1 < N) (hNdata : N ≤ ASize data) (ha : Nat.Coprime a N) (hc : c ∉ data.qubits)
    (hPc : ∀ x v, Pb x → Pb (RegEncoding.writeNat (qubitReg c) v x))
    (hPdata : ∀ x v, Pb x → Pb (RegEncoding.writeNat data v x))
    (ψ₀ : Model.qs.State) (hψ₀ : InRangeOn c data N Pb ψ₀) (hnorm : ‖ψ₀‖ = 1)
    {η : ℝ} (cfgOf : ℕ → ModMulConfig η) (core : ℕ → LowCoreSpec)
    (hcodeEq : ∀ j < m, (core j).code = coreInputCode (configContext (cfgOf j)))
    (hidealEq : ∀ j < m, (core j).ideal = (cfgOf j).idealGate)
    (hround : ∀ j < m, (cfgOf j).c = (a ^ (2 ^ (m - 1 - j))) % N ∧ (cfgOf j).env.N = N ∧
      (cfgOf j).env.data.active = data ∧ (cfgOf j).ctrl = c)
    (hPb : ∀ j < m, ∀ x, Pb x → EntryZeroed (configContext (cfgOf j)) x) :
    ∑ w : List.Vector Bool m,
        |recordProb ((lowRounds (fun j => (core j).gate) c m).eval (MState.init ψ₀)) w.1
          - recordProb ((semiclassicalIdeal a N m data c).eval (MState.init ψ₀)) w.1|
      ≤ 2 * ∑ j ∈ Finset.range m, (core j).err := by
  refine lowRounds_dist_of_specs a N m data c Pb hN hNdata ha hc hPc hPdata ψ₀ hψ₀ hnorm core
    (fun j hj => ?_) (fun j hj φ hφ => ?_)
  · obtain ⟨h1, h2, h3, h4⟩ := hround j hj
    rw [hidealEq j hj, ModMulConfig.idealGate, h1, h2, h3, h4]
  · obtain ⟨-, h2, h3, -⟩ := hround j hj
    rw [hcodeEq j hj]
    apply validSpan_le_coreInput (cfgOf j) (hPb j hj)
    change φ ∈ ValidSpan (qs := Model.qs) (cfgOf j).env.data.active (cfgOf j).env.N Pb
    rw [h2, h3]
    exact hφ

/-- **The reference's measured run with the driver** (σ3): every round runs ApproxQFT's registered
core at its own configuration; the record distribution is within
`2 ∑_j (coreQFTBudget + stepErr 1600 η)` of ForShor's ideal readout. -/
theorem aqftMeasured_dist (a N m : ℕ) (data : Reg) (c : ℕ) (Pb : Model.qs.Basis → Prop)
    (hN : 1 < N) (hNdata : N ≤ ASize data) (ha : Nat.Coprime a N) (hc : c ∉ data.qubits)
    (hPc : ∀ x v, Pb x → Pb (RegEncoding.writeNat (qubitReg c) v x))
    (hPdata : ∀ x v, Pb x → Pb (RegEncoding.writeNat data v x))
    (ψ₀ : Model.qs.State) (hψ₀ : InRangeOn c data N Pb ψ₀) (hnorm : ‖ψ₀‖ = 1)
    {η : ℝ} (cfgOf : ℕ → ModMulConfig η) (A : ArithmeticPolicy) (hp : A.compiler.policy.Admissible)
    (iso : ∀ j, FullControlIsolated (configContext (cfgOf j)))
    (fits : ∀ j s, (A.choice (siteRole s)).Fits A.compiler (siteRegister (configContext (cfgOf j)) s))
    (hw : ∀ j, A.compiler.GateWorkspaceOK (configContext (cfgOf j)).coreGate)
    (hround : ∀ j < m, (cfgOf j).c = (a ^ (2 ^ (m - 1 - j))) % N ∧ (cfgOf j).env.N = N ∧
      (cfgOf j).env.data.active = data ∧ (cfgOf j).ctrl = c)
    (hPb : ∀ j < m, ∀ x, Pb x → EntryZeroed (configContext (cfgOf j)) x) :
    ∑ w : List.Vector Bool m,
        |recordProb ((lowRounds (fun j => buildCore A (configContext (cfgOf j)) (hw j)) c m).eval
            (MState.init ψ₀)) w.1
          - recordProb ((semiclassicalIdeal a N m data c).eval (MState.init ψ₀)) w.1|
      ≤ 2 * ∑ j ∈ Finset.range m,
          ((coreQFTBudget A (configContext (cfgOf j)) : ℝ) + stepErr 1600 η) :=
  lowRounds_dist_of_cfgCores a N m data c Pb hN hNdata ha hc hPc hPdata ψ₀ hψ₀ hnorm cfgOf
    (fun j => aqftLowSpec (cfgOf j) A hp (iso j) (fits j) (hw j)) (fun _ _ => rfl) (fun _ _ => rfl)
    hround hPb

section HybridMeasured
variable (S : ℕ → SiteProvider) (L : PhaseProductLowerer) (hP : L.policy.Admissible)
  (F : PhaseProductLowerer.Facts L) {η : ℝ}
  (cfgOf : ℕ → ModMulConfig η) (profile : ∀ j, FactoringProfile (configContext (cfgOf j)))
  (pl : PolicyPools) (hpl : ∀ j, CorePools (configContext (cfgOf j)) pl)
  (hfit : ∀ j, CoreSitesFit L (configContext (cfgOf j)) pl)
  (hS : ∀ j, (S j).Exact (configContext (cfgOf j)) pl) (t : ℕ → CoreTerms)
  (hW : ∀ j, (S j).Walks (configContext (cfgOf j)) L.policy.negation (t j))
  (hF : ∀ j, (S j).Foot (configContext (cfgOf j)) pl.wires)
  (iso : ∀ j, FullControlIsolated (configContext (cfgOf j)))
  (hcap : ∀ j, P₀Capacity (configContext (cfgOf j)))
  (cw cd : FourierChoice) (hcw : ∀ j, HybridFits L pl (configContext (cfgOf j)).work.active cw)
  (hcd : ∀ j, HybridFits L pl (dataCarry (configContext (cfgOf j))) cd) {K : ℝ} (hK : ArithConst K)
include hP F hpl hfit hS hW hF iso hcap hcw hcd hK

/-- The round-`j` hybrid core with the driver. -/
noncomputable abbrev aqftHybridRound (j : ℕ) : LowCore L.policy :=
  aqftHybridLowCore (S j) L hP F (cfgOf j) (profile j) pl (hpl j) (hfit j) (hS j) (t j) (hW j) (hF j)
    (iso j) (hcap j) cw cd (hcw j) (hcd j) hK

/-- **The hybrid's measured run with the driver** (distance): within
`2 ∑_j (stepErr K η + 2 ε_work + 2 ε_dataCarry)` of ForShor's ideal readout. -/
theorem aqftHybridMeasured_dist (a N m : ℕ) (data : Reg) (c : ℕ) (Pb : Model.qs.Basis → Prop)
    (hN : 1 < N) (hNdata : N ≤ ASize data) (ha : Nat.Coprime a N) (hc : c ∉ data.qubits)
    (hPc : ∀ x v, Pb x → Pb (RegEncoding.writeNat (qubitReg c) v x))
    (hPdata : ∀ x v, Pb x → Pb (RegEncoding.writeNat data v x))
    (ψ₀ : Model.qs.State) (hψ₀ : InRangeOn c data N Pb ψ₀) (hnorm : ‖ψ₀‖ = 1)
    (hround : ∀ j < m, (cfgOf j).c = (a ^ (2 ^ (m - 1 - j))) % N ∧ (cfgOf j).env.N = N ∧
      (cfgOf j).env.data.active = data ∧ (cfgOf j).ctrl = c)
    (hPb : ∀ j < m, ∀ x, Pb x → EntryZeroed (configContext (cfgOf j)) x) :
    ∑ w : List.Vector Bool m,
        |recordProb ((lowRounds (fun j => ((S j).withFourier (policyMiddle L pl) cw cd).core
            (cfgOf j) (profile j)) c m).eval (MState.init ψ₀)) w.1
          - recordProb ((semiclassicalIdeal a N m data c).eval (MState.init ψ₀)) w.1|
      ≤ 2 * ∑ j ∈ Finset.range m, (stepErr K η +
          (2 * (cw.bound (regSize (configContext (cfgOf j)).work.active) : ℝ) +
            2 * (cd.bound (regSize (dataCarry (configContext (cfgOf j)))) : ℝ))) := by
  have h := lowRounds_dist_of_cfgCores a N m data c Pb hN hNdata ha hc hPc hPdata ψ₀ hψ₀ hnorm cfgOf
    (fun j => (aqftHybridRound S L hP F cfgOf profile pl hpl hfit hS t hW hF iso hcap cw cd hcw hcd hK
      j).toLowCoreSpec) (fun _ _ => rfl) (fun _ _ => rfl) hround hPb
  refine h.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact aqftHybridLowCore_err (S j) L hP F (cfgOf j) (profile j) pl (hpl j) (hfit j) (hS j) (t j)
    (hW j) (hF j) (iso j) (hcap j) cw cd (hcw j) (hcd j) hK

/-- **The hybrid's measured run with the driver** (peak): from every live set `L` holding each
round's base, whose live owned qubits are base qubits, with the control live, the loop returns to
`L` and peaks at `|L| + max_j` of the rounds' terms. -/
theorem aqftHybridMeasured_fact {c : ℕ} {Ls : Finset ℕ} (hc : c ∈ Ls) (m : ℕ)
    (hB : ∀ j < m, hybridBase (configContext (cfgOf j)) ⊆ Ls)
    (hL : ∀ j < m, ∀ q ∈ Ls, q ∈ (coreOwned (configContext (cfgOf j))).toFinset →
      q ∈ hybridBase (configContext (cfgOf j))) :
    MFact L.policy (lowRounds (fun j => ((S j).withFourier (policyMiddle L pl) cw cd).core
        (cfgOf j) (profile j)) c m) Ls Ls
      (Ls.card + (Finset.range m).sup fun j =>
        ((t j).withFourier F (configContext (cfgOf j)) cw cd).total
          (coreLayout (configContext (cfgOf j))).highWork) :=
  lowRounds_fact_of_cores
    (aqftHybridRound S L hP F cfgOf profile pl hpl hfit hS t hW hF iso hcap cw cd hcw hcd hK) hc m hB hL

end HybridMeasured

#print axioms classicSlot_qftErrorOn
#print axioms classicSlot_fact
#print axioms fourierSlot_qftErrorOn
#print axioms fourierSlot_fact
#print axioms fourierSlot_ownedFoot
#print axioms withFourier_walks
#print axioms withFourier_foot
#print axioms aqftHybridLowCore
#print axioms aqftHybridLowCore_err
#print axioms aqftHybridCore_peak
#print axioms aqftLowSpec
#print axioms aqftLowSpec_err
#print axioms validSpan_le_coreInput
#print axioms lowRounds_dist_of_cfgCores
#print axioms aqftMeasured_dist
#print axioms aqftHybridMeasured_dist
#print axioms aqftHybridMeasured_fact

end Hybrid
