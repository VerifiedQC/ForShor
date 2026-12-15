import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybQ
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybPeakSkel
import ForShor.ShorVerification.Submission.ShaveKickCutCert
import ForShor.Extensions.HRSHybrid.Proofs.ShaveCut
import ForShor.Extensions.HRSHybrid.Proofs.ShaveFlag

/-!
# #17h: the cut and flag hybrids in kick form, node statements (lane K)

The policy-board cut and flag kick certificates (`Submission/ShaveKickCutCert.lean`) from node statements, each a
`Prop` `X_Stmt`, on the K5 hybrid machinery (`KickHybQ.lean`: `sf_HKPL`, `sf17_coreFor`, `sf17_HKPL_scaledCT`,
`sf17_shared`, `sf17_core2_Stmt`):

* correctness, per round: `cutCore2_Stmt` (`afCutCoreAtLK` against lane B's `afCutCoreAtL`, every cut `a` and both
  Step 3s), `flagCore2_Stmt` (`afFlagCoreAtLK` against `afFlagCoreAtL`); the hybrid's `sf17_core2_Stmt` with the
  provider's slots replaced (`.truncated` / members: `approxCTWith` over the kick-form middle; `.leadingBit` /
  `.classic`: the printed rotation plans, identical on both sides);
* peaks, per round: `cutCoreM_Stmt`, `cutCoreC_Stmt`, `flagCoreM_Stmt`, `flagCoreC_Stmt` (as the hybrid's
  `SF17p.hybCoreM_Stmt` / `hybCoreC_Stmt`).

The circuits' certificates follow from these as the hybrid's (`KickCertFinal.hybrid_*_kick`,
`sf_hyb_*_dist_of2`) and their peaks as the hybrid's (`HybridMeasured/CoherentKickPeak2048Stmt` from
`hybCoreM/C_Stmt`); those assemblies are package claims with these `Prop`s as hypotheses.
-/

set_option autoImplicit false

namespace Shor.AF.SF17h

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF16
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid IR.HRSHybrid.ShaveCert

/-- **cutCore2.** One round of the cut hybrid (policy board, every cut `a`, both Step 3s) in kick form against lane B's
printed core, on the attach map, within the ledger of the same core (the hypotheses of `SF16.sf17_core2_Stmt`). -/
abbrev cutCore2_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1)
    (c ctrl : ℕ) (_hc : Nat.Coprime c inst.N)
    (_hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active.qubits)
    (Q : Set ℕ) (_hQ : (cutRunL (ofPolicyShaved P) σ p inst m .gadget).lay.tIdle ∈ Q ∧
      ∀ q ∈ (cutRunL (ofPolicyShaved P) σ p inst m .gadget).lay.car.qubits, q ∈ Q)
    (_hQB : ∀ q ∈ Q, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) ≤ q),
    sf_HKPL (cutRunL (ofPolicyShaved P) σ p inst m .gadget) Q
      (afCutCoreAtLK P .bands (ofPolicyShaved P) σ p a flag inst m c ctrl .gadget)
      (afCutCoreAtL (ofPolicyShaved P) a flag inst m c ctrl)
      (afCutCoreAtLK P .bands (ofPolicyShaved P) σ p a flag inst m c ctrl .ledger)

/-- **flagCore2.** The same for the flag hybrid's core. -/
abbrev flagCore2_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m) (_hodd : inst.N % 2 = 1)
    (c ctrl : ℕ) (_hc : Nat.Coprime c inst.N)
    (_hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active.qubits)
    (Q : Set ℕ) (_hQ : (cutRunL (ofPolicyShaved P) σ p inst m .gadget).lay.tIdle ∈ Q ∧
      ∀ q ∈ (cutRunL (ofPolicyShaved P) σ p inst m .gadget).lay.car.qubits, q ∈ Q)
    (_hQB : ∀ q ∈ Q, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) ≤ q),
    sf_HKPL (cutRunL (ofPolicyShaved P) σ p inst m .gadget) Q
      (afFlagCoreAtLK P .bands (ofPolicyShaved P) σ p inst m c ctrl .gadget)
      (afFlagCoreAtL (ofPolicyShaved P) inst m c ctrl)
      (afFlagCoreAtLK P .bands (ofPolicyShaved P) σ p inst m c ctrl .ledger)

/-- **cutCoreM.** One measured round of the cut hybrid in kick form (policy board, 2048-bit, every scope in the form
`f`, reference control), from the measured base plus the run's catalyst: returns it, peaks `carries + 1` above it, and
reaches that (as `SF17p.hybCoreM_Stmt`). -/
abbrev cutCoreM_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (f : Form), (∀ s, σ s = some f) → f ≠ .b3 → 4 ≤ p.W → p.W ≤ 64 →
    ∀ (a : _root_.Shor.HybridApproxCT) (flag : Bool),
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    ∀ c : ℕ, Nat.Coprime c inst.N →
      let Lw := ofPolicyShaved P
      let ctrl := PhaseProductLowerer.Reference.referenceControl Lw inst Reference.m2048
      let k := cutRunL Lw σ p inst Reference.m2048
      let L0 := measuredBaseAtL Lw inst Reference.m2048 ∪ regQubitSet k.lay.cat
      SF17p.kW P.negation (afCutCoreAtLK P .bands Lw σ p a flag inst Reference.m2048 c ctrl) L0 L0
          (L0.card + (k.lay.car.width + 1)) ∧
        L0.card + (k.lay.car.width + 1) ≤
          peak (scratchFor P.negation) (afCutCoreAtLK P .bands Lw σ p a flag inst Reference.m2048 c ctrl) true L0

/-- **cutCoreC.** One coherent step of the cut hybrid (every exponent qubit as control) from the coherent live set plus
the catalyst: returns it, peaks at most `carries + 1` above it. -/
abbrev cutCoreC_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (f : Form), (∀ s, σ s = some f) → f ≠ .b3 → 4 ≤ p.W → p.W ≤ 64 →
    ∀ (a : _root_.Shor.HybridApproxCT) (flag : Bool),
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    ∀ c : ℕ, Nat.Coprime c inst.N →
    ∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048).x.active.qubits,
      let Lw := ofPolicyShaved P
      let k := cutRunL Lw σ p inst Reference.m2048
      let L0 := coherentLiveAtL Lw inst Reference.m2048 ∪ regQubitSet k.lay.cat
      SF17p.kW P.negation (afCutCoreAtLK P .bands Lw σ p a flag inst Reference.m2048 c q) L0 L0
        (L0.card + (k.lay.car.width + 1))

/-- **flagCoreM.** `cutCoreM_Stmt` for the flag hybrid's core. -/
abbrev flagCoreM_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (f : Form), (∀ s, σ s = some f) → f ≠ .b3 → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    ∀ c : ℕ, Nat.Coprime c inst.N →
      let Lw := ofPolicyShaved P
      let ctrl := PhaseProductLowerer.Reference.referenceControl Lw inst Reference.m2048
      let k := cutRunL Lw σ p inst Reference.m2048
      let L0 := measuredBaseAtL Lw inst Reference.m2048 ∪ regQubitSet k.lay.cat
      SF17p.kW P.negation (afFlagCoreAtLK P .bands Lw σ p inst Reference.m2048 c ctrl) L0 L0
          (L0.card + (k.lay.car.width + 1)) ∧
        L0.card + (k.lay.car.width + 1) ≤
          peak (scratchFor P.negation) (afFlagCoreAtLK P .bands Lw σ p inst Reference.m2048 c ctrl) true L0

/-- **flagCoreC.** `cutCoreC_Stmt` for the flag hybrid's core. -/
abbrev flagCoreC_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (f : Form), (∀ s, σ s = some f) → f ≠ .b3 → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    ∀ c : ℕ, Nat.Coprime c inst.N →
    ∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048).x.active.qubits,
      let Lw := ofPolicyShaved P
      let k := cutRunL Lw σ p inst Reference.m2048
      let L0 := coherentLiveAtL Lw inst Reference.m2048 ∪ regQubitSet k.lay.cat
      SF17p.kW P.negation (afFlagCoreAtLK P .bands Lw σ p inst Reference.m2048 c q) L0 L0
        (L0.card + (k.lay.car.width + 1))

/-- `cutRunL` on the policy board is the hybrid's run. -/
theorem cutRunL_eq (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance) (m : ℕ)
    (mode : KMode) : cutRunL (ofPolicyShaved P) σ p inst m mode = hybridRun P σ p inst m mode := rfl

/-- With no cut and the plain Step 3, the kick-form cut core is the hybrid's. -/
theorem afCutCoreAtLK_none (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance)
    (m c ctrl : ℕ) (mode : KMode) :
    afCutCoreAtLK P .bands (ofPolicyShaved P) σ p {} false inst m c ctrl mode = afCoreAtK P σ p inst m c ctrl mode := by
  rfl

end Shor.AF.SF17h
