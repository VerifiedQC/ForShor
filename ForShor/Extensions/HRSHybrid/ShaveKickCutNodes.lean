import ForShor.ShorVerification.Submission.ShaveKickCutCert
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybQ

/-!
# #17h: the cut and flag-carry cores in kick form, the transport nodes (lane B, build 19; after lane K's K19)

Lane K's hybrid certificate (`AF.hybrid_coherent_kick` / `_measured_kick`) runs on one core-level transport,
`SF16.sf17_core2_Stmt`: the kick-form core is within the ledger of its own ledger-mode circuit of the printed core under
the catalyst (`SF16.sf_HKPL`), for every invariant set `Q` above the reference layout holding the idle transient and the
carries. The cut and flag hybrids (K19, `KickCert.CutHybrid*KickCorrectStmtL`, `FlagHybrid*KickCorrectStmtL`) need the
same transport for their cores, on the policy board (`ofPolicyShaved P`, tree `.bands`):

* **H1** `CutCoreKickStmt false`: the cut core (`afCutCoreAtLK … a false`, K19) against lane B's printed
  `ShaveCert.afCutCoreAtL … a false`. Beyond `sf17_core2`: the `.truncated` slots and comparator members are
  `approxCTWith` over the kick-form middle (the truncated Cooley–Tukey analogue of `sf17_HKPL_scaledCT`); the
  `.leadingBit` and `.classic` slots are the same circuit in all three (`sf17_shared`).
* **H2** `CutCoreKickStmt true` and `FlagCoreKickStmt`: the same with the flag-carry Step 3 (`coreForFlag`, lane B's
  `ProviderStep3Flag`), for the cut core with `flag` and for the flag hybrid's core (`afFlagCoreAtLK` against
  `ShaveCert.afFlagCoreAtL`).
* **H3** (lane K): the run-level claims from H1/H2 (as `sf_hyb_meas_dist_proof` / `sf_hyb_coh_dist_proof` from
  `sf17_core2`), lane B's printed certificates (`afCutHybrid_measured` / `_coherent`, `afFlagHybrid_*_correct`), and
  the tree board.

`Prop` definitions only. The hypotheses are `sf17_core2_Stmt`'s, with `cutRunL (ofPolicyShaved P)` for `hybridRun`.
-/

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveKick

open AF AF.KickForm AF.KickLower AF.KickBoards AF.KickCert AF.SF16 PhaseProductLowerer

/-- **H1 (`flag = false`) / H2 (`flag = true`), node.** The cut core in kick form is within its ledger of the printed
cut core under the catalyst. -/
abbrev CutCoreKickStmt (flag : Bool) : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p)
    (a : _root_.Shor.HybridApproxCT) (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m)
    (_hodd : inst.N % 2 = 1) (c ctrl : ℕ) (_hc : Nat.Coprime c inst.N)
    (_hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active.qubits)
    (Q : Set ℕ) (_hQ : (cutRunL (ofPolicyShaved P) σ p inst m .gadget).lay.tIdle ∈ Q ∧
      ∀ q ∈ (cutRunL (ofPolicyShaved P) σ p inst m .gadget).lay.car.qubits, q ∈ Q)
    (_hQB : ∀ q ∈ Q, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) ≤ q),
    sf_HKPL (cutRunL (ofPolicyShaved P) σ p inst m .gadget) Q
      (afCutCoreAtLK P .bands (ofPolicyShaved P) σ p a flag inst m c ctrl .gadget)
      (ShaveCert.afCutCoreAtL (ofPolicyShaved P) a flag inst m c ctrl)
      (afCutCoreAtLK P .bands (ofPolicyShaved P) σ p a flag inst m c ctrl .ledger)

/-- **H2, node.** The flag hybrid's core in kick form is within its ledger of the printed flag core. -/
abbrev FlagCoreKickStmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_hP : P.Admissible) (σ : KScopes) (p : KParams) (_hσ : ScopesOK σ p)
    (inst : ShorOrderFindingInstance) (m : ℕ) (_hK : KickSizeOK inst m)
    (_hodd : inst.N % 2 = 1) (c ctrl : ℕ) (_hc : Nat.Coprime c inst.N)
    (_hctrl : ctrl ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m).x.active.qubits)
    (Q : Set ℕ) (_hQ : (cutRunL (ofPolicyShaved P) σ p inst m .gadget).lay.tIdle ∈ Q ∧
      ∀ q ∈ (cutRunL (ofPolicyShaved P) σ p inst m .gadget).lay.car.qubits, q ∈ Q)
    (_hQB : ∀ q ∈ Q, layoutTop (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) ≤ q),
    sf_HKPL (cutRunL (ofPolicyShaved P) σ p inst m .gadget) Q
      (afFlagCoreAtLK P .bands (ofPolicyShaved P) σ p inst m c ctrl .gadget)
      (ShaveCert.afFlagCoreAtL (ofPolicyShaved P) inst m c ctrl)
      (afFlagCoreAtLK P .bands (ofPolicyShaved P) σ p inst m c ctrl .ledger)

/-- **H2.** Both flag-carry nodes. -/
abbrev FlagKickNodesStmt : Prop := CutCoreKickStmt true ∧ FlagCoreKickStmt

/-- `cutRunL` on the policy board is lane K's `hybridRun`. -/
theorem cutRunL_ofPolicy (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance)
    (m : ℕ) (mode : KMode) : cutRunL (ofPolicyShaved P) σ p inst m mode = hybridRun P σ p inst m mode := rfl

end ShaveKick
end HRSHybrid
end IR
end Shor
