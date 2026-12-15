import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardTreeLabel
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybPeakFinal
import ForShor.ShorVerification.Implementation.AF.Proofs.KickCutPeakFinal
import ForShor.ShorVerification.Implementation.AF.Proofs.KickTreeCutPeakFinal
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2HybMixedCells
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardTreeHybCells
import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybridComparatorCutPeak

/-!
# The hybrid boards' peaks against the printed full-board label (lane G, G20b)

The bridges `KickBoardQ.peakBridge` names for the policy hybrid (K20a) and the #17h cut and flag-carry runs (K20c on
the policy board, D1tree `KickTreeCutPeakFinal` on the tree): under `covered`'s conditions (one form on every scope,
`4 ≤ W ≤ 64`, `stmtQ = Q`) the printed circuit, at the printed `W, g` and the effective cut record `a`, peaks at the
printed `Q`; coherent at the benchmark's exponent width, one more above it. And the partial-map bridges for
`KickBoardQ.hybPartialCovered`: the printer's bounds are `SF17p.hybrid_measured_mixed`'s /
`tree_hybrid_measured_mixed`'s at the run's layout, and its cell scope maps are K2's.
-/

set_option autoImplicit false

namespace Shor
namespace AF
namespace KickBoardQ

open KickForm KickLower KickCert KickBoards PhaseProductLowerer IR.HRSHybrid.ShaveKick IR.HRSHybrid
  IR.HRSHybrid.ShaveCert

/-- The printed one-form map is a leaf's. -/
theorem leaf_of_stmtForm {P : ShorLoweringPolicy} {c : Circuit} {plain : Bool} {σ : KScopes} {f : Form}
    (hσ : stmtForm P c plain σ = some f) : ∃ l : PhaseLeaf, LeafForm l f ∧ σ = leafScopes l := by
  obtain ⟨hall, hf, -⟩ := k2_stmtForm_spec hσ
  obtain ⟨l, hl, hls⟩ := k2_leaf_of_form f hf
  exact ⟨l, hl, by rw [hls]; exact funext hall⟩

/-- The coherent hybrid right-hand side at the benchmark's exponent width, and above it. -/
theorem hybCohRHS (b : BoardPeak) (hb : stmtQ b = stmtQ .hybCoh) (f : Form) (W : ℕ)
    (inst : ShorOrderFindingInstance) (hx : Reference.referenceXWidth inst = rounds) :
    Reference.referenceXWidth inst + 4398 + catW f W + carW f W + 2 = stmtQ b f W := by
  rw [hb, hx]; rfl

theorem hybCohRHS_4096 (b : BoardPeak) (hb : stmtQ b = stmtQ .hybCoh) (f : Form) (W : ℕ)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hx : ¬ 2 * inst.N ^ 2 < 2 ^ 4096) :
    Reference.referenceXWidth inst + 4398 + catW f W + carW f W + 2 = stmtQ b f W + 1 := by
  have hbd := QubitCount.log2_two_mul_sq_bounds hN
  have hne : Reference.referenceXWidth inst ≠ rounds := fun e => hx ((k2_xW_rounds_iff inst hN).1 e)
  have h4096 : Reference.referenceXWidth inst = 4096 := by
    unfold Reference.referenceXWidth at hbd ⊢; unfold rounds at hne
    unfold Reference.referenceXWidth at hne
    omega
  rw [hb, h4096]
  cases f <;> simp only [stmtQ, stmtCatW, stmtCarW, rounds, catW, carW] <;> omega

/-! ## The policy hybrid (K20a: `AF.hybrid_{measured,coherent}_kick_peak`) -/

theorem hybMeas_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (board : String)
    (σ : KScopes) (plain : Bool) (k : FullKick) (_hk : choose P t board σ = some k) (f : Form)
    (hσ : stmtForm P .hybrid plain σ = some f) (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64)
    (hQ : stmtQ .hybMeas f k.p.W = k.Q) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    (afMeasuredHybridK P σ k.p inst Reference.m2048).peakQubitsFor P.negation
        (measuredBaseK P inst Reference.m2048 ∪ regQubitSet (hybridRun P σ k.p inst Reference.m2048).lay.cat) =
      k.Q := by
  obtain ⟨l, hl, rfl⟩ := leaf_of_stmtForm hσ
  rw [← hQ]
  exact hybrid_measured_kick_peak P hP l f k.p hl hW4 hW64 inst hN

theorem hybCoh_any (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (plain : Bool) (f : Form)
    (hσ : stmtForm P .hybrid plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048).x) :
    (afCoherentHybridK P σ p inst Reference.m2048 hq).peakQubitsFor P.negation
        (coherentLiveAt P inst Reference.m2048 ∪ regQubitSet (hybridRun P σ p inst Reference.m2048).lay.cat) =
      Reference.referenceXWidth inst + 4398 + catW f p.W + carW f p.W + 2 := by
  obtain ⟨l, hl, rfl⟩ := leaf_of_stmtForm hσ
  exact hybrid_coherent_kick_peak P hP l f p hl hW4 hW64 inst hN hodd hq

theorem hybCoh_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (board : String)
    (σ : KScopes) (plain : Bool) (k : FullKick) (_hk : choose P t board σ = some k) (f : Form)
    (hσ : stmtForm P .hybrid plain σ = some f) (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64)
    (hQ : stmtQ .hybCoh f k.p.W = k.Q) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hodd : inst.N % 2 = 1) (hx : Reference.referenceXWidth inst = rounds)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048).x) :
    (afCoherentHybridK P σ k.p inst Reference.m2048 hq).peakQubitsFor P.negation
        (coherentLiveAt P inst Reference.m2048 ∪ regQubitSet (hybridRun P σ k.p inst Reference.m2048).lay.cat) =
      k.Q := by
  rw [hybCoh_any P hP σ plain f hσ k.p hW4 hW64 inst hN hodd hq, hybCohRHS .hybCoh rfl f k.p.W inst hx, hQ]

theorem hybCoh_label_4096 (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (plain : Bool) (f : Form)
    (hσ : stmtForm P .hybrid plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1)
    (hx : ¬ 2 * inst.N ^ 2 < 2 ^ 4096)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048).x) :
    (afCoherentHybridK P σ p inst Reference.m2048 hq).peakQubitsFor P.negation
        (coherentLiveAt P inst Reference.m2048 ∪ regQubitSet (hybridRun P σ p inst Reference.m2048).lay.cat) =
      stmtQ .hybCoh f p.W + 1 := by
  rw [hybCoh_any P hP σ plain f hσ p hW4 hW64 inst hN hodd hq, hybCohRHS_4096 .hybCoh rfl f p.W inst hN hx]

/-! ## The #17h cut and flag-carry runs (K20c policy, D1tree tree), at the effective cut record `a` -/

section cut

variable (P : ShorLoweringPolicy) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (σ : KScopes) (plain : Bool)
  (f : Form) (p : KParams) (inst : ShorOrderFindingInstance)

/-- A cut / flag measured statement at the printed one-form map gives the printed `Q`. -/
theorem cutMeas_of (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (h : CutHybridMeasuredKickPeak2048StmtL P t Lw a flag) (hP : Lw.policy.Admissible)
    (hσ : stmtForm P .hybrid plain σ = some f) (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64) (hN : Is2048Bit inst.N) :
    (afCutMeasuredHybridLK P t Lw σ p a flag inst Reference.m2048).peakQubitsFor Lw.policy.negation
        (measuredBaseAtL Lw inst Reference.m2048 ∪ regQubitSet (cutRunL Lw σ p inst Reference.m2048).lay.cat) =
      stmtQ .cutMeas f p.W := by
  obtain ⟨l, hl, rfl⟩ := leaf_of_stmtForm hσ
  exact h hP l f p hl hW4 hW64 inst hN

theorem flagMeas_of (h : FlagHybridMeasuredKickPeak2048StmtL P t Lw) (hP : Lw.policy.Admissible)
    (hσ : stmtForm P .hybrid plain σ = some f) (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64) (hN : Is2048Bit inst.N) :
    (afFlagMeasuredHybridLK P t Lw σ p inst Reference.m2048).peakQubitsFor Lw.policy.negation
        (measuredBaseAtL Lw inst Reference.m2048 ∪ regQubitSet (cutRunL Lw σ p inst Reference.m2048).lay.cat) =
      stmtQ .flagMeas f p.W := by
  obtain ⟨l, hl, rfl⟩ := leaf_of_stmtForm hσ
  exact h hP l f p hl hW4 hW64 inst hN

theorem cutCoh_of (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (h : CutHybridCoherentKickPeak2048StmtL P t Lw a flag) (hP : Lw.policy.Admissible)
    (hσ : stmtForm P .hybrid plain σ = some f) (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64) (hN : Is2048Bit inst.N)
    (hodd : inst.N % 2 = 1)
    (hq : Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst Reference.m2048).x) :
    (afCutCoherentHybridLK P t Lw σ p a flag inst Reference.m2048 hq).peakQubitsFor Lw.policy.negation
        (coherentLiveAtL Lw inst Reference.m2048 ∪ regQubitSet (cutRunL Lw σ p inst Reference.m2048).lay.cat) =
      Reference.referenceXWidth inst + 4398 + catW f p.W + carW f p.W + 2 := by
  obtain ⟨l, hl, rfl⟩ := leaf_of_stmtForm hσ
  exact h hP l f p hl hW4 hW64 inst hN hodd hq

theorem flagCoh_of (h : FlagHybridCoherentKickPeak2048StmtL P t Lw) (hP : Lw.policy.Admissible)
    (hσ : stmtForm P .hybrid plain σ = some f) (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64) (hN : Is2048Bit inst.N)
    (hodd : inst.N % 2 = 1)
    (hq : Lw.QFTReserveOK (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst Reference.m2048).x) :
    (afFlagCoherentHybridLK P t Lw σ p inst Reference.m2048 hq).peakQubitsFor Lw.policy.negation
        (coherentLiveAtL Lw inst Reference.m2048 ∪ regQubitSet (cutRunL Lw σ p inst Reference.m2048).lay.cat) =
      Reference.referenceXWidth inst + 4398 + catW f p.W + carW f p.W + 2 := by
  obtain ⟨l, hl, rfl⟩ := leaf_of_stmtForm hσ
  exact h hP l f p hl hW4 hW64 inst hN hodd hq

end cut

/-- **A covered printed policy cut choice** (measured): `afCutMeasuredHybridLK P .bands (ofPolicyShaved P)` at the
printed `W, g` and the effective record `a` peaks at the printed `Q`. -/
theorem cutMeas_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (_board : String) (σ : KScopes) (plain : Bool)
    (k : FullKick) (f : Form) (hσ : stmtForm P .hybrid plain σ = some f) (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64)
    (hQ : stmtQ .cutMeas f k.p.W = k.Q) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    (afCutMeasuredHybridLK P .bands (ofPolicyShaved P) σ k.p a flag inst Reference.m2048).peakQubitsFor
        (ofPolicyShaved P).policy.negation
        (measuredBaseAtL (ofPolicyShaved P) inst Reference.m2048 ∪
          regQubitSet (cutRunL (ofPolicyShaved P) σ k.p inst Reference.m2048).lay.cat) = k.Q := by
  rw [← hQ]
  exact cutMeas_of P .bands (ofPolicyShaved P) σ plain f k.p inst a flag (cut_measured_kick_peak P a flag) hP hσ
    hW4 hW64 hN

theorem flagMeas_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (_board : String) (σ : KScopes) (plain : Bool)
    (k : FullKick) (f : Form) (hσ : stmtForm P .hybrid plain σ = some f) (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64)
    (hQ : stmtQ .flagMeas f k.p.W = k.Q) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    (afFlagMeasuredHybridLK P .bands (ofPolicyShaved P) σ k.p inst Reference.m2048).peakQubitsFor
        (ofPolicyShaved P).policy.negation
        (measuredBaseAtL (ofPolicyShaved P) inst Reference.m2048 ∪
          regQubitSet (cutRunL (ofPolicyShaved P) σ k.p inst Reference.m2048).lay.cat) = k.Q := by
  rw [← hQ]
  exact flagMeas_of P .bands (ofPolicyShaved P) σ plain f k.p inst (flag_measured_kick_peak P) hP hσ hW4 hW64 hN

theorem treeCutMeas_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (_board : String)
    (σ : KScopes) (plain : Bool) (k : FullKick) (f : Form) (hσ : stmtForm P .hybrid plain σ = some f)
    (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64) (hQ : stmtQ .treeCutMeas f k.p.W = k.Q) (a : _root_.Shor.HybridApproxCT)
    (flag : Bool) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    (afCutMeasuredHybridLK P t (ofTreeShaved P t) σ k.p a flag inst Reference.m2048).peakQubitsFor
        (ofTreeShaved P t).policy.negation
        (measuredBaseAtL (ofTreeShaved P t) inst Reference.m2048 ∪
          regQubitSet (cutRunL (ofTreeShaved P t) σ k.p inst Reference.m2048).lay.cat) = k.Q := by
  rw [← hQ]
  exact cutMeas_of P t (ofTreeShaved P t) σ plain f k.p inst a flag (tree_cut_measured_kick_peak P t a flag) hP hσ
    hW4 hW64 hN

theorem treeFlagMeas_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (_board : String)
    (σ : KScopes) (plain : Bool) (k : FullKick) (f : Form) (hσ : stmtForm P .hybrid plain σ = some f)
    (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64) (hQ : stmtQ .treeFlagMeas f k.p.W = k.Q)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    (afFlagMeasuredHybridLK P t (ofTreeShaved P t) σ k.p inst Reference.m2048).peakQubitsFor
        (ofTreeShaved P t).policy.negation
        (measuredBaseAtL (ofTreeShaved P t) inst Reference.m2048 ∪
          regQubitSet (cutRunL (ofTreeShaved P t) σ k.p inst Reference.m2048).lay.cat) = k.Q := by
  rw [← hQ]
  exact flagMeas_of P t (ofTreeShaved P t) σ plain f k.p inst (tree_flag_measured_kick_peak P t) hP hσ hW4 hW64 hN

/-- The coherent cut / flag choices at the benchmark's exponent width (`_printed`) and above it (`_label_4096`). -/
theorem cutCoh_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (_board : String) (σ : KScopes) (plain : Bool)
    (k : FullKick) (f : Form) (hσ : stmtForm P .hybrid plain σ = some f) (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64)
    (hQ : stmtQ .cutCoh f k.p.W = k.Q) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1)
    (hx : Reference.referenceXWidth inst = rounds)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048).x) :
    (afCutCoherentHybridLK P .bands (ofPolicyShaved P) σ k.p a flag inst Reference.m2048 hq).peakQubitsFor
        (ofPolicyShaved P).policy.negation
        (coherentLiveAtL (ofPolicyShaved P) inst Reference.m2048 ∪
          regQubitSet (cutRunL (ofPolicyShaved P) σ k.p inst Reference.m2048).lay.cat) = k.Q := by
  rw [cutCoh_of P .bands (ofPolicyShaved P) σ plain f k.p inst a flag (cut_coherent_kick_peak P a flag) hP hσ hW4
    hW64 hN hodd hq, hybCohRHS .cutCoh rfl f k.p.W inst hx, hQ]

theorem cutCoh_label_4096 (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (plain : Bool) (f : Form)
    (hσ : stmtForm P .hybrid plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64)
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hodd : inst.N % 2 = 1) (hx : ¬ 2 * inst.N ^ 2 < 2 ^ 4096)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048).x) :
    (afCutCoherentHybridLK P .bands (ofPolicyShaved P) σ p a flag inst Reference.m2048 hq).peakQubitsFor
        (ofPolicyShaved P).policy.negation
        (coherentLiveAtL (ofPolicyShaved P) inst Reference.m2048 ∪
          regQubitSet (cutRunL (ofPolicyShaved P) σ p inst Reference.m2048).lay.cat) = stmtQ .cutCoh f p.W + 1 := by
  rw [cutCoh_of P .bands (ofPolicyShaved P) σ plain f p inst a flag (cut_coherent_kick_peak P a flag) hP hσ hW4
    hW64 hN hodd hq, hybCohRHS_4096 .cutCoh rfl f p.W inst hN hx]

theorem flagCoh_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (_board : String) (σ : KScopes) (plain : Bool)
    (k : FullKick) (f : Form) (hσ : stmtForm P .hybrid plain σ = some f) (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64)
    (hQ : stmtQ .flagCoh f k.p.W = k.Q) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hodd : inst.N % 2 = 1) (hx : Reference.referenceXWidth inst = rounds)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048).x) :
    (afFlagCoherentHybridLK P .bands (ofPolicyShaved P) σ k.p inst Reference.m2048 hq).peakQubitsFor
        (ofPolicyShaved P).policy.negation
        (coherentLiveAtL (ofPolicyShaved P) inst Reference.m2048 ∪
          regQubitSet (cutRunL (ofPolicyShaved P) σ k.p inst Reference.m2048).lay.cat) = k.Q := by
  rw [flagCoh_of P .bands (ofPolicyShaved P) σ plain f k.p inst (flag_coherent_kick_peak P) hP hσ hW4 hW64 hN hodd
    hq, hybCohRHS .flagCoh rfl f k.p.W inst hx, hQ]

theorem flagCoh_label_4096 (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (plain : Bool) (f : Form)
    (hσ : stmtForm P .hybrid plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1)
    (hx : ¬ 2 * inst.N ^ 2 < 2 ^ 4096)
    (hq : (ofPolicyShaved P).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048).x) :
    (afFlagCoherentHybridLK P .bands (ofPolicyShaved P) σ p inst Reference.m2048 hq).peakQubitsFor
        (ofPolicyShaved P).policy.negation
        (coherentLiveAtL (ofPolicyShaved P) inst Reference.m2048 ∪
          regQubitSet (cutRunL (ofPolicyShaved P) σ p inst Reference.m2048).lay.cat) = stmtQ .flagCoh f p.W + 1 := by
  rw [flagCoh_of P .bands (ofPolicyShaved P) σ plain f p inst (flag_coherent_kick_peak P) hP hσ hW4 hW64 hN hodd hq,
    hybCohRHS_4096 .flagCoh rfl f p.W inst hN hx]

theorem treeCutCoh_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (_board : String)
    (σ : KScopes) (plain : Bool) (k : FullKick) (f : Form) (hσ : stmtForm P .hybrid plain σ = some f)
    (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64) (hQ : stmtQ .treeCutCoh f k.p.W = k.Q) (a : _root_.Shor.HybridApproxCT)
    (flag : Bool) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1)
    (hx : Reference.referenceXWidth inst = rounds)
    (hq : (ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048).x) :
    (afCutCoherentHybridLK P t (ofTreeShaved P t) σ k.p a flag inst Reference.m2048 hq).peakQubitsFor
        (ofTreeShaved P t).policy.negation
        (coherentLiveAtL (ofTreeShaved P t) inst Reference.m2048 ∪
          regQubitSet (cutRunL (ofTreeShaved P t) σ k.p inst Reference.m2048).lay.cat) = k.Q := by
  rw [cutCoh_of P t (ofTreeShaved P t) σ plain f k.p inst a flag (tree_cut_coherent_kick_peak P t a flag) hP hσ hW4
    hW64 hN hodd hq, hybCohRHS .treeCutCoh rfl f k.p.W inst hx, hQ]

theorem treeCutCoh_label_4096 (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (σ : KScopes)
    (plain : Bool) (f : Form) (hσ : stmtForm P .hybrid plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W)
    (hW64 : p.W ≤ 64) (a : _root_.Shor.HybridApproxCT) (flag : Bool) (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1) (hx : ¬ 2 * inst.N ^ 2 < 2 ^ 4096)
    (hq : (ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048).x) :
    (afCutCoherentHybridLK P t (ofTreeShaved P t) σ p a flag inst Reference.m2048 hq).peakQubitsFor
        (ofTreeShaved P t).policy.negation
        (coherentLiveAtL (ofTreeShaved P t) inst Reference.m2048 ∪
          regQubitSet (cutRunL (ofTreeShaved P t) σ p inst Reference.m2048).lay.cat) =
      stmtQ .treeCutCoh f p.W + 1 := by
  rw [cutCoh_of P t (ofTreeShaved P t) σ plain f p inst a flag (tree_cut_coherent_kick_peak P t a flag) hP hσ hW4
    hW64 hN hodd hq, hybCohRHS_4096 .treeCutCoh rfl f p.W inst hN hx]

theorem treeFlagCoh_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (_board : String)
    (σ : KScopes) (plain : Bool) (k : FullKick) (f : Form) (hσ : stmtForm P .hybrid plain σ = some f)
    (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64) (hQ : stmtQ .treeFlagCoh f k.p.W = k.Q)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1)
    (hx : Reference.referenceXWidth inst = rounds)
    (hq : (ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048).x) :
    (afFlagCoherentHybridLK P t (ofTreeShaved P t) σ k.p inst Reference.m2048 hq).peakQubitsFor
        (ofTreeShaved P t).policy.negation
        (coherentLiveAtL (ofTreeShaved P t) inst Reference.m2048 ∪
          regQubitSet (cutRunL (ofTreeShaved P t) σ k.p inst Reference.m2048).lay.cat) = k.Q := by
  rw [flagCoh_of P t (ofTreeShaved P t) σ plain f k.p inst (tree_flag_coherent_kick_peak P t) hP hσ hW4 hW64 hN
    hodd hq, hybCohRHS .treeFlagCoh rfl f k.p.W inst hx, hQ]

theorem treeFlagCoh_label_4096 (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (σ : KScopes)
    (plain : Bool) (f : Form) (hσ : stmtForm P .hybrid plain σ = some f) (p : KParams) (hW4 : 4 ≤ p.W)
    (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (hodd : inst.N % 2 = 1)
    (hx : ¬ 2 * inst.N ^ 2 < 2 ^ 4096)
    (hq : (ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048).x) :
    (afFlagCoherentHybridLK P t (ofTreeShaved P t) σ p inst Reference.m2048 hq).peakQubitsFor
        (ofTreeShaved P t).policy.negation
        (coherentLiveAtL (ofTreeShaved P t) inst Reference.m2048 ∪
          regQubitSet (cutRunL (ofTreeShaved P t) σ p inst Reference.m2048).lay.cat) =
      stmtQ .treeFlagCoh f p.W + 1 := by
  rw [flagCoh_of P t (ofTreeShaved P t) σ plain f p inst (tree_flag_coherent_kick_peak P t) hP hσ hW4 hW64 hN hodd
    hq, hybCohRHS_4096 .treeFlagCoh rfl f p.W inst hN hx]

/-! ## Partial and mixed maps on the plain measured hybrid (K2_20f policy, D1tree tree) -/

theorem hybPartialHigh_eq (σ : KScopes) (car : ℕ) : hybPartialHigh σ car = SF17p.k2hE σ car := by
  simp [hybPartialHigh, hybSlotK, hybRootK, SF17p.k2hE, SF17p.k2hsK, SF17p.k2hrK]

theorem noB3_of (σ : KScopes) (h : (KScope.all.all fun s => σ s != some .b3) = true) :
    ∀ s g, σ s = some g → g ≠ .b3 := by
  intro s g hs hg
  subst hg
  simp only [List.all_eq_true] at h
  have := h s (by cases s <;> simp [KScope.all])
  simp [hs] at this

theorem kicked_of (σ : KScopes) (h : (KScope.all.any fun s => (σ s).isSome) = true) :
    ∃ s f, σ s = some f := by
  simp only [List.any_eq_true] at h
  obtain ⟨s, -, hs⟩ := h
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨s, f, hf⟩

/-- **The printed policy hybrid partial bounds are `SF17p.hybrid_measured_mixed`'s** at the run's layout. -/
theorem hybPartial_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (h3 : (KScope.all.all fun s => σ s != some .b3) = true) (hk : (KScope.all.any fun s => (σ s).isSome) = true)
    (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    4399 + layoutCat σ p.W + hybPartialLow σ (layoutCar σ p.W) ≤
        MLowGate.peakQubitsFor P.negation (afMeasuredHybridK P σ p inst Reference.m2048)
          (measuredBaseK P inst Reference.m2048 ∪ regQubitSet (hybridRun P σ p inst Reference.m2048).lay.cat) ∧
      MLowGate.peakQubitsFor P.negation (afMeasuredHybridK P σ p inst Reference.m2048)
          (measuredBaseK P inst Reference.m2048 ∪ regQubitSet (hybridRun P σ p inst Reference.m2048).lay.cat) ≤
        4399 + layoutCat σ p.W + hybPartialHigh σ (layoutCar σ p.W) := by
  obtain ⟨s0, f0, hs0⟩ := kicked_of σ hk
  have h := SF17p.hybrid_measured_mixed P hP σ p s0 f0 hs0 (noB3_of σ h3) hW4 hW64 inst hN
  have e1 : regSize (hybridRun P σ p inst Reference.m2048).lay.cat = layoutCat σ p.W := by
    unfold hybridRun KickBoards.runLayout layoutCat KLayout.above; exact regSize_interval _ _
  have e2 : (hybridRun P σ p inst Reference.m2048).lay.car.width = layoutCar σ p.W := by
    unfold hybridRun KickBoards.runLayout layoutCar KLayout.above; exact regSize_interval _ _
  dsimp only at h
  rw [e1, e2] at h
  rw [hybPartialHigh_eq]
  exact h

/-- **The printed tree hybrid partial bounds are `SF17p.tree_hybrid_measured_mixed`'s** at the run's layout. -/
theorem treeHybPartial_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (σ : KScopes)
    (p : KParams) (h3 : (KScope.all.all fun s => σ s != some .b3) = true)
    (hk : (KScope.all.any fun s => (σ s).isSome) = true)
    (hW4 : 4 ≤ p.W) (hW64 : p.W ≤ 64) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    4399 + layoutCat σ p.W + hybPartialLow σ (layoutCar σ p.W) ≤
        MLowGate.peakQubitsFor P.negation (afTreeMeasuredHybridK P t σ p inst Reference.m2048)
          (measuredBaseKTree P t inst Reference.m2048 ∪ regQubitSet (treeHybridRun P t σ p inst Reference.m2048).lay.cat) ∧
      MLowGate.peakQubitsFor P.negation (afTreeMeasuredHybridK P t σ p inst Reference.m2048)
          (measuredBaseKTree P t inst Reference.m2048 ∪ regQubitSet (treeHybridRun P t σ p inst Reference.m2048).lay.cat) ≤
        4399 + layoutCat σ p.W + hybPartialHigh σ (layoutCar σ p.W) := by
  obtain ⟨s0, f0, hs0⟩ := kicked_of σ hk
  have h := SF17p.tree_hybrid_measured_mixed t P hP σ p s0 f0 hs0 (noB3_of σ h3) hW4 hW64 inst hN
  have e1 : regSize (treeHybridRun P t σ p inst Reference.m2048).lay.cat = layoutCat σ p.W := by
    unfold treeHybridRun KickBoards.runLayout layoutCat KLayout.above; exact regSize_interval _ _
  have e2 : (treeHybridRun P t σ p inst Reference.m2048).lay.car.width = layoutCar σ p.W := by
    unfold treeHybridRun KickBoards.runLayout layoutCar KLayout.above; exact regSize_interval _ _
  dsimp only at h
  rw [e1, e2] at h
  rw [hybPartialHigh_eq]
  exact h

/-- The printer's cell scope maps are K2's (`KickBoardK2HybCells`, `KickBoardK2HybMixedCells`, the tree's reuse). -/
theorem hybCells_σ : σK3 = SF17p.k2σK3 ∧ σK2 = SF17p.k2σK2 ∧ σF8 = SF17p.k2σF8 ∧ σHMx = SF17p.k2σHMx :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem sameScopes_eq {σ τ : KScopes} (h : sameScopes σ τ = true) : σ = τ := by
  funext s
  simp only [sameScopes, List.all_eq_true] at h
  have := h s (by cases s <;> simp [KScope.all])
  simpa using this

/-- **A covered printed policy comparator-only cut choice**: the printed circuit at the printed `W, g` and the effective
record `a` peaks at most at the printed `Q` (`cutCmpCovered`'s conditions). -/
theorem cutCmp_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (σ : KScopes) (hσ : sameScopes σ σK3 = true)
    (k : FullKick) (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64) (hQ : k.Q = 4399 + k.p.W + (k.p.W - 2))
    (a : _root_.Shor.HybridApproxCT) (flag : Bool) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    (afCutMeasuredHybridLK P .bands (ofPolicyShaved P) σ k.p a flag inst Reference.m2048).peakQubitsFor P.negation
        (measuredBaseAtL (ofPolicyShaved P) inst Reference.m2048 ∪
          regQubitSet (cutRunL (ofPolicyShaved P) σ k.p inst Reference.m2048).lay.cat) ≤ k.Q := by
  rw [sameScopes_eq hσ, hQ]
  exact SF17h.cut_comparator_peak_le P hP k.p hW4 hW64 a flag inst hN

theorem treeCutCmp_printed (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (σ : KScopes)
    (hσ : sameScopes σ σK3 = true) (k : FullKick) (hW4 : 4 ≤ k.p.W) (hW64 : k.p.W ≤ 64)
    (hQ : k.Q = 4399 + k.p.W + (k.p.W - 2)) (a : _root_.Shor.HybridApproxCT) (flag : Bool)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    (afCutMeasuredHybridLK P t (ofTreeShaved P t) σ k.p a flag inst Reference.m2048).peakQubitsFor P.negation
        (measuredBaseAtL (ofTreeShaved P t) inst Reference.m2048 ∪
          regQubitSet (cutRunL (ofTreeShaved P t) σ k.p inst Reference.m2048).lay.cat) ≤ k.Q := by
  rw [sameScopes_eq hσ, hQ]
  exact SF17h.tree_cut_comparator_peak_le P t hP k.p hW4 hW64 a flag inst hN

end KickBoardQ
end AF
end Shor
