import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardSkel
import ForShor.ShorVerification.Submission.ShaveKickCert

/-!
# The hybrid kick board peaks at 2048: node statements (lane K, P-AF17p)

The two hybrid board peaks (`KickCert.HybridMeasuredKickPeak2048Stmt`, `HybridCoherentKickPeak2048Stmt`) from node
statements, each a `Prop` `X_Stmt`:

* `mid_Stmt`: a kicked middle (`middleK`, an uncontrolled unsigned product) walks `carries` above a live set holding
  its operands and the catalyst.
* `root_Stmt`: a kicked root (`rootK`); controlled, the fresh transient's window adds one.
* `ct_Stmt`: a Cooley-Tukey slot over a kicked middle (`scaledCT (middleK …)`) walks at most `carries` above.
* `hybCoreM_Stmt`: one round's kick-form core (`afCoreAtK`, reference control) from the measured base plus the
  catalyst: returns it, peaks `carries + 1` above it, and reaches that.
* `hybCoreC_Stmt`: the same from the coherent live set plus the catalyst, every exponent qubit as control (upper
  bound; the coherent peak is reached at the exponent QFT).

The assemblies (`HybridMeasuredKickPeak2048Stmt P`, `HybridCoherentKickPeak2048Stmt P` from these and
`SF17p.qft_Stmt`) are package claims stated with those workbench `Prop`s as hypotheses.
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid
open Shor.AF.Quotient.PQ5 (sf_LW)

/-- **mid.** A kicked middle (any tree `t`, lowerer `Lw`; scope `s` in form `f`, gadgets) from a live set holding its
operands and the catalyst, the carries outside: well formed, returns `L`, peaks at most `carries` above it. -/
abbrev mid_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_ : P.Admissible) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun)
    (s : KScope) (f : Form), k.σ s = some f → k.mode = .gadget → f ≠ .b3 → LayoutFits f k.p k.lay →
    ∀ (x z : Reg) (θ : Angle) (L : Finset ℕ), regQubitSet x ⊆ L → regQubitSet z ⊆ L →
      regQubitSet k.lay.cat ⊆ L → _root_.Disjoint L (regQubitSet k.lay.car) → B2uWidthsOK f x.width z.width →
        sf_LW P.negation (middleK P t Lw k s x z θ) L k.lay.car.width

/-- **root.** A kicked root with a fresh transient (outside the live set and the carries): well formed, returns `L`,
peaks at most `carries` above it, one more when controlled (the transient's window). -/
abbrev root_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_ : P.Admissible) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun)
    (s : KScope) (f : Form), k.σ s = some f → k.mode = .gadget → f ≠ .b3 → LayoutFits f k.p k.lay →
    k.lay.tFresh = true →
    ∀ (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (L : Finset ℕ), regQubitSet x ⊆ L → regQubitSet z ⊆ L →
      (∀ c, ctrl = some c → c ∈ L) → k.lay.t ∉ L → regQubitSet k.lay.cat ⊆ L →
      _root_.Disjoint (L ∪ {k.lay.t}) (regQubitSet k.lay.car) → B2uWidthsOK f x.width z.width →
        sf_LW P.negation (rootK P t Lw k s ctrl phi x z) L (k.lay.car.width + if ctrl.isSome then 1 else 0)

/-- **ct.** A Cooley-Tukey slot over a kicked middle, on a live register: well formed, returns `L`, peaks at most
`carries` above it. -/
abbrev ct_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_ : P.Admissible) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun)
    (s : KScope) (f : Form), k.σ s = some f → k.mode = .gadget → f ≠ .b3 → LayoutFits f k.p k.lay →
    ∀ (a : ℤ) (r : Reg) (L : Finset ℕ), regQubitSet r ⊆ L → regQubitSet k.lay.cat ⊆ L →
      _root_.Disjoint L (regQubitSet k.lay.car) → r.width < bigMstar →
        sf_LW P.negation (scaledCT (middleK P t Lw k s) a r) L k.lay.car.width

/-- **hybCoreM.** One round of the measured hybrid in kick form (every scope in the form `f`, 2048-bit, any
multiplier coprime to `N`, the reference control), from the measured base plus the run's catalyst: returns it, peaks
`carries + 1` above it, and reaches that. -/
abbrev hybCoreM_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (f : Form), (∀ s, σ s = some f) → f ≠ .b3 → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    ∀ c : ℕ, Nat.Coprime c inst.N →
      let ctrl := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048
      let L0 := measuredBaseK P inst Reference.m2048 ∪ regQubitSet (hybridRun P σ p inst Reference.m2048).lay.cat
      kW P.negation (afCoreAtK P σ p inst Reference.m2048 c ctrl) L0 L0
          (L0.card + ((hybridRun P σ p inst Reference.m2048).lay.car.width + 1)) ∧
        L0.card + ((hybridRun P σ p inst Reference.m2048).lay.car.width + 1) ≤
          peak (scratchFor P.negation) (afCoreAtK P σ p inst Reference.m2048 c ctrl) true L0

/-- **hybCoreC.** One coherent step (every exponent qubit as control, any multiplier coprime to `N`) from the coherent
live set plus the run's catalyst: returns it and peaks at most `carries + 1` above it. -/
abbrev hybCoreC_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams) (f : Form), (∀ s, σ s = some f) → f ≠ .b3 → 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    ∀ (c : ℕ), Nat.Coprime c inst.N →
    ∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048).x.active.qubits,
      let L0 := IR.HRSHybrid.ShaveCert.coherentLiveAt P inst Reference.m2048 ∪
        regQubitSet (hybridRun P σ p inst Reference.m2048).lay.cat
      kW P.negation (afCoreAtK P σ p inst Reference.m2048 c q) L0 L0
        (L0.card + ((hybridRun P σ p inst Reference.m2048).lay.car.width + 1))

/-- The hybrid board-peak nodes. -/
structure HybPeakNodes : Prop where
  mid : mid_Stmt
  root : root_Stmt
  ct : ct_Stmt
  coreM : hybCoreM_Stmt
  coreC : hybCoreC_Stmt

end Shor.AF.SF17p
