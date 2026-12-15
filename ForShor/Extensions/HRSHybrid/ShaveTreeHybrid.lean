import ForShor.Extensions.HRSHybrid.ShaveCertificate
import ForShor.Extensions.HRSHybrid.ShaveCoherentPeak
import ForShor.ShorVerification.Implementation.Lowerer.AFTreeClosed
import ForShor.ShorVerification.Implementation.AF.Proofs.Hybrid

/-!
# The ancilla-free HRS-PP-hybrid of a tree submission (`ofTreeShaved P t`)

The circuits of `ShaveCertificate.lean` / `ShaveCoherentPeak.lean` with every phase product lowered through the tree
lowerer `ofTreeShaved P t` (`Hybrid.AFProvider.afProvider` takes any lowerer): the core `afTreeCoreAt`, the coherent
`afTreeCoherentHybrid` and the measured `afTreeMeasuredHybrid`, what `forshor_tree_policy_submission` prints for
`.shave` + `.hrsPPHybrid` (`ShaveTreeTemplates.lean`; cells `ShaveTreeTests.lean`).

* **Measured qubits (proved here):** `afTreePeak2048` (4,399), P-AF9's provider walks with the tree lowerer's.
* **Statements:** `AFTreeHybridMeasuredCorrectStmt`, `AFTreeHybridCoherentCorrectStmt` (P-AF13's), and
  `AFTreeHybridCoherentPeak2048Stmt` (P-AF14's, 8,495). Proofs: `Proofs/ShaveTreeCertificate.lean`,
  `Proofs/ShaveTreeCoherentPeak.lean` (P-AF13 / P-AF14 ported to the tree lowerer).
-/

namespace Shor
namespace IR
namespace HRSHybrid
namespace ShaveCert

open Hybrid ArithmeticAQFT Reference QubitCount

/-- The AF core of the printed hybrid at multiplier `c` and control `ctrl` (`ShaveTests.afCore`). -/
def afTreeCoreAt (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m c ctrl : ℕ) : LowGate :=
  let ctx := refContextL (PhaseProductLowerer.ofTreeShaved P t) inst m c ctrl
  if hs : step3Helper ctx ∉ (ctx.data.grow 1).active.qubits ∧ ctx.flag ∉ (ctx.data.grow 1).active.qubits
      ∧ step3Helper ctx ≠ ctx.flag then
    (Hybrid.AFProvider.afProvider (PhaseProductLowerer.ofTreeShaved P t) ctx).coreFor ctx ⟨hs.1, hs.2.1, hs.2.2⟩
  else .id

/-- **The printed coherent AF hybrid**: exponent Hadamards, `initY1`, the AF core per exponent qubit, the
inverse exponent QFT through the lowerer. -/
def afTreeCoherentHybrid (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hq : (PhaseProductLowerer.ofTreeShaved P t).QFTReserveOK
      (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t) inst m).x) :
    LowGate :=
  let Lw := PhaseProductLowerer.ofTreeShaved P t
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  coherentCircuit Lay.x.active Lay.data.active
    (fun e q => afTreeCoreAt P t inst m (inst.a ^ (2 ^ e) % inst.N) q) (LowGate.adj (Lw.lowerQFT Lay.x hq))

/-- **The printed measured AF hybrid**: `initY1`, then `referenceXWidth` rounds on the reference control. -/
def afTreeMeasuredHybrid (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) : MLowGate :=
  let Lw := PhaseProductLowerer.ofTreeShaved P t
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let rounds := referenceXWidth inst
  let ctrl := PhaseProductLowerer.Reference.referenceControl Lw inst m
  measuredCircuit Lay.data.active
    (fun j => afTreeCoreAt P t inst m (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) ctrl) ctrl rounds

/-- **Statement (P-AF13, measured).** The measured AF hybrid meets the reference bound, odd `N`. -/
def AFTreeHybridMeasuredCorrectStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 →
        referenceSuccessProbabilityAt m inst.N ≤
          probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
            (referenceXWidth inst) (ord inst.a inst.N inst.coprime) (2 ^ referenceXWidth inst)
            ((afTreeMeasuredHybrid P t inst m).eval
              (MState.init (Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))))

/-- **Statement (P-AF13, coherent).** The coherent AF hybrid meets the reference bound, odd `N`. -/
def AFTreeHybridCoherentCorrectStmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
      ∀ inst : ShorOrderFindingInstance, inst.N % 2 = 1 →
        ∀ hq : (PhaseProductLowerer.ofTreeShaved P t).QFTReserveOK
          (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t) inst m).x,
        referenceSuccessProbabilityAt m inst.N ≤
          probability_of_success (qs := Model.qs) (evalC := LowerGateClass.evalL (qs := Model.qs)) (T := T)
            (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
            (x := (PhaseProductLowerer.Reference.allocateReferenceLayout
              (PhaseProductLowerer.ofTreeShaved P t) inst m).x.active)
            (r := ord inst.a inst.N inst.coprime)
            (Q := ASize (PhaseProductLowerer.Reference.allocateReferenceLayout
              (PhaseProductLowerer.ofTreeShaved P t) inst m).x.active)
            (C := afTreeCoherentHybrid P t inst m hq)
            (ψ := Model.qs.ket (RegEncoding.zero (Basis := Model.qs.Basis)))

/-- The coherent AF hybrid's live set on the reference layout: the exponent register, data, work, the flag, the
data carry and the Step-4 helper (`coherentLive` of the hybrid). -/
def coherentLiveAtTree (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) : Finset ℕ :=
  let Lw := PhaseProductLowerer.ofTreeShaved P t
  let Lay := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst m
  let ctx := refContextL Lw inst m 1 (Lay.x.active.qubits.headD 0)
  regQubitSet Lay.x.active ∪ regQubitSet Lay.data.active ∪ regQubitSet Lay.work.active ∪
    {Lay.flag, dataTop ctx, step4Helper ctx}

/-- **Statement (P-AF14).** At every odd 2048-bit modulus, the printed coherent AF hybrid returns to its live set and
peaks at `xW + 4,398 + 2` (8,495 at `xW = 4,095`). -/
def AFTreeHybridCoherentPeak2048Stmt (P : ShorLoweringPolicy) (t : ShorLoweringTree) : Prop :=
  P.Admissible →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N → inst.N % 2 = 1 →
      ∀ hq : (PhaseProductLowerer.ofTreeShaved P t).QFTReserveOK
        (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofTreeShaved P t) inst m2048).x,
      (coherentLiveAtTree P t inst m2048).card = referenceXWidth inst + 4398 ∧
        after (afTreeCoherentHybrid P t inst m2048 hq) true (coherentLiveAtTree P t inst m2048) = coherentLiveAtTree P t inst m2048 ∧
        (afTreeCoherentHybrid P t inst m2048 hq).peakQubitsFor (PhaseProductLowerer.ofTreeShaved P t).policy.negation
            (coherentLiveAtTree P t inst m2048) =
          referenceXWidth inst + 4398 + 2

/-- **The measured core's peak through the tree lowerer** (4,399 at the 2048-bit configurations; P-AF9's form). -/
theorem afTreePeak2048 (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible) :
    Hybrid.AFProvider.AFPeak2048Stmt (PhaseProductLowerer.ofTreeShaved P t) := by
  intro η cfg profile hd hw iso
  rw [Hybrid.AFProvider.afPeak_of_walks cfg profile (Hybrid.AFProvider.afProvider_walks _ rfl
    (PhaseProductLowerer.ofTreeShavedFacts P t).peak.walk (PhaseProductLowerer.ofTreeShavedFacts P t).peak.cwalk hP cfg
    profile iso) iso, hd, hw]

end ShaveCert
end HRSHybrid
end IR
end Shor
