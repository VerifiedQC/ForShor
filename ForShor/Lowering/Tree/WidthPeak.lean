import ForShor.Lowering.Tree.Width
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMulAFLProofs
import ForShor.ShorVerification.Implementation.Lowerer.AFTreeClosed

/-!
# Order-finding peak for every supported width

For every width `n` in `inRange` (`128 ≤ n ≤ 16384`), every `n`-bit modulus `N` (`IsNBit n N`), and
every admissible policy `P` (and tree `t`), the ancilla-free reference order-finding circuit
lowered through `ofPolicyShaved P` or `ofTreeShaved P t` at `geometryLevel n = Reference.m2048`
peaks at:

* **coherent readout** (`peak_universal`, `peak_universal_tree`):
  `referenceXWidth inst + ((n + 1) + workW n + scratchW n + 1) + step3Peak P.negation (scratchW n)`
  (`= referenceXWidth inst + (4n + 603) + step3Peak P.negation (2n + 302)`), which holds for both
  disjuncts `referenceXWidth inst ∈ {2n - 1, 2n}` and specializes at `n = 2048` to
  `referenceXWidth inst + 8795 + step3Peak P.negation 4398`;
* **semiclassical readout** (`peak_semiclassical_universal`, `peak_semiclassical_universal_tree`):
  `(4n + 604) + step3Peak P.negation (scratchW n)`, which specializes at `n = 2048` to
  `8796 + step3Peak P.negation 4398` (`8799` for `.oneQubit`).

The 2048-bit theorems `j5CoherentPeak2048`, `j5CoherentPeak2048_oneQubit`,
`j5SemiclassicalPeak2048`, `j5SemiclassicalPeak2048_oneQubit` (`AFReferenceBoard.lean`) and their
tree counterparts (`ShaveJ5Tree.lean`) are one-line corollaries at `n = 2048`.
-/

namespace Shor

open QubitCount

namespace PhaseProductLowerer
namespace ReferenceAF

/-- With no extra qubits per product, a QFT's recursion peaks at `2` (the two twiddle-product
extensions), and at `0` below two qubits. -/
theorem qftPeakOf_zeroWalk_le (n : ℕ) : Rec.qftPeakOf AF.zeroWalk n ≤ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [Rec.qftPeakOf]
    | 1, _ => simp [Rec.qftPeakOf]
    | n + 2, ih =>
      have h1 := ih ((n + 2) / 2) (by omega)
      have h2 := ih (n + 2 - (n + 2) / 2) (by omega)
      simp only [Rec.qftPeakOf, AF.zeroWalk, max_le_iff]
      omega

/-- The Step-3 comparator's peak is at least `3`. -/
theorem three_le_step3Peak (m : NegationMethod) (sW : ℕ) : 3 ≤ step3Peak m sW := by
  unfold step3Peak; omega

/-- **One multiplication with every site and QFT walked at `0`** peaks at the Step-3 comparator. -/
theorem modMulPeakWithLAF_zeroWalk (L : PhaseProductLowerer) (dW wW sW : ℕ) :
    Rec.modMulPeakWithLAF L AF.zeroWalk dW wW sW = step3Peak L.policy.negation sW := by
  have h1 := qftPeakOf_zeroWalk_le wW
  have h2 := qftPeakOf_zeroWalk_le (dW + 1)
  have h3 := qftPeakOf_zeroWalk_le sW
  have h4 := three_le_step3Peak L.policy.negation sW
  simp only [Rec.modMulPeakWithLAF, Rec.modMulPhasePeaksWithLAF, List.foldr_cons, List.foldr_nil]
  simp only [max_def]
  split_ifs <;> omega

/-- **The order-finding recursion** with every site and QFT walked at `0` is the Step-3 comparator's
peak, at every positive exponent width. -/
theorem orderFindingPeakLAF_zeroWalk (L : PhaseProductLowerer) {xW : ℕ} (hx : 0 < xW) (dW wW sW : ℕ) :
    Rec.orderFindingPeakLAF L AF.zeroWalk xW dW wW sW = step3Peak L.policy.negation sW := by
  have h1 := qftPeakOf_zeroWalk_le xW
  have h4 := three_le_step3Peak L.policy.negation sW
  simp only [Rec.orderFindingPeakLAF, ite_eq_left hx, modMulPeakWithLAF_zeroWalk]
  simp only [max_def]
  split_ifs <;> omega

end ReferenceAF
end PhaseProductLowerer
end Shor

namespace ForShor.Lowering.Tree

open Shor Shor.QubitCount Shor.PhaseProductLowerer Shor.PhaseProductLowerer.ReferenceAF

/-- Work register width at modulus bit width `n` under `geometryLevel n` (`n + 299`). -/
def workW (n : ℕ) : ℕ :=
  n + Reference.algorithm1ExtraBitsNat (geometryLevel n)

/-- Scratch comparator width at modulus bit width `n` under `geometryLevel n` (`2n + 3 + 299`). -/
def scratchW (n : ℕ) : ℕ :=
  2 * n + 3 + Reference.algorithm1ExtraBitsNat (geometryLevel n)

/-- Non-exponent base register count `(n + 1) + workW n + scratchW n + 1` (`4n + 603`, `8795` at `2048`). -/
def baseRegsW (n : ℕ) : ℕ :=
  (n + 1) + workW n + scratchW n + 1

theorem workW_eq (n : ℕ) : workW n = n + 299 := by
  rw [workW, algorithm1ExtraBitsNat_geometryLevel]

theorem scratchW_eq (n : ℕ) : scratchW n = 2 * n + 302 := by
  rw [scratchW, algorithm1ExtraBitsNat_geometryLevel]

theorem baseRegsW_eq (n : ℕ) : baseRegsW n = 4 * n + 603 := by
  rw [baseRegsW, workW_eq, scratchW_eq]
  omega

theorem workW_2048 : workW 2048 = 2347 := by
  rw [workW_eq]

theorem scratchW_2048 : scratchW 2048 = 4398 := by
  rw [scratchW_eq]

theorem baseRegsW_2048 : baseRegsW 2048 = 8795 := by
  rw [baseRegsW_eq]

/-- Coherent AF reference peak at any width `n` in `inRange`, for any lowerer whose products walk
at `0`. Holds for both disjuncts `referenceXWidth inst ∈ {2n - 1, 2n}`. -/
theorem peak_universal_of_zeroWalk {n : ℕ} (hn : inRange n) (L : PhaseProductLowerer)
    (hw : PlanWalk L AF.zeroWalk) (hcw : CPlanWalk L AF.zeroWalk) (hP : L.policy.Admissible) :
    ReferencePeakAFIsN n L 1 (step3Peak L.policy.negation (scratchW n)) := by
  intro inst hN h
  have key := referencePeakAF L 1 hw hcw hP inst Reference.m2048 h
  obtain ⟨hd, hw_eq, hs, hx⟩ := width_geometry_universal hn hN
  have hx0 : 0 < Reference.referenceXWidth inst := by
    have := hn.1
    rcases hx with hx | hx <;> omega
  have hwork : Reference.referenceWorkWidth inst Reference.m2048 = n + 299 := by
    rw [← geometryLevel_eq n, hw_eq, algorithm1ExtraBitsNat_geometryLevel]
  have hscratch : Reference.referenceScratchWidth inst Reference.m2048 = scratchW n := by
    rw [← geometryLevel_eq n, hs, scratchW]
  have hscratch_val : scratchW n = 2 * n + 302 := scratchW_eq n
  rw [key, hd, hwork, hscratch, orderFindingPeakLAF_zeroWalk _ hx0]
  omega

/-- **Universal coherent J5 peak (`ofPolicyShaved P`)**: for every `n` in `inRange` and every
admissible policy `P`, the coherent AF circuit peaks at
`referenceXWidth inst + (4n + 603) + step3Peak P.negation (scratchW n)`. -/
theorem peak_universal {n : ℕ} (hn : inRange n) (P : ShorLoweringPolicy) (hP : P.Admissible) :
    ReferencePeakAFIsN n (ofPolicyShaved P) 1 (step3Peak P.negation (scratchW n)) :=
  peak_universal_of_zeroWalk hn (ofPolicyShaved P)
    (AF.ofPolicyShavedOf_walk _ _ _).1 (AF.ofPolicyShavedOf_walk _ _ _).2 hP

/-- **Universal coherent J5 peak under `.oneQubit` negation (`ofPolicyShaved P`)**: extra peak is `3`. -/
theorem peak_universal_oneQubit {n : ℕ} (hn : inRange n) (P : ShorLoweringPolicy)
    (hP : P.Admissible) (hneg : P.negation = .oneQubit) :
    ReferencePeakAFIsN n (ofPolicyShaved P) 1 3 := by
  have h := peak_universal hn P hP
  rwa [hneg] at h

/-- **Universal semiclassical J5 peak (`ofPolicyShaved P`)**: for every `n` in `inRange` and every
admissible policy `P`, the semiclassical AF circuit peaks at
`(4n + 604) + step3Peak P.negation (scratchW n)` (`8796 + step3Peak P.negation 4398` at `n = 2048`). -/
theorem peak_semiclassical_universal {n : ℕ} (_hn : inRange n) (P : ShorLoweringPolicy)
    (hP : P.Admissible) (a N c m : ℕ) (y work scratch : ExtReg) (flag : ℕ)
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK (ofPolicyShaved P)
      (mapUnitary (AF.fullBoardAF 1) (orderFindingSemiclassical a N c m y work scratch flag hw hs4)))
    (hlay : SemiclassicalLayout c y work scratch flag)
    (hy : y.width = n) (hwk : work.width = workW n) (hsc : scratch.width = scratchW n) (hm : 0 < m) :
    ((ofPolicyShaved P).lowerM (mapUnitary (AF.fullBoardAF 1)
        (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) hws).peakQubitsFor
        (ofPolicyShaved P).policy.negation (orderFindingBaseSetSC c y work scratch flag) =
      (4 * n + 604) + step3Peak P.negation (scratchW n) := by
  have key := semiclassicalPeakAF (ofPolicyShaved P) 1 (AF.ofPolicyShavedOf_walk _ _ _).1
    (AF.ofPolicyShavedOf_walk _ _ _).2 hP a N c m y work scratch flag hw hs4 hws hlay
  rw [key, Readout.orderFindingBaseSetSC_card hw hs4 hlay, ite_eq_right (by omega), hy, hwk, hsc,
    modMulPeakWithLAF_zeroWalk]
  have hw_val := workW_eq n
  have hs_val := scratchW_eq n
  change 1 + (n + 1) + workW n + scratchW n + 1 + step3Peak P.negation (scratchW n) = _
  omega

/-- **Universal semiclassical J5 peak under `.oneQubit` negation**: `(4n + 604) + 3` (`8799` at `2048`). -/
theorem peak_semiclassical_universal_oneQubit {n : ℕ} (hn : inRange n) (P : ShorLoweringPolicy)
    (hP : P.Admissible) (hneg : P.negation = .oneQubit) (a N c m : ℕ) (y work scratch : ExtReg)
    (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK (ofPolicyShaved P)
      (mapUnitary (AF.fullBoardAF 1) (orderFindingSemiclassical a N c m y work scratch flag hw hs4)))
    (hlay : SemiclassicalLayout c y work scratch flag)
    (hy : y.width = n) (hwk : work.width = workW n) (hsc : scratch.width = scratchW n) (hm : 0 < m) :
    ((ofPolicyShaved P).lowerM (mapUnitary (AF.fullBoardAF 1)
        (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) hws).peakQubitsFor
        (ofPolicyShaved P).policy.negation (orderFindingBaseSetSC c y work scratch flag) =
      4 * n + 607 := by
  rw [peak_semiclassical_universal hn P hP a N c m y work scratch flag hw hs4 hws hlay hy hwk hsc hm,
    hneg]
  rfl

/-- **Universal coherent J5 peak through the tree lowerer (`ofTreeShaved P t`)**. -/
theorem peak_universal_tree {n : ℕ} (hn : inRange n) (P : ShorLoweringPolicy)
    (t : ShorLoweringTree) (hP : P.Admissible) :
    ReferencePeakAFIsN n (ofTreeShaved P t) 1 (step3Peak P.negation (scratchW n)) :=
  peak_universal_of_zeroWalk hn (ofTreeShaved P t)
    (ofTreeShavedFacts P t).peak.walk (ofTreeShavedFacts P t).peak.cwalk hP

/-- **Universal coherent J5 peak through the tree lowerer under `.oneQubit` negation**. -/
theorem peak_universal_tree_oneQubit {n : ℕ} (hn : inRange n) (P : ShorLoweringPolicy)
    (t : ShorLoweringTree) (hP : P.Admissible) (hneg : P.negation = .oneQubit) :
    ReferencePeakAFIsN n (ofTreeShaved P t) 1 3 := by
  have h := peak_universal_tree hn P t hP
  rwa [hneg] at h

/-- **Universal semiclassical J5 peak through the tree lowerer (`ofTreeShaved P t`)**. -/
theorem peak_semiclassical_universal_tree {n : ℕ} (_hn : inRange n) (P : ShorLoweringPolicy)
    (t : ShorLoweringTree) (hP : P.Admissible) (a N c m : ℕ) (y work scratch : ExtReg) (flag : ℕ)
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK (ofTreeShaved P t)
      (mapUnitary (AF.fullBoardAF 1) (orderFindingSemiclassical a N c m y work scratch flag hw hs4)))
    (hlay : SemiclassicalLayout c y work scratch flag)
    (hy : y.width = n) (hwk : work.width = workW n) (hsc : scratch.width = scratchW n) (hm : 0 < m) :
    ((ofTreeShaved P t).lowerM (mapUnitary (AF.fullBoardAF 1)
        (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) hws).peakQubitsFor
        (ofTreeShaved P t).policy.negation (orderFindingBaseSetSC c y work scratch flag) =
      (4 * n + 604) + step3Peak P.negation (scratchW n) := by
  have key := semiclassicalPeakAF (ofTreeShaved P t) 1 (ofTreeShavedFacts P t).peak.walk
    (ofTreeShavedFacts P t).peak.cwalk hP a N c m y work scratch flag hw hs4 hws hlay
  rw [key, Readout.orderFindingBaseSetSC_card hw hs4 hlay, ite_eq_right (by omega), hy, hwk, hsc,
    modMulPeakWithLAF_zeroWalk]
  have hw_val := workW_eq n
  have hs_val := scratchW_eq n
  change 1 + (n + 1) + workW n + scratchW n + 1 + step3Peak P.negation (scratchW n) = _
  omega

end ForShor.Lowering.Tree
