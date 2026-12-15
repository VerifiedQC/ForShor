import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMulAFLProofs

/-!
# The J5 full board's qubit statements at every policy (board convention, and the strict count)

P-AF7b proves the J5 peaks at the reference lowerer only (`coherentTarget2048`, `semiclassical2048` at
`afLowerer2048 = ofPolicyShaved AfPp2048`, through the kernel-decided `afPeak_recursion_2048`). Here the
recursion is evaluated **by hand for every lowerer**: with every phase-product site and QFT walked at `0`,
the order-finding recursion is the Step-3 comparator's `step3Peak` (`orderFindingPeakLAF_zeroWalk`). So,
for every admissible policy `P`:

* `j5CoherentPeak2048 P`: the coherent J5 circuit (`circuitOf`) peaks at
  `xW + 8795 + step3Peak P.negation 4398` at every 2048-bit instance (P-AF7b's form);
  **12,893** at `xW = 4095` when `P.negation = .oneQubit` (`j5CoherentPeak2048_oneQubit`);
* `j5SemiclassicalPeak2048 P`: the semiclassical J5 circuit peaks at `8796 + step3Peak P.negation 4398`;
  **8,799** at `.oneQubit`.

Both are the **board convention**: a Toffoli takes no extra qubit (`peakQubitsFor`). The **strict** count
adds one clean qubit for a 4-T in-place Toffoli (`strictQubits`: 12,894 and 8,800), as on the PP and PTP
boards. No 2048-wide kernel evaluation is used.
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

/-- **The coherent J5 board, every admissible policy** (P-AF7b's `Reference2048PeakAFIs` form): at every
2048-bit instance the J5 circuit peaks at `xW + 8795 + step3Peak P.negation 4398`. -/
theorem j5CoherentPeak2048 (P : ShorLoweringPolicy) (hP : P.Admissible) :
    Reference2048PeakAFIs (ofPolicyShaved P) 1 (step3Peak P.negation 4398) := by
  intro inst hN h
  have key := referencePeakAF (ofPolicyShaved P) 1 (AF.ofPolicyShavedOf_walk _ _ _).1
    (AF.ofPolicyShavedOf_walk _ _ _).2 hP inst Reference.m2048 h
  obtain ⟨hd, hw, hs, hx⟩ := reference_widths_2048 hN
  have hx0 : 0 < Reference.referenceXWidth inst := by rcases hx with hx | hx <;> omega
  rw [key, hd, hw, hs, orderFindingPeakLAF_zeroWalk _ hx0]
  rfl

/-- **12,893** for every admissible policy with the one-qubit negation (the shipped default). -/
theorem j5CoherentPeak2048_oneQubit (P : ShorLoweringPolicy) (hP : P.Admissible)
    (hneg : P.negation = .oneQubit) : Reference2048PeakAFIs (ofPolicyShaved P) 1 3 := by
  have h := j5CoherentPeak2048 P hP
  rwa [hneg] at h

/-- **The semiclassical J5 board, every admissible policy**: `8796 + step3Peak P.negation 4398`. -/
theorem j5SemiclassicalPeak2048 (P : ShorLoweringPolicy) (hP : P.Admissible) (a N c m : ℕ)
    (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK (ofPolicyShaved P)
      (mapUnitary (AF.fullBoardAF 1) (orderFindingSemiclassical a N c m y work scratch flag hw hs4)))
    (hlay : SemiclassicalLayout c y work scratch flag)
    (hy : y.width = 2048) (hwk : work.width = 2347) (hsc : scratch.width = 4398) (hm : 0 < m) :
    ((ofPolicyShaved P).lowerM (mapUnitary (AF.fullBoardAF 1)
        (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) hws).peakQubitsFor
        (ofPolicyShaved P).policy.negation (orderFindingBaseSetSC c y work scratch flag) =
      8796 + step3Peak P.negation 4398 := by
  have key := semiclassicalPeakAF (ofPolicyShaved P) 1 (AF.ofPolicyShavedOf_walk _ _ _).1
    (AF.ofPolicyShavedOf_walk _ _ _).2 hP a N c m y work scratch flag hw hs4 hws hlay
  rw [key, Readout.orderFindingBaseSetSC_card hw hs4 hlay, ite_eq_right (by omega), hy, hwk, hsc,
    modMulPeakWithLAF_zeroWalk]
  rfl

/-- **8,799** at the one-qubit negation. -/
theorem j5SemiclassicalPeak2048_oneQubit (P : ShorLoweringPolicy) (hP : P.Admissible)
    (hneg : P.negation = .oneQubit) (a N c m : ℕ) (y work scratch : ExtReg) (flag : ℕ)
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK (ofPolicyShaved P)
      (mapUnitary (AF.fullBoardAF 1) (orderFindingSemiclassical a N c m y work scratch flag hw hs4)))
    (hlay : SemiclassicalLayout c y work scratch flag)
    (hy : y.width = 2048) (hwk : work.width = 2347) (hsc : scratch.width = 4398) (hm : 0 < m) :
    ((ofPolicyShaved P).lowerM (mapUnitary (AF.fullBoardAF 1)
        (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) hws).peakQubitsFor
        (ofPolicyShaved P).policy.negation (orderFindingBaseSetSC c y work scratch flag) = 8799 := by
  rw [j5SemiclassicalPeak2048 P hP a N c m y work scratch flag hw hs4 hws hlay hy hwk hsc hm, hneg]
  rfl

/-- The strict qubit count of a board figure: one clean qubit more, for a 4-T in-place Toffoli (the
convention the PP and PTP boards publish beside the board count). -/
def strictQubits (q : ℕ) : ℕ := q + 1

theorem strictQubits_j5 : strictQubits (4095 + 8795 + 3) = 12894 ∧ strictQubits (8796 + 3) = 8800 :=
  ⟨rfl, rfl⟩

end ReferenceAF
end PhaseProductLowerer
end Shor
