import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMulAFLProofs
import ForShor.Lowering.Tree.WidthPeak

/-!
# The J5 full board's qubit statements at every policy (board convention, and the strict count)

P-AF7b proves the J5 peaks at the reference lowerer only (`coherentTarget2048`, `semiclassical2048` at
`afLowerer2048 = ofPolicyShaved AfPp2048`, through the kernel-decided `afPeak_recursion_2048`). In
`ForShor.Lowering.Tree.WidthPeak` the recursion is evaluated **by hand for every lowerer and every
supported width `n` (`128 ≤ n ≤ 16384`)**: with every phase-product site and QFT walked at `0`,
the order-finding recursion is the Step-3 comparator's `step3Peak` (`orderFindingPeakLAF_zeroWalk`).
The 2048-bit statements below are corollaries of `peak_universal`, `peak_universal_oneQubit`,
`peak_semiclassical_universal` and `peak_semiclassical_universal_oneQubit` at `n = 2048`:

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

/-- **The coherent J5 board, every admissible policy** (P-AF7b's `Reference2048PeakAFIs` form): at every
2048-bit instance the J5 circuit peaks at `xW + 8795 + step3Peak P.negation 4398`. -/
theorem j5CoherentPeak2048 (P : ShorLoweringPolicy) (hP : P.Admissible) :
    Reference2048PeakAFIs (ofPolicyShaved P) 1 (step3Peak P.negation 4398) := by
  rw [← ForShor.Lowering.Tree.scratchW_2048]
  exact ForShor.Lowering.Tree.peak_universal (n := 2048) (by decide) P hP

/-- **12,893** for every admissible policy with the one-qubit negation (the shipped default). -/
theorem j5CoherentPeak2048_oneQubit (P : ShorLoweringPolicy) (hP : P.Admissible)
    (hneg : P.negation = .oneQubit) : Reference2048PeakAFIs (ofPolicyShaved P) 1 3 :=
  ForShor.Lowering.Tree.peak_universal_oneQubit (n := 2048) (by decide) P hP hneg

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
  have h := ForShor.Lowering.Tree.peak_semiclassical_universal (n := 2048) (by decide) P hP
    a N c m y work scratch flag hw hs4 hws hlay hy
    (hwk.trans ForShor.Lowering.Tree.workW_2048.symm)
    (hsc.trans ForShor.Lowering.Tree.scratchW_2048.symm) hm
  rwa [ForShor.Lowering.Tree.scratchW_2048] at h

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
        (ofPolicyShaved P).policy.negation (orderFindingBaseSetSC c y work scratch flag) = 8799 :=
  ForShor.Lowering.Tree.peak_semiclassical_universal_oneQubit (n := 2048) (by decide) P hP hneg
    a N c m y work scratch flag hw hs4 hws hlay hy
    (hwk.trans ForShor.Lowering.Tree.workW_2048.symm)
    (hsc.trans ForShor.Lowering.Tree.scratchW_2048.symm) hm

/-- The strict qubit count of a board figure: one clean qubit more, for a 4-T in-place Toffoli (the
convention the PP and PTP boards publish beside the board count). -/
def strictQubits (q : ℕ) : ℕ := q + 1

theorem strictQubits_j5 : strictQubits (4095 + 8795 + 3) = 12894 ∧ strictQubits (8796 + 3) = 8800 :=
  ⟨rfl, rfl⟩

end ReferenceAF
end PhaseProductLowerer
end Shor
