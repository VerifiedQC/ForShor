import ForShor.Emit.Reflect.AFKickDoc
import ForShor.ShorVerification.Submission.ShaveRuleCore
import ForShor.ShorVerification.Submission.OptIn

/-!
# Cells: `R:shave-tree-hybrid-kick` (#27k), retired at build 19

The rule is no longer stated by a check (K2's `AF.tree_hybrid_*_kick` certify the tree hybrid's kick forms); these
cells keep its definition honest as the record of what build 18 refused, and check what the printed documents now cite.

* **The rule is the printer's kick test.** On the tree's hybrid, `ShaveRule.shaveTreeHybridKick` refuses exactly the
  declarations whose kick scopes (`AF.KickLower.KScopes.ofDecl`) kick a scope of the hybrid board
  (`KickDoc.fullBoardScopes`, coherent: its scopes include the semiclassical readout's). The grid covers 3 primitives,
  5 leaves and 10 designs, over the (primitive, leaf) pairs `R:leaf-twice` admits (`OptIn.leafTwice`: a non-default
  primitive with a non-default leaf is refused at `.grow` and `.shave` alike, e.g. `adaptiveB3` with a `cma` leaf). The step-4 and scratch-family designs are not hybrid scopes; the scratch-family ones are refused at `.grow`
  beside the hybrid (`R:cmp-scratch-family`; `R:cmp-catalytic-step` is discharged), and the rule refuses both, for safety.
* **What stays open.** The plain tree hybrid, the tree's kick forms without the hybrid, `adaptiveB3`, and `.grow`.
  The retired rule kept `adaptiveB3` plain (`ShaveRule.kickDeclared` does not count it), so the grid's equivalence is
  stated for the other primitives; the lowering now kicks the hybrid run under `adaptiveB3` in AF-B3
  (`KScopes.ofDecl_b3_full`), checked separately below.
* **The text** is subs's, word for word (`FROM_SUBS_27k.md`).
-/

namespace Shor.Emit.Tests.ShaveTreeHybridKick

open Shor AF KickLower

private def ceil25e5 : ErrorCeiling := ⟨25, 5, by decide, by decide, by decide⟩

def prims : List PrimitiveSynthesis := [.rossSelinger, .catalyticB2, .adaptiveB3]
def leaves : List PhaseLeaf := [PhaseLeaf.defaultLeaf, .uniform, .cma ceil25e5, .rotations .direct, .signedProduct]
def cat : PhaseBackend := .catalytic ceil25e5 (some 13)
def catF : QftChoice := ⟨.catalytic, .exact⟩
def designs : List FullRunDesign :=
  [{}, { step1 := some cat }, { step2 := some cat }, { step5 := some cat }, { data := some catF }, { work := some catF },
   { comparator := some catF }, { exponent := some catF }, { step1 := some .fallback }, { synthesis := some .direct }]

def printerKicks (p : PrimitiveSynthesis) (l : PhaseLeaf) (d : FullRunDesign) : Bool :=
  (KickDoc.fullBoardScopes "tree-hybrid-coherent").any fun s => (KScopes.ofDecl false p l d s).isSome

#guard prims.all fun p => leaves.all fun l => designs.all fun d => !OptIn.leafTwice p l || p == .adaptiveB3 ||
  ShaveRule.shaveTreeHybridKick .shave .hrsPPHybrid p l d == !printerKicks p l d
-- non-vacuous: both sides occur
#guard (prims.any fun p => leaves.any fun l => designs.any fun d => printerKicks p l d) &&
  (prims.any fun p => leaves.any fun l => designs.any fun d => !printerKicks p l d)
-- not refused: the tree's kick forms without the hybrid, and `.grow`
#guard prims.all fun p => leaves.all fun l => designs.all fun d =>
  ShaveRule.shaveTreeHybridKick .shave .scratch p l d && ShaveRule.shaveTreeHybridKick .grow .hrsPPHybrid p l d
-- the retired rule kept adaptiveB3 plain (it never refused it); the lowering now kicks the hybrid run in AF-B3
#guard ShaveRule.shaveTreeHybridKick .shave .hrsPPHybrid .adaptiveB3 PhaseLeaf.defaultLeaf {}
#guard printerKicks .adaptiveB3 PhaseLeaf.defaultLeaf {} &&
  (KickDoc.fullBoardScopes "tree-hybrid-coherent").any fun s => KScopes.ofDecl false .adaptiveB3 PhaseLeaf.defaultLeaf {} s == some .b3
-- step 4 and the scratch family: not hybrid scopes, refused by the rule anyway
#guard !ShaveRule.shaveTreeHybridKick .shave .hrsPPHybrid .rossSelinger PhaseLeaf.defaultLeaf { step4 := some cat } &&
  !ShaveRule.shaveTreeHybridKick .shave .hrsPPHybrid .rossSelinger PhaseLeaf.defaultLeaf { scratch := some catF }
#guard ShaveRule.treeHybridKickRefusal.startsWith "submittedOverflow := .shave together with submittedComparator := .hrsPPHybrid and a kick form" &&
  ShaveRule.treeHybridKickRefusal.endsWith "Remove the kick form, or remove submittedComparator."

-- build 19: the tree's full boards in kick form cite K2's twins; the hybrid with cuts, flag-carry or the driver is derived
#guard (KickDoc.fullBoardCertificate "tree-hybrid-coherent").1 == "Shor.AF.tree_hybrid_coherent_kick"
#guard (KickDoc.fullBoardCertificate "tree-hybrid-semiclassical").1 == "Shor.AF.tree_hybrid_measured_kick"
#guard (KickDoc.fullBoardCertificate "tree-hybrid-coherent" false).1 == "derived"
#guard (KickDoc.fullBoardCertificate "tree-j5-coherent").1 == "Shor.AF.j5_tree_coherent_kick"
#guard (KickDoc.fullBoardCertificate "tree-j5-semiclassical").1 == "Shor.AF.j5_tree_semiclassical_kick"
#guard (KickDoc.fullBoardCertificate "tree-quotient-semiclassical").1 == "derived"
#guard (KickDoc.fullBoardCertificate "hybrid-coherent").1 == "Shor.AF.hybrid_coherent_kick"

end Shor.Emit.Tests.ShaveTreeHybridKick
