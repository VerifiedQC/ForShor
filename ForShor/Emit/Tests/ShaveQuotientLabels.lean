import ForShor.Emit.Reflect.AFKickDoc
import ForShor.Emit.Reflect.AFQuotientBand
import ForShor.Emit.Tests.Common

/-!
# The four other quotient-stream profiles under `.shave` (lane Q, Q-K / Q-B / Q-F; `OTHER_LABELS.md`)

For each of `quotient-catalytic`, `quotient-banded-data-catalytic-work`, `quotient-fallback-data-catalytic-work` and
`quotient-step2-fallback`:
* **Q-K.** The kick scopes the declarations select (`KScopes.ofDecl`) and the quotient board's kick block
  (`fullBoardKickJson "quotient-semiclassical"`): exactly the catalytic families, no `step4` and no `qftScratch`, lowerer
  `quotientSemiclassicalK`. The J5 board's block is unchanged.
* **Q-B.** The banded profiles' `shave_ir` (`quotientBandDoc`, data banded) is well formed, its entry is the quotient
  round, and it prints the banded QFT and the W1 templates but neither of J5's rounds.
* **Q-F.** The fallback profiles' document: the synthesis method is fallback (`synthesisOf`, `scopedMeasured`), which
  adds no qubit (no peak window rotates). The plain board's label is 4,412 (strict 4,413). The kick profiles' label is
  the kick-form circuit's, 4,488 (`Kick.attest`, cells `ShaveQuotientKick.lean`).
-/

namespace Shor.Emit.Tests.ShaveQuotientLabels

open Shor Lean AF

def has (s pat : String) : Bool := (s.splitOn pat).length > 1

def σ (d : FullRunDesign) : KickLower.KScopes := KickLower.KScopes.ofDecl false .rossSelinger .defaultLeaf d

def keys (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.obj m) => m.toList.map (·.1)
  | _ => []

def kickBlock (board : String) (d : FullRunDesign) : Json := KickDoc.fullBoardKickJson board (σ d)

/-! ## Q-K -/

#guard (σ .quotientCatalytic .qftData).isSome && (σ .quotientCatalytic .qftWork).isSome
#guard [KickLower.KScope.step1, .step2, .step4, .step5, .qftScratch, .qftExponent, .qftComparator, .product].all
  fun s => (σ .quotientCatalytic s).isNone
#guard (σ .quotientBandedDataCatalyticWork .qftData).isNone && (σ .quotientBandedDataCatalyticWork .qftWork).isSome
#guard (σ .quotientFallbackDataCatalyticWork .qftData).isNone && (σ .quotientFallbackDataCatalyticWork .qftWork).isSome
#guard (σ .quotientStep2Fallback .qftData).isSome && (σ .quotientStep2Fallback .step2).isNone
#guard (σ .quotientExact).any == false

#guard KickDoc.fullBoardScopes "quotient-semiclassical" == [.step1, .step2, .step5, .qftData, .qftWork]
#guard KickDoc.fullBoardScopes "tree-quotient-semiclassical" == [.step1, .step2, .step5, .qftData, .qftWork]
#guard KickDoc.fullBoardScopes "j5-semiclassical" == [.step1, .step2, .step4, .step5, .qftData, .qftWork, .qftScratch]

#guard keys (kickBlock "quotient-semiclassical" .quotientCatalytic) "forms" == ["qftData", "qftWork"]
#guard keys (kickBlock "quotient-semiclassical" .quotientStep2Fallback) "forms" == ["qftData", "qftWork"]
#guard keys (kickBlock "quotient-semiclassical" .quotientBandedDataCatalyticWork) "forms" == ["qftWork"]
#guard keys (kickBlock "quotient-semiclassical" .quotientFallbackDataCatalyticWork) "forms" == ["qftWork"]
#guard has (kickBlock "quotient-semiclassical" .quotientCatalytic).compress "Shor.AF.Quotient.quotientSemiclassicalK"
#guard has (kickBlock "tree-quotient-semiclassical" .quotientCatalytic).compress "Shor.AF.Quotient.quotientTreeSemiclassicalK"
#guard !has (kickBlock "j5-semiclassical" .quotientCatalytic).compress "Quotient"
#guard has (kickBlock "quotient-semiclassical" .quotientCatalytic).compress "P-Q5"

/-- `attestKick` on the quotient board adds the full-board block for the catalytic profiles only, and no `shave_kick`
(the PP product is not kicked by the default leaf). -/
def attested (d : FullRunDesign) : Json :=
  KickDoc.attestKick Emit.Tests.smallPolicy .bands "pp" "quotient-semiclassical" .rossSelinger .defaultLeaf d
    (Json.mkObj [])

#guard [FullRunDesign.quotientCatalytic, .quotientBandedDataCatalyticWork, .quotientFallbackDataCatalyticWork,
  .quotientStep2Fallback].all fun d =>
    (attested d).getObjVal? "shave_kick_full_board" |>.isOk
#guard !((attested .quotientExact).getObjVal? "shave_kick_full_board").isOk
#guard !((attested .quotientCatalytic).getObjVal? "shave_kick").isOk

/-! ## Q-B -/

def bdoc (d : FullRunDesign) : IR.Doc :=
  AFSym.Quotient.quotientBandDoc Emit.Tests.smallPolicy ((ShaveRule.approxFamilies d).map (·.1))

def irOf (d : IR.Doc) : String := (IR.docJson d).compress

#guard (bdoc .quotientBandedDataCatalyticWork).wellFormed && (bdoc .quotientFallbackDataCatalyticWork).wellFormed
#guard (bdoc .quotientBandedDataCatalyticWork).entry == "shave_quotient_readout_round"
#guard has (irOf (bdoc .quotientBandedDataCatalyticWork)) "\"shave_qft_band_ext\"" &&
  has (irOf (bdoc .quotientBandedDataCatalyticWork)) "\"shave_q_step4\"" &&
  has (irOf (bdoc .quotientBandedDataCatalyticWork)) "\"cut_data\""
#guard !has (irOf (bdoc .quotientBandedDataCatalyticWork)) "\"shave_shor\"" &&
  !has (irOf (bdoc .quotientBandedDataCatalyticWork)) "\"shave_readout_round\""
-- no banded family: the quotient document itself
#guard bdoc .quotientCatalytic == AFSym.Quotient.quotientDoc Emit.Tests.smallPolicy

/-! ## Q-F: the labels -/

def qdoc (d : FullRunDesign) : Json :=
  AFSym.fullBoardDocumentJson Emit.Tests.smallPolicy [(6, 6)] [(6, 6)] false true
    (AFSym.synthesisOf .defaultLeaf d) (some (bdoc d)) (scopedM := AFSym.scopedMeasured d) (quotient := true)

def q (d : FullRunDesign) (k : String) : Option Nat :=
  (d |> qdoc).getObjVal? "qubit_label" |>.toOption.bind fun l => (l.getObjValAs? Nat k).toOption

#guard q .quotientExact "qubits" == some 4412 && q .quotientExact "qubits_strict" == some 4413
#guard AFSym.scopedMeasured .quotientFallbackDataCatalyticWork && AFSym.scopedMeasured .quotientStep2Fallback
#guard !AFSym.scopedMeasured .quotientBandedDataCatalyticWork && !AFSym.scopedMeasured .quotientCatalytic
#guard [FullRunDesign.quotientExact, .quotientCatalytic, .quotientBandedDataCatalyticWork,
  .quotientFallbackDataCatalyticWork, .quotientStep2Fallback].all fun d =>
    ((qdoc d).getObjValAs? String "certificate").toOption == some "Shor.AF.Quotient.quotientSemiclassicalCorrect"

end Shor.Emit.Tests.ShaveQuotientLabels
