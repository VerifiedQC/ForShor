import ForShor.Emit.Reflect.AFShorTarget

/-!
# The complete ancilla-free full-board document

`shave_shor` and `shave_readout_round`, extracted at build time (`extract_shave_template`; they do not
depend on the policy), next to the symbolic phase-product, QFT and square+strip templates of
`AFSym.doc P`.
-/

namespace Shor.AFSym

extract_shave_template shaveShorTemplate shor
extract_shave_template shaveReadoutRoundTemplate readout

/-- The full-board `shave_ir` of `P`: `AFSym.doc P` plus `shave_shor` (entry) and
`shave_readout_round`. -/
def fullDoc (P : ShorLoweringPolicy) : IR.Doc :=
  { doc P with
    templates := (doc P).templates ++ [shaveShorTemplate, shaveReadoutRoundTemplate]
    opaqueFns := (doc P).opaqueFns ++ [("modpow", 3), ("step5Const", 2), ("log2", 1), ("mod", 2)]
    entry := "shave_shor" }

end Shor.AFSym
