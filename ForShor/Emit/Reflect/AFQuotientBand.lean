import ForShor.Emit.Reflect.AFTreeQuotient
import ForShor.Emit.Reflect.AFQftBand

/-!
# The quotient-stream document with banded families (lane Q, Q-B: `quotient-banded-data-catalytic-work`, `quotient-fallback-data-catalytic-work`)

A4's banded AF QFT (`AFSym.bandTemplate`) applied to the quotient round. Every `shave_qft_ext` call on a banded
family's register (root `y` for the data family, `work` for the work family) becomes `shave_qft_band_ext [w, cut_<f>]`,
and the round gains the cut parameters. The W1 templates have no QFT and are unchanged. On a tree, the banded QFT
templates' products call the tree, as in `treeBandFullDoc`. Cells: `Emit/Tests/ShaveQuotientCircuit.lean`.
-/

namespace Shor
namespace AFSym
namespace Quotient

open IR

/-- **The quotient-stream `shave_ir` with banded families** (`quotientDoc P` when none is banded). -/
def quotientBandDoc (P : ShorLoweringPolicy) (banded : List String) : Doc :=
  if banded.isEmpty then quotientDoc P
  else { quotientDoc P with
    templates := (quotientDoc P).templates.map (fun t =>
        if t.name == "shave_quotient_readout_round" then bandTemplate banded t else t) ++
      [qftBandTemplate, qftBandExtTemplate] }

/-- The tree's quotient-stream `shave_ir` with banded families. -/
def treeQuotientBandDoc (P : ShorLoweringPolicy) (t : ShorLoweringTree) (banded : List String) : Doc :=
  if banded.isEmpty then treeQuotientDoc P t
  else
    { templates := ((treeDoc P t).templates ++ (roundT?.toList.map (bandTemplate banded)) ++ templates ++
          [qftBandTemplate, qftBandExtTemplate]).map fun tm =>
        if treeKeeps P tm.name then tm else { tm with body := renameCalls treeTarget tm.body }
      opaqueFns := (fullDoc P).opaqueFns
      entry := "shave_quotient_readout_round" }

end Quotient
end AFSym
end Shor
