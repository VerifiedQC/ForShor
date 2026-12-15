import ForShor.Emit.Reflect.AFShorDoc
import ForShor.Emit.Reflect.AFTreeShorDoc
import ForShor.ShorVerification.Submission.ShaveRuleCore

/-!
# The banded ancilla-free QFT (`shave_qft_band`): approximate Ross–Selinger families under `.shave`

`shave_qft` (`AFSym.qftTemplate`) with each split node's twiddle product on the top bits of its two halves:
- a node of width `w` has halves `lo = ⌊w/2⌋` (`leftReg`, the low slice) and `hi = w − lo`;
- at cut `c` its product is on the top `a = min(lo, c)` bits of the low half and the top `b = min(hi, c)` bits of
  the high half, at angle `qftPhi(a + b) = 2 / 2^(a+b)`;
- both are zero-extended by the node's one pool qubit, as in `shave_qft`.

A node with both halves `≤ c` is `shave_qft`'s node. This is `approxCTWith (policyMiddle L pools) c`
(`Hybrid.QftBand.bandedQFT`) written as a template. Its distance from the exact transform is
`ctBound(w, c)` (`Hybrid.QftBand.ShaveQftBandStmt`). Agreement cells: `Extensions/HRSHybrid/ShaveQftBandTests.lean`.
-/

namespace Shor
namespace AFSym

open IR

/-- The banded QFT on `r` with the pools `xw`, `zw`, at cut `c`. -/
def qftBandTemplate : Template :=
  let w := WExpr.var "w"
  let c := WExpr.var "c"
  let r := RegExpr.var "r"
  let half := WExpr.div w (wl 2)
  let hi := WExpr.sub w half
  let a := WExpr.min half c
  let b := WExpr.min hi c
  let left := RegExpr.activeSlice r (wl 0) half
  let right := RegExpr.activeSlice r half w
  let xE := RegExpr.ext (RegExpr.activeSlice r (.sub half a) half) (.var "xw")
  let zE := RegExpr.ext (RegExpr.activeSlice r (.sub w b) w) (.var "zw")
  { name := "shave_qft_band", wParams := ["w", "c"], aParams := [], rParams := ["r", "xw", "zw"]
    body := .cond (.eq w (wl 0)) (.seq []) (.cond (.eq w (wl 1)) (.op "H" [.qubit r (wl 0)] [] none [])
      (.seq [.call "shave_qft_band" [hi, c] [] [right, .var "xw", .var "zw"],
        .op "zeroExtend" [xE] [wl 1] none [],
        .op "zeroExtend" [zE] [wl 1] none [],
        .call "shave_product" [.add a (wl 1), .add b (wl 1)] [.qftPhi (.add a b)]
          [.grow xE (wl 1), .grow zE (wl 1)],
        .op "zeroDealloc" [zE] [wl 1] none [],
        .op "zeroDealloc" [xE] [wl 1] none [],
        .call "shave_qft_band" [half, c] [] [left, .var "xw", .var "zw"],
        .op "RadixReverse" [r] [half] none []]))
    provenance := "Hybrid.QftBand.bandedQFT" }

/-- The banded QFT of a register with reserve, with `shave_qft_ext`'s two one-qubit pools. -/
def qftBandExtTemplate : Template :=
  let w := WExpr.var "w"
  let n1 := WExpr.min (wl 1) (.div w (wl 2))
  { name := "shave_qft_band_ext", wParams := ["w", "c"], aParams := [], rParams := ["r"]
    body := .call "shave_qft_band" [w, .var "c"] []
      [.var "r", .reserveSlice (.var "r") (wl 0) n1, .reserveSlice (.var "r") n1 (.add n1 n1)]
    provenance := "Hybrid.QftBand.bandedQFT" }

/-- `doc P` with the two banded templates. -/
def bandDoc (P : ShorLoweringPolicy) : Doc :=
  { doc P with templates := (doc P).templates ++ [qftBandTemplate, qftBandExtTemplate] }

/-! ## The J5 full board with banded families

`shave_shor` and `shave_readout_round` call `shave_qft_ext` on four registers. The QFT family of a call is read
from its register's root (submissions' `shave_qft_band._sites` width map):

| Root | Family | Width |
|---|---|---|
| `y` | `data` | `yW + 1` |
| `work` | `work` | `workW` |
| `scratch` | `scratch` | `scratchW` |
| `x` | `exponent` | `xW` (coherent readout only) |

A banded family's calls become `shave_qft_band_ext [w, cut_<family>]`. The cut is a new width parameter of the
entry template, so the document stays symbolic, and `qft_band` records each cut at the board's instance. -/

/-- The register a `RegExpr` is a view of. -/
def regRoot : RegExpr → String
  | .var n => n
  | .activeSlice r _ _ => regRoot r
  | .reserveSlice r _ _ => regRoot r
  | .ext a _ => regRoot a
  | .qubit r _ => regRoot r
  | .grow r _ => regRoot r

/-- The QFT family of a transform on a register with this root. -/
def familyOfRoot : String → Option String
  | "y" => some "data"
  | "work" => some "work"
  | "scratch" => some "scratch"
  | "x" => some "exponent"
  | _ => none

/-- The cut parameter of a family. -/
def cutParam (family : String) : String := "cut_" ++ family

/-- Every `shave_qft_ext` call of a family in `banded` becomes `shave_qft_band_ext` at the family's cut parameter. -/
partial def bandNode (banded : List String) : Node → Node
  | .call "shave_qft_ext" [w] [] [r] =>
      match familyOfRoot (regRoot r) with
      | some f => if banded.contains f then .call "shave_qft_band_ext" [w, .var (cutParam f)] [] [r]
          else .call "shave_qft_ext" [w] [] [r]
      | none => .call "shave_qft_ext" [w] [] [r]
  | .seq b => .seq (b.map (bandNode banded))
  | .adj b => .adj (bandNode banded b)
  | .cond g a b => .cond g (bandNode banded a) (bandNode banded b)
  | .loop v lo hi b => .loop v lo hi (bandNode banded b)
  | n => n

/-- A template with its banded families' calls rewritten and their cut parameters appended. -/
def bandTemplate (banded : List String) (t : Template) : Template :=
  { t with body := bandNode banded t.body, wParams := t.wParams ++ banded.map cutParam }

/-- **The full-board `shave_ir` with banded families**: `fullDoc P` with `shave_shor` and
`shave_readout_round` rewritten (`bandTemplate`) and the two banded QFT templates. With no banded family it is
`fullDoc P`. -/
def bandFullDoc (P : ShorLoweringPolicy) (banded : List String) : Doc :=
  if banded.isEmpty then fullDoc P
  else { fullDoc P with
    templates := (fullDoc P).templates.map (fun t =>
        if t.name == "shave_shor" || t.name == "shave_readout_round" then bandTemplate banded t else t) ++
      [qftBandTemplate, qftBandExtTemplate] }

/-- **The tree's full-board `shave_ir` with banded families**: `treeFullDoc P t` built from the banded entry templates
and the banded QFT templates, whose products call the tree (`renameCalls treeTarget`). With no banded family it is
`treeFullDoc P t`. -/
def treeBandFullDoc (P : ShorLoweringPolicy) (t : ShorLoweringTree) (banded : List String) : Doc :=
  if banded.isEmpty then treeFullDoc P t
  else
    let base := treeDoc P t
    { templates := (base.templates ++ [bandTemplate banded shaveShorTemplate, bandTemplate banded shaveReadoutRoundTemplate,
          qftBandTemplate, qftBandExtTemplate]).map fun tm =>
        if treeKeeps P tm.name then tm else { tm with body := renameCalls treeTarget tm.body }
      opaqueFns := (fullDoc P).opaqueFns
      entry := "shave_shor" }

/-- The `(family, width, calls)` of every `shave_qft_ext` call of a template body, the loops' trip counts
multiplied in. The widths are evaluated in `env`, and the QFT widths do not depend on a loop variable. -/
partial def qftSites (env : Env) : Node → Except String (List (String × ℕ × ℕ))
  | .call "shave_qft_ext" [w] [] [r] => do
      match familyOfRoot (regRoot r) with
      | some f => return [(f, ← evalW env w, 1)]
      | none => return []
  | .call .. => return []
  | .op .. => return []
  | .seq b => return (← b.mapM (qftSites env)).flatten
  | .adj b => qftSites env b
  | .cond g a b => do if ← evalProp env g then qftSites env a else qftSites env b
  | .loop v lo hi b => do
      let l ← evalW env lo
      let h ← evalW env hi
      let inner ← qftSites (env.bindW v l) b
      return inner.map fun (f, w, n) => (f, w, n * (h - l))

/-- `qftSites` merged per `(family, width)`. -/
def mergeSites (l : List (String × ℕ × ℕ)) : List (String × ℕ × ℕ) :=
  l.foldl (fun acc (f, w, n) =>
    if acc.any (fun e => e.1 == f && e.2.1 == w) then acc.map (fun e => if e.1 == f && e.2.1 == w then (f, w, e.2.2 + n) else e)
    else acc ++ [(f, w, n)]) []

/-- The board instance of the J5 run (`n = 2048`): exponent `xW = 2n − 1`, `y` 2048, work 2347, scratch 4398. The
consumer passes the same widths (`AFFullDoc`'s register labels). -/
def boardWidths (semiclassical : Bool) : List (String × ℕ) :=
  [("xW", if semiclassical then 1 else 4095), ("rounds", 4095), ("j", 0), ("yW", 2048), ("workW", 2347),
   ("scratchW", 4398), ("a", 2), ("N", 0), ("xCap", 0), ("yCap", 2), ("workCap", 0), ("scratchCap", 0)]

/-- A family's sites `(width, calls)` in the J5 run at the board instance. The coherent run is `shave_shor`; the
semiclassical run is `rounds` × `shave_readout_round`. -/
def boardSites (semiclassical : Bool) (family : String) : Except String (List (ℕ × ℕ)) := do
  let env : Env := { w := fun n => (boardWidths semiclassical).lookup n, a := fun _ => none, r := fun _ => none
                     opaqueW := fun _ _ => none, coeff := fun _ _ => none }
  let t := if semiclassical then shaveReadoutRoundTemplate else shaveShorTemplate
  let per := mergeSites (← qftSites env t.body)
  let k := if semiclassical then 4095 else 1
  return (per.filter (·.1 == family)).map fun (_, w, n) => (w, k * n)

end AFSym
end Shor
