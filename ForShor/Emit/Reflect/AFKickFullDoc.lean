import ForShor.Emit.Reflect.AFKickSymbolic
import ForShor.Emit.Reflect.AFShorDoc

/-!
# The J5 full board's symbolic `kick_ir` (K3; lane K)

The printed J5 templates `shave_shor` / `shave_readout_round` (`AFSym.fullDoc`) with every site of a kicked scope
retargeted to its kick form. The scopes are read off each call's registers, as `AF.KickBoards.j5Classifier` reads
them off the gate:

| call | registers | scope |
|---|---|---|
| `shave_cusing` | `y.active`, `work` | `step1` |
| `shave_cusing` | `grow(y, 1)`, `work` | `step5` |
| `shave_using` | `work`, `grow(y, 1)` | `step2` |
| `shave_using` | `work`, `scratch` | `step4` |
| `shave_qft_ext` | `work` / `grow(y, 1)` / `scratch` / `x` | `qftWork` / `qftData` / `qftScratch` / `qftExponent` |

A kicked site calls `kick_using_m<m>` / `kick_cusing_m<m>` (the transient is the `flag` register) or
`kick_qft_ext_m<m>`, the kick document at the scope's threshold `m` with every `kick_*` name suffixed. `instantiateKL`
reads the document back to gates, the kicks through `KickLower.opsLow r` (as the lowering), so the cells compare the
printed circuit with `KickBoards.j5SemiclassicalK` gate by gate.
-/

namespace Shor
namespace KSym

open IR AF AFSym AF.KickForm AF.KickLower

/-- The QFT in kick form (`shave_qft` with its twiddle product through `kick_product`). -/
def qftTemplateK : Template :=
  let w := WExpr.var "w"
  let r := RegExpr.var "r"
  let half := WExpr.div w (wl 2)
  let left := RegExpr.activeSlice r (wl 0) half
  let right := RegExpr.activeSlice r half w
  let xE := RegExpr.ext left (.var "xw")
  let zE := RegExpr.ext right (.var "zw")
  { name := "kick_qft", wParams := ["w"], aParams := [], rParams := ["r", "xw", "zw"]
    body := .cond (.eq w (wl 0)) (.seq []) (.cond (.eq w (wl 1)) (.op "H" [.qubit r (wl 0)] [] none [])
      (.seq [.call "kick_qft" [.sub w half] [] [right, .var "xw", .var "zw"],
        .op "zeroExtend" [xE] [wl 1] none [],
        .op "zeroExtend" [zE] [wl 1] none [],
        .call "kick_product" [.add half (wl 1), .add (.sub w half) (wl 1)] [.qftPhi w]
          [.grow xE (wl 1), .grow zE (wl 1)],
        .op "zeroDealloc" [zE] [wl 1] none [],
        .op "zeroDealloc" [xE] [wl 1] none [],
        .call "kick_qft" [half] [] [left, .var "xw", .var "zw"],
        .op "RadixReverse" [r] [half] none []]))
    provenance := "Shor.AF.KickLower.lowerQFTK" }

def qftExtTemplateK : Template :=
  let w := WExpr.var "w"
  let n1 := WExpr.min (wl 1) (.div w (wl 2))
  { name := "kick_qft_ext", wParams := ["w"], aParams := [], rParams := ["r"]
    body := .call "kick_qft" [w] []
      [.var "r", .reserveSlice (.var "r") (wl 0) n1, .reserveSlice (.var "r") n1 (.add n1 n1)]
    provenance := "Shor.AF.KickLower.lowerQFTK (reserve pools)" }

/-! ## Renaming (one copy of the kick document per threshold) -/

def suffixed (sfx : String) (n : String) : String := if n.startsWith "kick_" then n ++ sfx else n

partial def renameNode (sfx : String) : Node → Node
  | .call t w a r => .call (suffixed sfx t) w a r
  | .seq b => .seq (b.map (renameNode sfx))
  | .adj b => .adj (renameNode sfx b)
  | .cond g a b => .cond g (renameNode sfx a) (renameNode sfx b)
  | .loop v lo hi b => .loop v lo hi (renameNode sfx b)
  | n => n

def renameTemplate (sfx : String) (t : Template) : Template :=
  { t with name := suffixed sfx t.name, body := renameNode sfx t.body }

/-- The kick templates at threshold `m`, every `kick_*` name suffixed `_m<m>`. -/
def kickTemplatesAt (P : ShorLoweringPolicy) (m : ℕ) : List Template :=
  ((docK P m).templates ++ [qftTemplateK, qftExtTemplateK]).filter (fun t => t.name.startsWith "kick_") |>.map
    (renameTemplate s!"_m{m}")

/-! ## Retargeting the J5 templates -/

/-- The register variable a register expression is a slice of, and whether it is grown. -/
partial def baseOf : RegExpr → String × Bool
  | .var n => (n, false)
  | .activeSlice r _ _ => baseOf r
  | .reserveSlice r _ _ => baseOf r
  | .ext a _ => baseOf a
  | .qubit r _ => baseOf r
  | .grow r _ => ((baseOf r).1, true)

/-- The scope of a J5 template call (`j5Classifier`'s, on the template's registers). -/
def scopeOfCall (t : String) (r : List RegExpr) : Option KScope :=
  match t, r with
  | "shave_cusing", [_, X, Z] =>
      if baseOf Z == ("work", false) then
        if baseOf X == ("y", false) then some .step1 else if baseOf X == ("y", true) then some .step5 else none
      else none
  | "shave_using", [X, Z] =>
      if baseOf X == ("work", false) then
        if baseOf Z == ("y", true) then some .step2 else if baseOf Z == ("scratch", false) then some .step4 else none
      else none
  | "shave_qft_ext", [R] =>
      match baseOf R with
      | ("work", false) => some .qftWork
      | ("y", true) => some .qftData
      | ("scratch", false) => some .qftScratch
      | ("x", false) => some .qftExponent
      | _ => none
  | _, _ => none

/-- Retarget every call of a kicked scope (`p` for the automatic threshold). -/
partial def retarget (σ : KScopes) (p : KParams) : Node → Node
  | .call t w a r =>
      match scopeOfCall t r, (scopeOfCall t r).bind σ with
      | some _, some f =>
          let m := s!"_m{f.mstar p}"
          match t, r with
          | "shave_cusing", [c, X, Z] => .call ("kick_cusing" ++ m) w a [c, .qubit (.var "scratch") (.lit 0), X, Z]
          | "shave_using", _ => .call ("kick_using" ++ m) w a r
          | "shave_qft_ext", _ => .call ("kick_qft_ext" ++ m) w a r
          | _, _ => .call t w a r
      | _, _ => .call t w a r
  | .seq b => .seq (b.map (retarget σ p))
  | .adj b => .adj (retarget σ p b)
  | .cond g a b => .cond g (retarget σ p a) (retarget σ p b)
  | .loop v lo hi b => .loop v lo hi (retarget σ p b)
  | n => n

/-- **The J5 full board's kick document**: `AFSym.fullDoc P` with `kick_shor` / `kick_readout_round` (the J5
templates retargeted) and the kick templates at every threshold a kicked J5 scope uses. -/
def j5DocK (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) : Doc :=
  let scopes : List KScope := [.step1, .step2, .step4, .step5, .qftData, .qftWork, .qftScratch, .qftExponent]
  let ms := (scopes.filterMap fun s => (σ s).map (·.mstar p)).eraseDups
  let base := fullDoc P
  let rt (t : Template) (nm : String) : Template :=
    { name := nm, wParams := t.wParams, aParams := t.aParams, rParams := t.rParams,
      body := retarget σ p t.body, provenance := t.provenance ++ " (kick form)" }
  let sh := rt shaveShorTemplate "kick_shor"
  let rr := rt shaveReadoutRoundTemplate "kick_readout_round"
  let ts : List Template := base.templates ++ [sh, rr] ++ ms.flatMap (kickTemplatesAt P)
  { base with templates := ts, entry := "kick_shor" }

/-! ## Reading the document back to gates -/

partial def evalNodeKL (d : Doc) (r : Realisation) (fuel : ℕ) (env : Env) : Node → Except String LowGate
  | .op name regs nats angle flags => do
      let regs' ← regs.mapM (evalReg env)
      let nats' ← nats.mapM (evalW env)
      let angle' ← angle.mapM (evalA env)
      if name == "KICK" || name == "KREG" then return opsLow r (← opK name regs' nats' angle' flags)
      else buildLowGate name regs' nats' angle' flags
  | .seq body => do return foldLowGateSeq (← body.mapM (evalNodeKL d r fuel env))
  | .adj b => do return .adj (← evalNodeKL d r fuel env b)
  | .cond g a b => do if (← evalProp env g) then evalNodeKL d r fuel env a else evalNodeKL d r fuel env b
  | .call template wArgs aArgs rArgs => do
      if fuel = 0 then .error "kick_ir: fuel" else
      match d.templates.find? (·.name == template) with
      | none => .error s!"kick_ir: unknown template {template}"
      | some t =>
          evalNodeKL d r (fuel - 1)
            (env.call t.wParams (← wArgs.mapM (evalW env)) t.aParams (← aArgs.mapM (evalA env)) t.rParams
              (← rArgs.mapM (evalReg env))) t.body
  | .loop v lo hi body => do
      let l ← evalW env lo
      let h ← evalW env hi
      return foldLowGateSeq (← (List.range (h - l)).mapM fun i => evalNodeKL d r fuel (env.bindW v (l + i)) body)

def instantiateKL (d : Doc) (r : Realisation) (t : String) (env : Env) (fuel : ℕ := 4000) : Except String LowGate :=
  match d.templates.find? (·.name == t) with
  | none => .error s!"kick_ir: unknown template {t}"
  | some tpl => evalNodeKL d r fuel env tpl.body

end KSym
end Shor
