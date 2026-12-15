import ForShor.Emit.Reflect.Driver
import ForShor.Emit.Reflect.AFSymbolic

/-!
# The ancilla-free `shor` template (`shave_shor`): reflection over the AF full board

The grow route's `shor` template is `translateLowerGate` over `Shor.orderFindingApprox` on symbolic
registers (`PolicyTargets.extractPolicyShorBody`). The ancilla-free full board
(`PhaseProductLowerer.ReferenceAF.circuitOf`) is

  `(ofPolicyShaved P).lowerGate (AF.fullBoardAF 1 (orderFindingApprox …))`

on the AF reference layout. The only difference in the `Gate` walk is `AF.fullBoardAF`
(`unextendBy stripUsingGate cStripUsingGate`): every `PhaseProdUsing` / `CPhaseProdUsing` macro site
becomes the unsigned square+strip site, and everything else is unchanged. The layout is the caller's,
as for `shor`: the template takes the registers and their widths and capacities.

`translateLowerGateAF` is `translateLowerGate` with these changes:

| `Gate` | grow (`translateLowerGate`) | ancilla-free |
|---|---|---|
| `PhaseProdUsing φ x z ws` | unfolded (extend, `phase_product`, deallocate) | **recognised by name** before unfolding: `call shave_using [|x|, |z|] [φ] [x, z]` |
| `CPhaseProdUsing c φ x z ws` | unfolded | `call shave_cusing [|x|, |z|] [φ] [c, x, z]` |
| `SignedPhaseProd φ x z` | `call phase_product [xw, zw, xCap, zCap]` | `call shave_product [xw, zw]` |
| `CSignedPhaseProd c φ x z` | `call cphase_product …` | `call shave_cproduct [xw, zw] [φ] [c, x, z]` |
| `QFT r` | `call qft [w, …]` with the policy's pools | `call shave_qft_ext [w] [] [r]` (pools from `r`'s reserve, `qftWorkspaceNeedOf AF.zeroNeed`) |
| everything else | — | as `translateLowerGate` |

Recognising the macro by name is what `macroSite?` does structurally on the unfolded gate. They can
differ only where a macro's unfolded shape is re-associated before `unextendBy` sees it, and the
agreement cells (`Tests/ShaveShor.lean`) are what rule that out at the sampled instances. The template
is policy-independent (it calls the dispatchers by name), so it is extracted once
(`shaveShorTemplate`, at build time).
-/

namespace Shor.Reflect

open Lean Meta

/-- A `PhaseProdUsing` / `CPhaseProdUsing` macro site, as its square+strip call. -/
def macroCall? (reg : Registry) (gE : Expr) : MetaM (Option IR.Node) := do
  match gE.getAppFnArgs with
  | (``Shor.Gate.PhaseProdUsing, #[phi, x, z, _ws]) => do
      let xw ← translateW reg (← mkAppM ``Shor.regSize #[x])
      let zw ← translateW reg (← mkAppM ``Shor.regSize #[z])
      return some (.call "shave_using" [xw, zw] [← translateA reg phi]
        [← translateReg reg x, ← translateReg reg z])
  | (``Shor.Gate.CPhaseProdUsing, #[ctrl, phi, x, z, _ws]) => do
      let xw ← translateW reg (← mkAppM ``Shor.regSize #[x])
      let zw ← translateW reg (← mkAppM ``Shor.regSize #[z])
      return some (.call "shave_cusing" [xw, zw] [← translateA reg phi]
        [← translateQubitIndex reg ctrl, ← translateReg reg x, ← translateReg reg z])
  | _ => return none

/-- `translateLowerGate` for the ancilla-free full board (see the module docstring). -/
partial def translateLowerGateAF (reg : Registry) (gE : Expr) : MetaM IR.Node := do
  if let some n ← macroCall? reg gE then return n
  let gE ← whnfR gE
  if let some n ← macroCall? reg gE then return n
  match gE.getAppFnArgs with
  | (``Shor.Gate.id, #[]) => return .op "id" [] [] none []
  | (``Shor.Gate.seq, #[a, b]) =>
      return .seq [← translateLowerGateAF reg a, ← translateLowerGateAF reg b]
  | (``Shor.Gate.adj, #[a]) => return .adj (← translateLowerGateAF reg a)
  | (``Shor.Gate.H, #[q]) => return .op "H" [← translateQubitIndex reg q] [] none []
  | (``Shor.Gate.X, #[q]) => return .op "X" [← translateQubitIndex reg q] [] none []
  | (``Shor.Gate.CNOT, #[c, t]) =>
      return .op "CNOT" [← translateQubitIndex reg c, ← translateQubitIndex reg t] [] none []
  | (``Shor.Gate.Toffoli, #[c1, c2, t]) =>
      return .op "Toffoli"
        [← translateQubitIndex reg c1, ← translateQubitIndex reg c2, ← translateQubitIndex reg t]
        [] none []
  | (``Shor.Gate.ShiftL, #[r, n]) =>
      return .op "ShiftL" [← translateReg reg r] [← translateW reg n] none []
  | (``Shor.Gate.ShiftR, #[r, n]) =>
      return .op "ShiftR" [← translateReg reg r] [← translateW reg n] none []
  | (``Shor.Gate.Negate, #[r]) => return .op "Negate" [← translateReg reg r] [] none []
  | (``Shor.Gate.AddScaled, #[dst, src, negSrc, sh]) => do
      let negSrcB ←
        if negSrc.isConstOf ``Bool.true then pure true
        else if negSrc.isConstOf ``Bool.false then pure false
        else throwError "translateLowerGateAF: AddScaled negSrc not a literal Bool: {negSrc}"
      return .op "AddScaled" [← translateReg reg dst, ← translateReg reg src]
        [← translateW reg sh] none [negSrcB]
  | (``Shor.Gate.zeroExtend, #[r, n]) =>
      return .op "zeroExtend" [← translateReg reg r] [← translateW reg n] none []
  | (``Shor.Gate.signExtend, #[r, n]) =>
      return .op "signExtend" [← translateReg reg r] [← translateW reg n] none []
  | (``Shor.Gate.zeroDealloc, #[r, n]) =>
      return .op "zeroDealloc" [← translateReg reg r] [← translateW reg n] none []
  | (``Shor.Gate.signDealloc, #[r, n]) =>
      return .op "signDealloc" [← translateReg reg r] [← translateW reg n] none []
  | (``Shor.Gate.RadixReverse, #[r, m]) =>
      return .op "RadixReverse" [← translateReg reg r] [← translateW reg m] none []
  | (``Shor.Gate.QFT, #[r]) => do
      let w ← translateW reg (← mkAppM ``Shor.regSize #[← mkAppM ``Shor.ExtReg.active #[r]])
      return .call "shave_qft_ext" [w] [] [← translateReg reg r]
  | (``Shor.Gate.SignedPhaseProd, #[phi, x, z]) => do
      let xw ← translateW reg (← mkAppM ``Shor.ExtReg.width #[x])
      let zw ← translateW reg (← mkAppM ``Shor.ExtReg.width #[z])
      return .call "shave_product" [xw, zw] [← translateA reg phi]
        [← translateReg reg x, ← translateReg reg z]
  | (``Shor.Gate.CSignedPhaseProd, #[ctrl, phi, x, z]) => do
      let xw ← translateW reg (← mkAppM ``Shor.ExtReg.width #[x])
      let zw ← translateW reg (← mkAppM ``Shor.ExtReg.width #[z])
      return .call "shave_cproduct" [xw, zw] [← translateA reg phi]
        [← translateQubitIndex reg ctrl, ← translateReg reg x, ← translateReg reg z]
  | (``Shor.Gate.CmpGeConst, #[nE, data, scratch, flag]) => do
      let hE ← mkSorry (← mkAppM ``Shor.ConstArithmeticWorkspace #[nE, data, scratch, flag]) false
      translateNode reg (← mkAppM ``Shor.lowerCmpGeConst #[nE, data, scratch, flag, hE])
  | (``Shor.Gate.CSubConst, #[nE, data, scratch, flag]) => do
      let hE ← mkSorry (← mkAppM ``Shor.ConstArithmeticWorkspace #[nE, data, scratch, flag]) false
      translateNode reg (← mkAppM ``Shor.lowerCSubConst #[nE, data, scratch, flag, hE])
  | (``Shor.H_reg, #[rE]) => do
      let rw ← translateW reg (← mkAppM ``Shor.regSize #[rE])
      let rReg ← translateReg reg rE
      return .loop "i" (.lit 0) rw
        (.op "H" [.qubit rReg (.sub (.sub rw (.lit 1)) (.var "i"))] [] none [])
  | (``Shor.initY1, #[yE]) => do
      let yw ← translateW reg (← mkAppM ``Shor.regSize #[yE])
      let yReg ← translateReg reg yE
      return .cond (.eq yw (.lit 0)) (.op "id" [] [] none [])
        (.op "X" [.qubit yReg (.lit 0)] [] none [])
  | (``Shor.modExpApproxValid,
      #[aE, nE, xE, dataE, workE, scratchE, flagE, hworkspaceE, hstep4E]) => do
      let xw ← translateW reg (← mkAppM ``Shor.regSize #[xE])
      let body ← translateModMulRound reg "e" (.var "e")
        (return .qubit (← translateReg reg xE) (.var "e"))
        aE nE dataE workE scratchE flagE hworkspaceE hstep4E (fun r g => translateLowerGateAF r g)
      return .loop "e" (.lit 0) xw body
  | _ =>
      match ← unfoldDefinition? gE with
      | some gE' => translateLowerGateAF reg gE'
      | none => throwError "translateLowerGateAF: unrecognised Gate constructor {gE}"

/-- The symbolic order-finding layout (`PolicyTargets.withOrderFindingLayout`, which is private). -/
def withOrderFindingLayoutAF (k : Registry → Expr → Expr → Expr → Expr → Expr → Expr →
    Expr → Expr → Expr → MetaM IR.Template) : MetaM IR.Template := do
  let natTy : Expr := mkConst ``Nat
  let regTy : Expr := mkConst ``Shor.ExtReg
  withLocalDecl `a .default natTy fun a =>
  withLocalDecl `N .default natTy fun N =>
  withLocalDecl `x .default regTy fun x =>
  withLocalDecl `y .default regTy fun y =>
  withLocalDecl `work .default regTy fun work =>
  withLocalDecl `scratch .default regTy fun scratch =>
  withLocalDecl `flag .default natTy fun flag => do
    let hworkTy ← mkAppM ``Shor.ModMulCircuitWorkspaceOK #[y, work]
    withLocalDecl `hworkspace .default hworkTy fun hworkspace => do
    let yGrow1 ← mkAppM ``Shor.ExtReg.grow #[y, mkNatLit 1]
    let hstep4Ty ← mkAppM ``Shor.CmpLtNWWorkspace #[N, yGrow1, work, scratch, flag]
    withLocalDecl `hstep4 .default hstep4Ty fun hstep4 => do
      let regs : Array (Expr × IR.RegExpr) :=
        #[(x, .var "x"), (y, .var "y"), (work, .var "work"), (scratch, .var "scratch"),
          (flag, .var "flag")]
      let xW ← mkAppM ``Shor.ExtReg.width #[x]
      let xCap ← mkAppM ``Shor.ExtReg.capacity #[x]
      let yW ← mkAppM ``Shor.ExtReg.width #[y]
      let yCap ← mkAppM ``Shor.ExtReg.capacity #[y]
      let workW ← mkAppM ``Shor.ExtReg.width #[work]
      let workCap ← mkAppM ``Shor.ExtReg.capacity #[work]
      let scratchW ← mkAppM ``Shor.ExtReg.width #[scratch]
      let scratchCap ← mkAppM ``Shor.ExtReg.capacity #[scratch]
      let widths : Array (Expr × IR.WExpr) :=
        #[(a, .var "a"), (N, .var "N"), (xW, .var "xW"), (xCap, .var "xCap"),
          (yW, .var "yW"), (yCap, .var "yCap"), (workW, .var "workW"), (workCap, .var "workCap"),
          (scratchW, .var "scratchW"), (scratchCap, .var "scratchCap")]
      let reg : Registry :=
        { regs := regs, widths := widths, angles := #[]
          phaseCoeffFVar := none, coeffMExpr := .lit 0, nextWidthArgs := [] }
      k reg a N x y work scratch flag hworkspace hstep4

/-- **`shave_shor`**: the ancilla-free full board (coherent readout, scratch comparator). -/
def extractShaveShorBody : MetaM IR.Template :=
  withOrderFindingLayoutAF fun reg a N x y work scratch flag hworkspace hstep4 => do
    let gE ← mkAppM ``Shor.orderFindingApprox #[a, N, x, y, work, scratch, flag, hworkspace, hstep4]
    let node ← translateLowerGateAF reg gE
    return {
      name := "shave_shor"
      wParams := ["a", "N", "xW", "xCap", "yW", "yCap", "workW", "workCap", "scratchW", "scratchCap"]
      aParams := []
      rParams := ["x", "y", "work", "scratch", "flag"]
      body := node
      provenance := "Shor.PhaseProductLowerer.ReferenceAF.circuitOf (ofPolicyShaved P, ρ = 1)" }

/-- **`shave_readout_round`**: one arithmetic round of the semiclassical readout, ancilla-free
(`ReferenceAF.mapUnitary (AF.fullBoardAF 1)` of `readout_round`). -/
def extractShaveReadoutRound : MetaM IR.Template :=
  withOrderFindingLayoutAF fun reg a N _x y work scratch flag hworkspace hstep4 => do
    let powerIndex : IR.WExpr := .sub (.sub (.var "rounds") (.lit 1)) (.var "j")
    let body ← translateModMulRound reg "j" powerIndex (pure (.var "ctrl"))
      a N y work scratch flag hworkspace hstep4 (fun r g => translateLowerGateAF r g)
    return {
      name := "shave_readout_round"
      wParams := ["a", "N", "rounds", "j", "yW", "yCap", "workW", "workCap", "scratchW", "scratchCap"]
      aParams := []
      rParams := ["ctrl", "y", "work", "scratch", "flag"]
      body := body
      provenance := "ReferenceAF.mapUnitary (AF.fullBoardAF 1) ∘ Shor.Readout.semiclassicalMultipliers" }

open Lean Elab Command in
/-- `extract_shave_template <id> shor|readout`: run the extractor at build time and define
`<id> : IR.Template`. -/
elab "extract_shave_template " id:ident kind:ident : command => do
  let declName := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let t ← match kind.getId.toString with
      | "shor" => extractShaveShorBody
      | "readout" => extractShaveReadoutRound
      | k => throwError "extract_shave_template: unknown kind {k}"
    let decl := Declaration.defnDecl
      { name := declName, levelParams := [], type := mkConst ``Shor.IR.Template
        value := toExpr t, hints := .regular 0, safety := .safe }
    addDecl decl
    compileDecl decl

end Shor.Reflect
