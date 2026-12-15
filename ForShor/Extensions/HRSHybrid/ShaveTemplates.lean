import ForShor.Extensions.HRSHybrid.Templates
import ForShor.Emit.Reflect.AFSymbolic

/-!
# The HRS-PP hybrid with ancilla-free sites, in ForShor's IR (`Hybrid.AFProvider.afProvider`)

The parallel of `Templates.lean` for the ancilla-free provider (P-AF9, 4,399 at 2048). Those templates
are unchanged. Here every site of the core is the provider's, built in the IR's vocabulary from the
symbolic AF document (`Reflect/AFSymbolic.lean`):

| Slot | `policyProvider` (`Templates.lean`) | `afProvider L` (here) |
|---|---|---|
| roots R1, R2, R5; P3; P4a, P4b | `product`: extend into the pools, `phase_product` / `cphase_product`, deallocate | `shave_unsigned` / `shave_cunsigned`: `AF.lowerPhaseProdUsingAF` (`callChild` on the unextended registers; no pools) |
| `qft1/2/5`, `cmpWide/Carry/Accum/Low` | `qft` on the pools | `shave_ct`: `Hybrid.scaledCT (afMiddle L) 1` |
| `cmpScaled` (`a = −M`) | `scaled_qft` | `shave_ct_scaled`: `scaledCT (afMiddle L) (−M)` |
| the exponent IQFT (`shave_shor_hybrid`) | `qft` on `x`'s reserve | `shave_qft_ext` (`lowerQFT` through the AF lowerer) |

Covered: the hybrid as built (exact transforms, the borrowed-helper Step 3, the in-place `a = −M`
route), odd modulus. The flag-carry Step 3 is `ShaveFlagTemplates.lean` (this core with Step 3
replaced); the approximate CT cuts are `ShaveCutTemplates.lean` (this core with its transform calls
re-targeted). Only the catalytic routes keep `R:shave-hybrid-option`. Checked against `(afProvider L ctx).coreFor` and
`Hybrid.coherentCircuit` by evaluation (`Tests/ShaveHybrid.lean`), not proved.
-/

namespace Shor
namespace IR
namespace HRSHybrid
namespace Shave

open AFSym (SR callChildSym)

private def v (s : String) : WExpr := .var s
private def n (k : ℕ) : WExpr := .lit k
private def pow2 (e : WExpr) : WExpr := .opaque "pow" [.lit 2, e]
private def half (w : WExpr) : WExpr := .div w (n 2)
private def upper (w : WExpr) : WExpr := .sub w (half w)
private def op (name : String) (regs : List RegExpr) (nats : List WExpr := [])
    (angle : Option AExpr := none) : Node :=
  .op name regs nats angle []

def unsignedName (controlled : Bool) : String := if controlled then "shave_cunsigned" else "shave_unsigned"
def ctName : String := "shave_ct"
def ctScaledName : String := "shave_ct_scaled"
def coreName : String := "shave_hybrid_core"
def roundName : String := "shave_hybrid_round"
def shorName : String := "shave_shor_hybrid"

/-- `AF.lowerPhaseProdUsingAF L φ x z` (`shave_unsigned`) and its controlled twin: `callChild` on the
unextended, unsigned registers, the child through the dispatcher. -/
def unsignedTemplate (controlled : Bool) : Template :=
  let ctrl : Option RegExpr := if controlled then some (.var "ctrl") else none
  let X : SR := ⟨"x", n 0, v "xw"⟩
  let Z : SR := ⟨"z", n 0, v "zw"⟩
  { name := unsignedName controlled, wParams := ["xw", "zw"], aParams := ["phi"],
    rParams := if controlled then ["ctrl", "x", "z"] else ["x", "z"],
    body := ((callChildSym (if controlled then "shave_cproduct" else "shave_product") ctrl (.var "phi")
      false X Z false false none).run (0, #[])).1,
    provenance := if controlled then "Shor.AF.lowerCPhaseProdUsingAF" else "Shor.AF.lowerPhaseProdUsingAF" }

/-- An unsigned AF product call. -/
def unsigned (ctrl : Option RegExpr) (X Z : RegExpr) (xw zw : WExpr) (phi : AExpr) : Node :=
  .call (unsignedName ctrl.isSome) [xw, zw] [phi] (ctrl.toList ++ [X, Z])

/-- `Hybrid.scaledCT (afMiddle L) a` at `a = 1` (`shave_ct`) or `a = −M` (`shave_ct_scaled`). -/
def ctTemplate (scaled : Bool) : Template :=
  let r := RegExpr.var "r"
  let nm := if scaled then ctScaledName else ctName
  let args (w' : WExpr) : List WExpr := if scaled then [w', v "M"] else [w']
  let ang : AExpr := if scaled then .neg (.mul (.qftPhi (v "w")) (v "M")) else .qftPhi (v "w")
  { name := nm, wParams := if scaled then ["w", "M"] else ["w"], aParams := [], rParams := ["r"],
    body := ctBase r (ctSplit r (.call nm (args (upper (v "w"))) [] [rightHalf r])
      (unsigned none (leftHalf r) (rightHalf r) (half (v "w")) (upper (v "w")) ang)
      (.call nm (args (half (v "w"))) [] [leftHalf r])),
    provenance := "Hybrid.scaledCT (Hybrid.AFProvider.afMiddle L) a" }

/-- `shave_hybrid_core(c, N, d, w)` on `ctrl, data, work, flag`: `(afProvider L ctx).coreFor`, odd
modulus, the borrowed-helper Step 3. The shape of `Templates.coreTemplate` with every slot the AF one. -/
def coreTemplate : Template :=
  let d := v "d"
  let w := v "w"
  let N := v "N"
  let c := v "c"
  let data := RegExpr.var "data"
  let work := RegExpr.var "work"
  let ctrl := RegExpr.var "ctrl"
  let flagQ := RegExpr.qubit (.var "flag") (n 0)
  let W := RegExpr.activeSlice work (n 0) w
  let Dat := RegExpr.activeSlice data (n 0) d
  let D := RegExpr.activeSlice (.grow data (n 1)) (n 0) (.add d (n 1))
  let wide := RegExpr.grow (.ext D (.qubit work (n 0))) (n 1)
  let accum := RegExpr.grow (.ext Dat (.reserveSlice work (n 0) (n 1))) (n 1)
  let helper3 := RegExpr.qubit work (n 0)
  let top := RegExpr.qubit (.reserveSlice data (n 0) (n 1)) (n 0)
  let helper4 := RegExpr.qubit (.reserveSlice work (n 0) (n 1)) (n 0)
  let fam (r : RegExpr) (w' : WExpr) : Node := .call ctName [w'] [] [r]
  let hadamards := Node.loop "i" (n 0) w (op "H" [.qubit work (.sub (.sub w (n 1)) (v "i"))])
  let phi1 := AExpr.ratio (.mul (n 2) (.opaque "mod" [.sub (.add c N) (n 1), N])) N
  let phi2 := AExpr.mul (.qftPhi (.add w (.add d (n 1)))) N
  let phi5 := AExpr.ratio (.mul (n 2) (.opaque "mod" [.opaque "step5Const" [c, N], N])) N
  let load := unsigned (some ctrl) Dat W d w phi1
  let subtract := unsigned none W D w (.add d (n 1)) phi2
  let unload := unsigned (some ctrl) D W (.add d (n 1)) w phi5
  let Fw := fam wide (.add d (n 2))
  let A := Node.seq [Fw, .call gradientName [.add d (n 2), N] [] [wide], .adj Fw]
  let C := op "CNOT" [helper3, flagQ]
  let Fd := fam D (.add d (n 1))
  let p3 := unsigned none (.var "flag") D (n 1) (.add d (n 1))
    (.neg (.ratio (.mul (n 2) N) (pow2 (.add d (n 1)))))
  let step3 := Node.seq [.seq [.seq [C, .seq [A, C, .adj A]], op "X" [flagQ]], .seq [Fd, p3, .adj Fd]]
  let Fz := fam accum (.add d (n 1))
  let Fa := Node.call ctScaledName [w, N] [] [W]
  let F1 := fam W w
  let pa := unsigned none W accum w (.add d (n 1))
    (.neg (.ratio (.mul (n 2) N) (pow2 (.add w (.add d (n 1))))))
  let pb := unsigned none W accum w (.add d (n 1))
    (.neg (.ratio (n 2) (pow2 (.add w (.add d (n 1))))))
  let body := Node.seq [Fz, pa, .seq [Fa, .adj F1], pb, .adj Fz]
  let mask := Node.seq [op "X" [top], op "Toffoli" [top, helper4, flagQ], op "X" [top]]
  let step4 := Node.seq [mask, .seq [body, mask, .adj body]]
  { name := coreName, wParams := ["c", "N", "d", "w"], aParams := [],
    rParams := ["ctrl", "data", "work", "flag"],
    body := .seq [
      .seq [hadamards, load, .adj (fam W w)],
      .seq [fam D (.add d (n 1)), subtract, .adj (fam D (.add d (n 1)))],
      step3,
      step4,
      .adj (.seq [hadamards, unload, .adj (fam W w)])],
    provenance := "Hybrid.SiteProvider.coreFor (Hybrid.AFProvider.afProvider L) (built, not extracted; odd modulus)" }

/-- `shave_hybrid_round(a, N, rounds, j, yW, workW)`: round `j` of the measured readout. -/
def roundTemplate : Template :=
  { name := roundName, wParams := ["a", "N", "rounds", "j", "yW", "workW"], aParams := [],
    rParams := ["ctrl", "y", "work", "flag"],
    body := .call coreName
      [.opaque "modpow" [v "a", .sub (.sub (v "rounds") (n 1)) (v "j"), v "N"], v "N", v "yW", v "workW"] []
      [.var "ctrl", .var "y", .var "work", .var "flag"],
    provenance := "Hybrid.measuredCircuit's round multiplier, AF provider (built, not extracted)" }

/-- `shave_shor_hybrid(a, N, xW, yW, workW)`: `H_reg x ;; initY1 ;; Π_e core(a^(2^e), x[e]) ;; IQFT x`,
the exponent IQFT through the AF lowerer (`shave_qft_ext` on `x`). -/
def shorTemplate : Template :=
  let x := RegExpr.var "x"
  let xw := v "xW"
  { name := shorName, wParams := ["a", "N", "xW", "yW", "workW"], aParams := [],
    rParams := ["x", "y", "work", "flag"],
    body := .seq [
      .loop "i" (n 0) xw (op "H" [.qubit (.activeSlice x (n 0) xw) (.sub (.sub xw (n 1)) (v "i"))]),
      .cond (.eq (v "yW") (n 0)) (op "id" []) (op "X" [.qubit (.activeSlice (.var "y") (n 0) (v "yW")) (n 0)]),
      .loop "e" (n 0) xw
        (.call coreName [.opaque "modpow" [v "a", v "e", v "N"], v "N", v "yW", v "workW"] []
          [.qubit (.activeSlice x (n 0) xw) (v "e"), .var "y", .var "work", .var "flag"]),
      .adj (.call "shave_qft_ext" [xw] [] [x])],
    provenance := "Hybrid.coherentCircuit of the AF provider's cores, the exponent IQFT through the AF lowerer" }

/-- The AF hybrid templates (they call `AFSym.doc`'s by name). -/
def templates : List Template :=
  [unsignedTemplate false, unsignedTemplate true, ctTemplate false, ctTemplate true,
    phaseGradientTemplate, coreTemplate, roundTemplate, shorTemplate]

/-- The AF hybrid document of `P`: `AFSym.doc P` plus the hybrid templates. -/
def doc (P : ShorLoweringPolicy) (measured : Bool) : Doc :=
  { AFSym.doc P with
    templates := (AFSym.doc P).templates ++ templates
    opaqueFns := (AFSym.doc P).opaqueFns ++ [("mod", 2), ("modpow", 3), ("step5Const", 2)]
    entry := if measured then roundName else shorName }

end Shave
end HRSHybrid
end IR
end Shor
