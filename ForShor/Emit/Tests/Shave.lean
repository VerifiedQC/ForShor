import ForShor.Emit.Tests.Common
import ForShor.Emit.Reflect.Verify
import ForShor.Emit.Reflect.AFTargets
import ForShor.ShorVerification.Implementation.AF.External

/-!
# `shave_ir` and the external borrow: small-width canaries

* **`shave_ir`** (`Reflect/AFTargets.lean`). At small widths and three policies (Karatsuba,
  Toom-3, and a two-band policy), the document's dispatcher is instantiated at the canonical
  registers. It must agree gate by gate with `lowerGateRec (AF.signedPlan …)` and its controlled
  twin. The document's structural count and the instantiated circuit's resources must both equal
  `AF.Rec.census` / `cCensus`.
* **External dirty borrow** (`AF/External.lean`, evidence for P-AF8's `ExtBodyRunStmt`). On every
  basis input, the external wire `g` included, a bit-mask simulator of the op list must return every
  wire and add the product's phase. As a negative control, a "borrowed" wire inside an operand must
  fail.

Widths stay at most 7 and inputs at most `2^12`: these run in the interpreter.
-/

namespace Shor.Emit.Tests.Shave

open Shor AFIR

def k2P : ShorLoweringPolicy := smallPolicy
def k3P : ShorLoweringPolicy := standardPolicy 3 (by decide)
def twoBand : ShorLoweringPolicy where
  bands := [⟨6, (standardLoweringSetup 3 (by decide)).table⟩, ⟨3, (standardLoweringSetup 2 (by decide)).table⟩]
  sorted := by decide

/-- The document of one signature. -/
def docFor (P : ShorLoweringPolicy) (s : Sig) : Except String IR.Doc :=
  AFIR.doc P (if s.ctrl then [] else [(s.wx, s.wz)]) (if s.ctrl then [(s.wx, s.wz)] else [])

/-- Instantiated dispatcher = real lowered circuit, token for token. -/
def agrees (P : ShorLoweringPolicy) (s : Sig) : Bool :=
  match docFor P s with
  | .error _ => false
  | .ok d => match instantiateAt P d s (3 / 7) with
    | .error _ => false
    | .ok g => Reflect.lowGateAgrees g (realAt P s (3 / 7))

/-- The document's structural count = the census. -/
def countAgrees (P : ShorLoweringPolicy) (s : Sig) : Bool :=
  match docFor P s with
  | .error _ => false
  | .ok d => match docCount d s with
    | .error _ => false
    | .ok r => r == censusOf P s

/-- The instantiated circuit's resources = the census. -/
def resourcesAgree (P : ShorLoweringPolicy) (s : Sig) : Bool :=
  match docFor P s with
  | .error _ => false
  | .ok d => match instantiateAt P d s (3 / 7) with
    | .error _ => false
    | .ok g => LowGate.resources shorGateResourceModel g == censusOf P s

def cells : List (ShorLoweringPolicy × Sig) :=
  [(k2P, ⟨false, 4, 4⟩), (k2P, ⟨false, 5, 3⟩), (k2P, ⟨false, 6, 6⟩), (k2P, ⟨true, 4, 4⟩),
   (k2P, ⟨true, 5, 6⟩), (k2P, ⟨false, 1, 2⟩), (k3P, ⟨false, 6, 6⟩), (k3P, ⟨true, 6, 7⟩),
   (twoBand, ⟨false, 7, 7⟩), (twoBand, ⟨true, 7, 6⟩)]

#guard cells.all fun c => agrees c.1 c.2
#guard cells.all fun c => countAgrees c.1 c.2
#guard cells.all fun c => resourcesAgree c.1 c.2
-- The 4 × 4 Karatsuba document shaves (it is not the leaf).
#guard match docFor k2P ⟨false, 4, 4⟩ with
  | .ok d => d.templates.any (fun t => t.name == "shave_product_w4_4") &&
      (AF.Rec.census k2P 4 4).toffoli > 0
  | .error _ => false
/-- An unvisited width pair is refused by the dispatcher, not guessed. -/
def refusesUnvisited : Bool :=
  match docFor k2P ⟨false, 4, 4⟩ with
  | .ok d => (instantiateAt k2P d ⟨false, 5, 5⟩ (3 / 7)).toBool == false
  | .error _ => false
#guard refusesUnvisited

/-! ## External dirty borrow: bit-mask canary -/

/-- Two's-complement value of `X` on the bit mask `v`. -/
def sv (X : Reg) (v : ℕ) : ℚ :=
  ((List.range X.qubits.length).map fun i =>
    if v.testBit (X.qubits.getD i 0) then (AF.bitWeight X.qubits.length i : ℚ) else 0).sum

/-- The action of an op list on a bit mask: final mask and phase (units of `π`), as `AF.run`. -/
def simOps (ops : List AF.Op) (v0 : ℕ) : ℕ × ℚ :=
  ops.foldl (fun acc o =>
    let v := acc.1
    let ph := acc.2
    match o with
    | .cnot c t => (if c ≠ t && v.testBit c then v ^^^ (1 <<< t) else v, ph)
    | .tof a b t =>
        (if a ≠ b && a ≠ t && b ≠ t && v.testBit a && v.testBit b then v ^^^ (1 <<< t) else v, ph)
    | .tap θ a b => (v, if v.testBit a && v.testBit b then ph + θ else ph)
    | .ctap θ c a b => (v, if v.testBit c && v.testBit a && v.testBit b then ph + θ else ph)
    | .child _ θ X Z => (v, ph + θ * sv X v * sv Z v)
    | .cchild _ c θ X Z => (v, if v.testBit c then ph + θ * sv X v * sv Z v else ph)) (v0, 0)

/-- Every input of `x`, `z`, the control and `g`: the external body returns every wire and adds the
product's phase. -/
def extCheck (T : ToomCookTable) (wx wz : ℕ) (ctrl : Bool) (g : ℕ) : Bool :=
  let x := ExtReg.ofReg (Reg.interval 0 wx)
  let z := ExtReg.ofReg (Reg.interval wx wz)
  let c := wx + wz
  let phi : Angle := 3 / 7
  let ops := if ctrl then AF.cBodyOpsExt T g c phi x z else AF.bodyOpsExt T g phi x z
  (List.range (2 ^ (wx + wz + 2))).all fun v =>
    let want : ℚ := if ctrl && !v.testBit c then 0 else phi * sv x.active v * sv z.active v
    simOps ops v == (v, want)

def T2 := (standardLoweringSetup 2 (by decide)).table
def T3 := (standardLoweringSetup 3 (by decide)).table

#guard extCheck T2 4 4 false 9
#guard extCheck T2 4 4 true 9
#guard extCheck T2 3 5 false 9
#guard extCheck T3 3 4 false 8
-- Negative control: "borrowing" an operand bit (qubit 0 of `x`) breaks the product.
#guard !extCheck T2 4 4 false 0
-- The simulator agrees with the proved internal body (`AF.body_run`) on the same inputs.
#guard (List.range (2 ^ 9)).all fun v =>
  simOps (AF.bodyOps T2 (3 / 7) (ExtReg.ofReg (Reg.interval 0 4)) (ExtReg.ofReg (Reg.interval 4 4))) v ==
    (v, 3 / 7 * sv (Reg.interval 0 4) v * sv (Reg.interval 4 4) v)

end Shor.Emit.Tests.Shave
