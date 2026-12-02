import ForShor.ShorVerification.Framework.PrimitiveSynthesis

namespace Shor

/-! # The comparator choice

Which comparator Steps 3 and 4 of the controlled modular multiplication use. `scratch` is the
existing comparator on the scratch register (Step 3 `CmpGeConst`/`CSubConst` on dataCarry and
scratch, Step 4 `cmpLtNW`); it is the default, and omitting the declaration chooses it.
`hrsPPHybrid` is the HRS streamed PhaseProduct/CT comparator, which removes the scratch register
and takes every phase product from the submission's policy.

Like `PrimitiveSynthesis` and `FullRunDesign`, these are typed *declarations*: this repository
checks their types and which combinations it admits (`Submission/PolicyCheck.lean`), not that a
circuit realises them. The hybrid is priced by the consumer's comparator overlay from the `hybrid`
block the executable prints (`Extensions/HRSHybrid`). -/

inductive ComparatorChoice where
  | scratch
  | hrsPPHybrid
  deriving BEq, DecidableEq, Repr

namespace ComparatorChoice

/-- The printed label, `none` for the default. -/
def label? : ComparatorChoice → Option String
  | .scratch => none
  | .hrsPPHybrid => some "HRS-PP-hybrid"

/-- The document, with the selection declared unless it is the default, so a policy that omits
the declaration or declares `.scratch` prints exactly the document it printed before. The label is
the submitter's declaration: nothing here proves the price. -/
def attest (choice : ComparatorChoice) (out : Lean.Json) : Lean.Json :=
  match choice.label? with
  | none => out
  | some label => out.mergeObj (Lean.Json.mkObj [("submitted_comparator", Lean.Json.str label)])

end ComparatorChoice

/-- How one of the hybrid's retained `work`/`data` transforms (Step 1, 2 or 5) is approximated.
Two different Lean-proved constructions, each with its own label; neither is the `approximate`
target of a `QftChoice`, which keeps its Python-band meaning. -/
inductive HybridCut where
  /-- The hybrid's leading-bit truncated Cooley–Tukey transform with the policy middle, cutoff `t`
  (`approxCTWith (policyMiddle P pl) t`; template `approx_qft`). -/
  | truncated (t : Nat)
  /-- ApproxQFT's leading-bit plan, cutoff `t` (`lowerPlan (leadingPlan r t)`; template
  `leading_qft`). -/
  | leadingBit (t : Nat)
  /-- ApproxQFT's order-truncated plan, cutoff `m` (`lowerPlan (truncPlan r m)`: the cross pairs of
  order `≤ m` at every split, direct `CPhase`s; template `classic_qft`; forshor_aqft's `classic m`).
  Its JSON carries `m` under the slot's parameter key `t`. -/
  | classic (m : Nat)
  deriving BEq, DecidableEq, Repr

namespace HybridCut

/-- `cut` is `truncated`, `leading_bit` or `classic`: never `approximate`, the Python band's label. -/
def json : HybridCut → Lean.Json
  | .truncated t => Lean.Json.mkObj [("cut", Lean.Json.str "truncated"), ("t", (t : Lean.Json))]
  | .leadingBit t => Lean.Json.mkObj [("cut", Lean.Json.str "leading_bit"), ("t", (t : Lean.Json))]
  | .classic m => Lean.Json.mkObj [("cut", Lean.Json.str "classic"), ("t", (m : Lean.Json))]

end HybridCut

/-- The hybrid's approximate CT: an optional cutoff per retained transform, `none`
meaning that transform is exact. Its own optional declaration, independent of the per-family
`QftChoice`; absent (or every slot `none`) means exact CT. Meaningful only with `.hrsPPHybrid`.

* `t1`, `t5`: the Step 1 and Step 5 transforms (`work` family), `t2`: the Step 2 transform (`data`
  family); each is a `HybridCut`.
* `wide`, `carry`, `accum`, `low`: the `comparator` family's `a = 1` members (`cmpWide`, the Step 3
  dataCarry translation `cmpCarry`, `cmpAccum`, `cmpLow` on lowWork), truncated CT only
  (`withCmp`).
* The comparator's `a = −M` transform has no field: it is exact only. -/
structure HybridApproxCT where
  t1 : Option HybridCut := none
  t2 : Option HybridCut := none
  t5 : Option HybridCut := none
  wide : Option Nat := none
  carry : Option Nat := none
  accum : Option Nat := none
  low : Option Nat := none
  deriving BEq, DecidableEq, Repr

namespace HybridApproxCT

/-- Some `work` transform (Step 1 or 5) carries a cutoff. -/
def cutsWork (a : HybridApproxCT) : Bool := a.t1.isSome || a.t5.isSome

/-- The `data` transform (Step 2) carries a cutoff. -/
def cutsData (a : HybridApproxCT) : Bool := a.t2.isSome

/-- Some `a = 1` comparator member carries a cutoff. -/
def cutsComparator (a : HybridApproxCT) : Bool :=
  a.wide.isSome || a.carry.isSome || a.accum.isSome || a.low.isSome

/-- The declaration in canonical form: a declaration that cuts nothing is exact CT, the same value as
omitting it (as an explicit default is for every other opt-in). -/
def canon : Option HybridApproxCT → Option HybridApproxCT
  | some a => if a == {} then none else some a
  | none => none

def json (a : HybridApproxCT) : Lean.Json :=
  let member (t : Option Nat) : Option Lean.Json := t.map fun t => HybridCut.json (.truncated t)
  let cuts : List (String × Option Lean.Json) :=
    [("t1", a.t1.map HybridCut.json), ("t2", a.t2.map HybridCut.json), ("t5", a.t5.map HybridCut.json),
     ("wide", member a.wide), ("carry", member a.carry), ("accum", member a.accum), ("low", member a.low)]
  Lean.Json.mkObj ([("schema", Lean.Json.str "forshor.hybrid-approx-ct/v2")] ++
    cuts.filterMap fun (k, v) => v.map fun j => (k, j))

/-- The document, with the cutoffs declared when there are any; exact CT adds nothing. -/
def attest (choice : Option HybridApproxCT) (out : Lean.Json) : Lean.Json :=
  match canon choice with
  | none => out
  | some a => out.mergeObj (Lean.Json.mkObj [("submitted_hybrid_approx_ct", a.json)])

end HybridApproxCT

/-- How the comparator's `a = −M` transform is built when the `comparator` QFT family is catalytic
The default is route A; the other three are the realisations of route B.
Meaningful only with `.hrsPPHybrid` and a catalytic `comparator` family. -/
inductive ScaledCatalyticRoute where
  /-- A: the proved in-place multiply by −M, then the board's exact catalytic QFT. -/
  | inPlaceMultiply
  /-- B-Y: the Cooley–Tukey recursion with the board's `LeafY` leaves. -/
  | leafY
  /-- B-ext: in-place multiply of the zero-extended half, then the merged rows. -/
  | extendedHalf
  /-- B-pp: one doubly controlled constant kick per partial product. -/
  | partialProductKicks
  deriving BEq, DecidableEq, Repr

namespace ScaledCatalyticRoute

def label : ScaledCatalyticRoute → String
  | .inPlaceMultiply => "A"
  | .leafY => "B-Y"
  | .extendedHalf => "B-ext"
  | .partialProductKicks => "B-pp"

/-- The document, with the route declared unless it is the default A. -/
def attest (route : ScaledCatalyticRoute) (out : Lean.Json) : Lean.Json :=
  if route == .inPlaceMultiply then out
  else out.mergeObj (Lean.Json.mkObj [("submitted_scaled_catalytic_route", Lean.Json.str route.label)])

end ScaledCatalyticRoute

/-- How the HRS-PP-hybrid's Step 3 compares and subtracts `N` (an opt-in
declaration). The default `borrowedHelper` is the hybrid as built (comparison on `dataCarry ++ [helper]`
by compute–copy–uncompute, four `comparator` transforms of width d+2); `flagCarry` is the flag-carry
Step 3 (forshor-hrs-hybrid `Hybrid.Step3.step3FlagG`, `SiteProvider.coreForFlag`): constant translation
by `−N` on `dataCarry ++ [flag]`, the `+N` translation controlled by the flag, `X flag`; two `comparator`
transforms of width d+2, one phase gradient, no CNOT. Meaningful only with `.hrsPPHybrid`. -/
inductive HybridStep3 where
  | borrowedHelper
  | flagCarry
  deriving BEq, DecidableEq, Repr

namespace HybridStep3

def label : HybridStep3 → String
  | .borrowedHelper => "borrowed_helper"
  | .flagCarry => "flag_carry"

/-- The document, with the Step 3 declared unless it is the default, so a policy that omits the
declaration or declares `.borrowedHelper` prints exactly the document it printed before. -/
def attest (step3 : HybridStep3) (out : Lean.Json) : Lean.Json :=
  if step3 == .borrowedHelper then out
  else out.mergeObj (Lean.Json.mkObj [("submitted_hybrid_step3", Lean.Json.str step3.label)])

end HybridStep3

open Lean Elab Term in
/-- `resolveOptional` for a declaration whose absence is not a value of its type: `some` of the
declaration's kernel value when it is declared, `none` when it is absent. A private declaration or
one of another type is an error, exactly as for every other opt-in. -/
def resolveOptionalSome (ty name : Name) (sourceModule : Option Name := none) : TermElabM Expr := do
  let value ← resolveOptional ty name name sourceModule
  if ((← getEnv).find? name).isSome then
    return mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ty) value
  return mkApp (mkConst ``Option.none [Level.zero]) (mkConst ty)

end Shor
