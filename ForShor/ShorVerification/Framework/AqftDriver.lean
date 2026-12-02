import ForShor.ShorVerification.Framework.ComparatorChoice

namespace Shor

/-! # The approximate-QFT driver (forshor_aqft `FourierChoice`)

forshor_aqft's `ArithmeticAQFT.FourierChoice`, one per Fourier **role** of the controlled modular
multiplication: `work` (Step 1 inverse QFT, Step 5 QFT), `dataCarry` (Step 2 QFT and inverse) and
`scratch` (the four Step 4 transforms of the scratch comparator). The same choice is used at every
occurrence of a role, an inverse site by its adjoint. Absent (or every role `exact`) is the run as
built: omission and the explicit all-exact value print the same document.

This is a different declaration from the hybrid's own approximate CT (`HybridApproxCT`: a cutoff
per *slot*, two fixed constructions) and from a family's `QftChoice` (the Python band). Its proofs
come from forshor-hrs-hybrid (`integration/AqftDriver.lean`, `integration/AqftReferencePeak.lean`), vendored
into `Extensions/HRSHybrid/Vendor/DriverProofs/`, built by CI and audited by `scripts/AxiomCheck.lean`:

* reference core: `aqftLowSpec` (error `2 ε_work + 2 ε_dataCarry + 4 ε_scratch + stepErr 1600 η`,
  forshor_aqft's `core_total_error_1600`), `aqftMeasured_dist` (the measured run), and the peak;
* hybrid: `aqftHybridLowCore` (error and peak), `aqftHybridMeasured_dist`/`_fact`. On the hybrid a
  role's choice is realised in the role's slots: `directCT t` is ApproxQFT's leading-bit plan
  (`leading_bit` cut), `arithmeticCT t` is the leading-bit CT with the policy's phase products
  (`truncated` cut), `classic m` is ApproxQFT's order-truncated plan (`classic` cut,
  template `classic_qft`; hybrid `classicSlot`, census label `Hybrid.Template.classicQft`).

Like the other opt-ins this is a typed *declaration*; `Submission/PolicyCheck.lean` decides which
combinations are admitted. -/

/-- Mirrors `ArithmeticAQFT.FourierChoice` constructor for constructor. -/
inductive AqftChoice where
  | exact
  /-- Keep the cross pairs of order `≤ m` at every Cooley–Tukey split (`truncPlan r m`). -/
  | classic (m : Nat)
  /-- Direct phases on the retained `t` high bits of each half at every split (`leadingPlan r t`). -/
  | directCT (t : Nat)
  /-- The same retained bits, through the policy's phase-product compiler (`tableCT`). -/
  | arithmeticCT (t : Nat)
  deriving BEq, DecidableEq, Repr

namespace AqftChoice

def isExact : AqftChoice → Bool
  | .exact => true
  | _ => false

/-- forshor_aqft's `ParameterOK`: every approximate choice has a positive cutoff or retention. -/
def parameterOK : AqftChoice → Bool
  | .exact => true
  | .classic n | .directCT n | .arithmeticCT n => 0 < n

/-- The construction label and its parameter, `none` for `exact`. -/
def json? : AqftChoice → Option Lean.Json
  | .exact => none
  | .classic m => some (Lean.Json.mkObj [("choice", Lean.Json.str "classic"), ("m", (m : Lean.Json))])
  | .directCT t => some (Lean.Json.mkObj [("choice", Lean.Json.str "directCT"), ("t", (t : Lean.Json))])
  | .arithmeticCT t =>
      some (Lean.Json.mkObj [("choice", Lean.Json.str "arithmeticCT"), ("t", (t : Lean.Json))])

/-- The hybrid's realisation of a role's choice in one of its `work`/`data` slots (`none`: exact). -/
def hybridCut? : AqftChoice → Option HybridCut
  | .exact => none
  | .classic m => some (.classic m)
  | .directCT t => some (.leadingBit t)
  | .arithmeticCT t => some (.truncated t)

end AqftChoice

/-- The driver: one choice per role, `exact` by default. -/
structure AqftDriver where
  work : AqftChoice := .exact
  dataCarry : AqftChoice := .exact
  scratch : AqftChoice := .exact
  deriving BEq, DecidableEq, Repr

namespace AqftDriver

/-- The roles in a fixed order, with their names. -/
def roles (a : AqftDriver) : List (String × AqftChoice) :=
  [("work", a.work), ("dataCarry", a.dataCarry), ("scratch", a.scratch)]

/-- Canonical form: a driver that approximates nothing is omission. -/
def canon : Option AqftDriver → Option AqftDriver
  | some a => if a == {} then none else some a
  | none => none

def json (a : AqftDriver) : Lean.Json :=
  Lean.Json.mkObj ([("schema", Lean.Json.str "forshor.aqft-driver/v1")] ++
    a.roles.filterMap fun (k, c) => c.json?.map fun j => (k, j))

/-- The document, with the driver declared when it approximates some role; all-exact adds nothing. -/
def attest (choice : Option AqftDriver) (out : Lean.Json) : Lean.Json :=
  match canon choice with
  | none => out
  | some a => out.mergeObj (Lean.Json.mkObj [("submitted_aqft_driver", a.json)])

/-- The hybrid's slot cutoffs the driver selects (`t1 = t5` from `work`, `t2` from `dataCarry`). -/
def hybridCuts (a : AqftDriver) : HybridApproxCT :=
  { t1 := a.work.hybridCut?, t2 := a.dataCarry.hybridCut?, t5 := a.work.hybridCut? }

/-- The hybrid's effective approximate CT: the submission's own cutoffs with the driver's roles
filled in. The driver and the cutoffs never name the same slot (`R:aqft-stacked`), so this is a
disjoint union. -/
def mergeInto (a : Option AqftDriver) (ct : Option HybridApproxCT) : Option HybridApproxCT :=
  match canon a with
  | none => ct
  | some a =>
    let c := ct.getD {}
    let d := a.hybridCuts
    HybridApproxCT.canon (some { c with
      t1 := c.t1.orElse fun _ => d.t1, t2 := c.t2.orElse fun _ => d.t2,
      t5 := c.t5.orElse fun _ => d.t5 })

end AqftDriver

end Shor
