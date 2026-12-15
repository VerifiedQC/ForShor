import ForShor.Extensions.HRSHybrid.ShaveJ5AqftKick
import ForShor.Extensions.HRSHybrid.ShaveJ5AqftDocTests

/-!
# Cells: J5 + driver + kick forms (lane B, build 17), on P-AF21 run 1's toy context

* Every scope off: `j5AqftCoreRK` = `j5AqftCoreR`, and `j5CoreK` = `j5Core`, token for token.
* Kick scopes on (AF-B2u, AF-B2r on the products, the steps and the exact QFT families), for 12 drivers:
  - the kick-form driver core returns to its live set, the catalyst resident;
  - it peaks no higher than J5's kick-form core.
  This is the shape of the composed peak claim.
-/

namespace Hybrid.J5Aqft.KickTests

open Shor Hybrid.J5Aqft Shor.QubitCount Shor.AF.KickForm Shor.AF.KickLower Shor.AFSym.Driver Shor.AFSym.Driver.Tests

/-- The toy classifier (`KickBoards.j5Classifier`'s rule on `sf_ctx`'s registers). -/
def toyCls : Classifier where
  site ctrl x z :=
    let dc := (sf_ctx.data.grow 1).active
    match ctrl with
    | some _ => if x = sf_ctx.data.active ∧ z = sf_ctx.work.active then some .step1
        else if x = dc ∧ z = sf_ctx.work.active then some .step5 else none
    | none => if x = sf_ctx.work.active ∧ z = dc then some .step2
        else if x = sf_ctx.work.active ∧ z = sf_ctx.scratch.active then some .step4 else none
  qft r := if r.active = sf_ctx.work.active then some .qftWork
    else if r.active = (sf_ctx.data.grow 1).active then some .qftData
    else if r.active = sf_ctx.scratch.active then some .qftScratch else none
  prod _ _ _ := none

/-- A run above the toy's qubits (18..), the transient on the scratch's first qubit (8), as `KickBoards.j5Run`. -/
def toyRun (σ : KScopes) (p : KParams) : KRun :=
  { p := p, lay := Shor.AF.KickBoards.runLayout σ p 18 (some 8), σ := σ }

def off : KScopes := fun _ => none
def allOf (f : Form) : KScopes := fun s => match s with
  | .product | .step1 | .step2 | .step4 | .step5 | .qftData | .qftWork | .qftScratch => some f
  | _ => none
def p6 : KParams := { W := 6, g := 0 }

-- every scope off: the non-kick cores
#guard drivers.all fun a =>
  Reflect.lowGateAgrees (j5AqftCoreRK sf_P0 (toyRun off p6) toyCls (roleChoice a) sf_ctx sf_hw0)
    (j5AqftCoreR sf_P0 (roleChoice a) sf_ctx sf_hw0)
#guard Reflect.lowGateAgrees (j5CoreK sf_P0 (toyRun off p6) toyCls sf_ctx sf_hw0) (j5Core sf_P0 sf_ctx sf_hw0)

/-- The live set with the run's catalyst resident. -/
def L0 (k : KRun) : Finset ℕ := sf_L0 ∪ regQubitSet k.lay.cat

def walkOK (σ : KScopes) (a : AqftDriver) : Bool :=
  let k := toyRun σ p6
  let g := j5AqftCoreRK sf_P0 k toyCls (roleChoice a) sf_ctx sf_hw0
  after g true (L0 k) == L0 k &&
    decide (peak (scratchFor sf_P0.negation) g true (L0 k) ≤
      peak (scratchFor sf_P0.negation) (j5CoreK sf_P0 k toyCls sf_ctx sf_hw0) true (L0 k))

#guard [allOf .b2u, allOf (.b2r 2), allOf (.b2r 1)].all fun σ => drivers.all (walkOK σ)

/-! ## The printed J5 + driver kick document is the construction -/

def printedK (a : AqftDriver) (σ : KScopes) : Option LowGate :=
  let k := toyRun σ p6
  match KSym.instantiateKL (driverDocK sf_P0 a σ p6) (.gadget k.p k.lay) "kick_readout_round" toyEnv with
  | .ok g => some g
  | .error _ => none

def mixed : KScopes := fun s => match s with
  | .step1 | .step5 => some (.b2r 3) | .qftWork => some (.b2r 0) | .step2 => some .b2u | _ => none

#guard [allOf .b2u, allOf (.b2r 2), mixed].all fun σ => drivers.all fun a =>
  (printedK a σ).any fun g => Reflect.lowGateAgrees g (j5AqftCoreRK sf_P0 (toyRun σ p6) toyCls (roleChoice a) sf_ctx sf_hw0)
-- with no approximated role the document is K's J5 kick document, the kick-form J5 core
#guard [allOf .b2u, mixed].all fun σ => (printedK {} σ).any fun g =>
  Reflect.lowGateAgrees g (j5CoreK sf_P0 (toyRun σ p6) toyCls sf_ctx sf_hw0)
-- negative control: the kick document without the driver differs from the driver core
#guard !((printedK {} (allOf .b2u)).any fun g =>
  Reflect.lowGateAgrees g (j5AqftCoreRK sf_P0 (toyRun (allOf .b2u) p6) toyCls (roleChoice { scratch := .classic 1 }) sf_ctx sf_hw0))

end Hybrid.J5Aqft.KickTests
