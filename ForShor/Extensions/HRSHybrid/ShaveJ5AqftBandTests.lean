import ForShor.Extensions.HRSHybrid.ShaveJ5AqftBand
import ForShor.Extensions.HRSHybrid.ShaveJ5AqftKickTests

/-!
# Cells: J5 + driver + banded families (lane B, build 19), on P-AF21 run 1's toy context

* `driverBandDoc`'s `shave_readout_round`, at the cut parameters `cut_<family>`, = `j5AqftCoreRB` token for token, for
  drivers beside a banded family the driver leaves exact.
* No band: `j5AqftCoreR`.
* Kick form: `driverBandDocK` read back through `KSym.instantiateKL` = `j5AqftCoreRKB`.
* Negative control: the doc without the band differs from the banded core.
-/

namespace Hybrid.J5Aqft.BandTests

open Shor Hybrid.J5Aqft Shor.QubitCount Shor.AF.KickForm Shor.AF.KickLower Shor.AFSym.Driver Shor.AFSym.Driver.Tests
  Hybrid.J5Aqft.KickTests

def envCuts (cuts : List (String × ℕ)) : IR.Env :=
  cuts.foldl (fun e (f, c) => e.bindW (AFSym.cutParam f) c) toyEnv

def printedB (a : AqftDriver) (cuts : List (String × ℕ)) : Option LowGate :=
  match IR.instantiate (driverBandDoc sf_P0 a (cuts.map (·.1))) "shave_readout_round" (envCuts cuts) 4000 with
  | .ok g => some g
  | .error _ => none

/-- (driver, banded families) pairs: the band on a family the driver leaves exact. -/
def pairs : List (AqftDriver × List (String × ℕ)) :=
  [({ scratch := .classic 1 }, [("work", 1)]), ({ work := .directCT 1 }, [("data", 1), ("scratch", 2)]),
   ({ dataCarry := .arithmeticCT 1 }, [("scratch", 1)]), ({ scratch := .directCT 2 }, [("work", 2), ("data", 1)]),
   ({}, [("work", 1)])]

#guard pairs.all fun (a, cuts) => (printedB a cuts).any fun g =>
  Reflect.lowGateAgrees g (j5AqftCoreRB sf_P0 (roleChoice a) cuts sf_ctx sf_hw0)
#guard drivers.all fun a => Reflect.lowGateAgrees (j5AqftCoreRB sf_P0 (roleChoice a) [] sf_ctx sf_hw0)
  (j5AqftCoreR sf_P0 (roleChoice a) sf_ctx sf_hw0)
-- negative control: the band is in the printed circuit (the toy's work and data registers are 2 wide, where every cut
-- is exact; the 6-wide scratch at cut 1 is not)
#guard !((printedB { work := .directCT 1 } []).any fun g =>
  Reflect.lowGateAgrees g (j5AqftCoreRB sf_P0 (roleChoice { work := .directCT 1 }) [("scratch", 1)] sf_ctx sf_hw0))

def printedBK (a : AqftDriver) (cuts : List (String × ℕ)) (σ : KScopes) : Option LowGate :=
  let k := toyRun σ p6
  match KSym.instantiateKL (driverBandDocK sf_P0 a (cuts.map (·.1)) σ p6) (.gadget k.p k.lay) "kick_readout_round"
      (envCuts cuts) with
  | .ok g => some g
  | .error _ => none

#guard [allOf .b2u, mixed].all fun σ => pairs.all fun (a, cuts) => (printedBK a cuts σ).any fun g =>
  Reflect.lowGateAgrees g (j5AqftCoreRKB sf_P0 (toyRun σ p6) toyCls (roleChoice a) cuts sf_ctx sf_hw0)

end Hybrid.J5Aqft.BandTests
