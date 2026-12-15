import ForShor.Extensions.HRSHybrid.ShaveJ5AqftDoc
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5Aqft
import ForShor.Emit.Reflect.Verify
import ForShor.ShorVerification.Submission.Policies.AfPp2048
import ForShor.Extensions.HRSHybrid.ShaveQftBand
import ForShor.Emit.Tests.Common

/-!
# Cells: the printed J5 full board with the approximate-QFT driver (COMPAT #18; lane B)

* On P-AF21 run 1's toy context (`Hybrid.J5Aqft.sf_ctx`), `shave_readout_round` of `driverFullDoc` instantiates
  token for token to the certified core `j5AqftCoreR P (roleChoice a) sf_ctx sf_hw0`. The drivers tested:
  - every role approximated, the scratch only, mixed, all exact;
  - with all exact, `fullDoc`, which is J5's `j5Core`.
* The printed circuit returns to the live set (`after = sf_L0`, the repair).
* Negative controls: the unrepaired core `j5AqftCore` and J5's `j5Core` differ from it, and without the release
  qubit 14 stays live.
* At the board: the record's sites and widths (work 2347 × 8190, data 2049 × 8190, scratch 4398 × 16380); the ledger
  refuses PP-19 (`work := classic 8`) and accepts `directCT 40`.
-/

namespace Shor.AFSym.Driver.Tests

open Shor Hybrid.J5Aqft Shor.QubitCount

def toyEnv : IR.Env :=
  { w := fun name =>
      if name == "a" then some 3 else if name == "N" then some sf_ctx.N
      else if name == "rounds" then some 1 else if name == "j" then some 0
      else if name == "yW" then some sf_ctx.data.width else if name == "yCap" then some sf_ctx.data.capacity
      else if name == "workW" then some sf_ctx.work.width else if name == "workCap" then some sf_ctx.work.capacity
      else if name == "scratchW" then some sf_ctx.scratch.width
      else if name == "scratchCap" then some sf_ctx.scratch.capacity else none
    a := fun _ => none
    r := fun name =>
      if name == "ctrl" then some (ExtReg.ofReg (Reg.interval sf_ctx.ctrl 1)) else if name == "y" then some sf_ctx.data
      else if name == "work" then some sf_ctx.work else if name == "scratch" then some sf_ctx.scratch
      else if name == "flag" then some (ExtReg.ofReg (Reg.interval sf_ctx.flag 1)) else none
    opaqueW := Reflect.policyOpaqueDispatch sf_P0
    coeff := AFIR.coeffDispatch sf_P0 }

def printed (d : IR.Doc) : Option LowGate :=
  match IR.instantiate d "shave_readout_round" toyEnv 4000 with
  | .ok g => some g
  | .error _ => none

def drivers : List AqftDriver :=
  [{ work := .classic 1, dataCarry := .classic 1, scratch := .classic 1 },
   { work := .directCT 1, dataCarry := .directCT 1, scratch := .directCT 1 },
   { scratch := .classic 1 }, { scratch := .directCT 2 }, { work := .classic 3, dataCarry := .directCT 2 },
   { work := .directCT 1, scratch := .classic 2 }, {},
   -- arithmeticCT: the banded AF QFT (forshor_aqft's tableCT through ofPolicyShaved)
   { work := .arithmeticCT 1 }, { dataCarry := .arithmeticCT 1 }, { scratch := .arithmeticCT 1 },
   { work := .arithmeticCT 2, scratch := .arithmeticCT 2 }, { scratch := .arithmeticCT 3, dataCarry := .classic 1 }]

/-- The printed driver round is the certified repaired core. -/
def agrees (a : AqftDriver) : Bool :=
  (printed (driverFullDoc sf_P0 a)).any fun g => Reflect.lowGateAgrees g (j5AqftCoreR sf_P0 (roleChoice a) sf_ctx sf_hw0)

#guard drivers.all agrees
-- all exact: J5's printed round, J5's core
#guard (printed (driverFullDoc sf_P0 {})).any fun g => Reflect.lowGateAgrees g (j5Core sf_P0 sf_ctx sf_hw0)
-- the printed circuit returns to the live set (the repair, P-AF21 run 1's counterexample)
#guard drivers.all fun a => (printed (driverFullDoc sf_P0 a)).any fun g => after g true sf_L0 == sf_L0
-- negative controls: a non-exact scratch differs from the unrepaired core and from J5's; without the release the
-- unit (qubit 14) stays live
#guard [({ scratch := .classic 1 } : AqftDriver), { scratch := .directCT 2 }].all fun a =>
  (printed (driverFullDoc sf_P0 a)).any fun g =>
    !Reflect.lowGateAgrees g (j5AqftCore sf_P0 (roleChoice a) sf_ctx sf_hw0) && !Reflect.lowGateAgrees g (j5Core sf_P0 sf_ctx sf_hw0)
#guard (printed { driverFullDoc sf_P0 { scratch := .classic 1 } with
    templates := (fullDoc sf_P0).templates.map (fun t => if t.name == "shave_readout_round" then
        { t with body := (driverNode { scratch := .classic 1 } true true t.body).1 } else t) ++
      [IR.HRSHybrid.leadingQftTemplate, IR.HRSHybrid.classicQftTemplate] }).any fun g =>
  decide (14 ∈ after g true sf_L0)

-- the peak (P-AF21p / P-AF21q's claims) on the toy context, both negation methods: the core returns to `L` and peaks
-- no higher than J5's, `arithmeticCT` on the scratch included
def sf_PS : ShorLoweringPolicy := { sf_P0 with negation := .scratch }
#guard [sf_P0, sf_PS].all fun P => drivers.all fun a =>
  after (j5AqftCoreR P (roleChoice a) sf_ctx sf_hw0) true sf_L0 == sf_L0 &&
    decide (peak (scratchFor P.negation) (j5AqftCoreR P (roleChoice a) sf_ctx sf_hw0) true sf_L0 ≤
      peak (scratchFor P.negation) (j5Core P sf_ctx sf_hw0) true sf_L0)

/-! ## `arithmeticCT` is the banded AF QFT (register level, three policies) -/

def k2P : ShorLoweringPolicy := Emit.Tests.smallPolicy
def twoBand : ShorLoweringPolicy where
  bands := [⟨6, (standardLoweringSetup 3 (by decide)).table⟩, ⟨3, (standardLoweringSetup 2 (by decide)).table⟩]
  sorted := by decide
def afLow : ShorLoweringPolicy where
  bands := [⟨16, PolicySubmission.Policies.AfPp2048.t0.table⟩, ⟨9, PolicySubmission.Policies.AfPp2048.t1.table⟩,
    ⟨4, PolicySubmission.Policies.AfPp2048.t2.table⟩]
  sorted := by decide

/-- `FourierChoice.circuit (.arithmeticCT t)` (forshor_aqft's `tableCT`) and the printed `bandedQFT` at `t`, on
`[0, w)` with a two-qubit reserve. -/
def tableIsBand (P : ShorLoweringPolicy) (w t : ℕ) : Bool :=
  let L := PhaseProductLowerer.ofPolicyShaved P
  if h : Shor.Disjoint (Reg.interval 0 w) (Reg.interval w 2) then
    let r := ExtReg.withReserve (Reg.interval 0 w) (Reg.interval w 2) h
    if hc : (L.qftWorkspaceNeed r.width).1 + (L.qftWorkspaceNeed r.width).2 ≤ r.capacity then
      Reflect.lowGateAgrees ((ArithmeticAQFT.FourierChoice.arithmeticCT t).circuit L r ⟨hc⟩) (Hybrid.QftBand.bandedQFT L t r ⟨hc⟩)
    else false
  else false

#guard [(2, 1), (3, 1), (5, 2), (8, 2), (8, 3), (11, 2), (16, 3), (16, 8)].all fun (w, t) => tableIsBand k2P w t
#guard [(7, 2), (12, 3), (19, 4)].all (fun (w, t) => tableIsBand twoBand w t) &&
  [(9, 2), (17, 3), (24, 5)].all fun (w, t) => tableIsBand afLow w t

/-! ## At the board (n = 2048, δ = 1e-2) -/

#guard (driverRows true { work := .directCT 40, dataCarry := .directCT 40, scratch := .directCT 40 }).toOption.map
    (·.map fun (r, _, w, n, _) => (r, w, n)) ==
  some [("work", 2347, 8190), ("dataCarry", 2049, 8190), ("scratch", 4398, 16380)]
#guard (driverRows false { scratch := .directCT 40 }).toOption.map (·.map fun (r, _, w, n, _) => (r, w, n)) ==
  some [("scratch", 4398, 16380)]
-- PP-19 (`work := classic 8`): over the pool; `directCT 40` on every role fits
#guard (recordJson true { work := .classic 8 }).toOption.isNone
#guard (recordJson true { work := .directCT 40, dataCarry := .directCT 40, scratch := .directCT 40 }).toOption.isSome
#guard (recordJson false { work := .directCT 40 }).toOption.isSome
#guard (recordJson true { work := .arithmeticCT 40, scratch := .arithmeticCT 40 }).toOption.isSome

end Shor.AFSym.Driver.Tests
