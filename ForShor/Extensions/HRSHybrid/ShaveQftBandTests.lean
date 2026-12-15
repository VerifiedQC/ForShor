import ForShor.Extensions.HRSHybrid.Proofs.ShaveQftBand
import ForShor.Emit.Reflect.AFQftBand
import ForShor.Emit.Reflect.AFQuotientKick
import ForShor.Emit.Reflect.Verify
import ForShor.Emit.Tests.Common
import ForShor.Emit.Tests.ShaveShor
import ForShor.ShorVerification.Submission.ShaveJ5Tree
import ForShor.ShorVerification.Submission.Policies.AfPp2048

/-!
# Cells: the banded AF QFT (A4 under `.shave`)

* The template `shave_qft_band_ext` instantiates to `bandedQFT` (`Reflect.lowGateAgrees`) at small widths and cuts,
  for three policies.
* At a cut at least every half, `bandedQFT` is `lowerQFT`, the exact print. Below it, it is not.
* `cutFor` at `max_error = 25e-5` on the AfPp2048 J5 families gives submissions' cuts (M6_REPORT §M6g): data 34,
  work 35, scratch 36, exponent 23. The family bounds round to M6g's figures, and the cut one lower does not fit.
-/

namespace Hybrid.QftBand.Tests

open Shor Hybrid.QftBand PolicySubmission.Policies

def k2P : ShorLoweringPolicy := Emit.Tests.smallPolicy
def twoBand : ShorLoweringPolicy where
  bands := [⟨6, (standardLoweringSetup 3 (by decide)).table⟩, ⟨3, (standardLoweringSetup 2 (by decide)).table⟩]
  sorted := by decide
def afLow : ShorLoweringPolicy where
  bands := [⟨16, AfPp2048.t0.table⟩, ⟨9, AfPp2048.t1.table⟩, ⟨4, AfPp2048.t2.table⟩]
  sorted := by decide

/-- The register `[0, w)` with a two-qubit reserve, its exact AF QFT and its banded AF QFT at `c`. -/
def real (P : ShorLoweringPolicy) (w c : ℕ) : Option (ExtReg × LowGate × LowGate) :=
  let L := PhaseProductLowerer.ofPolicyShaved P
  if h : Shor.Disjoint (Reg.interval 0 w) (Reg.interval w 2) then
    let r := ExtReg.withReserve (Reg.interval 0 w) (Reg.interval w 2) h
    if hc : (L.qftWorkspaceNeed r.width).1 + (L.qftWorkspaceNeed r.width).2 ≤ r.capacity then
      some (r, L.lowerQFT r ⟨hc⟩, bandedQFT L c r ⟨hc⟩)
    else none
  else none

def templateAgrees (P : ShorLoweringPolicy) (w c : ℕ) : Bool :=
  match real P w c with
  | none => false
  | some (r, _, g) =>
      match IR.instantiate (AFSym.bandDoc P) "shave_qft_band_ext"
          { w := fun n => if n == "w" then some w else if n == "c" then some c else none, a := fun _ => none
            r := fun n => if n == "r" then some r else none
            opaqueW := AFSym.opaqueFn, coeff := AFIR.coeffDispatch P } 4096 with
      | .error _ => false
      | .ok g' => Reflect.lowGateAgrees g' g

def exactAt (P : ShorLoweringPolicy) (w c : ℕ) : Bool :=
  match real P w c with
  | none => false
  | some (_, e, g) => Reflect.lowGateAgrees g e

#guard [(2, 1), (3, 1), (5, 1), (5, 2), (8, 2), (8, 3), (11, 2), (16, 3), (16, 8)].all fun (w, c) => templateAgrees k2P w c
#guard [(7, 2), (12, 3), (19, 4)].all (fun (w, c) => templateAgrees twoBand w c) &&
  [(9, 2), (17, 3), (24, 5)].all fun (w, c) => templateAgrees afLow w c
-- `c ≥` every half: the exact print; a smaller cut changes it
#guard [(2, 1), (5, 3), (8, 4), (11, 6), (16, 8)].all fun (w, c) => exactAt k2P w c
#guard [(5, 2), (8, 3), (11, 3), (16, 7)].all fun (w, c) => !exactAt k2P w c

/-! ## Cuts at the AfPp2048 J5 families (`max_error` 25e-5, M6g) -/

def ε : ℚ := 25 / 100000
def dataSites : List (ℕ × ℕ) := [(2049, 8190)]
def workSites : List (ℕ × ℕ) := [(2347, 8190)]
def scratchSites : List (ℕ × ℕ) := [(4398, 16380)]
def exponentSites : List (ℕ × ℕ) := [(4095, 1)]

#guard cutFor ε dataSites 64 == some 34 && cutFor ε workSites 64 == some 35
-- Keep the core quotient census synchronized with the hybrid printer's sites, family and cut.
#guard [FullRunDesign.quotientBandedDataCatalyticWork, .quotientFallbackDataCatalyticWork].all fun d =>
  match ShaveRule.approxFamilies d, AFSym.boardSites true "data" with
  | [("data", e)], .ok sites => sites == [(AF.Quotient.Kick.dataW, 2 * AF.Quotient.Kick.rounds)] &&
      cutFor (ceilingQ e) sites == some (AF.Quotient.Kick.dataCut d)
  | _, _ => false
#guard cutFor ε scratchSites 64 == some 36 && cutFor ε exponentSites 64 == some 23
-- M6g's bounds (1.86e-4, 1.57e-4, 1.89e-4, 1.90e-4), to three digits
#guard (185 / 1000000 : ℚ) < familyBound dataSites 34 && familyBound dataSites 34 < 187 / 1000000
#guard (156 / 1000000 : ℚ) < familyBound workSites 35 && familyBound workSites 35 < 158 / 1000000
#guard (188 / 1000000 : ℚ) < familyBound scratchSites 36 && familyBound scratchSites 36 < 190 / 1000000
#guard (189 / 1000000 : ℚ) < familyBound exponentSites 23 && familyBound exponentSites 23 < 191 / 1000000

/-! ## The board's sites, read from the printed templates

`AFSym.boardSites` walks `shave_shor` (coherent) or `rounds` × `shave_readout_round` (semiclassical) at the board
instance. These are the sites above, so the cuts follow from the printed circuit. -/

#guard AFSym.boardSites false "data" == .ok dataSites && AFSym.boardSites false "work" == .ok workSites
#guard AFSym.boardSites false "scratch" == .ok scratchSites && AFSym.boardSites false "exponent" == .ok exponentSites
#guard AFSym.boardSites true "data" == .ok dataSites && AFSym.boardSites true "scratch" == .ok scratchSites
-- the semiclassical readout has no exponent transform
#guard AFSym.boardSites true "exponent" == .ok []

/-! ## The banded full board -/

-- no banded family: the document is `fullDoc`
#guard AFSym.bandFullDoc k2P [] == AFSym.fullDoc k2P
-- a banded family: its calls are rewritten in both entry templates, the others are not
def countCalls (name : String) : IR.Node → ℕ
  | .call t _ _ _ => if t == name then 1 else 0
  | .seq b => (b.attach.map fun ⟨n, _⟩ => countCalls name n).sum
  | .adj b => countCalls name b
  | .cond _ a b => countCalls name a + countCalls name b
  | .loop _ _ _ b => countCalls name b
  | .op .. => 0

def entryOf (d : IR.Doc) (n : String) : Option IR.Template := d.templates.find? (·.name == n)

#guard (entryOf (AFSym.bandFullDoc k2P ["data"]) "shave_shor").map (fun t => countCalls "shave_qft_band_ext" t.body) == some 2
#guard (entryOf (AFSym.bandFullDoc k2P ["data", "work", "scratch", "exponent"]) "shave_shor").map
  (fun t => (countCalls "shave_qft_band_ext" t.body, countCalls "shave_qft_ext" t.body)) == some (9, 0)
#guard (entryOf (AFSym.bandFullDoc k2P ["scratch"]) "shave_readout_round").map
  (fun t => (countCalls "shave_qft_band_ext" t.body, countCalls "shave_qft_ext" t.body)) == some (4, 4)
#guard (entryOf (AFSym.bandFullDoc k2P ["work"]) "shave_shor").map (·.wParams.getLast?) == some (some "cut_work")
#guard (AFSym.bandFullDoc k2P ["data"]).wellFormed

/-! ## The whole banded J5 board, printed = lowered

`bandFullDoc` / `treeBandFullDoc` instantiated at the small instance (`a = 2`, `N = 15`, the AF reference layout) is,
gate by gate, `lowerGateBand` of the J5 gate (`circuitOf`'s gate and workspace) with the same cuts. This holds for the
policy's lowerer and for a tree's, and for the coherent board with every family banded. With no family banded it is
`circuitOf`. -/

open PhaseProductLowerer.ReferenceAF Emit.Tests.ShaveShor in
/-- The cut of a register at the small instance: data (`y` grown), work, scratch, exponent `x`. -/
def cutsAt (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) (cd cw cs cx : ℕ) : ExtReg → Option ℕ :=
  fun r =>
    if r.active.qubits == ((data L inst m).grow 1).active.qubits then some cd
    else if r.active.qubits == (work L inst m).active.qubits then some cw
    else if r.active.qubits == (scratch L inst m).active.qubits then some cs
    else if r.active.qubits == (x L inst m).active.qubits then some cx
    else none

open Emit.Tests.ShaveShor in
def bandEnv (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m cd cw cs cx : ℕ) : IR.Env :=
  { afEnv P inst m with w := fun n =>
      if n == "cut_data" then some cd else if n == "cut_work" then some cw
      else if n == "cut_scratch" then some cs else if n == "cut_exponent" then some cx else (afEnv P inst m).w n }

def allFour : List String := ["data", "work", "scratch", "exponent"]

open PhaseProductLowerer.ReferenceAF Emit.Tests.ShaveShor in
def boardAgrees (P : ShorLoweringPolicy) (cd cw cs cx : ℕ) : Bool :=
  let h := ready_shaved P 1 Emit.Tests.smallInst 2
  let L := PhaseProductLowerer.ofPolicyShaved P
  match IR.instantiate (AFSym.bandFullDoc P allFour) "shave_shor" (bandEnv P Emit.Tests.smallInst 2 cd cw cs cx) 4000 with
  | .error _ => false
  | .ok g => Reflect.lowGateAgrees g (lowerGateBand L (cutsAt L Emit.Tests.smallInst 2 cd cw cs cx) (h.layout.gateAF 1) h.lowering)

open PhaseProductLowerer.ReferenceAF Emit.Tests.ShaveShor in
def treeBoardAgrees (P : ShorLoweringPolicy) (t : ShorLoweringTree) (cd cw cs cx : ℕ) : Bool :=
  let h := ready_treeShaved P t 1 Emit.Tests.smallInst 2
  let L := PhaseProductLowerer.ofTreeShaved P t
  match IR.instantiate (AFSym.treeBandFullDoc P t allFour) "shave_shor" (bandEnv P Emit.Tests.smallInst 2 cd cw cs cx) 4000 with
  | .error _ => false
  | .ok g => Reflect.lowGateAgrees g (lowerGateBand L (cutsAt L Emit.Tests.smallInst 2 cd cw cs cx) (h.layout.gateAF 1) h.lowering)

def tK2 : ShorLoweringTree := .node 0 3 ![.leaf, .bands, .node 0 3 ![.leaf, .leaf, .bands]]

#guard boardAgrees k2P 1 1 1 1 && boardAgrees k2P 2 1 2 1
#guard boardAgrees (standardPolicy 3 (by decide)) 1 2 1 2
#guard treeBoardAgrees k2P tK2 1 1 1 1 && treeBoardAgrees k2P .bands 2 1 2 1
-- a large cut is the exact board (`circuitOf`), and a cut of 1 is not
open PhaseProductLowerer.ReferenceAF Emit.Tests.ShaveShor in
#guard match IR.instantiate (AFSym.bandFullDoc k2P allFour) "shave_shor" (bandEnv k2P Emit.Tests.smallInst 2 64 64 64 64) 4000 with
  | .ok g => Reflect.lowGateAgrees g (circuitOf (ready_shaved k2P 1 Emit.Tests.smallInst 2))
  | .error _ => false
open PhaseProductLowerer.ReferenceAF Emit.Tests.ShaveShor in
#guard match IR.instantiate (AFSym.bandFullDoc k2P allFour) "shave_shor" (bandEnv k2P Emit.Tests.smallInst 2 1 1 1 1) 4000 with
  | .ok g => !Reflect.lowGateAgrees g (circuitOf (ready_shaved k2P 1 Emit.Tests.smallInst 2))
  | .error _ => false
-- the tree's need is zero, so the statement covers it
example (P : ShorLoweringPolicy) (t : ShorLoweringTree) : (PhaseProductLowerer.ofTreeShaved P t).need = AF.zeroNeed := rfl
example (P : ShorLoweringPolicy) : (PhaseProductLowerer.ofPolicyShaved P).need = AF.zeroNeed := rfl

/-! ## The rule and the printed record -/

def c25 : ErrorCeiling := ⟨25, 5, by decide, by decide, by decide⟩
def apx : QftChoice := ⟨.rossSelinger, .approximate c25⟩

open Shor.ShaveRule in
#guard shaveQftBand .shave false true { data := some apx, work := some apx, scratch := some apx } &&
  shaveQftBand .shave false false { exponent := some apx } &&
  !shaveQftBand .shave false true { exponent := some apx } &&
  !shaveQftBand .shave false false { comparator := some apx } &&
  !shaveQftBand .shave true false { data := some apx } &&
  shaveQftBand .grow true true { comparator := some apx } &&
  shaveQftBand .shave true true { data := some ⟨.rossSelinger, .exact⟩ }
#guard (Shor.ShaveRule.approxFamilies { data := some apx, work := some ⟨.rossSelinger, .exact⟩, exponent := some apx }).map
  (·.1) == ["data", "exponent"]

open Lean in
def cutOf (j : Json) (i : ℕ) : Option ℕ :=
  ((j.getObjValD "families").getArrVal? i |>.toOption).bind fun r => (r.getObjValAs? ℕ "cut").toOption

#guard match bandRecordJson false [("data", c25), ("exponent", c25)] with
  | .ok j => cutOf j 0 == some 34 && cutOf j 1 == some 23
  | .error _ => false
#guard match bandRecordJson true [("data", c25), ("work", c25), ("scratch", c25)] with
  | .ok j => cutOf j 0 == some 34 && cutOf j 1 == some 35 && cutOf j 2 == some 36 &&
      (((j.getObjValD "families").getArrVal? 0).toOption.bind fun r => (r.getObjValAs? String "bound_upper").toOption) ==
        some "185785e-9"
  | .error _ => false
#guard (match bandRecordJson true [("exponent", c25)] with | .ok _ => false | .error e => e.startsWith "R:shave-qft-band")
#guard (match bandRecordJson false [("comparator", c25)] with | .ok _ => false | .error e => e.startsWith "R:shave-qft-band")

end Hybrid.QftBand.Tests
