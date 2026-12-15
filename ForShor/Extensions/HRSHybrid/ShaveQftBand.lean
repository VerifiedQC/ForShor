import ApproxPolicyCore
import PolicyQFTCore
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed
import ForShor.Emit.Reflect.AFQftBand

/-!
# Approximate Ross–Selinger QFT families under `.shave`: the banded AF transform (COMPAT A4)

An approximate family `⟨rossSelinger, approximate ε⟩` under `.shave` is priced, and printed, as the **banded** AF
QFT. This is ApproxQFT's leading-bit Cooley–Tukey transform `approxCTWith` at a cut `c`, with J5's own twiddle as
the middle:
- `policyMiddle (ofPolicyShaved P)` on the two one-qubit pools `lowerQFT` takes from the register's reserve
  (`reservePools`);
- each split node's product is on the top `min(lo, c)` / `min(hi, c)` bits of its halves;
- a node with both halves `≤ c` is the exact node. With `c ≥` every half, `bandedQFT` is `lowerQFT`
  (`scaledCT_policy_eq_lowerQFTPlan`).

* `familyBound sites c = Σ calls · ctBound(w, c)` over the family's `(width, calls)` sites. `ctBound` is ApproxQFT's
  certified bound: `44/7` times the summed exact dropped turns, capped at `2`.
* `cutFor ε sites` is the least `c ≥ 1` with `familyBound sites c ≤ ε` (submissions' `shave_qft_band.py` choice).
* **Statement** `ShaveQftBandStmt`: for any ancilla-free lowerer (the policy's and the tree's), on states whose pools
  are clean, `bandedQFT` is within `ctBound(|r|, c)` of `lowerQFT`, the printed exact transform. Proof: `Proofs/ShaveQftBand.lean`, by hand from lemma 8
  (`approxCTWith_error_on`).

Not claimed here: the run-level composition of the family allowances (submissions' ledger, as at `.grow`) and the
banded run's qubit peak (cells only).
-/

namespace Hybrid
namespace QftBand

open Shor ArithmeticAQFT

/-- The two pools `lowerQFT` uses: `qftXWork` / `qftZWork` of the register's reserve. -/
def reservePools (L : PhaseProductLowerer) (r : ExtReg) (h : L.QFTReserveOK r) : PolicyPools :=
  ⟨L.qftXWork r, L.qftZWork r, h.explicitWorkspace.work_disjoint⟩

/-- **The banded AF QFT** of `r` at cut `c`. -/
def bandedQFT (L : PhaseProductLowerer) (c : ℕ) (r : ExtReg) (h : L.QFTReserveOK r) : LowGate :=
  approxCTWith (policyMiddle L (reservePools L r h)) c r.active

/-- A family's bound at cut `c`: `Σ calls · ctBound(w, c)` over its `(width, calls)` sites. -/
def familyBound (sites : List (ℕ × ℕ)) (c : ℕ) : ℚ :=
  (sites.map fun s => (s.2 : ℚ) * ctBound s.1 c).sum

/-- The least cut `1 ≤ c ≤ cmax` whose family bound fits `maxErr`. -/
def cutFor (maxErr : ℚ) (sites : List (ℕ × ℕ)) (cmax : ℕ := 4096) : Option ℕ :=
  (List.range' 1 cmax).find? fun c => decide (familyBound sites c ≤ maxErr)

/-- **Statement (A4 under `.shave`).** For an ancilla-free lowerer (need `0`, admissible policy:
`ofPolicyShaved P`, `ofTreeShaved P t`), on states with clean pools, the banded AF QFT at any cut `c` is within
`ctBound(|r|, c)` of the exact AF QFT `L.lowerQFT`. -/
def ShaveQftBandStmt : Prop :=
  ∀ (L : PhaseProductLowerer), L.need = AF.zeroNeed → L.policy.Admissible →
    ∀ (r : ExtReg) (h : L.QFTReserveOK r) (c : ℕ),
      GateErrorOn (retainedCode (reservePools L r h).code) (bandedQFT L c r h) (L.lowerQFT r h)
        (ctBound (regSize r.active) c)

/-- **A gate with banded QFTs**: `L.lowerGate` with each QFT on a register `cutOf` names lowered as `bandedQFT` at its
cut. With `cutOf = fun _ => none` it is `L.lowerGate`. The printed banded J5 board is this at the J5 gate
(`ShaveQftBandTests`: `bandFullDoc` instantiates to it). -/
def lowerGateBand (L : PhaseProductLowerer) (cutOf : ExtReg → Option ℕ) :
    (G : Gate) → L.GateWorkspaceOK G → LowGate
  | Gate.seq U V, h => .seq (lowerGateBand L cutOf U h.1) (lowerGateBand L cutOf V h.2)
  | Gate.adj U, h => .adj (lowerGateBand L cutOf U h)
  | Gate.QFT r, h => match cutOf r with
    | some c => bandedQFT L c r h
    | none => L.lowerGate (Gate.QFT r) h
  | G, h => L.lowerGate G h

/-! ## The printed record (`qft_band`) -/

/-- A ceiling as a rational. -/
def ceilingQ (e : ErrorCeiling) : ℚ := (e.units : ℚ) / 10 ^ e.scale

/-- A ceiling as `qft_overlay` spells it (`<units>e-<scale>`, lowest terms). -/
def ceilingStr (e : ErrorCeiling) : String :=
  s!"{(ErrorCeiling.canon e.scale e.units).1}e-{(ErrorCeiling.canon e.scale e.units).2}"

/-- `⌈q · 10^k⌉e-k`: an upper rounding of a non-negative rational. -/
def decUp (q : ℚ) (k : ℕ := 9) : String := s!"{(⌈q * 10 ^ k⌉).toNat}e-{k}"

/-- The rule a cut follows, as printed. -/
def bandRule : String :=
  "c is the least cut >= 1 with sum over the family's transforms of calls * ctBound(w, c) <= the family's max_error; " ++
  "ctBound(w, c) = min(2, 44/7 * ctTail(w, c)), ctTail the summed exact dropped turns of the leading-bit Cooley-Tukey " ++
  "transform at cut c (ApproxQFT.ctBound); a node with both halves <= c keeps its exact twiddle"

open Lean (Json toJson) in
/-- **The `qft_band` record** of a design's approximate families on the J5 run at the board instance: each family's
`max_error`, its transforms `(w, calls)` read from the printed template (`AFSym.boardSites`), its cut (`cutFor`),
the bound at that cut (rounded up), the cut parameter the entry template takes, the rule, the statement and its proof.
An error names a family that `R:shave-qft-band` refuses, or a ceiling no cut meets. -/
def bandRecordJson (semiclassical : Bool) (fams : List (String × ErrorCeiling)) : Except String Json := do
  let rows ← fams.mapM fun (f, e) => do
    unless _root_.Shor.ShaveRule.j5BandFamily semiclassical f do
      throw s!"R:shave-qft-band: the J5 run has no banded '{f}' transform under this readout"
    let sites ← AFSym.boardSites semiclassical f
    if sites.isEmpty then throw s!"R:shave-qft-band: the J5 run has no '{f}' transform"
    let some c := cutFor (ceilingQ e) sites | throw s!"R:shave-qft-band: no cut meets '{f}''s max_error {ceilingStr e}"
    return Json.mkObj [("family", Json.str f), ("max_error", Json.str (ceilingStr e)),
      ("sites", Json.arr (sites.map fun (w, n) => Json.mkObj [("w", toJson w), ("calls", toJson n)]).toArray),
      ("cut", toJson c), ("cut_param", Json.str (AFSym.cutParam f)), ("bound_upper", Json.str (decUp (familyBound sites c)))]
  return Json.mkObj [("families", Json.arr rows.toArray), ("rule", Json.str bandRule),
    ("transform", Json.str "Hybrid.QftBand.bandedQFT (AFSym.qftBandTemplate: shave_qft_band, shave_qft_band_ext)"),
    ("statement", Json.str "Hybrid.QftBand.ShaveQftBandStmt"),
    ("proof", Json.str "proved: Hybrid.QftBand.bandedQFT_error : ShaveQftBandStmt (by hand, from approxCTWith_error_on)"),
    ("status", Json.str "the per-family bound is proved; the run's composition of the family allowances is the price's ledger (derived, as at .grow)")]

end QftBand
end Hybrid
