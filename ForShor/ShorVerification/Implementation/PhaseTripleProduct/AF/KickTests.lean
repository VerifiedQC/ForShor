import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.Kick
import ForShor.Emit.Tests.ShavePTP
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.KickCensus
import ForShor.ShorVerification.Implementation.AF.KickCert

/-!
# Cells: the kick-form PTP against the PTP phase, on every basis state

The exact realisation of the kick-form stream (`opsLow .exact`: every kick one `Phase`, every register kick its
per-qubit `Phase`s) is simulated on bit masks (lane K's `KickLower.simL`). On every basis state of three small signed
registers (and a sample at the widest cell) it must restore every wire, the transient included, and add exactly
`φ · ⟦X⟧ ⟦Y⟧ ⟦Z⟧` (units of `π`, mod 2). The weights are the **real** interpolation weights (`PTP.AF.weight`'s linear
system `Mᵀ w = (1, B, B², …)`, solved exactly here), so a wrong weight, sign, slice or child fails. Cells cover the
leaf (below every band), `k = 2` nodes at equal and unequal widths, both register-kick thresholds (`mstar` above every
width: site kicks only; `mstar = 2`: register kicks), and the PP children through lane K's `prodOps`.

Negative controls: a wrong angle, a dropped slice, the transient on an operand qubit.
-/

namespace Shor.PTP.AF.PTPKickTests

open Shor PTP Shor.AF Shor.AF.KickForm Shor.AF.KickLower Shor.PTP.AF.PTPKick Shor.Emit.Tests.ShavePTP

/-! ## Exact weights (test-only Gauss–Jordan over ℚ) -/

/-- Solve `A x = b` (square, nonsingular) by Gauss–Jordan; `none` if a pivot is missing. -/
def solve (A : List (List ℚ)) (b : List ℚ) : Option (List ℚ) := Id.run do
  let n := A.length
  let at_ (M : Array (Array ℚ)) (i j : ℕ) : ℚ := (M.getD i #[]).getD j 0
  let mut M : Array (Array ℚ) := (A.zip b).toArray.map fun (r, v) => (r ++ [v]).toArray
  for c in [0:n] do
    let some p := (List.range n).find? (fun i => c ≤ i && at_ M i c != 0) | return none
    let rc := M.getD c #[]
    let rp := M.getD p #[]
    M := (M.set! c rp).set! p rc
    let pv := at_ M c c
    M := M.set! c ((M.getD c #[]).map (· / pv))
    for i in [0:n] do
      if i != c then
        let f := at_ M i c
        M := M.set! i (((M.getD i #[]).zip (M.getD c #[])).map fun (x, y) => x - f * y)
  return some ((List.range n).map fun i => at_ M i n)

/-- `PTP.AF.weight T W l`, computed: `Mᵀ w = v`, `M i j = pointRowQ q (ptᵢ) j`, `vⱼ = (2^W)^j`. -/
def realW (T : PTPTable) (W l : ℕ) : ℚ :=
  let q := T.pts.length
  let M : List (List ℚ) := (List.range q).map fun i => (List.range q).map fun j =>
    if hj : j < q then pointRowQ q (T.pts.getD i (.int 0)) ⟨j, hj⟩ else 0
  let Mt := (List.range q).map fun j => (List.range q).map fun i => (M.getD i []).getD j 0
  let v := (List.range q).map fun j => ((2 : ℚ) ^ W) ^ j
  match solve Mt v with
  | some w => w.getD l 0
  | none => 0

/-! ## The simulation -/

def regAt (lo w : ℕ) : Reg := Reg.interval lo w

/-- Two's-complement value of `w` bits of the mask from bit `lo`. -/
def sv (s lo w : ℕ) : ℤ :=
  let u : ℤ := ((List.range w).map fun i => if s.testBit (lo + i) then (2 : ℤ) ^ i else 0).sum
  if w > 0 && s.testBit (lo + w - 1) then u - 2 ^ w else u

def red (v : ℚ) : ℚ := v - 2 * ((⌊v / 2⌋ : ℤ) : ℚ)

/-- One basis state: wires and transient restored, phase `φ·X·Y·Z` mod 2. -/
def okAt (ops : List KOp) (φ : ℚ) (wx wy wz s : ℕ) : Bool :=
  let (s', ph, ok) := simL (opsLow .exact ops) (s, 0, true)
  ok && s' == s &&
    red ph == red (φ * (sv s 0 wx : ℚ) * (sv s wx wy : ℚ) * (sv s (wx + wy) wz : ℚ))

def streamAt (wt : PTPTable → ℕ → ℕ → ℚ) (Pt : PTPPolicy) (mstar : ℕ) (φ : ℚ) (wx wy wz : ℕ) : List KOp :=
  lowerKW wt Pt ppSmall { mstar := mstar, t := wx + wy + wz } φ (regAt 0 wx) (regAt wx wy) (regAt (wx + wy) wz)

/-- Every basis state (the transient bit `wx+wy+wz` starts at `0`), or the states `s` with `s % stride = 0`. -/
def allOk (wt : PTPTable → ℕ → ℕ → ℚ) (Pt : PTPPolicy) (mstar : ℕ) (φ : ℚ) (wx wy wz : ℕ) (stride : ℕ := 1) :
    Bool :=
  let ops := streamAt wt Pt mstar φ wx wy wz
  (List.range (2 ^ (wx + wy + wz))).all fun s => s % stride != 0 || okAt ops φ wx wy wz s

def φ0 : ℚ := 3 / 7

-- the leaf (widths below every band of `ptpSmall`), both thresholds
#guard allOk realW ptpSmall bigMstar φ0 3 3 3 && allOk realW ptpSmall 2 φ0 3 3 3
#guard allOk realW ptpSmall bigMstar φ0 2 3 1
-- k = 2 nodes (with the PP children through lane K's kick form)
#guard allOk realW ptpSmall bigMstar φ0 4 4 4
#guard allOk realW ptpSmall 2 φ0 4 4 4
#guard allOk realW ptpSmall bigMstar φ0 5 4 6 (stride := 7)
#guard allOk realW ptpSmall 3 (5 / 11) 4 5 6 (stride := 11)
-- the node is a node (not the leaf) at 4 4 4
#guard (match ptpSmall.choose 4 with | some T => decide (1 ≤ limbWidth3 ![4, 4, 4] T.k) | none => false)

/-! ## Negative controls -/

-- the wrong weights (the arbitrary oracle of `ShavePTP`) fail at a node, not at the leaf
#guard !allOk testW ptpSmall bigMstar φ0 4 4 4
#guard allOk testW ptpSmall bigMstar φ0 3 3 3
-- a wrong angle fails
#guard !(let ops := streamAt realW ptpSmall bigMstar φ0 4 4 4; (List.range 4096).all fun s => okAt ops (φ0 + 1 / 64) 4 4 4 s)
-- a dropped kick fails
#guard !(let ops := (streamAt realW ptpSmall bigMstar φ0 3 3 3).filter (fun | .kick q _ => q != 1 | _ => true);
  (List.range 512).all fun s => okAt ops φ0 3 3 3 s)
-- the transient on an operand qubit breaks a node (its controlled blocks no longer restore)
#guard !(let ops := lowerKW realW ptpSmall ppSmall { mstar := bigMstar, t := 0 } φ0 (regAt 0 4) (regAt 4 4) (regAt 8 4);
  (List.range 4096).all fun s => okAt ops φ0 4 4 4 s)
-- the kick form is not the CPhase circuit (it has kicks and no CPhase), and the node uses the transient
#guard (streamAt realW ptpSmall bigMstar φ0 4 4 4).any (fun | .tof _ _ t => t == 12 | _ => false)
#guard (streamAt realW ptpSmall 2 φ0 4 4 4).any (fun | .kreg .. => true | _ => false)

end Shor.PTP.AF.PTPKickTests

/-! ## The census against the stream (K's `streamCensus`), and the board's choice -/

namespace Shor.PTP.AF.PTPKickCensusTests
open Shor PTP Shor.AF Shor.AF.KRec Shor.AF.KickLower Shor.PTP.AF.PTPKick Shor.PTP.AF.PTPKickTests Shor.Emit.Tests.ShavePTP

def censusAgrees (mstar wx wy wz : ℕ) : Bool :=
  streamCensus (wx + wy + wz) (streamAt realW ptpSmall mstar φ0 wx wy wz) == ptpCensus ptpSmall ppSmall mstar wx wy wz

#guard [(3, 3, 3), (2, 3, 1), (4, 4, 4), (5, 4, 6), (4, 5, 6), (6, 6, 6), (8, 7, 9)].all fun (a, b, c) =>
  censusAgrees bigMstar a b c && censusAgrees 2 a b c && censusAgrees 3 a b c
-- negative control: a census of the wrong widths differs
#guard ptpCensus ptpSmall ppSmall bigMstar 4 4 4 != ptpCensus ptpSmall ppSmall bigMstar 4 4 5
-- the board's choice exists for every kick form at a small width, and Q = 3n + 1 + |cat| + |car|
#guard [PrimitiveSynthesis.catalyticB2, .adaptiveB3].all fun p =>
  match ptpKick ptpSmall ppSmall p .defaultLeaf 8 with
  | some k => k.Q == 3 * 8 + 1 + k.lay.cat.width + k.lay.car.width
  | none => false
#guard (ptpKick ptpSmall ppSmall .rossSelinger .defaultLeaf 8).isNone

end Shor.PTP.AF.PTPKickCensusTests

/-! ## The restated interface (P-AF16r shape): T1 and the diagonal statement's inequality

`PTPKickDiagStmt`'s premises, checked where they matter: the stream is child-free (one gadget stream), every register
it kicks is at most the widest operand (so `B2uWidths3OK` excludes register kicks under AF-B2u: T1), and the rounded
phase `runRoundedG` (the phase the gadgets realise, `GadgetTransport*`) is within `boundG` of `φ·X·Y·Z` mod 2 on every
basis state, with a bound below `1` and a rounding that is not zero (non-vacuous). -/

namespace Shor.PTP.AF.PTPKickDiagTests
open Shor PTP Shor.AF Shor.AF.KickForm Shor.AF.KickLower Shor.PTP.AF.PTPKick Shor.PTP.AF.PTPKickTests Shor.Emit.Tests.ShavePTP

def maxKreg (ops : List KOp) : ℕ := ops.foldl (fun m o => match o with | .kreg Q _ _ => max m Q.length | _ => m) 0

def widths : List (ℕ × ℕ × ℕ) := [(3, 3, 3), (2, 3, 1), (4, 4, 4), (5, 4, 6), (4, 5, 6), (6, 6, 6), (8, 7, 9), (10, 3, 10)]

-- child-free, and register kicks never wider than the widest operand (mstar = 1: every register kicked whole)
#guard widths.all fun (a, b, c) =>
  let o := streamAt realW ptpSmall 1 φ0 a b c
  o.all (·.isChild == false) && maxKreg o ≤ max a (max b c)
-- mstar above the widest operand (AF-B2u's regime under `B2uWidths3OK`): no register kick at all
#guard widths.all fun (a, b, c) => maxKreg (streamAt realW ptpSmall (max a (max b c) + 1) φ0 a b c) == 0

def exactPh (wx wy wz s : ℕ) : ℚ := φ0 * (sv s 0 wx : ℚ) * (sv s wx wy : ℚ) * (sv s (wx + wy) wz : ℚ)

/-- On every basis state (transient `0`): `circDist (runRoundedG) (φ·X·Y·Z) ≤ boundG`. -/
def diagOk (p : KParams) (mstar wx wy wz : ℕ) : Bool :=
  let ops := streamAt realW ptpSmall mstar φ0 wx wy wz
  (List.range (2 ^ (wx + wy + wz))).all fun s =>
    circDist (runRoundedG p.W p.G ops (fun q => s.testBit q)) (exactPh wx wy wz s) ≤ boundG p.W p.G ops

/-- Some basis state where the rounded phase differs from the exact one (the rounding is not trivial). -/
def someDist (p : KParams) (mstar wx wy wz : ℕ) : Bool :=
  let ops := streamAt realW ptpSmall mstar φ0 wx wy wz
  (List.range (2 ^ (wx + wy + wz))).any fun s =>
    0 < circDist (runRoundedG p.W p.G ops (fun q => s.testBit q)) (exactPh wx wy wz s)

-- AF-B2u (site kicks only) and AF-B2r (register kicks, mstar 2) on every basis state (`runRoundedG` is slow: ~2 min each)
#guard diagOk { W := 10, g := 0 } bigMstar 2 3 1
#guard diagOk { W := 12, g := 1 } 2 2 3 1
-- non-vacuous: the bound is below 1 at W = 16, and the rounding is not zero
#guard boundG 16 ({ W := 16, g := 1 } : KParams).G (streamAt realW ptpSmall bigMstar φ0 3 3 3) < 1
#guard someDist { W := 10, g := 0 } bigMstar 2 3 1
-- negative control: against a wrong phase (φ·X·Y·Z + 1/2) the inequality fails
#guard !((List.range (2 ^ 6)).all fun s =>
  let ops := streamAt realW ptpSmall bigMstar φ0 2 3 1
  circDist (runRoundedG 10 ({ W := 10, g := 0 } : KParams).G ops (fun q => s.testBit q)) (exactPh 2 3 1 s + 1 / 2) ≤
    boundG 10 ({ W := 10, g := 0 } : KParams).G ops)

end Shor.PTP.AF.PTPKickDiagTests
