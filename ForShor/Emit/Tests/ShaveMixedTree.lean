import ForShor.ShorVerification.Implementation.AF.MixedTree
import ForShor.Emit.Tests.Common
import ForShor.Emit.Reflect.Verify

/-!
# Mixed grow/shave trees: small-width canaries (evidence for P-AF10)

* An all-grow mixed tree lowers to ForShor's tree circuit, and an all-shave one to the AF tree (J2a),
  token for token (`MixedOfTreeStmt`, `MixedOfTreeShavedStmt`).
* On genuinely mixed trees (a shaved root over grow children, and a grow root over shaved children),
  with reserves sized by `mixedReserveNeed`:
  - the lowered circuit names only owned qubits;
  - it returns the live set;
  - it peaks at the live set plus `mixedPeakNeed` (`MixedFootprintStmt`, `MixedWalkStmt`).
-/

namespace Shor.AF.MixedTreeTests

open Shor Shor.Emit.Tests QubitCount

local instance (a b : Reg) : Decidable (Disjoint a b) := by
  unfold Disjoint List.Disjoint
  infer_instance

/-- Operands of widths `wx`, `wz` with reserves `(rx, rz)`. -/
def regsWith (wx wz rx rz : ℕ) : Option (ExtReg × ExtReg) :=
  let xa := Reg.interval 0 wx
  let xr := Reg.interval wx rx
  let za := Reg.interval (wx + rx) wz
  let zr := Reg.interval (wx + rx + wz) rz
  if hx : Disjoint xa xr then
    if hz : Disjoint za zr then some (ExtReg.withReserve xa xr hx, ExtReg.withReserve za zr hz) else none
  else none

def P := smallPolicy

def tGrow : ShorLoweringTree := .node 0 3 ![.leaf, .bands, .node 0 3 ![.leaf, .leaf, .bands]]

/-- All-grow mixed = ForShor's tree, on operands with the tree's reserve. -/
def growAgrees (wx wz : ℕ) : Bool :=
  let need := Tree.reserveNeed P tGrow wx wz
  match regsWith wx wz need.1 need.2 with
  | none => false
  | some (x, z) =>
      Reflect.lowGateAgrees (lowerGateRec (mixedSignedPlan P (MixedTree.ofTree tGrow) (3 / 7) x z))
        (Tree.lowerSignedPhaseProd P tGrow (3 / 7) x z)

/-- All-shave mixed = the AF tree, on reserve-free operands. -/
def shaveAgrees (wx wz : ℕ) : Bool :=
  let x := ExtReg.ofReg (Reg.interval 0 wx)
  let z := ExtReg.ofReg (Reg.interval wx wz)
  Reflect.lowGateAgrees (lowerGateRec (mixedSignedPlan P (MixedTree.ofTreeShaved tGrow) (3 / 7) x z))
    (lowerGateRec (treeSignedPlan P tGrow (3 / 7) x z))

#guard [(4, 4), (6, 5), (8, 8)].all fun p => growAgrees p.1 p.2
#guard [(4, 4), (6, 5), (8, 8)].all fun p => shaveAgrees p.1 p.2

/-- A shaved root over grow children, and a grow root over shaved children. -/
def tShaveGrow : MixedTree := .node .shave 0 3 ![.node .grow 0 3 ![.leaf, .leaf, .leaf], .bands .grow, .leaf]
def tGrowShave : MixedTree := .node .grow 0 3 ![.node .shave 0 3 ![.leaf, .leaf, .bands .shave], .bands .shave, .leaf]

/-- Footprint, return and peak of the lowered mixed circuit at the path-maximum reserve. -/
def walkCheck (t : MixedTree) (wx wz : ℕ) : Bool :=
  let need := mixedReserveNeed P t wx wz
  match regsWith wx wz need.1 need.2 with
  | none => false
  | some (x, z) =>
      let g := lowerGateRec (mixedSignedPlan P t (3 / 7) x z)
      let Ls := regQubitSet x.active ∪ regQubitSet z.active
      let owned := (x.ownedQubits ++ z.ownedQubits).toFinset
      decide (LowGate.usedQubits g ⊆ owned) && decide (after g true Ls = Ls) &&
        decide (g.peakQubitsFor P.negation Ls = Ls.card + mixedPeakNeed P t wx wz)

/-- The same, with `(ex, ez)` reserve qubits beyond the need (the walk statements are for every
workspace-OK layout), uncontrolled and controlled (control at the top, live). -/
def walkCheckExtra (t : MixedTree) (wx wz ex ez : ℕ) : Bool :=
  let need := mixedReserveNeed P t wx wz
  match regsWith wx wz (need.1 + ex) (need.2 + ez) with
  | none => false
  | some (x, z) =>
      let c := wx + wz + need.1 + need.2 + ex + ez
      let g := lowerGateRec (mixedSignedPlan P t (3 / 7) x z)
      let cg := lowerGateRec (mixedCSignedPlan P t c (3 / 7) x z)
      let Ls := regQubitSet x.active ∪ regQubitSet z.active
      let owned := (x.ownedQubits ++ z.ownedQubits).toFinset
      decide (LowGate.usedQubits g ⊆ owned) && decide (after g true Ls = Ls) &&
        decide (g.peakQubitsFor P.negation Ls = Ls.card + mixedPeakNeed P t wx wz) &&
        decide (LowGate.usedQubits cg ⊆ insert c owned) && decide (after cg true (insert c Ls) = insert c Ls) &&
        decide (cg.peakQubitsFor P.negation (insert c Ls) = Ls.card + 1 + mixedPeakNeed P t wx wz)

-- The path maximum is not trivial at these widths: a shaved root over grow children needs the grow
-- children's reserve from 24 bits (its children run at 12), a grow root over shaved children from 12 bits.
#guard mixedReserveNeed P tShaveGrow 24 24 == (10, 10) && mixedPeakNeed P tShaveGrow 24 24 == 21
#guard mixedReserveNeed P tGrowShave 16 16 == (10, 10) && mixedPeakNeed P tGrowShave 16 16 == 21
#guard [(8, 8), (24, 24), (25, 23)].all fun p => walkCheck tShaveGrow p.1 p.2
#guard [(8, 8), (12, 12), (16, 16), (20, 19)].all fun p => walkCheck tGrowShave p.1 p.2
/-- `shaveChildWidth` is the width of every child the shaved body calls (the widths the path maximum is
taken at), and every point calls one, on ±1 or planned rows alike. -/
def childWidthsAgree (T : ToomCookTable) (wx wz : ℕ) : Bool :=
  let x := ExtReg.ofReg (Reg.interval 0 wx)
  let z := ExtReg.ofReg (Reg.interval wx wz)
  let ops := bodyOps T (3 / 7) x z
  let kids := ops.filterMap fun o => match o with | .child l _ X Z => some (l, X.width, Z.width) | _ => none
  kids.all (fun c => shaveChildWidth T wx wz c.1 == (c.2.1, c.2.2)) &&
    (List.range T.pts.length).all fun l => kids.any (·.1 == l)

def T2 := (standardLoweringSetup 2 (by decide)).table
def T3 := (standardLoweringSetup 3 (by decide)).table

#guard (List.range 27).all fun i => (List.range 27).all fun j =>
  let wx := i + 4; let wz := j + 4
  !(shaveable T2 wx wz) || childWidthsAgree T2 wx wz
#guard (List.range 22).all fun i => (List.range 22).all fun j =>
  let wx := i + 6; let wz := j + 6
  !(shaveable T3 wx wz) || childWidthsAgree T3 wx wz

#guard [(8, 8, 0, 0), (24, 24, 0, 0), (24, 24, 2, 3), (25, 23, 1, 0)].all fun p =>
  walkCheckExtra tShaveGrow p.1 p.2.1 p.2.2.1 p.2.2.2
#guard [(12, 12, 0, 0), (16, 16, 0, 0), (16, 16, 3, 2), (20, 19, 0, 1)].all fun p =>
  walkCheckExtra tGrowShave p.1 p.2.1 p.2.2.1 p.2.2.2

-- An all-shave mixed tree: no reserve, peak 2n.
#guard walkCheck (MixedTree.ofTreeShaved tGrow) 8 8 && mixedReserveNeed P (MixedTree.ofTreeShaved tGrow) 8 8 == (0, 0)

end Shor.AF.MixedTreeTests
