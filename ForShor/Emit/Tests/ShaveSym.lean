import ForShor.Emit.Tests.Common
import ForShor.Emit.Reflect.Verify
import ForShor.Emit.Reflect.AFSymbolic
import ForShor.ShorVerification.Submission.Policies.AfPp2048
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed
import ForShor.ShorVerification.Implementation.AF.Tree

/-!
# Symbolic `shave_ir`: agreement canaries

The symbolic document (`Reflect/AFSymbolic.lean`, one body per band) is instantiated at many width
pairs and compared:
- gate by gate with `lowerGateRec (AF.signedPlan P φ x z)` and its controlled twin (`lowGateAgrees`);
- on resources with `AF.Rec.census` / `cCensus`.

Five policies are used: Karatsuba, Toom-3, a two-band policy, and the three `AfPp2048` tables moved down
(Toom-4 with `frac` points from 16, Toom-3 from 9, Karatsuba from 4). Together they cover recursion, the
leaf, the narrowness fallback, signed sources, full-width adders and the carry-in's sign cases. Widths
stay at most 24: these run in the interpreter.
-/

namespace Shor.Emit.Tests.ShaveSym

open Shor AFIR PolicySubmission.Policies

def k2P : ShorLoweringPolicy := smallPolicy
def k3P : ShorLoweringPolicy := standardPolicy 3 (by decide)
def twoBand : ShorLoweringPolicy where
  bands := [⟨6, (standardLoweringSetup 3 (by decide)).table⟩, ⟨3, (standardLoweringSetup 2 (by decide)).table⟩]
  sorted := by decide
def afLow : ShorLoweringPolicy where
  bands := [⟨16, AfPp2048.t0.table⟩, ⟨9, AfPp2048.t1.table⟩, ⟨4, AfPp2048.t2.table⟩]
  sorted := by decide

def agrees (P : ShorLoweringPolicy) (s : Sig) : Bool :=
  match AFSym.instantiateAt P (AFSym.doc P) s (3 / 7) with
  | .error _ => false
  | .ok g => Reflect.lowGateAgrees g (realAt P s (3 / 7))

def resourcesAgree (P : ShorLoweringPolicy) (s : Sig) : Bool :=
  match AFSym.instantiateAt P (AFSym.doc P) s (3 / 7) with
  | .error _ => false
  | .ok g => LowGate.resources shorGateResourceModel g == censusOf P s

def sigs (ps : List (ℕ × ℕ)) : List Sig := ps.flatMap fun p => [⟨false, p.1, p.2⟩, ⟨true, p.1, p.2⟩]

def cells : List (ShorLoweringPolicy × Sig) :=
  (sigs [(1, 2), (2, 2), (3, 3), (4, 4), (5, 3), (3, 7), (6, 6), (8, 8), (9, 7), (12, 12)]).map (k2P, ·) ++
  (sigs [(3, 3), (6, 6), (7, 5), (9, 9), (10, 13)]).map (k3P, ·) ++
  (sigs [(5, 5), (7, 7), (7, 6), (12, 9)]).map (twoBand, ·) ++
  (sigs [(4, 4), (5, 7), (9, 9), (11, 10), (16, 16), (17, 19), (24, 24)]).map (afLow, ·)

#guard cells.all fun c => agrees c.1 c.2
#guard cells.all fun c => resourcesAgree c.1 c.2

/-! ## `shave_qft`: against `PhaseProductLowerer.lowerQFT (ofPolicyShaved P)` -/

def qftReal (P : ShorLoweringPolicy) (w : ℕ) : Option (ExtReg × LowGate) :=
  let L := PhaseProductLowerer.ofPolicyShaved P
  if h : Disjoint (Reg.interval 0 w) (Reg.interval w 2) then
    let r := ExtReg.withReserve (Reg.interval 0 w) (Reg.interval w 2) h
    if hc : (L.qftWorkspaceNeed r.width).1 + (L.qftWorkspaceNeed r.width).2 ≤ r.capacity then
      some (r, PhaseProductLowerer.lowerQFT L r ⟨hc⟩)
    else none
  else none

def qftAgrees (P : ShorLoweringPolicy) (w : ℕ) : Bool :=
  match qftReal P w with
  | none => false
  | some (r, g) =>
      match IR.instantiate (AFSym.doc P) "shave_qft_ext"
          { w := fun n => if n == "w" then some w else none, a := fun _ => none
            r := fun n => if n == "r" then some r else none
            opaqueW := AFSym.opaqueFn, coeff := coeffDispatch P } 4096 with
      | .error _ => false
      | .ok g' => Reflect.lowGateAgrees g' g

#guard [0, 1, 2, 3, 5, 8, 11, 16].all (qftAgrees k2P)
#guard [7, 12, 19].all (qftAgrees twoBand) && [9, 17].all (qftAgrees afLow)

/-! ## Trees: against `lowerGateRec (AF.treeSignedPlan P t …)` -/

def treeReal (P : ShorLoweringPolicy) (t : ShorLoweringTree) (s : Sig) (phi : Angle) : LowGate :=
  if s.ctrl then lowerGateRec (AF.treeCSignedPlan P t (canonCtrl s.wx s.wz) phi (canonX s.wx) (canonZ s.wx s.wz))
  else lowerGateRec (AF.treeSignedPlan P t phi (canonX s.wx) (canonZ s.wx s.wz))

def treeAgrees (P : ShorLoweringPolicy) (t : ShorLoweringTree) (s : Sig) : Bool :=
  match IR.instantiate (AFSym.treeDoc P t) (if s.ctrl then "shave_ctree" else "shave_tree")
      { AFIR.env P s (3 / 7) with opaqueW := AFSym.opaqueFn } 4096 with
  | .error _ => false
  | .ok g => Reflect.lowGateAgrees g (treeReal P t s (3 / 7))

def tK2 : ShorLoweringTree := .node 0 3 ![.leaf, .bands, .node 0 3 ![.leaf, .leaf, .bands]]
def tTwo : ShorLoweringTree := .node 0 5 ![.bands, .leaf, .node 1 3 ![.leaf, .leaf, .leaf], .bands, .leaf]
def tBadArity : ShorLoweringTree := .node 0 2 ![.leaf, .leaf]

#guard (sigs [(4, 4), (6, 5), (9, 9)]).all (treeAgrees k2P tK2)
#guard (sigs [(7, 7), (12, 10)]).all (treeAgrees twoBand tTwo)
#guard (sigs [(6, 6)]).all (treeAgrees k2P tBadArity) && (sigs [(8, 8)]).all (treeAgrees k2P .bands)

-- The document does not grow with the width: the same document serves every root.
#guard (IR.docJson (AFSym.doc afLow)).compress.length < 400000

end Shor.Emit.Tests.ShaveSym
