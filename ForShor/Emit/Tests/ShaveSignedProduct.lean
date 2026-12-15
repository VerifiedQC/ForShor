import ForShor.Emit.Reflect.AFLeafCharge
import ForShor.Emit.Tests.Common
import ForShor.ShorVerification.Implementation.AF.Plan
import ForShor.ShorVerification.Submission.ShaveRuleCore
import ForShor.ShorVerification.Submission.Policies.AfPp2048
import ForShor.ShorVerification.Submission.Policies.RefPp2048
import ForShor.ShorVerification.Submission.TreePolicyMainShared
import ForShor.ShorVerification.Submission.PolicyMainShared
import ForShor.Emit.Tests.ShaveShor
import ForShor.Extensions.HRSHybrid.ShaveFlagTemplates

/-!
# Cells: upstream #101's signed-product leaf beside `.shave`

* **The walk is the plan's leaves.** On `shave_product` / `shave_cproduct` at small widths, `LeafCharge.leafCharge`
  (the printed document's `naive_leaf` calls) gives the largest `shellQubitCharge` among the leaves of `AF.signedPlan` /
  `cSignedPlan` (its `signedBase` / `cSignedBase` nodes). This holds for three policies.
* **The walk is the run's leaves.** On the whole J5 run at the small instance (`ShaveShor.afEnv`, `a = 2`, `N = 15`),
  coherent (`shave_shor`) and per round (`shave_readout_round`), the walk equals the largest charge among the leaves
  the instantiated document calls (`IR.instantiate` on the document with each leaf's body a marker gate that carries
  its widths).
* **The label.** `withCharge` adds the charge to `qubits` and `qubits_strict` and reads "plus 2w + 1 clean qubits
  (signedProduct leaf)" with the number it adds, e.g. "plus 2w + 1 = 9 clean qubits (signedProduct leaf, w = 4)". On a
  `w × w` leaf the charge is `2w + 1`.
* **The live rule.** Q gains `max 0 (offset + c − K)` over the run's leaves (`liveCharge`): synthetic documents.
* **Every board at 2048.** AfPp2048: J5 +86 (the 43-wide leaf is a QFT twiddle's, at +2, one under Step 3's window),
  hybrid +87 (coherent at the exponent QFT's window, measured at the base), product +59; RefPp2048 J5 +76, product +45;
  the template policy J5 +26, product +25; the template tree's J5 +1,560 (its 781-wide leaf is an AF site's, at +0),
  product +1,363. The printed
  documents (`PolicyCell.shaveJ5Doc`, `treeShaveDoc`) carry them in `qubits` and `qubits_strict`, and print unchanged
  under any other leaf.
* **The rule** admits the leaf beside `.shave`.
-/

namespace Shor.Emit.Tests.ShaveSignedProduct

open Shor AFSym AFSym.LeafCharge PolicySubmission PolicySubmission.Policies

/-- The leaves of a plan: its `signedBase` / `cSignedBase` nodes, as `(x.width, z.width)`. -/
partial def planLeaves {P : ShorLoweringPolicy} {n : ℕ} {U : Gate} : PhaseLoweringPlan P n U → List (ℕ × ℕ)
  | .seq l r => planLeaves l ++ planLeaves r
  | .signedBase _ x z => [(x.width, z.width)]
  | .cSignedBase _ _ x z => [(x.width, z.width)]
  | .signedStep _ _ _ _ _ c => planLeaves c
  | .cSignedStep _ _ _ _ _ _ c => planLeaves c
  | .signedVia _ _ _ _ _ c => planLeaves c
  | .cSignedVia _ _ _ _ _ _ c => planLeaves c
  | .signedBy _ _ _ _ c => planLeaves c
  | .cSignedBy _ _ _ _ _ c => planLeaves c
  | _ => []

def maxCharge (l : List (ℕ × ℕ)) : ℕ := l.foldl (fun a s => max a (PhaseLeaf.shellQubitCharge s.1 s.2)) 0

def k3P : ShorLoweringPolicy := standardPolicy 3 (by decide)
def afLow : ShorLoweringPolicy where
  bands := [⟨16, AfPp2048.t0.table⟩, ⟨9, AfPp2048.t1.table⟩, ⟨4, AfPp2048.t2.table⟩]
  sorted := by decide

def walked (P : ShorLoweringPolicy) (ctrl : Bool) (wx wz : ℕ) : Option ℕ :=
  match leafCharge (doc P) (if ctrl then "shave_cproduct" else "shave_product") [("xw", wx), ("zw", wz)]
      (Reflect.policyOpaqueDispatch P) (AFIR.coeffDispatch P) with
  | .ok b => some b.1
  | .error _ => none

def planned (P : ShorLoweringPolicy) (ctrl : Bool) (wx wz : ℕ) : ℕ :=
  let x := ExtReg.ofReg (Reg.interval 0 wx)
  let z := ExtReg.ofReg (Reg.interval wx wz)
  if ctrl then maxCharge (planLeaves (AF.cSignedPlan P (wx + wz) (3 / 7) x z))
  else maxCharge (planLeaves (AF.signedPlan P (3 / 7) x z))

def sigs : List (ℕ × ℕ) := [(2, 2), (3, 3), (4, 4), (5, 3), (3, 7), (6, 6), (8, 8), (9, 7), (12, 12), (16, 16), (17, 19)]

#guard [Emit.Tests.smallPolicy, k3P, afLow].all fun P =>
  sigs.all fun (wx, wz) => [false, true].all fun c => walked P c wx wz == some (planned P c wx wz)
-- non-vacuous: some cell has a positive charge, and the walk sees the leaf (not 0) there
#guard [(4, 4), (8, 8), (12, 12)].any fun (wx, wz) => planned Emit.Tests.smallPolicy false wx wz > 0

/-! ## The run's leaves at the small instance -/

def markBase : ℕ := 1000000000

/-- The document with each leaf's body one marker gate, `ShiftL x (markBase + 10⁴ xw + zw)`. -/
def marked (d : IR.Doc) : IR.Doc :=
  { d with templates := d.templates.map fun tm =>
      if tm.name == "naive_leaf" || tm.name == "naive_cleaf" then
        let n : IR.WExpr := .add (.lit markBase) (.add (.mul (.var "xw") (.lit 10000)) (.var "zw"))
        { tm with body := .op "ShiftL" [.var "x"] [n] none [] }
      else tm }

/-- The leaves an instantiated gate calls (the marker gates). -/
def gateLeaves : LowGate → List (ℕ × ℕ)
  | .seq a b => gateLeaves a ++ gateLeaves b
  | .adj a => gateLeaves a
  | .ShiftL _ n => if n ≥ markBase then [((n - markBase) / 10000, (n - markBase) % 10000)] else []
  | _ => []

def widthNames : List String := ["a", "N", "rounds", "xW", "xCap", "yW", "yCap", "workW", "workCap", "scratchW", "scratchCap", "j"]

/-- The instantiated run's largest charge, and the walk's, at the small instance (`j` the round of `xW` rounds, on a
fresh control qubit). -/
def runBoth (P : ShorLoweringPolicy) (entry : String) (j : ℕ) : Option ℕ × Option ℕ :=
  let e0 := Emit.Tests.ShaveShor.afEnv P Emit.Tests.smallInst 2
  let e1 : IR.Env := { e0 with r := fun n => if n == "ctrl" then some (ExtReg.ofReg (Reg.interval 1000 1)) else e0.r n }
  let env := (e1.bindW "rounds" ((e0.w "xW").getD 0)).bindW "j" j
  let inst := (IR.instantiate (marked (fullDoc P)) entry env 4000).toOption.map (maxCharge ∘ gateLeaves)
  let ws := widthNames.filterMap fun n => (env.w n).map (n, ·)
  let walked := (leafCharge (fullDoc P) entry ws (Reflect.policyOpaqueDispatch P) (AFIR.coeffDispatch P)).toOption.map (·.1)
  (inst, walked)

#guard [Emit.Tests.smallPolicy, k3P].all fun P =>
  let (i, w) := runBoth P "shave_shor" 0
  i.isSome && i == w && i.getD 0 > 0
#guard [Emit.Tests.smallPolicy, k3P].all fun P => [0, 1, 3].all fun j =>
  let (i, w) := runBoth P "shave_readout_round" j
  i.isSome && i == w && i.getD 0 > 0

/-! ## The walk on a synthetic document

Loops whose iterations call leaves of different widths, a loop bound that is a parameter used nowhere else, a guard,
and a parameter that only reaches an angle and is not evaluated (`c` = `2 ^ 2 ^ 40` would overflow). -/

def leafCall (xw zw : IR.WExpr) : IR.Node := .call "naive_leaf" [xw, zw] [.var "phi"] [.var "x", .var "z"]

def synthT (name : String) (ws : List String) (body : IR.Node) : IR.Template :=
  { name, wParams := ws, aParams := [], rParams := ["x", "z"], body, provenance := "test" }

def synth : IR.Doc :=
  { templates := [
      synthT "inner" ["n", "c"] (.loop "i" (.lit 0) (.var "n") (leafCall (.add (.var "i") (.lit 1)) (.add (.var "i") (.lit 1)))),
      synthT "guarded" ["m"] (.cond (.lt (.var "m") (.lit 2)) (leafCall (.lit 9) (.lit 9)) (leafCall (.lit 1) (.lit 1))),
      synthT "top" ["k"] (.seq [
        .call "inner" [.var "k", .opaque "modpow" [.lit 2, .lit 40, .lit 0]] [] [.var "x", .var "z"],
        .call "guarded" [.lit 5] [] [.var "x", .var "z"],
        .loop "e" (.lit 0) (.lit 3) (.call "guarded" [.var "e"] [] [.var "x", .var "z"])])]
    opaqueFns := [], entry := "top" }

def synthCharge (k : ℕ) : Option Best :=
  (leafCharge synth "top" [("k", k)] (Reflect.policyOpaqueDispatch Emit.Tests.smallPolicy) (fun _ _ => none)).toOption

-- `inner` at n = 5 has leaves 1 … 5 (its largest the last iteration's); `guarded` 9 × 9 only at m < 2 (e = 0, 1)
#guard synthCharge 5 == some (19, 9, 9)
#guard (leafCharge { synth with templates := synth.templates.map fun t =>
    if t.name == "guarded" then { t with body := leafCall (.lit 1) (.lit 1) } else t } "top" [("k", 5)]
    (fun _ _ => none) (fun _ _ => none)).toOption == some (11, 5, 5)
#guard (leafCharge { synth with templates := synth.templates.map fun t =>
    if t.name == "guarded" then { t with body := .cond (.lt (.var "m") (.lit 0)) (leafCall (.lit 9) (.lit 9)) (leafCall (.lit 1) (.lit 1)) } else t }
    "top" [("k", 7)] (fun _ _ => none) (fun _ _ => none)).toOption == some (15, 7, 7)

/-! ## The live walk

A leaf in a QFT twiddle product sits at `+2` (the halves grown by one), an AF site's at `+0`; a leaf-free subtree is
skipped. `liveCharge` keeps the top leaf's offset; `k = max 0 (offset + c − K)`. -/

def lvl (d : IR.Doc) (entry : String) (ws : List (String × ℕ)) (K : ℕ) : Option Charge :=
  (liveCharge d entry ws (fun _ _ => none) (fun _ _ => none) K).toOption

def growT : IR.Template :=
  synthT "grown" ["n"] (.seq [.op "zeroExtend" [.var "x"] [.lit 1] none [], .op "zeroExtend" [.var "z"] [.lit 1] none [],
    leafCall (.var "n") (.var "n"), .op "zeroDealloc" [.var "z"] [.lit 1] none [], .op "zeroDealloc" [.var "x"] [.lit 1] none []])

def grownDoc : IR.Doc :=
  { templates := [growT, synthT "top2" ["a", "b"] (.seq [leafCall (.var "a") (.var "a"),
      .call "grown" [.var "b"] [] [.var "x", .var "z"], .adj (.call "grown" [.var "b"] [] [.var "x", .var "z"])])]
    opaqueFns := [], entry := "top2" }

-- the grown leaf (w = 4, c = 9) at +2 beats a bare one of the same width at +0, and one under the window
#guard lvl grownDoc "top2" [("a", 4), ("b", 4)] 3 == some { k := 8, c := 9, lx := 4, lz := 4, live := 2, K := 3 }
#guard lvl grownDoc "top2" [("a", 6), ("b", 4)] 3 == some { k := 10, c := 13, lx := 6, lz := 6, live := 0, K := 3 }
#guard (lvl grownDoc "top2" [("a", 1), ("b", 0)] 3).map (·.k) == some 0
-- the adjoint undoes the moves in reverse: its leaf is at +2 too
#guard lvl { grownDoc with templates := grownDoc.templates ++ [synthT "adjOnly" ["b"]
    (.adj (.call "grown" [.var "b"] [] [.var "x", .var "z"]))] } "adjOnly" [("b", 4)] 0 ==
  some { k := 11, c := 9, lx := 4, lz := 4, live := 2, K := 0 }

/-! ## The label -/

#guard (List.range 40).all fun w => PhaseLeaf.shellQubitCharge w w == 2 * w + 1

open Lean in
def lbl : Json := Json.mkObj [("qubits", toJson (100 : ℕ)), ("qubits_strict", toJson (101 : ℕ)),
  ("label", Json.str "ancilla-free PhaseProduct arithmetic")]

def ch (k c w live K : ℕ) : Charge := { k, c, lx := w, lz := w, live, K }

open Lean in
#guard let j := withCharge (ch 9 9 4 0 0) lbl
  (j.getObjValAs? ℕ "qubits").toOption == some 109 && (j.getObjValAs? ℕ "qubits_strict").toOption == some 110 &&
    ((j.getObjValAs? String "label").toOption.getD "").endsWith ", plus 2w + 1 = 9 clean qubits (signedProduct leaf, w = 4)" &&
    (((j.getObjValD "signed_product_leaf").getObjValAs? ℕ "qubits").toOption == some 9)
open Lean in
#guard let j := withCharge (ch 86 87 43 2 3) lbl
  (j.getObjValAs? ℕ "qubits").toOption == some 186 &&
    ((j.getObjValAs? String "label").toOption.getD "").endsWith
      ", plus 86 clean qubits (signedProduct leaf, w = 43: 2w + 1 = 87, run 1 below the board's peak)"
#guard chargeText { k := 7, c := 7, lx := 2, lz := 5, live := 0, K := 0 } == "plus 7 clean qubits (signedProduct leaf, 2 x 5)"
-- a document without the label key is unchanged; an error is recorded, not hidden
open Lean in
#guard chargeKey (Json.mkObj []) "qubit_label" (.ok (ch 9 9 4 0 0)) == Json.mkObj []
open Lean in
#guard ((chargeKey lbl "qubit_label" (.error "x")).getObjVal? "signed_product_leaf_error").isOk

/-! ## Every board at 2048

`(Q gained, 2w + 1, w, live offset, K)`. J5 (both readouts) and the tree's J5: K = step3Peak = 3; the hybrids: 2
coherent, 0 measured; the products: 0. -/

def AfP : ShorLoweringPolicy := AfPp2048.policy.policy
def RefP : ShorLoweringPolicy := RefPp2048.policy.policy
def TmP : ShorLoweringPolicy := PolicySubmission.policy.policy
def Tr := TreePolicySubmission.policy

def fig (b : Except String Charge) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) := b.toOption.map fun c => (c.k, c.c, c.lx, c.live, c.K)

#guard [false, true].all fun m => fig (boardCharge AfP (fullDoc AfP) false m) == some (86, 87, 43, 2, 3)
#guard fig (boardCharge AfP (IR.HRSHybrid.Shave.doc AfP false) true false) == some (87, 87, 43, 2, 2)
#guard fig (boardCharge AfP (IR.HRSHybrid.Shave.doc AfP true) true true) == some (87, 87, 43, 0, 0)
#guard [false, true].all fun m => fig (boardCharge AfP (IR.HRSHybrid.Shave.docFlag AfP m) true m) ==
  fig (boardCharge AfP (IR.HRSHybrid.Shave.doc AfP m) true m)
#guard fig (productCharge AfP (doc AfP)) == some (59, 59, 29, 0, 0)
#guard [false, true].all fun m => fig (boardCharge RefP (fullDoc RefP) false m) == some (76, 77, 38, 2, 3)
#guard fig (productCharge RefP (doc RefP)) == some (45, 45, 22, 0, 0)
#guard [false, true].all fun m => fig (boardCharge TmP (fullDoc TmP) false m) == some (26, 27, 13, 2, 3)
#guard fig (productCharge TmP (doc TmP)) == some (25, 25, 12, 0, 0)
-- the tree board (the template tree): its top leaf (w = 781) is an AF site's, at +0
#guard [false, true].all fun m => fig (boardCharge Tr.policy (treeFullDoc Tr.policy Tr.tree) false m) == some (1560, 1563, 781, 0, 3)
#guard fig (productCharge Tr.policy (treeDoc Tr.policy Tr.tree) "shave_tree") == some (1363, 1363, 681, 0, 0)

/-! ## The printed documents -/

def labelNat (j : Lean.Json) (o k : String) : Option ℕ :=
  ((j.getObjValD o).getObjValAs? ℕ k).toOption
def labelStr (j : Lean.Json) (o : String) : String :=
  (((j.getObjValD o).getObjValAs? String "label").toOption).getD ""

def sp : PhaseLeaf := .signedProduct

/-- A document under the signed-product leaf against the same under the default leaf: `qubits` and `qubits_strict`
gain `run` on `qubit_label` (`full_board`'s on a tree) and `pp` on `pp_qubit_label`, and the chips say so. -/
def gains (base j : Lean.Json) (tree : Bool) (run pp : ℕ) (runChip ppChip : String) : Bool :=
  let fb (x : Lean.Json) := if tree then x.getObjValD "full_board" else x
  ["qubits", "qubits_strict"].all (fun k =>
    labelNat (fb j) "qubit_label" k == (labelNat (fb base) "qubit_label" k).map (· + run) &&
    labelNat j "pp_qubit_label" k == (labelNat base "pp_qubit_label" k).map (· + pp)) &&
  (labelNat (fb base) "qubit_label" "qubits").isSome &&
  (labelStr (fb j) "qubit_label").endsWith runChip && (labelStr j "pp_qubit_label").endsWith ppChip

def j5At (s : ShorPolicySubmission) (m : SubmissionReadout) (l : PhaseLeaf) : Lean.Json :=
  ({ readout := m, overflow := .shave, leaf := l, policy := s, policyExact := s } : PolicyCell).shaveJ5Doc s

#guard [SubmissionReadout.semiclassical, .coherent].all fun m =>
  gains (j5At AfPp2048.policy m .defaultLeaf) (j5At AfPp2048.policy m sp) false 86 59
    ", plus 86 clean qubits (signedProduct leaf, w = 43: 2w + 1 = 87, run 1 below the board's peak)"
    ", plus 2w + 1 = 59 clean qubits (signedProduct leaf, w = 29)"
#guard [SubmissionReadout.semiclassical, .coherent].all fun m =>
  gains (j5At RefPp2048.policy m .defaultLeaf) (j5At RefPp2048.policy m sp) false 76 45
    ", plus 76 clean qubits (signedProduct leaf, w = 38: 2w + 1 = 77, run 1 below the board's peak)"
    ", plus 2w + 1 = 45 clean qubits (signedProduct leaf, w = 22)"
-- any other leaf prints unchanged
#guard ([PhaseLeaf.uniform, .rotations .direct] : List PhaseLeaf).all fun l =>
  let c : PolicyCell := { readout := .semiclassical, overflow := .shave, leaf := l }
  c.leafCharged AfP (fullDoc AfP) (Lean.Json.mkObj [("x", 1)]) == Lean.Json.mkObj [("x", 1)]

-- the tree's printed document (the template tree), both readouts: `full_board` gains 1,560, the product 1,363
#guard [SubmissionReadout.semiclassical, .coherent].all fun m =>
  gains (treeShaveDoc { readout := m, overflow := .shave }) (treeShaveDoc { readout := m, overflow := .shave, leaf := sp })
    true 1560 1363
    ", plus 1560 clean qubits (signedProduct leaf, w = 781: 2w + 1 = 1563, run 3 below the board's peak)"
    ", plus 2w + 1 = 1363 clean qubits (signedProduct leaf, w = 681)"

/-! ## The rule -/

#guard ShaveRule.shaveLeaf .shave .signedProduct && ShaveRule.shaveLeaf .grow .signedProduct

end Shor.Emit.Tests.ShaveSignedProduct
