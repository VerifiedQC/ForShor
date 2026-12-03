import ForShor.Extensions.HRSHybrid.Block
import ForShor.ShorVerification.Submission.TreePolicyTemplate
import ForShor.ShorVerification.Framework.AqftDriver
import ForShor.Emit.Reflect.Driver
import ForShor.ShorVerification.Implementation.Reference.Standard.Main

/-!
# Tests of the hybrid templates (positive controls and mutants)

Build-time evaluation (`#guard`) on a one-band `k = 2` policy whose threshold is above every width the
reference instances reach (so every product is the schoolbook leaf and the checks stay cheap under the
interpreter); the reference document is extracted at build time (`extract_policy_ir_doc`). The engaged
bands are exercised by the executable's tier (own-rule probe).

Every mutant names the production change it stands for and must be refused by at least one check:

| mutant | production change | refused by |
|---|---|---|
| `m1` | `scaled_qft` replaced by `qft` (`a = 1` for `a = −M`) | census (template), agreement |
| `m2` | P4 called twice instead of four times (`pb` dropped) | census (count), agreement |
| `m3` | the adjoint stream body dropped (half of Step 4) | census (count, direction), agreement |
| `m4` | phase gradient without the sign (`+N` for `−N`) | agreement (census is angle-blind) |
| `m5` | pools one qubit short | agreement (a site falls off `PoolFit`) |
| `m6` | even modulus (`N = 20`, valuation 2) | refused before any comparison |
| `m8` | the core body passed through `Balanced.retarget` (P3 balanced) | census only: at `N = 15` the balanced template takes its fallback, so instantiation agrees |
| `m9` | a comparator member cut silently ignored by the selector (`shapeOf` dropping `wide`/`carry`/`accum`/`low`, or one of them, or putting a cutoff on the wrong member) | `selectionCheck` (the declarations against the emitted census); the templates and the hybrid's provider would still agree with each other |
| `m10` | a comparator member cut silently ignored by the template (`approx_qft` member call emitted as `qft`) | census (template), agreement |
| `m11` | a `classic_qft` slot emitted as ApproxQFT's other plan (`leading_qft`) | census (template), agreement |
| `m12` | `classic_qft` keeping one order too many (`t + 1` for `t`) | agreement (census carries the declared cutoff) |
-/

namespace Shor.IR.HRSHybrid.Tests

open Shor Shor.Reflect Hybrid ArithmeticAQFT

def testSubmission : ShorPolicySubmission where
  bands := [(64, standardLoweringSetup 2 (by decide))]
  sorted := by decide
  widthRule := .exact

set_option maxHeartbeats 4000000 in
extract_policy_ir_doc testDoc testSubmission

def ref : Doc := IR.Balanced.balanceDoc testDoc

def exactBalanced : Shape := ⟨true, .exact, .exact, .exact, {}, false⟩
def exactPolicy : Shape := ⟨false, .exact, .exact, .exact, {}, false⟩
def stacked : Shape := ⟨true, .approx 1, .approx 2, .approx 1, {}, false⟩
/-- The comparator members cut at `1` on the balanced provider. -/
def membersBalanced : Shape := ⟨true, .exact, .exact, .exact, ⟨some 1, some 1, some 1, some 1⟩, false⟩

def ctx15 (P : ShorLoweringPolicy) : ArithmeticContext :=
  let L := Reference.allocateReferenceLayout P canaryInst 0
  refContext P canaryInst 0 (canaryInst.a % canaryInst.N) (L.x.active.qubits.headD 0)

/-! ## Positive controls -/

#guard sampleShapes.all fun sh => (withReference ref sh true).wellFormed
#guard sampleShapes.all fun sh => okB (hybridRowsCheck testSubmission.policy sh 15 4 8 9 9)
#guard sampleShapes.all fun sh => okB (hybridRowsCheck testSubmission.policy sh 143 8 12 9 9)
#guard okB (hybridRowsCheck testSubmission.policy exactBalanced (2 ^ 2047 + 1) 2048 2347 3298 3297)
-- the block's balanced split is the lowerer's own site: the policy version is the `ofPolicy` wrapper
#guard [3, 5, 8].all fun xw => [2, 4, 7].all fun zw => [(4, 4), (9, 9), (40, 40)].all fun cap =>
  [false, true].all fun ctl =>
    splitTakenWith testSubmission.policy ctl xw zw cap.1 cap.2 ==
      splitTakenWithL (PhaseProductLowerer.ofPolicy testSubmission.policy) ctl xw zw cap.1 cap.2
#guard [3, 5, 8].any fun xw => [2, 4, 7].any fun zw =>
  splitTakenWithL (PhaseProductLowerer.ofPolicy testSubmission.policy) false xw zw 40 40
#guard [1, 2, 3, 4, 5, 7, 8].all fun w =>
  okB (checkTransformsAt testSubmission (withReference ref exactBalanced true) w [1, 15] [0, 1, 2, w])
#guard [1, 2, 6].all fun n => okB (checkGradientAt testSubmission (withReference ref exactBalanced true) n 15)
#guard [exactBalanced, exactPolicy, stacked].all fun sh =>
  okB (checkCoreAt testSubmission (withReference ref sh true) sh (ctx15 testSubmission.policy))
-- Every member-cut sample shape agrees (withCmp; approxCmpCoreWithMid; cmpStackedProvider),
-- its pools satisfy CmpApproxSitesFit, and its cuts change the core at `N = 15`
#guard sampleShapes.memberShapes.all fun sh =>
  (checkCoreAt testSubmission (withReference ref sh true) sh (ctx15 testSubmission.policy)).map (·.membersCut) == .ok true
-- each member alone: the cut changes the core (each slot reaches the circuit)
#guard [(⟨some 1, none, none, none⟩ : MemberCuts), ⟨none, some 1, none, none⟩, ⟨none, none, some 1, none⟩,
    ⟨none, none, none, some 1⟩].all fun c =>
  let sh := { exactBalanced with cmp := c }
  (checkCoreAt testSubmission (withReference ref sh true) sh (ctx15 testSubmission.policy)).map (·.membersCut) == .ok true
-- a cutoff at or above every member's half width is the exact member (15c): agreement holds, no change
#guard let sh := { exactBalanced with cmp := ⟨some 64, some 64, some 64, some 64⟩ }
  (checkCoreAt testSubmission (withReference ref sh true) sh (ctx15 testSubmission.policy)).map (·.membersCut) == .ok false
#guard okB (checkMeasuredAt testSubmission (withReference ref membersBalanced true) membersBalanced canaryInst 0)
#guard okB (checkCoherentAt testSubmission (withReference ref membersBalanced true) membersBalanced canaryInst 0)
#guard okB (checkMeasuredAt testSubmission (withReference ref exactBalanced true) exactBalanced canaryInst 0)
#guard okB (checkCoherentAt testSubmission (withReference ref exactBalanced true) exactBalanced canaryInst 0)

/-! ## Mutants -/

partial def mentions (t : String) : Node → Bool
  | .call t' _ _ _ => t' == t
  | .seq b => b.any (mentions t)
  | .adj b => mentions t b
  | .cond _ a b => mentions t a || mentions t b
  | .loop _ _ _ b => mentions t b
  | .op .. => false

partial def Node.rewrite (f : Node → Option Node) (nd : Node) : Node :=
  match f nd with
  | some n' => n'
  | none =>
    match nd with
    | .seq b => .seq (b.map (Node.rewrite f))
    | .adj b => .adj (Node.rewrite f b)
    | .cond g a b => .cond g (Node.rewrite f a) (Node.rewrite f b)
    | .loop v lo hi b => .loop v lo hi (Node.rewrite f b)
    | n => n

/-- `ref` plus the hybrid templates of `shape`, with `hybrid_core` (or `phase_gradient`) rewritten. -/
def mutantDoc (shape : Shape) (onCore : Node → Node) (onGradient : Template → Template := id) : Doc :=
  let d := withReference ref shape true
  { d with templates := d.templates.map fun t =>
      if t.name == coreName then { t with body := onCore t.body }
      else if t.name == gradientName then onGradient t else t }

def m1 : Node → Node := Node.rewrite fun
  | .call t w a r => if t == scaledName then some (.call "qft" (w.take 3) a r) else none
  | _ => none

def m2 : Node → Node := Node.rewrite fun
  | .seq [fz, pa, x, _pb, adjFz] => if mentions scaledName x then some (.seq [fz, pa, x, adjFz]) else none
  | _ => none

def m3 : Node → Node := Node.rewrite fun
  | .adj b => if mentions scaledName b then some (.op "id" [] [] none []) else none
  | _ => none

def m4 (t : Template) : Template :=
  { t with body := Node.rewrite (fun
      | .op "Phase" r n (some (.neg a)) f => some (.op "Phase" r n (some a) f)
      | _ => none) t.body }

def m8 : Node → Node := IR.Balanced.retarget

def checkMutant (shape : Shape) (d : Doc) : Bool :=
  okB (checkCoreAt testSubmission d shape (ctx15 testSubmission.policy))

def censusMutant (shape : Shape) (onCore : Node → Node) : Bool :=
  let P := testSubmission.policy
  let wk := walk P (HRSHybrid.doc shape true) 4 (coreWalkEnv 15 4 8 9 9) (onCore (coreTemplate shape).body)
  match wk with
  | .error _ => false
  | .ok w => w.sites.map SiteCall.key == (hybridRows shape.labels 4 8 0).map rowKey &&
      w.sites.map (·.adjoint) == ((siteList shapeOnly shape.labels (ctx15 P)).map (·.adj))

-- the controls pass both
#guard checkMutant exactBalanced (mutantDoc exactBalanced id)
#guard censusMutant exactBalanced id
-- every mutant is refused
#guard !checkMutant exactBalanced (mutantDoc exactBalanced m1) && !censusMutant exactBalanced m1
#guard !checkMutant exactBalanced (mutantDoc exactBalanced m2) && !censusMutant exactBalanced m2
#guard !checkMutant exactBalanced (mutantDoc exactBalanced m3) && !censusMutant exactBalanced m3
#guard !checkMutant exactBalanced (mutantDoc exactBalanced id m4) && censusMutant exactBalanced id
-- m8: the census refuses a balanced P3. Instantiation alone does not, at `N = 15`: the balanced site
-- template takes its fallback there (the original `phase_product` call), so the circuits agree; this is
-- why the census is checked against the hybrid's site list at every width, not only sampled.
#guard !censusMutant exactBalanced m8 && !censusMutant exactPolicy m8
#guard checkMutant exactBalanced (mutantDoc exactBalanced m8)

/-- The roomy layout: pools `need + 16`; the balanced split engages there (the balanced core differs
from the policy core), and `m8` is then refused by instantiation too. -/
def roomy : Except String ArithmeticContext := roomyContext 15 2 4 8 (1 + 16 + 1) (1 + 16)
#guard match roomy with
  | .ok ctx => [exactBalanced, exactPolicy, stacked].all fun sh =>
      okB (checkCoreAt testSubmission (withReference ref sh true) sh ctx 16)
  | .error _ => false
#guard match roomy with
  | .ok ctx => checkCoreAt testSubmission (withReference ref exactBalanced true) exactBalanced ctx 16 ==
      .ok { balancedSplit := true }
  | .error _ => false
#guard match roomy with
  | .ok ctx => checkCoreAt testSubmission (withReference ref membersBalanced true) membersBalanced ctx 16 ==
      .ok { balancedSplit := true, membersCut := true }
  | .error _ => false
#guard match roomy with
  | .ok ctx => !okB (checkCoreAt testSubmission (mutantDoc exactBalanced m8) exactBalanced ctx 16)
  | .error _ => false

/-- m5: the core instantiated on pools one qubit short of the need. -/
def m5 : Bool :=
  let P := testSubmission.policy
  let ctx := ctx15 P
  match coreSetup (PhaseProductLowerer.ofPolicy P) exactBalanced ctx with
  | .error _ => false
  | .ok su =>
    let real := (provider exactBalanced (PhaseProductLowerer.ofPolicy P) su.pl su.roots).coreFor ctx su.layout
    match instantiate (withReference ref exactBalanced true) coreName (coreEnv testSubmission ctx (su.pX - 1) su.pZ) fuel with
    | .ok g => lowGateAgrees g real
    | .error _ => false
#guard !m5

/-- m6: an even modulus is refused by name before anything is compared. -/
def evenInst : ShorOrderFindingInstance := ⟨3, 20, by decide, by decide⟩
#guard match checkCoreAt testSubmission (withReference ref exactBalanced true) exactBalanced
    (refContext testSubmission.policy evenInst 0 3 ((Reference.allocateReferenceLayout testSubmission.policy evenInst 0).x.active.qubits.headD 0)) with
  | .error e => e.startsWith "even modulus"
  | .ok _ => false

/-! The submitted selectors reach the shape: each `work`/`data` slot takes
its own cutoff and construction, each comparator member its truncated cutoff, an unset slot stays
`qft`. -/
#guard shapeOf none == ⟨true, .exact, .exact, .exact, {}, false⟩
#guard shapeOf (some {}) == ⟨true, .exact, .exact, .exact, {}, false⟩
#guard shapeOf (some { t1 := some (.truncated 85), t2 := some (.leadingBit 12) }) == ⟨true, .approx 85, .leading 12, .exact, {}, false⟩
#guard shapeOf (some { t5 := some (.leadingBit 3), wide := some 9 }) == ⟨true, .exact, .exact, .leading 3, ⟨some 9, none, none, none⟩, false⟩
#guard shapeOf (some { wide := some 85, carry := some 85, accum := some 85, low := some 85 }) ==
  ⟨true, .exact, .exact, .exact, ⟨some 85, some 85, some 85, some 85⟩, false⟩

/-! ## The comparator members at 2048 -/

/-- The fully stacked shape of the hybrid's census theorems: balanced, ApproxQFT's plan on `work`
at 85, the truncated CT on `data` and on the four `a = 1` members at 85. -/
def cmpStacked85 : Shape := ⟨true, .leading 85, .approx 85, .leading 85, ⟨some 85, some 85, some 85, some 85⟩, false⟩

/-- The emitter's labels of that shape are the hybrid's `cmpStackedLabels85`. -/
theorem cmpStacked85_labels : cmpStacked85.labels = cmpStackedLabels85 := by
  funext s
  cases s <;> rfl

/-- **The emitted census of the fully stacked shape is the kernel-checked table**
(`Hybrid.cmpStackedCensus_2347`): `approx_qft(85)` at 2049 ×8 (qft2 ×2, cmpCarry ×2, cmpAccum ×4),
at 2050 ×4 (cmpWide), at 2347 ×2 (cmpLow); `scaled_qft` 2347 ×2 (`a = −M`, exact). -/
theorem cmpStacked85_census_2347 :
    tabulate (hybridCallList cmpStacked85.labels 2048 2347 0) =
      [((.balancedCPhaseProduct, 2049, 2348), 1), ((.leadingQft 85, 2347, 0), 2),
        ((.approxQft 85, 2049, 0), 8), ((.balancedPhaseProduct, 2348, 2050), 5),
        ((.approxQft 85, 2050, 0), 4), ((.phaseProduct, 2, 2050), 1), ((.scaledQft, 2347, 0), 2),
        ((.approxQft 85, 2347, 0), 2), ((.balancedCPhaseProduct, 2050, 2348), 1)] := by
  rw [cmpStacked85_labels]
  exact cmpStackedCensus_2347

theorem cmpStacked85_census_2153 :
    tabulate (hybridCallList cmpStacked85.labels 2048 2153 0) =
      [((.balancedCPhaseProduct, 2049, 2154), 1), ((.leadingQft 85, 2153, 0), 2),
        ((.approxQft 85, 2049, 0), 8), ((.balancedPhaseProduct, 2154, 2050), 5),
        ((.approxQft 85, 2050, 0), 4), ((.phaseProduct, 2, 2050), 1), ((.scaledQft, 2153, 0), 2),
        ((.approxQft 85, 2153, 0), 2), ((.balancedCPhaseProduct, 2050, 2154), 1)] := by
  rw [cmpStacked85_labels]
  exact cmpStackedCensus_2153

/-- The walked 2048 rows of a shape (the walk is checked against `hybridRows` position by position). -/
def rows2048 (sh : Shape) (w : ℕ := 2347) : List (Hybrid.Slot × Hybrid.Template × ℕ × ℕ) :=
  match hybridRowsCheck testSubmission.policy sh (2 ^ 2047 + 1) 2048 w 3298 3297 with
  | .ok (rows, _) => rows
  | .error _ => []

-- the walk at 2048 is the closed form for the fully stacked shape (so its table is the theorem's), and
-- for the members-only shape the menu's comparator-cutoff designs select
#guard okB (hybridRowsCheck testSubmission.policy cmpStacked85 (2 ^ 2047 + 1) 2048 2347 3298 3297)
#guard okB (hybridRowsCheck testSubmission.policy cmpStacked85 (2 ^ 2047 + 1) 2048 2153 3298 3297)
#guard (rows2048 cmpStacked85).map (·.2) == hybridCallList cmpStackedLabels85 2048 2347 0
def members85 : Option _root_.Shor.HybridApproxCT :=
  some { wide := some 85, carry := some 85, accum := some 85, low := some 85 }
#guard okB (hybridRowsCheck testSubmission.policy (shapeOf members85) (2 ^ 2047 + 1) 2048 2347 3298 3297)
#guard tabulate ((rows2048 (shapeOf members85)).map (·.2)) ==
  [((.balancedCPhaseProduct, 2049, 2348), 1), ((.qft, 2347, 0), 2), ((.qft, 2049, 0), 2),
    ((.balancedPhaseProduct, 2348, 2050), 5), ((.approxQft 85, 2050, 0), 4), ((.approxQft 85, 2049, 0), 6),
    ((.phaseProduct, 2, 2050), 1), ((.scaledQft, 2347, 0), 2), ((.approxQft 85, 2347, 0), 2),
    ((.balancedCPhaseProduct, 2050, 2348), 1)]

/-! ### `selectionCheck` and mutant `m9` (a member cut silently ignored by the selector) -/

def cmpStacked85CT : Option _root_.Shor.HybridApproxCT :=
  some { t1 := some (.leadingBit 85), t2 := some (.truncated 85), t5 := some (.leadingBit 85),
         wide := some 85, carry := some 85, accum := some 85, low := some 85 }
#guard shapeOf cmpStacked85CT == cmpStacked85
-- controls: the selector's shape carries every declaration into the census
#guard ([none, some {}, members85, cmpStacked85CT, some { low := some 40 },
    some { carry := some 1, t2 := some (.leadingBit 3) }] : List (Option _root_.Shor.HybridApproxCT)).all
  fun a => okB (selectionCheck a (rows2048 (shapeOf a)))
-- m9: the member cuts dropped (all, or one), or moved to another member: refused (on real rows: every
-- mutant shape walks to the 26 sites of a round, so no refusal below comes from an empty walk)
#guard [{ shapeOf members85 with cmp := {} }, { shapeOf cmpStacked85CT with cmp := {} },
    { shapeOf members85 with cmp := ⟨some 85, some 85, some 85, none⟩ }, { cmpStacked85 with q2 := .exact },
    { shapeOf (some { wide := some 1, accum := some 2 }) with cmp := ⟨some 2, none, some 1, none⟩ }].all
  fun sh => (rows2048 sh).length == 26
#guard [members85, cmpStacked85CT].all fun a => !okB (selectionCheck a (rows2048 { shapeOf a with cmp := {} }))
#guard !okB (selectionCheck members85 (rows2048 { shapeOf members85 with cmp := ⟨some 85, some 85, some 85, none⟩ }))
#guard !okB (selectionCheck (some { wide := some 1, accum := some 2 })
  (rows2048 { shapeOf (some { wide := some 1, accum := some 2 }) with cmp := ⟨some 2, none, some 1, none⟩ }))
-- …and a work/data cut dropped is refused the same way
#guard !okB (selectionCheck cmpStacked85CT (rows2048 { cmpStacked85 with q2 := .exact }))

/-! ### Mutant `m10`: the template emits a cut member as `qft` -/

def m10 : Node → Node := Node.rewrite fun
  | .call t w a r => if t == approxName then some (.call "qft" [w.getD 0 (.lit 0), w.getD 2 (.lit 0), w.getD 3 (.lit 0)] a r) else none
  | _ => none

#guard checkMutant membersBalanced (mutantDoc membersBalanced id) && censusMutant membersBalanced id
#guard !checkMutant membersBalanced (mutantDoc membersBalanced m10) && !censusMutant membersBalanced m10

/-! ## The flag-carry Step 3 (`submittedHybridStep3 := .flagCarry`)

| mutant | production change | refused by |
|---|---|---|
| `m11` | the declaration dropped by the selector (`shapeOf` ignoring `submittedHybridStep3`) | `selectionCheck` (`cmpWide` ×2 declared, ×4 emitted) |
| `m12` | the flag shape emitted with the borrowed-helper Step 3 | census (count), agreement with `coreForFlag` |
| `m13` | the flag Step 3's P3 at `−2N/2^(d+1)` (the borrowed-helper sign) | agreement (census is angle-blind) |
-/

def flagBalanced : Shape := { exactBalanced with step3Flag := true }
def flagPolicy : Shape := { exactPolicy with step3Flag := true }
def flagStacked : Shape := { stacked with step3Flag := true }
def flagMembers : Shape := { membersBalanced with step3Flag := true }

#guard shapeOf none .flagCarry == flagBalanced
#guard shapeOf none .borrowedHelper == exactBalanced
#guard shapeOf none == exactBalanced
#guard (shapeOf (some { wide := some 1, carry := some 1, accum := some 1, low := some 1 }) .flagCarry) ==
  { flagMembers with balanced := true }
#guard [flagBalanced, flagPolicy, flagStacked, flagMembers].all fun sh => (withReference ref sh true).wellFormed
#guard [flagBalanced, flagPolicy, flagStacked, flagMembers].all fun sh =>
  okB (hybridRowsCheck testSubmission.policy sh 15 4 8 9 9) && okB (hybridRowsCheck testSubmission.policy sh 143 8 12 9 9)
-- agreement with the hybrid's `coreForFlag` and the walked census with the hybrid's `siteListFlag`
#guard [flagBalanced, flagPolicy, flagStacked].all fun sh =>
  okB (checkCoreAt testSubmission (withReference ref sh true) sh (ctx15 testSubmission.policy))
#guard (checkCoreAt testSubmission (withReference ref flagMembers true) flagMembers (ctx15 testSubmission.policy)).map
  (·.membersCut) == .ok true
#guard match roomy with
  | .ok ctx => checkCoreAt testSubmission (withReference ref flagBalanced true) flagBalanced ctx 16 ==
      .ok { balancedSplit := true }
  | .error _ => false
#guard okB (checkMeasuredAt testSubmission (withReference ref flagBalanced true) flagBalanced canaryInst 0)
#guard okB (checkCoherentAt testSubmission (withReference ref flagBalanced true) flagBalanced canaryInst 0)
-- non-vacuity: the flag core is a different circuit from the borrowed-helper core
#guard match coreSetup (PhaseProductLowerer.ofPolicy testSubmission.policy) flagBalanced
    (ctx15 testSubmission.policy) with
  | .ok su =>
    let S := provider flagBalanced (PhaseProductLowerer.ofPolicy testSubmission.policy) su.pl su.roots
    !lowGateAgrees (S.coreForFlag (ctx15 testSubmission.policy) su.layout)
      (S.coreFor (ctx15 testSubmission.policy) su.layout)
  | .error _ => false

-- 2048: 24 sites per round, `cmpWide` (qft 2050) ×2; every other row as the borrowed-helper census
#guard okB (hybridRowsCheck testSubmission.policy flagBalanced (2 ^ 2047 + 1) 2048 2347 3298 3297)
#guard (rows2048 flagBalanced).length == 24 && (rows2048 exactBalanced).length == 26
#guard tabulate ((rows2048 flagBalanced).map (·.2)) ==
  [((.balancedCPhaseProduct, 2049, 2348), 1), ((.qft, 2347, 0), 4), ((.qft, 2049, 0), 8),
    ((.balancedPhaseProduct, 2348, 2050), 5), ((.qft, 2050, 0), 2), ((.phaseProduct, 2, 2050), 1),
    ((.scaledQft, 2347, 0), 2), ((.balancedCPhaseProduct, 2050, 2348), 1)]
#guard rows2048 flagBalanced == Hybrid.hybridRowsFlag Hybrid.balancedLabels 2048 2347 0
#guard (rows2048 { cmpStacked85 with step3Flag := true }).map (·.2) == hybridCallListFlag cmpStackedLabels85 2048 2347 0

-- m11: the selection check reads the declaration directly
#guard okB (selectionCheck none (rows2048 flagBalanced) .flagCarry)
#guard okB (selectionCheck members85 (rows2048 (shapeOf members85 .flagCarry)) .flagCarry)
#guard !okB (selectionCheck none (rows2048 exactBalanced) .flagCarry)
#guard !okB (selectionCheck none (rows2048 flagBalanced))

def m13 : Node → Node := Node.rewrite fun
  | .call t w [.ratio (.mul (.lit 2) (.var "N")) den] r =>
      some (.call t w [.neg (.ratio (.mul (.lit 2) (.var "N")) den)] r)
  | _ => none

def censusMutantFlag (shape : Shape) (onCore : Node → Node) : Bool :=
  let P := testSubmission.policy
  let wk := walk P (HRSHybrid.doc shape true) 4 (coreWalkEnv 15 4 8 9 9) (onCore (coreTemplate shape).body)
  match wk with
  | .error _ => false
  | .ok w => w.sites.map SiteCall.key == (hybridRowsFlag shape.labels 4 8 0).map rowKey &&
      w.sites.map (·.adjoint) == ((siteListFlag shapeOnly shape.labels (ctx15 P)).map (·.adj))

#guard checkMutant flagBalanced (mutantDoc flagBalanced id) && censusMutantFlag flagBalanced id
#guard !checkMutant flagBalanced (mutantDoc flagBalanced fun _ => (coreTemplate exactBalanced).body) &&
  !censusMutantFlag flagBalanced fun _ => (coreTemplate exactBalanced).body
#guard !checkMutant flagBalanced (mutantDoc flagBalanced m13) && censusMutantFlag flagBalanced m13
-- m13 touches the flag Step 3 only: the borrowed-helper core has no such angle
#guard checkMutant exactBalanced (mutantDoc exactBalanced m13)

/-! ## `classic_qft` (forshor_aqft's `classic m` in a hybrid slot) -/

/-- The classic shape: balanced, `classic_qft` on `work` (3) and `data` (2). -/
def classicShape : Shape := ⟨true, .classic 3, .classic 2, .classic 3, {}, false⟩

#guard (withReference ref classicShape true).templates.any (·.name == classicName)
#guard !(withReference ref exactBalanced true).templates.any (·.name == classicName)
#guard [1, 2, 3, 4, 5, 7, 8].all fun w =>
  okB (checkTransformsAt testSubmission (withReference ref classicShape true) w [1, 15] [0, 1, 2, 3, w])
#guard okB (checkCoreAt testSubmission (withReference ref classicShape true) classicShape (ctx15 testSubmission.policy))
-- the driver's `classic m` reaches the census: `mergeInto` gives `.classic` cuts, `shapeOf` the shape
#guard shapeOf (_root_.Shor.AqftDriver.mergeInto (some { work := .classic 3, dataCarry := .classic 2 }) none) == classicShape

/-- forshor_aqft's `classic 60` on `work` and `data`: the emitter's labels are the hybrid's `classicLabels60`. -/
def classic60 : Shape := ⟨true, .classic 60, .classic 60, .classic 60, {}, false⟩

theorem classic60_labels : classic60.labels = classicLabels60 := by
  funext s
  cases s <;> rfl

/-- **The emitted census of `classic 60` is the kernel-checked table** (`Hybrid.classicCensus_2347`). -/
theorem classic60_census_2347 :
    tabulate (hybridCallList classic60.labels 2048 2347 0) =
      [((.balancedCPhaseProduct, 2049, 2348), 1), ((.classicQft 60, 2347, 0), 2),
        ((.classicQft 60, 2049, 0), 2), ((.balancedPhaseProduct, 2348, 2050), 5),
        ((.qft, 2050, 0), 4), ((.qft, 2049, 0), 6), ((.phaseProduct, 2, 2050), 1),
        ((.scaledQft, 2347, 0), 2), ((.qft, 2347, 0), 2),
        ((.balancedCPhaseProduct, 2050, 2348), 1)] := by
  rw [classic60_labels]
  exact classicCensus_2347

#guard okB (hybridRowsCheck testSubmission.policy classic60 (2 ^ 2047 + 1) 2048 2347 3298 3297)
#guard (rows2048 classic60).map (·.2) == hybridCallList classicLabels60 2048 2347 0
def classic60CT : Option _root_.Shor.HybridApproxCT :=
  some { t1 := some (.classic 60), t2 := some (.classic 60), t5 := some (.classic 60) }
#guard shapeOf classic60CT == classic60
#guard okB (selectionCheck classic60CT (rows2048 classic60))
#guard !okB (selectionCheck classic60CT (rows2048 { classic60 with q2 := .leading 60 }))

/-! ### Mutants `m11`, `m12` -/

def m11 : Node → Node := Node.rewrite fun
  | .call t w a r => if t == classicName then some (.call leadingName w a r) else none
  | _ => none

/-- `classic_qft` with its order cutoff one too high: the template itself rewritten. -/
def m12Doc : Doc :=
  let d := withReference ref classicShape true
  { d with templates := d.templates.map fun t =>
      if t.name == classicName then
        { t with body := Node.rewrite (fun
            | .call nm w a r => if nm == classicName then some (.call nm [w.getD 0 (.lit 0), .add (w.getD 1 (.lit 0)) (.lit 1)] a r) else none
            | _ => none) t.body }
      else t }

#guard checkMutant classicShape (mutantDoc classicShape id) && censusMutant classicShape id
#guard !checkMutant classicShape (mutantDoc classicShape m11) && !censusMutant classicShape m11
#guard !okB (checkTransformsAt testSubmission m12Doc 5 [1] [1, 2])

/-! ## The band's block is the one printed before the hybrid was read at a lowerer

`bandBlock` is the printed `hybrid` block of the one-band policy at 2048 bits: its length and hash, for the
shapes a declaration can select (exact and measured, flag-carry Step 3 and coherent, cut comparator members). The values were recorded from the block as `forshor_policy_submission` printed it
before the census and pools were stated over a lowerer; a change of any byte of the band's block moves one. -/

def bandBlock (ct : Option _root_.Shor.HybridApproxCT) (step3 : _root_.Shor.HybridStep3) (measured : Bool) :
    Option (ℕ × UInt64) :=
  match census2048 testSubmission.policy (shapeOf ct step3) with
  | .ok c =>
    let s := (blockJson ct measured [] c step3).compress
    some (s.length, hash s)
  | .error _ => none

#guard bandBlock none .borrowedHelper true == some (26240, 7766707054896977342)
#guard bandBlock none .flagCarry false == some (25751, 15494003714726694451)
#guard bandBlock (some { wide := some 1, carry := some 1, accum := some 1, low := some 1 })
  .borrowedHelper false == some (26793, 485401043775715644)

/-- A band policy's census is its lowerer's at `ofPolicy`. -/
example (P : ShorLoweringPolicy) (shape : Shape) :
    census2048 P shape = census2048L (PhaseProductLowerer.ofPolicy P) shape := rfl

/-! ## A tree whose palette mixes band tables and recursive nodes prints its hybrid block

The shipped tree: a Toom-3 node at the root whose checkpoints defer to the thresholds, stop, or recurse
into a Karatsuba or another Toom-3 node. Its reserve function is its own, so its pools are not the bands-only
tree's, and the block says so. -/

def mixedLowerer : PhaseProductLowerer :=
  PhaseProductLowerer.ofTree TreePolicySubmission.policy.bands.policy TreePolicySubmission.tree

def bandsLowerer : PhaseProductLowerer :=
  PhaseProductLowerer.ofTree TreePolicySubmission.policy.bands.policy .bands

def blockOf (L : PhaseProductLowerer) (ct : Option _root_.Shor.HybridApproxCT) (step3 : _root_.Shor.HybridStep3)
    (measured driver : Bool) : Option Lean.Json :=
  match lowererExtension ct step3 L measured driver with
  | .ok j => some (j.getObjValD "hybrid")
  | .error _ => none

def poolsOf (j : Lean.Json) : Option (Lean.Json × Lean.Json) :=
  let p := j.getObjValD "pools"
  if p == Lean.Json.null then none else some (p.getObjValD "X", p.getObjValD "Z")

/-- The pools of a tree's block are the 2048-bit pools of its own reserve function: `1 + max need` over the
core's sites (`poolNeedL`). -/
def poolsMatch (L : PhaseProductLowerer) (j : Lean.Json) : Bool :=
  let (pX, pZ) := poolNeedL L exactBalanced 2048 2347
  poolsOf j == some ((pX : Lean.Json), (pZ : Lean.Json))

-- the mixed tree's pools are its own reserve function's, and are not the bands-only tree's
#guard poolNeedL mixedLowerer exactBalanced 2048 2347 == (3796, 3795)
#guard poolNeedL bandsLowerer exactBalanced 2048 2347 == (3298, 3297)

/-- The block of the mixed tree with the approximate-QFT driver declared, measured readout (one census at 2048
bits: the whole record is read from this one value). -/
def mixedBlock : Option Lean.Json :=
  blockOf mixedLowerer (_root_.Shor.AqftDriver.mergeInto
    (some { work := .arithmeticCT 85, dataCarry := .directCT 85 }) none) .borrowedHelper true true

#guard match mixedBlock with
  | some j =>
    let lw := j.getObjValD "lowerer"
    j.getObjValD "schema" == Lean.Json.str "forshor.hybrid/v1" &&
      (j.getObjValD "census").getObjValD "sites" != Lean.Json.null &&
      poolsMatch mixedLowerer j &&
      lw.getObjValD "kind" == Lean.Json.str "tree" &&
      ((lw.getObjValD "theorems").getObjValD "driver").getArr?.toOption.map (·.size) == some 7 &&
      -- the IR agreement tier says plainly that it runs only where an extracted document exists
      (((j.getObjValD "checks").getObjValD "ir_agreement_scope").compress.startsWith
        "\"not run: the IR agreement tier") &&
      -- a tree's block does not describe itself by a band policy's constants
      (j.compress.splitOn "Policy.reserveNeed").length == 1 &&
      (j.compress.splitOn "Policy.lowerGate").length == 1
  | none => false

end Shor.IR.HRSHybrid.Tests
