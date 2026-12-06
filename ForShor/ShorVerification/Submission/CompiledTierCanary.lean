import ForShor.ShorVerification.Submission.TreePolicyTemplate
import ForShor.ShorVerification.Implementation.PhaseProduct.Statement

/-!
# Canary for the compiled tier of `PhaseProduct/Statement.lean`

Repo-owned; `lean_lib CompiledTierCanary` (lakefile). Nothing imports it.

`Statement.lean` carries five `@[csimp]` theorems and two `@[implemented_by]` memos. `collectAxioms`
cannot see either (`Submission/Audit.lean`), the memos are cache code keyed on object addresses
(`exactWidthMemoImpl`, `reserveNeedMemoImpl`: `unsafe`, trusted for compiled evaluation only), and the
comments there rely on declaration order: each memo implementation must be compiled **before** the
`@[csimp]` lemma that routes the function it calls to the memo, or it calls itself. The compiled tier feeds
`extract_ir_doc`'s `evalExpr`, the executables' printed prices and the `native_decide` examples of
`Check.lean`; no kernel claim rests on it. Until this file nothing compared it with the specification.

* **Pinned values.** The exact width of the shipped template's two programs at several board widths is
  compared three ways: the compiled memo (`exactWidthMemo`), the compiled specification
  (`exactSignedWidthOfWidths`, which the memo is defined as), and a literal that comes from the
  verifier's Python mirror (`ToomCookTable.child_width`, `export_v2.tree_overlay`); for the small widths
  the kernel evaluates the specification (`decide +kernel`) against the same literal, so the compiled
  and the kernel value meet at one number.
* **The cache is exercised, not only called.** Widths that repeat at run time (so the compiler cannot share
  them) must give the specification's answer on the hit as on the miss, programs of different arity and
  unequal operand widths must not collide, and the cache must grow by exactly the number of distinct keys
  (a key that is not stable, such as an address that moves, shows as extra entries).
* **Order.** A memo implementation that calls itself overflows the stack at the first call, which fails the
  build. The textual order is also guarded outside Lean by `scripts/check_compiled_tier.py`.

These are `#guard`/`#eval` checks, not theorems: they claim nothing and add no axiom.
-/

namespace CompiledTierCanary

open Shor
open TreePolicySubmission (band0Ops band1Ops)

/- (board width, exact width of band 0's program at that width on two operands of it): `ToomCookTable.child_width`
of the verifier's mirror. -/
def band0Pins : List (ℕ × ℕ) := [(16, 9), (32, 15), (40, 17), (100, 37), (2048, 687)]
/-- The same for band 1. -/
def band1Pins : List (ℕ × ℕ) := [(16, 10), (32, 18), (40, 22), (100, 52), (2048, 1026)]

/- The compiled memo gives the pinned widths. -/
#guard band0Pins.all fun (n, e) => exactWidthMemo band0Ops n n == e
#guard band1Pins.all fun (n, e) => exactWidthMemo band1Ops n n == e
/- The compiled specification gives them too (the path the memo is defined as). -/
#guard band0Pins.all fun (n, e) => exactSignedWidthOfWidths band0Ops n n == e
#guard band1Pins.all fun (n, e) => exactSignedWidthOfWidths band1Ops n n == e

/- The kernel's value of the specification, at the widths the kernel evaluates quickly. -/
example : (band0Pins.take 4).all (fun (n, e) => exactSignedWidthOfWidths band0Ops n n == e) = true := by
  decide +kernel
example : (band1Pins.take 4).all (fun (n, e) => exactSignedWidthOfWidths band1Ops n n == e) = true := by
  decide +kernel

/- Unequal operand widths and both programs: the memo equals the compiled specification. -/
#guard ([(100, 37), (37, 100), (64, 64), (5, 90), (90, 5), (1, 1), (2, 3)].all fun (x, z) =>
    exactWidthMemo band0Ops x z == exactSignedWidthOfWidths band0Ops x z
      && exactWidthMemo band1Ops x z == exactSignedWidthOfWidths band1Ops x z)

/- The cache. The widths depend on a run-time value (the cache's size), so repeated calls are real repeated
calls; the widths are fresh, so the cache must grow by exactly the number of distinct keys. -/
#eval show IO Unit from do
  let before := (← exactWidthCache.get).size
  let ws := [before + 1000, before + 2000, before + 1000, before + 1000, before + 2000]
  let memo := ws.map fun w => exactWidthMemo band0Ops w w
  let spec := ws.map fun w => exactSignedWidthOfWidths band0Ops w w
  unless memo == spec do throw <| IO.userError s!"exactWidthMemo {memo} differs from the specification {spec}"
  let after := (← exactWidthCache.get).size
  unless after - before == 2 do
    throw <| IO.userError s!"exactWidthMemo cache grew by {after - before} for 2 distinct keys"

/- The shipped template's policy, as one object (so the address that keys the cache is stable). -/
@[noinline] def canaryPolicy : ShorLoweringPolicy := TreePolicySubmission.bands.policy

/-- `Policy.reserveNeed` by fuel, copied from `Statement.lean`. A different constant, so `@[csimp]` does not
rewrite it; it calls `nextWidthBy`/`immediate*NeedBy`, which reach the exact-width memo, so this compares the
`reserveNeed` memo (the cache keyed on the policy's address) and not the width memo. -/
def reserveNeedRef (P : ShorLoweringPolicy) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (0, 0)
  | f + 1, wx, wz =>
    match P.choose (max wx wz) with
    | none => (0, 0)
    | some T =>
      let Wnext := RecursivePhaseWorkspace.nextWidthBy P.widthRule T.ops wx wz
      if Wnext < max wx wz then
        let childNeed := reserveNeedRef P f Wnext Wnext
        (RecursivePhaseWorkspace.immediateXNeedBy P.widthRule T.ops wx wz + T.k * childNeed.1,
         RecursivePhaseWorkspace.immediateZNeedBy P.widthRule T.ops wx wz + T.k * childNeed.2)
      else (0, 0)

/- `Policy.reserveNeed` (compiled through `@[csimp]` to the memo, since the shipped policy is on the exact rule)
agrees with the fuel copy on repeated and distinct widths, and the cache grows by the distinct keys. -/
#eval show IO Unit from do
  let before := (← Policy.reserveNeedCache.get).size
  let ws := [before + 700, before + 800, before + 700, before + 700, before + 800]
  let memo := ws.map fun w => Policy.reserveNeed canaryPolicy w w
  let spec := ws.map fun w => reserveNeedRef canaryPolicy (w + 1) w w
  unless memo == spec do throw <| IO.userError s!"reserveNeed {memo} differs from the specification {spec}"
  let after := (← Policy.reserveNeedCache.get).size
  unless after - before == 2 do
    throw <| IO.userError s!"reserveNeed cache grew by {after - before} for 2 distinct keys"

/- The scan rule bypasses the memo (`reserveNeedFast`), and a policy that is not the cached object does not
read its entries: a copy of the policy with the other width rule gives the specification's answer. -/
#eval show IO Unit from do
  let scan : ShorLoweringPolicy := { canaryPolicy with widthRule := .scan }
  let ws := [64, 90, 64]
  let memo := ws.map fun w => Policy.reserveNeed scan w w
  let spec := ws.map fun w => reserveNeedRef scan (w + 1) w w
  unless memo == spec do throw <| IO.userError s!"scan-rule reserveNeed {memo} differs from the specification {spec}"

end CompiledTierCanary
