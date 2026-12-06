import ForShor.Emit.Tests.Common

/-!
# Emitter acceptance tests: `shor` and the stack-safe comparison

`shor` against `Reference.referenceShorCircuit`, and the `StackSafeComparison` anchors (which read `r2_6_doc`).

Split out of `Emit/Tests.lean` (audit item I-07): the commands below are copied unchanged.
-/

namespace Shor.Emit.Tests

section ShorCircuit

set_option maxHeartbeats 4000000 in
extract_ir_doc r2_6_doc smallLowering

-- `shor`'s `Node.call`s reach into `qft`/`phase_product`/`cphase_product`'s
-- own bodies, so this env needs every opaque name/`coeff` those templates
-- need too (`r2_2_env`/`r2_5_env`'s formulas), on top of `shor_gate`'s own
-- `mod`/`pow`/`modpow`/`step5Const`/`log2` (`r2_6g_env`'s).
def r2_6_env (a N : ℕ) (x y work scratch : ExtReg) (flag : ℕ) : IR.Env :=
  { w := fun n =>
      if n == "a" then some a
      else if n == "N" then some N
      else if n == "xW" then some x.width
      else if n == "xCap" then some x.capacity
      else if n == "yW" then some y.width
      else if n == "yCap" then some y.capacity
      else if n == "workW" then some work.width
      else if n == "workCap" then some work.capacity
      else if n == "scratchW" then some scratch.width
      else if n == "scratchCap" then some scratch.capacity
      else none
    a := fun _ => none
    r := fun n =>
      if n == "x" then some x
      else if n == "y" then some y
      else if n == "work" then some work
      else if n == "scratch" then some scratch
      else if n == "flag" then some (ExtReg.ofReg (Reg.interval flag 1))
      else none
    opaqueW := fun name args =>
      match name, args with
      | "mod", [m, n] => some (m % n)
      | "pow", [b, e] => some (b ^ e)
      | "modpow", [b, e, n] => some ((b ^ (2 ^ e)) % n)
      | "step5Const", [c, n] => some (step5Constant c n)
      | "log2", [n] => some (Nat.log2 n)
      | "nextWidth", [xw, zw] => some (RecursivePhaseWorkspace.nextWidth r2_6g_ops xw zw)
      | "reserveNeed_x", [xw, zw] => some (RecursivePhaseWorkspace.reserveNeed r2_6g_ops xw zw).1
      | "reserveNeed_z", [xw, zw] => some (RecursivePhaseWorkspace.reserveNeed r2_6g_ops xw zw).2
      | "qftXWork", [w] => some (qftWorkspaceNeed r2_6g_ops w).1
      | "qftZWork", [w] => some (qftWorkspaceNeed r2_6g_ops w).2
      | _, _ => none
    coeff := fun l mv =>
      if h : l < q 2 then
        some (cramerCoeffFromPtsWidth 2 mv (standardLoweringSetup 2 (by decide)).pts
          (standardLoweringSetup 2 (by decide)).hpts ⟨l, h⟩)
      else none }

-- Same recursive-through-`adj` discipline as `r2_6g_flatten` — `cmpLtNW`'s
-- `†diff ;; †mul` and `CmodMulInPlaceCore`'s per-step adjoints are still
-- present after lowering.
partial def r2_6_flatten : LowGate → List LowGate
  | .id => []
  | .seq a b => r2_6_flatten a ++ r2_6_flatten b
  | .adj g => [LowGate.adj ((r2_6_flatten g).foldr LowGate.seq .id)]
  | g => [g]

def r2_6_real : LowGate :=
  Reference.referenceShorCircuit smallPolicy smallInst 0

example : IR.Doc.wellFormed r2_6_doc = true := by native_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
example :
    (match IR.instantiate r2_6_doc "shor"
        (r2_6_env smallInst.a smallInst.N r2_6g_layout.x r2_6g_layout.data r2_6g_layout.work
          r2_6g_layout.scratch r2_6g_layout.flag)
        300 with
      | .ok g => Reflect.lowGateAgrees g r2_6_real
      | .error _ => false) = true := by
  native_decide

end ShorCircuit

/-! =========================================================
    The circuit comparison must not recurse once per gate
========================================================= -/

-- `Reflect.lowGateAgrees`/`gateAgrees`, not `flattenLowGate a ==
-- flattenLowGate b`. The obvious comparison is not stack-safe:
-- `flattenLowGate` leaves an `.adj` element holding its whole re-folded
-- body, so the derived `BEq LowGate` walks that subtree one stack frame per
-- nested gate.
--
-- This is not a hypothetical. With the old comparison, `lake build
-- Submission` aborted with exit 134 —
--
--   libc++abi: terminating due to uncaught exception of type
--   lean::throwable: deep recursion was detected at 'interpreter'
--
-- — inside `native_decide`, i.e. the acceptance build a submitter runs, and
-- the whole build died rather than reporting a failed check. It was found
-- by a sweep over generated admissible tables: one batch of sixteen tables
-- produced no verdicts at all, just the abort. The observed limit was about
-- 8 600 frames, so a circuit of a few thousand gates was enough.
--
-- The two anchors below are the shape that broke (one adjoint wrapping a
-- long chain) and the size that broke (the reference Shor circuit at the
-- eight-bit instance, 247 428 leaf tokens).
section StackSafeComparison

/-- A right-nested `;;` chain of `n` gates under a single adjoint. Built
with a tail-recursive loop, so constructing it is not itself the test. -/
def deepChainGo : ℕ → LowGate → LowGate
  | 0, acc => acc
  | m + 1, acc => deepChainGo m (LowGate.seq (LowGate.H m) acc)

def deepAdjChain (n : ℕ) : LowGate := LowGate.adj (deepChainGo n LowGate.id)

-- Far past the depth at which the derived `BEq` aborted.
example : Reflect.lowGateAgrees (deepAdjChain 20000) (deepAdjChain 20000) = true := by
  native_decide

-- …and it still distinguishes: equal-length prefixes are not enough.
example : Reflect.lowGateAgrees (deepAdjChain 20000) (deepAdjChain 19999) = false := by
  native_decide

-- The real case, at the size that aborted the acceptance build: the flat
-- reference Shor circuit at `a = 2, N = 143, m = 1`.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
example :
    Reflect.okB (Reflect.checkShorAt smallLowering Reflect.largeInst 1 r2_6_doc) = true := by
  native_decide

-- …and it is exactly as discriminating as the comparison it replaced:
-- `;;` associativity and `.id` are quotiented away, adjoint boundaries and
-- leaf order/payload are not. (Checked against the old spelling on these
-- shapes before the switch; kept here as the contract, since a comparison
-- that got *weaker* would also have made the crash go away.)
def ssX : LowGate := LowGate.H 0
def ssY : LowGate := LowGate.H 1

example :
    -- associativity and identities: agree
    (Reflect.lowGateAgrees (LowGate.seq (LowGate.seq ssX ssY) (LowGate.H 2))
        (LowGate.seq ssX (LowGate.seq ssY (LowGate.H 2)))
      && Reflect.lowGateAgrees (LowGate.seq ssX (LowGate.seq LowGate.id ssY))
        (LowGate.seq ssX ssY)
      && Reflect.lowGateAgrees (LowGate.adj (LowGate.seq (LowGate.seq ssX ssY) LowGate.id))
        (LowGate.adj (LowGate.seq ssX ssY))
      -- adjoint boundaries, nesting, leaf order and payload: differ
      && !Reflect.lowGateAgrees (LowGate.adj (LowGate.seq ssX ssY))
        (LowGate.seq (LowGate.adj ssX) (LowGate.adj ssY))
      && !Reflect.lowGateAgrees (LowGate.adj (LowGate.adj ssX)) (LowGate.adj ssX)
      && !Reflect.lowGateAgrees (LowGate.adj ssX) ssX
      && !Reflect.lowGateAgrees (LowGate.seq ssX ssY) (LowGate.seq ssY ssX)
      && !Reflect.lowGateAgrees ssX ssY) = true := by
  native_decide

end StackSafeComparison

end Shor.Emit.Tests
