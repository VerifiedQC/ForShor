import ForShor.Emit.Tests.Common

/-!
# Emitter acceptance tests: `shor_gate`

`shor_gate` against `orderFindingApprox` as a `Gate`.

Split out of `Emit/Tests.lean` (audit item I-07): the commands below are copied unchanged.
-/

namespace Shor.Emit.Tests

section ShorGate

set_option maxHeartbeats 4000000 in
extract_ir_doc r2_6g_doc smallLowering

def r2_6g_env (a N : ℕ) (x y work scratch : ExtReg) (flag : ℕ) : IR.Env :=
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
      | _, _ => none
    coeff := fun _ _ => none }

-- Unlike every earlier `_flatten` (which only ever needs to flatten one
-- top-level `;;` chain), `orderFindingApprox`'s adjoints (`step5`'s
-- `†(H_reg ;; CPhaseProdUsing ;; IQFT)`, `cmpLtNW`'s `†diff ;; †mul`) wrap
-- *multi-gate* sub-sequences whose own `Node.seq`↦`foldGateSeq` folding
-- introduces a trailing `.id` the real term's direct `;;` chain never has —
-- `translateNode`'s `.seq`/`.adj` cases are exactly right (the
-- `flatten` idiom already handles it at the top level); it is only *this
-- test's own comparison* that must recurse into `.adj` bodies too, or a
-- mismatch hidden under an `adj` never surfaces (confirmed empirically).
partial def r2_6g_flatten : Gate → List Gate
  | .id => []
  | .seq a b => r2_6g_flatten a ++ r2_6g_flatten b
  | .adj g => [Gate.adj ((r2_6g_flatten g).foldr Gate.seq .id)]
  | g => [g]

theorem r2_6g_hworkspace : ModMulCircuitWorkspaceOK r2_6g_layout.data r2_6g_layout.work :=
  Reference.reference_modMulCircuitWorkspaceOK r2_6g_pol smallInst 0

def r2_6g_hstep4 :
    CmpLtNWWorkspace smallInst.N (r2_6g_layout.data.grow 1) r2_6g_layout.work r2_6g_layout.scratch
      r2_6g_layout.flag :=
  Reference.reference_step4Workspace r2_6g_pol smallInst 0

def r2_6g_real : Gate :=
  orderFindingApprox smallInst.a smallInst.N r2_6g_layout.x r2_6g_layout.data r2_6g_layout.work
    r2_6g_layout.scratch r2_6g_layout.flag r2_6g_hworkspace r2_6g_hstep4

example : IR.Doc.wellFormed r2_6g_doc = true := by native_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
example :
    (match IR.instantiateGate r2_6g_doc "shor_gate"
        (r2_6g_env smallInst.a smallInst.N r2_6g_layout.x r2_6g_layout.data r2_6g_layout.work
          r2_6g_layout.scratch r2_6g_layout.flag)
        300 with
      | .ok g => Reflect.gateAgrees g r2_6g_real
      | .error _ => false) = true := by
  native_decide

end ShorGate

end Shor.Emit.Tests
