import ForShor.ShorVerification.Implementation.PhaseProduct.Statement

/-!
# The kernel-evaluability rule, and the small-n checks that pin it

Repo-owned; `lean_lib KernelRulesCanary` (lakefile). Nothing imports it and no verifier target depends on it.

## The rule

A number that a generated module proves by `decide +kernel` (`TreePolicyQubits.peakAt`,
`TreePolicyWidths.widthsAt`, `TreePolicyFullQubits.peakAt4096/4095`, `TreePolicyAudit.docBinding`), or that a
theorem such a module cites is about, is computed by the **kernel**. The kernel reduces by substitution, has no
sharing and no memo, and cannot unfold some definitions at all. So every kernel-evaluated quantity has three parts,
and the repository keeps all three:

1. **A specification form**: the definition the claim is *about*, written for the reader and for the proofs
   (`Shor.Tree.peakNeed`, `Shor.Tree.widthCode`, `Shor.Policy.reserveNeed`, `Rec.peakReserve`, `Rec.qftPeakOf`).
   It may use well-founded recursion (`termination_by`), `Finset`, `Classical` choice. It is never evaluated by
   the kernel in a claim.
2. **A kernel form**: what the kernel actually reduces (`Shor.Tree.peakNeedF`, `widthCodeF`, `fullPeakF`,
   `forceTables`, `litsOfF`, `bandsF`, `qftPeakF`). It is **structural recursion or explicit fuel only**: no
   `termination_by`/`decreasing_by`, `partial`, `opaque`, `unsafe`, `irreducible`, `@[implemented_by]`,
   `@[extern]`, `@[csimp]`, `Std.HashMap`/`Array` loops, `open Classical` (a classical `Decidable` instance leaves
   `decide +kernel` stuck), `native_decide`/`Lean.ofReduceBool`, `set_option debug.*`. Natural-number
   literals are touched only through operations the kernel accelerates (`Nat.add/sub/mul/div/mod/pow/gcd/beq/ble/
   land/lor/xor/shiftLeft/shiftRight`; **not `Nat.log2`**, see below) and values that are used more than once are
   forced to a literal once (`forceN`, `forceRows`, `forceTables`: identities proved by `*_eq`, written in
   continuation-passing style because the kernel has no sharing).
3. **An equality theorem** `kernelForm … = specForm …` (`peakNeedF_eq`, `widthCodeF_eq`, `litsOfF_eq`,
   `bandsF_eq`, `orderFindingPeakUL_tree_eq`), proved, never decided. The generated text rewrites with it, so the
   claim stays about the specification.

Around the three parts:

* A body-only speedup (a better kernel form) keeps the specification, the names and types the generator mentions
  (`TreeRouteCanary`'s interface lock) and the equality theorem; its theorem is added to `scripts/AxiomCheck.lean`.
* The files that hold kernel forms are listed in `scripts/check_kernel_rules.py`, which refuses the tokens above
  there (and counts the `termination_by` lines, which only the specification forms may use).
* `TreeRouteCanary` evaluates the kernel forms on the shipped tree at small n and compares them with the other
  forms of the same numbers, so a stuck term is a CI failure here and not a first failure in the verifier after a
  pin move.
* Compiled-tier trust (`@[csimp]`, `@[implemented_by]`, address-keyed memos in `PhaseProduct/Statement.lean`) is
  never used for a kernel claim; `CompiledTierCanary` and `scripts/check_compiled_tier.py` guard it separately.
* A toolchain bump is its own pin move with these canaries green first (`PIN_MOVE_CHECKLIST.md`).

## `Nat.log2` is not a kernel primitive (measured, so LEAN-5 is not taken)

`Nat.log2` is `@[extern "lean_nat_log2"]` with a `Nat.rec` body; the kernel does not reduce it natively.
Measured on 4.36.0-rc1 (`decide +kernel`, `maxHeartbeats 2000`): `Nat.log2 (2 ^ 400000)` ends in
`(kernel) deterministic timeout` after about 140 s and 6 GiB, and the cost grows faster than the literal's size.
So the kernel forms keep the fuel search of `exactLeastExp`, and no kernel form may call `Nat.log2` on a large
literal. This file therefore asserts nothing large: only small-n kernel checks of `Shor.exactLeastExp` against an
independent reference (the first `e` with `D ≤ 2 ^ e`, by search).
-/

/-! ## `exactLeastExp` against an independent reference, small n -/

def leastExpRef (D : ℕ) : ℕ := ((List.range 400).find? fun e => D ≤ 2 ^ e).getD 0

example : ((List.range 70).all fun e =>
    [2 ^ e - 1, 2 ^ e, 2 ^ e + 1].all fun D => Shor.exactLeastExp D D 0 == leastExpRef D) = true := by
  decide +kernel

example : ((List.range 300).all fun D => Shor.exactLeastExp D D 0 == leastExpRef D) = true := by
  decide +kernel
