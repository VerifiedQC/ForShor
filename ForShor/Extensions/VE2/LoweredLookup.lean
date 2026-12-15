/-
Provenance (VE-2 Q1 (a), lane VE-Q1, D8; by hand). IF source (read-only): `best_candidate_qft…/candidate/lookup/
blocked_lookup.2026-10-09T092000Z.py` (`LazyBlockedLookup`: unary iteration over the high address bits fanning every
bank word out, then the 4T AND-based controlled-swap network with one helper), `census` there (forward:
`2^h − 2` unary ANDs, `n(2^k − 1)` swap ANDs, helper peak `max(h − 1, 1)`), and Qualtran's
`qualtran/bloqs/multiplexers/unary_iteration_bloq.py` (`_unary_iteration_segtree`,
`_unary_iteration_zero_control`), transcribed gate for gate.

**Deviation (documented).** The swap network runs in lane ve's order (`QROAM.swapNet`: levels `k−1 … 0`, word `j`
with word `j + 2^i`), not IF's (`swap_sequence`: levels `0 … k−1`, pairs `(left, left + 2^bit)`). Both networks have
`2^k − 1` word swaps, so T and helpers are identical; the junk permutation differs, and lane ve's order is kept so
that the bank holds lane ve's `qroamJunk` (VE-P5) and the erase's phase is lane ve's `B(v)` (VE-P19).
-/
import ForShor.Extensions.VE2.LoweredLang

/-!
# The native QROAM lookup (Q1 (a))

* `segtree act ctl sel anc l`: Qualtran's segment-tree unary iteration below control `ctl` over the selection
  qubits `sel` (most significant first), one ancilla per depth, leaves `l, l+1, …` with leaf action `act`.
* `unaryIter act sel anc`: the zero-control version (`X` on the top selection qubit around the left half).
* `fanout L T l ctl`: the leaf action of a lookup, `CNOT(ctl, ·)` onto the set bits of `T l` in `L`.
* `cswapN c a b t`: IF's exact 4T controlled swap with helper `t`:
  `CNOT(a,b); And(c,b,t); CNOT(t,a); And†(c,b,t); CNOT(a,b)`.
* `lookupN Ahi Alo bank anc W T`: unary iteration over `Ahi` loading word `j` with `T(vh·2^k + j)`, then the swap
  network on `Alo` with helper `anc[0]` (free again after the unary iteration).

**Claims.**
* `UnaryLookupKet` (package (a)): on a ket with clean ancillas, the coherent unary-iteration lookup XORs `T(A)`
  into `L` and restores the ancillas, and its AND-adjoints meet their precondition.
* `SwapNetKet`: the coherent native swap network acts as lane ve's `QROAM.swapNet` on kets with a clean helper,
  with the precondition met.
* `NativeLookupKet`: the native lookup's coherent semantics has the QROAM ket law (lane ve's `QroamKet` right-hand
  side, VE-P5), with the precondition met. It follows from the two above and VE-P5.
* Counts (by hand): `tcost (lookupN …) = TCount.lookupT n k c` for `W = 2n`, and the helpers are the `h − 1`
  ancillas.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

/-- **Qualtran's segment-tree unary iteration** below control `ctl`. -/
def segtree (act : ℕ → ℕ → NProg) : ℕ → List ℕ → List ℕ → ℕ → NProg
  | ctl, [], _, l => act l ctl
  | ctl, sq :: sel, a :: anc, l =>
      [NOp.and ctl sq a true false] ++ segtree act a sel anc l ++ [NOp.cx ctl a] ++
        segtree act a sel anc (l + 2 ^ sel.length) ++ [NOp.andAdj ctl sq a true true]
  | _, _ :: _, [], _ => []

/-- **Zero-control unary iteration** over all `2^|sel|` values (`sel` most significant first, `|sel| − 1`
ancillas). -/
def unaryIter (act : ℕ → ℕ → NProg) : List ℕ → List ℕ → NProg
  | [], _ => act 0 0
  | s₀ :: sel, anc =>
      [NOp.x s₀] ++ segtree act s₀ sel anc 0 ++ [NOp.x s₀] ++ segtree act s₀ sel anc (2 ^ sel.length)

/-- The lookup leaf: `CNOT(ctl, L_t)` for every set bit `t` of `T l`. -/
def fanout (L : Reg) (T : ℕ → ℕ) (l ctl : ℕ) : NProg :=
  ((List.range L.width).filter fun t => (T l).testBit t).map fun t => NOp.cx ctl (Lookup.qAt L t)

/-- **IF's 4T controlled swap** of `a`, `b` on `c`, with clean helper `t`. -/
def cswapN (c a b t : ℕ) : NProg :=
  [NOp.cx a b, NOp.and c b t true true, NOp.cx t a, NOp.andAdj c b t true true, NOp.cx a b]

/-- Controlled swap of two equal-width registers. -/
def cswapRegN (c : ℕ) (R1 R2 : Reg) (t : ℕ) : NProg :=
  (List.range R1.width).flatMap fun i => cswapN c (Lookup.qAt R1 i) (Lookup.qAt R2 i) t

/-- Level `i` of the network (lane ve's order). -/
def swapLevelN (Alo bank : Reg) (W i t : ℕ) : NProg :=
  (List.range (2 ^ i)).flatMap fun j =>
    cswapRegN (Lookup.qAt Alo i) (QROAM.word bank W j) (QROAM.word bank W (j + 2 ^ i)) t

/-- The native swap network, levels `k−1` down to `0`. -/
def swapNetN (Alo bank : Reg) (W t : ℕ) : NProg :=
  (List.range Alo.width).reverse.flatMap fun i => swapLevelN Alo bank W i t

/-- The select: unary iteration over `Ahi` loading the joint bank table. -/
def selectN (Ahi bank anc : Reg) (K W : ℕ) (T : ℕ → ℕ) : NProg :=
  unaryIter (fanout bank (QROAM.bankTable K W T)) Ahi.qubits.reverse anc.qubits

/-- **The native QROAM lookup** (IF's `LazyBlockedLookup`). -/
def lookupN (Ahi Alo bank anc : Reg) (W : ℕ) (T : ℕ → ℕ) : NProg :=
  selectN Ahi bank anc (2 ^ Alo.width) W T ++ swapNetN Alo bank W (Lookup.qAt anc 0)

/-! ## Claims -/

section Claims

variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- **(a) Unary-iteration lookup ket law** (package). For disjoint `A`, `L`, `anc` with `A.width = |anc| + 1 ≥ 1`
and `T` fitting `L`: on every ket with clean ancillas, the coherent run of `unaryIter (fanout L T)` over `A`
(most significant first) is `L ^= T(A)` (ancillas restored), and the AND-adjoints meet their precondition. -/
def UnaryLookupKet : Prop :=
  ∀ (A L anc : Reg) (T : ℕ → ℕ),
    A.qubits.Disjoint L.qubits → A.qubits.Disjoint anc.qubits → L.qubits.Disjoint anc.qubits →
    A.width = anc.width + 1 → (∀ a < 2 ^ A.width, T a < ASize L) →
    ∀ b : qs.Basis, RegEncoding.toNat anc b = 0 →
      LowerGateClass.evalL (NProg.coh (unaryIter (fanout L T) A.qubits.reverse anc.qubits)) (qs.ket b) =
          qs.ket (Lookup.xorWrite L (T (RegEncoding.toNat A b)) b) ∧
        AndOK (unaryIter (fanout L T) A.qubits.reverse anc.qubits) (qs.ket b)

/-- **The native swap network acts as lane ve's** on kets with a clean helper `t` outside `Alo` and the bank. -/
def SwapNetKet [GateSemanticsFacts qs] : Prop :=
  ∀ (Alo bank : Reg) (W t : ℕ), Alo.qubits.Disjoint bank.qubits → t ∉ Alo.qubits → t ∉ bank.qubits →
    bank.width = 2 ^ Alo.width * W →
    ∀ b : qs.Basis, RegEncoding.bit t b = false →
      LowerGateClass.evalL (NProg.coh (swapNetN Alo bank W t)) (qs.ket b) =
          qs.eval (QROAM.swapNet Alo bank W) (qs.ket b) ∧
        AndOK (swapNetN Alo bank W t) (qs.ket b)

/-- **The native lookup has the QROAM ket law** (lane ve's `QroamKet` right-hand side), on kets with the bank and
the ancillas clean, with the precondition met. -/
def NativeLookupKet : Prop :=
  ∀ (Ahi Alo bank anc : Reg) (W : ℕ) (T : ℕ → ℕ),
    Ahi.qubits.Disjoint Alo.qubits → Ahi.qubits.Disjoint bank.qubits → Ahi.qubits.Disjoint anc.qubits →
    Alo.qubits.Disjoint bank.qubits → Alo.qubits.Disjoint anc.qubits → bank.qubits.Disjoint anc.qubits →
    bank.width = 2 ^ Alo.width * W → Ahi.width = anc.width + 1 → 1 ≤ anc.width → (∀ v, T v < 2 ^ W) →
    ∀ b : qs.Basis, RegEncoding.toNat bank b = 0 → RegEncoding.toNat anc b = 0 →
      LowerGateClass.evalL (NProg.coh (lookupN Ahi Alo bank anc W T)) (qs.ket b) =
          qs.ket (RegEncoding.writeNat bank
            (QROAM.qroamJunk Alo.width W T (RegEncoding.toNat Ahi b) (RegEncoding.toNat Alo b)) b) ∧
        AndOK (lookupN Ahi Alo bank anc W T) (qs.ket b)

end Claims

end Shor.VE2.Native
