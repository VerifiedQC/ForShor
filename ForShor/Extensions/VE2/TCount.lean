import Mathlib.Data.List.Basic

/-!
# VE-2 T count: IF's convention as definitions (statement layer, package VE-P17; owner decision D7)

D7: certify IF's own T count for variant (e) at selected31 under IF's convention. That count is
**7,949,344,108 T per shot** (CL table; selected31 `ROOT_REVIEW.json` `T_worst`).

**IF's convention.**
- T is the number of `t` + `tdg` gates of the complete worst-case shot, over all branches.
- A computed AND costs 4 T inside its native definition. A measured AND adjoint costs 0.
- Opaque recipe receipts cost their own count: product tapes and weighted heaps `4·and` (0 when adjoint),
  deferred sources their `t + tdg`. They enter as leaves with that declared T.
- A definition's T is its own `t`/`tdg` gates plus, for each callee, the callee's T times its call multiplicity.

**IF law terms** (VE:16–21, `kmy_pareto/sites/variant_e.py`; checked equal to IF's `WINDOW_ROWS` by lane ve2
`data/extract_t.py`):
- lookup `4(2^(c−k) − 2 + 2n(2^k − 1))`;
- erase `4(2^⌊c/2⌋ + 2^⌈c/2⌉ − 4)`;
- each QFT `4·ands(w, p) + 1` with `ands = Σ_{f=4}^{p−1}(f − 2) + (w − p + 2)(p − 2) + 2(p − 2)`;
- U3 `4(2n + 1)`.

**Data, not laws.**
- U4: its native T per window, 5,748,596 (`u4_signed/packet.json`).
- The frozen synthesis words' T counts `wordT j` (IF `DYADIC_WORD_POOL`; owner D5 keeps their *accuracy* as the
  hypothesis H_syn; their T counts are data).
- Readout: `Σ_{j=2}^{26} (4097 − j)·wordT j`.
- Catalyst preparation (and, equally, its inverse cleanup): `Σ_{j=2}^{33} wordT j`.

As in VE-P10, `tcount d i` is the specification (well-founded recursion on `i`), and `TCertified d T` checks a
claimed table node by node.
-/

namespace Shor.VE2.TCount

/-- A definition for the T count: a leaf with declared T, or a body with its own T gates and a list of
`(callee index, multiplicity)`. -/
inductive TNode where
  | leaf (t : ℕ)
  | body (own : ℕ) (calls : List (ℕ × ℕ))
deriving DecidableEq, Repr

/-- **Specification**: the T count of definition `i`. It is `none` if a callee is not below its caller. -/
def tcount (d : List TNode) (i : ℕ) : Option ℕ :=
  match d[i]? with
  | none => none
  | some (.leaf t) => some t
  | some (.body own calls) =>
    (calls.map fun c => if _h : c.1 < i then (tcount d c.1).map (c.2 * ·) else none).allSome.map
      fun l => own + l.sum
termination_by i
decreasing_by all_goals omega

/-- One node's T from the claimed T of the earlier nodes. -/
def tNode (acc : List ℕ) : TNode → Option ℕ
  | .leaf t => some t
  | .body own calls =>
    (calls.map fun c => if c.1 < acc.length then acc[c.1]?.map (c.2 * ·) else none).allSome.map
      fun l => own + l.sum

/-- Local check of a claimed T table at node `i`. -/
def tCheckAt (d : List TNode) (T : List ℕ) (i : ℕ) : Bool :=
  match d[i]? with
  | some n => tNode (T.take i) n == T[i]?
  | none => false

/-- `T` is a certified T table for `d`. -/
def TCertified (d : List TNode) (T : List ℕ) : Prop :=
  d.length = T.length ∧ ∀ i, i < d.length → tCheckAt d T i = true

/-! ## IF's law terms -/

/-- Joint QROAM lookup of a width-`c` window, block `k`, word `2n`. -/
def lookupT (n k c : ℕ) : ℕ := 4 * (2 ^ (c - k) - 2 + 2 * n * (2 ^ k - 1))

/-- Measured bank erase of a width-`c` window. -/
def eraseT (c : ℕ) : ℕ := 4 * (2 ^ (c / 2) + 2 ^ ((c + 1) / 2) - 4)

/-- AND count of IF's parity-gradient QFT on `w` qubits at precision `p`. -/
def qftAnds (w p : ℕ) : ℕ :=
  (((List.range p).filter (4 ≤ ·)).map (· - 2)).sum + (w - p + 2) * (p - 2) + 2 * (p - 2)

/-- T count of one internal QFT. -/
def qftT (w p : ℕ) : ℕ := 4 * qftAnds w p + 1

/-- The native U3 comparator/subtractor. -/
def u3T (n : ℕ) : ℕ := 4 * (2 * n + 1)

/-- Semiclassical readout of one `L`-bit chain with cutoff index `c`: `Σ_{j=2}^{c} (L − j + 1)·wordT j`. -/
def readoutT (L c : ℕ) (wordT : ℕ → ℕ) : ℕ :=
  (((List.range (c + 1)).filter (2 ≤ ·)).map fun j => (L - j + 1) * wordT j).sum

/-- Catalyst preparation of width `B` (bit rotations `j = 2..B`): `Σ_{j=2}^{B} wordT j`. -/
def catalystPrepT (B : ℕ) (wordT : ℕ → ℕ) : ℕ :=
  (((List.range (B + 1)).filter (2 ≤ ·)).map wordT).sum

/-- A window as a T body (FLOW, JL:59–60). The arguments are the DAG indices of lookup, U1, the width-`m` QFT,
the width-`(n+1)` QFT, U2, U3, U4, U5 and erase. Each QFT runs twice. -/
def windowTNode (lookup u1 qftM qftD u2 u3 u4 u5 erase : ℕ) : TNode :=
  .body 0 [(lookup, 1), (u1, 1), (qftM, 2), (qftD, 2), (u2, 1), (u3, 1), (u4, 1), (u5, 1), (erase, 1)]

/-! ## Claims (VE-P17). The data names are in `TCountData.lean`. -/

/-- **C1, certificate soundness.** A certified T table lists the specification's T counts. -/
def TCertSoundClaim : Prop :=
  ∀ (d : List TNode) (T : List ℕ), TCertified d T → ∀ i, i < d.length → tcount d i = T[i]?

end Shor.VE2.TCount
