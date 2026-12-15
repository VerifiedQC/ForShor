/-
Provenance (VE-2, the QROAM select-swap lookup; by hand, construction and statement layer). IF source: JL:86–112
(`LazyBlockedLookup`, block k), JD, VE:16–21, 36; Berry et al. 2019 (select-swap QROAM). The unary select is W1's
`Lookup.lookupGate` (ported from QW, ket law `eval_lookupGate_ket`), applied once to the whole bank with a joint
table, as W1's joint A1|A5 lookup.
-/
import ForShor.Extensions.VE2.Erase

/-!
# QROAM select-swap (VE-P5 targets)

The address is split as `v = vh · K + vl` with `vl` on `Alo` (`k` qubits, `K = 2^k`) and `vh` on `Ahi`. The bank is
`K` words of width `W` (`word bank W j`, qubits `[jW, (j+1)W)`).

1. **Load** (`lookupGate Ahi bank anc (bankTable K W T)`): word `j` receives `T(vh · K + j)`, by W1's unary lookup
   with the joint table `Σ_j T(vh K + j) 2^{jW}`.
2. **Swap network** (`swapNet`): for `i = k−1, …, 0`, controlled on bit `i` of `vl`, swap word `j` with word
   `j + 2^i` for every `j < 2^i` (controlled swaps from `CNOT; Toffoli; CNOT`).

Afterwards word `0` holds `T(v)` and the other words hold a permutation of the loaded block, a function of `v` only
(the junk `G(v)`). `permOf k vl p` is the loaded index sitting at position `p`.

* `PermZero` (C1): `permOf k vl 0 = vl` for `vl < 2^k`.
* `QroamKet` (C2, main): from a ket with bank and lookup ancillas zero, the bank ends as
  `qroamJunk = Σ_j T(vh K + permOf k vl j) 2^{jW}`, everything else unchanged.
* `QroamWord0` (C3): word `0` of the result holds `T(vh K + vl)`.
-/

open Shor Shor.W1

namespace Shor.VE2.QROAM

/-- Word `j` of a bank of words of width `W`. -/
def word (bank : Reg) (W j : ℕ) : Reg := (bank.drop (j * W)).take W

/-- The controlled swap of qubits `a`, `b` on control `c`. -/
def fredkin (c a b : ℕ) : Gate := Gate.CNOT b a ;; Gate.Toffoli c a b ;; Gate.CNOT b a

/-- The controlled swap of two equal-width registers. -/
def cswapReg (c : ℕ) (R1 R2 : Reg) : Gate :=
  Lookup.seqList ((List.range R1.width).map fun t => fredkin c (Lookup.qAt R1 t) (Lookup.qAt R2 t))

/-- Level `i` of the network: on bit `i` of `Alo`, swap word `j` and word `j + 2^i` for `j < 2^i`. -/
def swapLevel (Alo bank : Reg) (W i : ℕ) : Gate :=
  Lookup.seqList ((List.range (2 ^ i)).map fun j => cswapReg (Lookup.qAt Alo i) (word bank W j) (word bank W (j + 2 ^ i)))

/-- The swap network, levels `k−1` down to `0`. -/
def swapNet (Alo bank : Reg) (W : ℕ) : Gate :=
  Lookup.seqList ((List.range Alo.width).reverse.map fun i => swapLevel Alo bank W i)

/-- The joint bank table: word `j` holds `T(vh · K + j)`. -/
def bankTable (K W : ℕ) (T : ℕ → ℕ) (vh : ℕ) : ℕ := ∑ j ∈ Finset.range K, T (vh * K + j) * 2 ^ (j * W)

/-- **The QROAM select-swap lookup.** -/
def qroam (Ahi Alo bank anc : Reg) (W : ℕ) (T : ℕ → ℕ) : Gate :=
  Lookup.lookupGate Ahi bank anc (bankTable (2 ^ Alo.width) W T) ;; swapNet Alo bank W

/-- One level of the network on word contents (`c p` = loaded index at position `p`). -/
def swapContent (i : ℕ) (on : Bool) (c : ℕ → ℕ) : ℕ → ℕ :=
  fun p => if on ∧ p < 2 ^ (i + 1) then (if p < 2 ^ i then c (p + 2 ^ i) else c (p - 2 ^ i)) else c p

/-- The loaded index at position `p` after the network, for low address `vl` on `k` bits. -/
def permOf (k vl : ℕ) : ℕ → ℕ :=
  ((List.range k).reverse).foldl (fun c i => swapContent i (vl.testBit i) c) id

/-- The bank after the lookup: the junk `G(v)`, word `0` included. -/
def qroamJunk (k W : ℕ) (T : ℕ → ℕ) (vh vl : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2 ^ k), T (vh * 2 ^ k + permOf k vl j) * 2 ^ (j * W)

/-- **C1: the selected word.** -/
def PermZero : Prop := ∀ k vl : ℕ, vl < 2 ^ k → permOf k vl 0 = vl

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs]

/-- **C2 (main): the QROAM ket law.** -/
def QroamKet :=
  -- Use the supplied core for evaluation; retain the facts parameter for callers.
  let law : Prop :=
    ∀ (Ahi Alo bank anc : Reg) (W : ℕ) (T : ℕ → ℕ),
      Ahi.qubits.Disjoint Alo.qubits → Ahi.qubits.Disjoint bank.qubits → Ahi.qubits.Disjoint anc.qubits →
      Alo.qubits.Disjoint bank.qubits → Alo.qubits.Disjoint anc.qubits → bank.qubits.Disjoint anc.qubits →
      bank.width = 2 ^ Alo.width * W → Ahi.width ≤ anc.width + 1 → (∀ v, T v < 2 ^ W) →
      ∀ b : qs.Basis, RegEncoding.toNat bank b = 0 → RegEncoding.toNat anc b = 0 →
        qs.eval (qroam Ahi Alo bank anc W T) (qs.ket b) =
          qs.ket (RegEncoding.writeNat bank
            (qroamJunk Alo.width W T (RegEncoding.toNat Ahi b) (RegEncoding.toNat Alo b)) b)
  fun [GateSemanticsFacts qs] => law

/-- **C3: word 0 of the junk is the table value.** -/
def QroamWord0 : Prop :=
  ∀ (k W : ℕ) (T : ℕ → ℕ) (vh vl : ℕ), vl < 2 ^ k → (∀ v, T v < 2 ^ W) →
    qroamJunk k W T vh vl % 2 ^ W = T (vh * 2 ^ k + vl)

end Shor.VE2.QROAM
