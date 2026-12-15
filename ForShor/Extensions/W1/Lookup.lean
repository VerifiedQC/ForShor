/-
Provenance (W1 task T2, lookup ket law): lines 1–797 are a verbatim copy of
`projects/quantum_wiring/extensions/shortdlp_submissions/bridge/ShortDLPBridge/Lookup.lean`
(repository `extensions/shortdlp_submissions`, file commit e1ae36a, HEAD 6fb11a4; written against ForShor a4628e5),
with the namespace `ShortDLPBridge` renamed `Shor.W1`. The section `Joint` at the end is new (W1's joint
`A1 | A5` table on one appended word, LEAN_REUSE §9 option 2).
-/
import ForShor.ShorVerification.Framework.Semantics.GateSemantics
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.States
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Registers
import ForShor.ShorVerification.Implementation.PhaseProduct.Statement

/-!
# Table lookup (QROM) as a ForShor `Gate`

`lookupGate A L anc T` computes `L ^= T(A)` with a clean AND-chain ancilla register `anc`,
using only `X`, `CNOT`, `Toffoli`, `seq` and `id`. For each address value `a < 2 ^ A.width`
(in increasing order) one block

1. flips (`X`) the address qubits where bit `i` of `a` is `0`;
2. computes the AND of the `w = A.width` address qubits into the chain
   (`anc[0] ^= A[0] ∧ A[1]`, `anc[j] ^= anc[j-1] ∧ A[j+1]`; Toffolis);
3. `CNOT`s the AND qubit (the last used ancilla `anc[w-2]`, or `A[0]` when `w = 1`) into
   each `L[i]` with bit `i` of `T a` set;
4. uncomputes the chain (same Toffolis, reverse order) and unflips the address.

For `w = 0` the gate is `xorConst L (T 0)`.

Proof method: every gate is classical, so a sequence maps `ket b` to `ket (listB l b)`
(`eval_seqList_ket`). The compute half `U` avoids `L` and commutes with writes to `L`; each
elementary gate is an involution, so `U.reverse` undoes `U` (`listB_reverse_listB`). The chain
invariant `chain_inv` puts the AND of the flipped address bits on the AND qubit, which is set
iff the address equals `a` (`bit_andQubit_compute`). Hence one block is
`b ↦ if toNat A b = a then xorWrite L (T a) b else b` (`listB_block`), and the blocks fold to
`xorWrite L (T (toNat A b)) b` (`listB_lookupGates`).

Main results: `eval_xorConst_ket`, `eval_lookupGate_ket`, `eval_lookupGate_block`,
`lookup_xor_cancel`, `eval_xorConst_xorConst`, `eval_xorConst_zero`,
`eval_lookup_three_cancel_ket`. No `sorry`, no new axiom, no `native_decide`.
-/

namespace Shor.W1
namespace Lookup

open Shor

universe u

section Basis
variable {Basis : Type u} [RegEncoding Basis]

/-- The physical qubit at logical position `i` of `r` (`0` out of range; only used in range). -/
def qAt (r : Reg) (i : ℕ) : ℕ := r.qubits.getD i 0

theorem qAt_eq_get (r : Reg) (i : Fin r.width) : qAt r i.1 = r.get i := by
  have hi : i.1 < r.qubits.length := i.2
  simp [qAt, Reg.get, List.getElem?_eq_getElem hi]

theorem qAt_mem (r : Reg) {i : ℕ} (hi : i < r.width) : qAt r i ∈ r.qubits := by
  rw [qAt_eq_get r ⟨i, hi⟩]
  simp [Reg.get]

theorem qAt_inj (r : Reg) {i j : ℕ} (hi : i < r.width) (hj : j < r.width)
    (h : qAt r i = qAt r j) : i = j := by
  rw [qAt_eq_get r ⟨i, hi⟩, qAt_eq_get r ⟨j, hj⟩] at h
  simp only [Reg.get, List.get_eq_getElem] at h
  exact (List.Nodup.getElem_inj_iff r.nodup).1 h

theorem mem_iff_qAt (r : Reg) {p : ℕ} : p ∈ r.qubits ↔ ∃ i < r.width, qAt r i = p := by
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    exact ⟨i, hi, by rw [qAt_eq_get r ⟨i, hi⟩]; simp [Reg.get]⟩
  · rintro ⟨i, hi, rfl⟩
    exact qAt_mem r hi

theorem bit_qAt (r : Reg) (b : Basis) {i : ℕ} (hi : i < r.width) :
    RegEncoding.bit (qAt r i) b = Nat.testBit (RegEncoding.toNat r b) i := by
  rw [qAt_eq_get r ⟨i, hi⟩]
  exact RegEncoding.bit_eq_testBit_toNat r b ⟨i, hi⟩

/-- Two basis states with equal bits on `r` have equal `toNat r`. -/
theorem toNat_eq_of_bits (r : Reg) {b₁ b₂ : Basis}
    (h : ∀ i < r.width, RegEncoding.bit (qAt r i) b₁ = RegEncoding.bit (qAt r i) b₂) :
    RegEncoding.toNat r b₁ = RegEncoding.toNat r b₂ := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < r.width
  · rw [← bit_qAt r b₁ hi, ← bit_qAt r b₂ hi, h i hi]
  · have h1 := RegEncoding.toNat_lt_ASize r b₁
    have h2 := RegEncoding.toNat_lt_ASize r b₂
    have hle : 2 ^ r.width ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [ASize, regSize] at h1 h2
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

/-- The basis action of `X q`. -/
def xB (q : ℕ) (b : Basis) : Basis :=
  RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b then 0 else 1) b

theorem bit_xB (q p : ℕ) (b : Basis) :
    RegEncoding.bit p (xB q b) = if p = q then !RegEncoding.bit q b else RegEncoding.bit p b := by
  unfold xB
  by_cases hp : p = q
  · subst hp
    rw [bit_writeNat_qubitReg p _ b (by split <;> norm_num)]
    cases RegEncoding.bit p b <;> simp
  · rw [RegEncoding.bit_writeNat_out _ _ _ _ (by simp [qubitReg, Reg.singleton, hp])]
    simp [hp]

theorem bit_xB_ne {q p : ℕ} (h : p ≠ q) (b : Basis) :
    RegEncoding.bit p (xB q b) = RegEncoding.bit p b := by
  rw [bit_xB]; simp [h]

theorem xB_xB (q : ℕ) (b : Basis) : xB q (xB q b) = b := by
  apply RegEncoding.basis_ext
  intro p
  rw [bit_xB, bit_xB, bit_xB]
  by_cases hp : p = q <;> simp [hp]

theorem xB_writeNat_comm (L : Reg) (v : ℕ) {q : ℕ} (hq : q ∉ L.qubits) (b : Basis) :
    xB q (RegEncoding.writeNat L v b) = RegEncoding.writeNat L v (xB q b) := by
  apply RegEncoding.basis_ext
  intro p
  rw [bit_xB]
  by_cases hp : p = q
  · subst hp
    rw [ite_eq_left rfl, RegEncoding.bit_writeNat_out _ _ _ _ hq,
      RegEncoding.bit_writeNat_out _ _ _ _ hq, bit_xB, ite_eq_left rfl]
  · rw [ite_eq_right hp]
    by_cases hpL : p ∈ L.qubits
    · exact RegEncoding.bit_writeNat_in _ _ _ _ _ hpL
    · rw [RegEncoding.bit_writeNat_out _ _ _ _ hpL, RegEncoding.bit_writeNat_out _ _ _ _ hpL,
        bit_xB_ne hp]

theorem cnotBasis_eq (c t : ℕ) (b : Basis) :
    cnotBasis c t b =
      if c = t then b else if RegEncoding.bit c b then xB t b else b := rfl

theorem toffoliBasis_eq (c₁ c₂ t : ℕ) (b : Basis) :
    toffoliBasis c₁ c₂ t b =
      if c₁ = c₂ ∨ c₁ = t ∨ c₂ = t then b
      else if RegEncoding.bit c₁ b ∧ RegEncoding.bit c₂ b then xB t b else b := rfl

/-- Elementary gate (`X`, `CNOT` or `Toffoli`) whose qubits all lie outside `S`. -/
def Avoids (S : List ℕ) : Gate → Prop
  | Gate.X q => q ∉ S
  | Gate.CNOT c t => c ∉ S ∧ t ∉ S
  | Gate.Toffoli c₁ c₂ t => c₁ ∉ S ∧ c₂ ∉ S ∧ t ∉ S
  | _ => False

/-- The basis action of an elementary gate (identity on the other constructors). -/
def elemB : Gate → Basis → Basis
  | Gate.X q, b => xB q b
  | Gate.CNOT c t, b => cnotBasis c t b
  | Gate.Toffoli c₁ c₂ t, b => toffoliBasis c₁ c₂ t b
  | _, b => b

/-- The basis action of a list of elementary gates, applied left to right. -/
def listB (l : List Gate) (b : Basis) : Basis := l.foldl (fun b g => elemB g b) b

/-- A list of gates sequenced with `;;`, ending in `Gate.id`. -/
def seqList : List Gate → Gate
  | [] => Gate.id
  | g :: l => g ;; seqList l

theorem listB_nil (b : Basis) : listB [] b = b := rfl

theorem listB_cons (g : Gate) (l : List Gate) (b : Basis) :
    listB (g :: l) b = listB l (elemB g b) := rfl

theorem listB_append (l₁ l₂ : List Gate) (b : Basis) :
    listB (l₁ ++ l₂) b = listB l₂ (listB l₁ b) := by
  simp [listB, List.foldl_append]

theorem elemB_elemB (g : Gate) (b : Basis) : elemB g (elemB g b) = b := by
  cases g with
  | X q => exact xB_xB q b
  | CNOT c t =>
    simp only [elemB, cnotBasis_eq]
    by_cases hct : c = t
    · simp [hct]
    · by_cases hc : RegEncoding.bit c b = true
      · simp [hct, hc, bit_xB_ne hct, xB_xB]
      · simp [hct, hc]
  | Toffoli c₁ c₂ t =>
    simp only [elemB, toffoliBasis_eq]
    by_cases hd : c₁ = c₂ ∨ c₁ = t ∨ c₂ = t
    · simp [hd]
    · have h1 : c₁ ≠ t := fun h => hd (Or.inr (Or.inl h))
      have h2 : c₂ ≠ t := fun h => hd (Or.inr (Or.inr h))
      by_cases hc : RegEncoding.bit c₁ b = true ∧ RegEncoding.bit c₂ b = true
      · rw [ite_eq_right hd, ite_eq_left hc, ite_eq_right hd, bit_xB_ne h1, bit_xB_ne h2, ite_eq_left hc, xB_xB]
      · rw [ite_eq_right hd, ite_eq_right hc, ite_eq_right hd, ite_eq_right hc]
  | _ => rfl

theorem listB_reverse_listB (l : List Gate) (b : Basis) : listB l.reverse (listB l b) = b := by
  induction l generalizing b with
  | nil => rfl
  | cons g l ih =>
    rw [List.reverse_cons, listB_append, listB_cons g l b, ih]
    exact elemB_elemB g b

theorem elemB_writeNat_comm (L : Reg) (v : ℕ) {g : Gate} (hg : Avoids L.qubits g) (b : Basis) :
    elemB g (RegEncoding.writeNat L v b) = RegEncoding.writeNat L v (elemB g b) := by
  cases g with
  | X q => exact xB_writeNat_comm L v hg b
  | CNOT c t =>
    simp only [elemB, cnotBasis_eq, RegEncoding.bit_writeNat_out _ _ _ _ hg.1]
    split_ifs <;> first | rfl | exact xB_writeNat_comm L v hg.2 b
  | Toffoli c₁ c₂ t =>
    simp only [elemB, toffoliBasis_eq, RegEncoding.bit_writeNat_out _ _ _ _ hg.1,
      RegEncoding.bit_writeNat_out _ _ _ _ hg.2.1]
    split_ifs <;> first | rfl | exact xB_writeNat_comm L v hg.2.2 b
  | _ => exact hg.elim

theorem listB_writeNat_comm (L : Reg) (v : ℕ) {l : List Gate}
    (hl : ∀ g ∈ l, Avoids L.qubits g) (b : Basis) :
    listB l (RegEncoding.writeNat L v b) = RegEncoding.writeNat L v (listB l b) := by
  induction l generalizing b with
  | nil => rfl
  | cons g l ih =>
    rw [listB_cons, listB_cons, elemB_writeNat_comm L v (hl g (by simp)),
      ih (fun g' hg' => hl g' (by simp [hg']))]

/-- A list of `X` gates on distinct qubits flips exactly those qubits. -/
theorem bit_listB_X {ts : List ℕ} (hnd : ts.Nodup) (b : Basis) (p : ℕ) :
    RegEncoding.bit p (listB (ts.map Gate.X) b) = (RegEncoding.bit p b ^^ decide (p ∈ ts)) := by
  induction ts generalizing b with
  | nil => simp [listB]
  | cons q ts ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, listB_cons, ih hnd.2]
    simp only [elemB]
    rw [bit_xB]
    by_cases hp : p = q
    · subst hp; simp [hnd.1]
    · simp [hp]

/-- A fan of `CNOT`s from `c` acts as the `X` fan when `c` is set, and as the identity otherwise. -/
theorem listB_map_CNOT {c : ℕ} {ts : List ℕ} (hc : c ∉ ts) (b : Basis) :
    listB (ts.map (Gate.CNOT c)) b =
      if RegEncoding.bit c b then listB (ts.map Gate.X) b else b := by
  induction ts generalizing b with
  | nil => simp [listB]
  | cons q ts ih =>
    have hcq : c ≠ q := fun h => hc (by simp [h])
    have hc' : c ∉ ts := fun h => hc (by simp [h])
    rw [List.map_cons, List.map_cons, listB_cons, listB_cons]
    simp only [elemB, cnotBasis_eq, ite_eq_right hcq]
    by_cases hb : RegEncoding.bit c b = true
    · rw [ite_eq_left hb, ih hc', bit_xB_ne hcq, ite_eq_left hb, ite_eq_left hb]
    · rw [ite_eq_right hb, ih hc', ite_eq_right hb, ite_eq_right hb]

theorem bit_toffoliBasis {c₁ c₂ t : ℕ} (h12 : c₁ ≠ c₂) (h1 : c₁ ≠ t) (h2 : c₂ ≠ t)
    (b : Basis) (p : ℕ) :
    RegEncoding.bit p (toffoliBasis c₁ c₂ t b) =
      if p = t then
        (RegEncoding.bit t b ^^ (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b))
      else RegEncoding.bit p b := by
  have hd : ¬ (c₁ = c₂ ∨ c₁ = t ∨ c₂ = t) := by tauto
  rw [toffoliBasis_eq, ite_eq_right hd]
  by_cases hc : RegEncoding.bit c₁ b = true ∧ RegEncoding.bit c₂ b = true
  · rw [ite_eq_left hc, bit_xB]
    by_cases hp : p = t
    · subst hp; simp [hc.1, hc.2]
    · simp [hp]
  · rw [ite_eq_right hc]
    have hf : (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b) = false := by
      revert hc; cases RegEncoding.bit c₁ b <;> cases RegEncoding.bit c₂ b <;> simp
    by_cases hp : p = t
    · subst hp; simp [hf]
    · simp [hp]

/-- Writing a register does not change the value of a disjoint register. -/
theorem toNat_writeNat_disjoint {r L : Reg} (h : r.qubits.Disjoint L.qubits) (v : ℕ) (b : Basis) :
    RegEncoding.toNat r (RegEncoding.writeNat L v b) = RegEncoding.toNat r b := by
  apply toNat_eq_of_bits
  intro i hi
  exact RegEncoding.bit_writeNat_out _ _ _ _ (fun hm => h (qAt_mem r hi) hm)

/-! ### XOR of a constant into a register -/

/-- `L ^= m` on a basis state. -/
def xorWrite (L : Reg) (m : ℕ) (b : Basis) : Basis :=
  RegEncoding.writeNat L (RegEncoding.toNat L b ^^^ m) b

theorem xor_lt_ASize (L : Reg) {x m : ℕ} (hx : x < ASize L) (hm : m < ASize L) :
    x ^^^ m < ASize L := by
  simp only [ASize] at *
  exact Nat.xor_lt_two_pow hx hm

theorem bit_xorWrite_out (L : Reg) (m : ℕ) (b : Basis) {p : ℕ} (hp : p ∉ L.qubits) :
    RegEncoding.bit p (xorWrite L m b) = RegEncoding.bit p b :=
  RegEncoding.bit_writeNat_out _ _ _ _ hp

theorem bit_xorWrite_in (L : Reg) {m : ℕ} (hm : m < ASize L) (b : Basis) {i : ℕ}
    (hi : i < L.width) :
    RegEncoding.bit (qAt L i) (xorWrite L m b) =
      (RegEncoding.bit (qAt L i) b ^^ m.testBit i) := by
  unfold xorWrite
  rw [bit_qAt L _ hi, bit_qAt L _ hi,
    RegEncoding.toNat_writeNat_of_lt _ _ _ (xor_lt_ASize L (RegEncoding.toNat_lt_ASize L b) hm),
    Nat.testBit_xor]

theorem toNat_xorWrite_disjoint {r L : Reg} (h : r.qubits.Disjoint L.qubits) (m : ℕ)
    (b : Basis) : RegEncoding.toNat r (xorWrite L m b) = RegEncoding.toNat r b :=
  toNat_writeNat_disjoint h _ b

/-- The qubits of `L` at the set bits of `m` (positions `< L.width`). -/
def xorTargets (L : Reg) (m : ℕ) : List ℕ :=
  ((List.range L.width).filter (fun i => m.testBit i)).map (qAt L)

theorem xorTargets_nodup (L : Reg) (m : ℕ) : (xorTargets L m).Nodup := by
  apply List.Nodup.map_on
  · intro x hx y hy hxy
    simp only [List.mem_filter, List.mem_range] at hx hy
    exact qAt_inj L hx.1 hy.1 hxy
  · exact List.nodup_range.filter _

theorem mem_xorTargets (L : Reg) (m : ℕ) {p : ℕ} :
    p ∈ xorTargets L m ↔ ∃ i < L.width, m.testBit i = true ∧ qAt L i = p := by
  simp [xorTargets, and_assoc]

theorem xorTargets_sub (L : Reg) (m : ℕ) {p : ℕ} (hp : p ∈ xorTargets L m) : p ∈ L.qubits := by
  obtain ⟨i, hi, -, rfl⟩ := (mem_xorTargets L m).1 hp
  exact qAt_mem L hi

/-- The `X` gates of `xorConst L m`. -/
def xorGates (L : Reg) (m : ℕ) : List Gate := (xorTargets L m).map Gate.X

theorem listB_xorGates (L : Reg) {m : ℕ} (hm : m < ASize L) (b : Basis) :
    listB (xorGates L m) b = xorWrite L m b := by
  apply RegEncoding.basis_ext
  intro p
  rw [xorGates, bit_listB_X (xorTargets_nodup L m)]
  by_cases hp : p ∈ L.qubits
  · obtain ⟨i, hi, rfl⟩ := (mem_iff_qAt L).1 hp
    rw [bit_xorWrite_in L hm b hi]
    congr 1
    by_cases hb : m.testBit i = true
    · simp only [hb, decide_eq_true_eq]
      exact (mem_xorTargets L m).2 ⟨i, hi, hb, rfl⟩
    · simp only [Bool.not_eq_true] at hb
      rw [hb, decide_eq_false_iff_not]
      intro hmem
      obtain ⟨j, hj, hbj, hji⟩ := (mem_xorTargets L m).1 hmem
      rw [qAt_inj L hj hi hji, hb] at hbj
      exact absurd hbj (by decide)
  · rw [bit_xorWrite_out L m b hp]
    have hnot : p ∉ xorTargets L m := fun h => hp (xorTargets_sub L m h)
    simp [hnot]

/-! ### The address flips and the AND chain -/

/-- The address qubits whose bit in `a` is `0`. -/
def flipTargets (A : Reg) (a : ℕ) : List ℕ :=
  ((List.range A.width).filter (fun i => !a.testBit i)).map (qAt A)

theorem flipTargets_nodup (A : Reg) (a : ℕ) : (flipTargets A a).Nodup := by
  apply List.Nodup.map_on
  · intro x hx y hy hxy
    simp only [List.mem_filter, List.mem_range] at hx hy
    exact qAt_inj A hx.1 hy.1 hxy
  · exact List.nodup_range.filter _

theorem mem_flipTargets (A : Reg) (a : ℕ) {p : ℕ} :
    p ∈ flipTargets A a ↔ ∃ i < A.width, a.testBit i = false ∧ qAt A i = p := by
  simp [flipTargets, and_assoc]

theorem flipTargets_sub (A : Reg) (a : ℕ) {p : ℕ} (hp : p ∈ flipTargets A a) : p ∈ A.qubits := by
  obtain ⟨i, hi, -, rfl⟩ := (mem_flipTargets A a).1 hp
  exact qAt_mem A hi

theorem bit_flip_A (A : Reg) (a : ℕ) (b : Basis) {i : ℕ} (hi : i < A.width) :
    RegEncoding.bit (qAt A i) (listB ((flipTargets A a).map Gate.X) b) =
      (RegEncoding.bit (qAt A i) b ^^ !a.testBit i) := by
  rw [bit_listB_X (flipTargets_nodup A a)]
  congr 1
  by_cases hb : a.testBit i = true
  · rw [hb, Bool.not_true, decide_eq_false_iff_not]
    intro hmem
    obtain ⟨j, hj, hbj, hji⟩ := (mem_flipTargets A a).1 hmem
    rw [qAt_inj A hj hi hji, hb] at hbj
    exact absurd hbj (by decide)
  · simp only [Bool.not_eq_true] at hb
    rw [hb, Bool.not_false, decide_eq_true_eq]
    exact (mem_flipTargets A a).2 ⟨i, hi, hb, rfl⟩

/-- First control of chain step `j`: `A[0]` for `j = 0`, `anc[j-1]` otherwise. -/
def chainCtrl (A anc : Reg) : ℕ → ℕ
  | 0 => qAt A 0
  | j + 1 => qAt anc j

/-- Chain step `j`: `anc[j] ^= ctrl_j ∧ A[j+1]`. -/
def chainStep (A anc : Reg) (j : ℕ) : Gate :=
  Gate.Toffoli (chainCtrl A anc j) (qAt A (j + 1)) (qAt anc j)

/-- The AND chain over the `A.width` address qubits (`A.width - 1` Toffolis). -/
def chainGates (A anc : Reg) : List Gate :=
  (List.range (A.width - 1)).map (chainStep A anc)

/-- The qubit holding the AND of all address qubits after the chain. -/
def andQubit (A anc : Reg) : ℕ :=
  if A.width ≤ 1 then qAt A 0 else qAt anc (A.width - 2)

/-- After `k` chain steps on a state with clean ancillas, ancilla `j < k` holds the AND of
address bits `0..j+1`, the others are still `0`, and no qubit outside `anc` changed. -/
theorem chain_inv (A anc : Reg) (hAanc : A.qubits.Disjoint anc.qubits)
    (hw : A.width ≤ anc.width + 1) (b₁ : Basis)
    (h0 : ∀ j < anc.width, RegEncoding.bit (qAt anc j) b₁ = false) :
    ∀ k, k ≤ A.width - 1 →
      (∀ p, p ∉ anc.qubits →
        RegEncoding.bit p (listB ((List.range k).map (chainStep A anc)) b₁) =
          RegEncoding.bit p b₁) ∧
      (∀ j < k, RegEncoding.bit (qAt anc j) (listB ((List.range k).map (chainStep A anc)) b₁) =
          (List.range (j + 2)).all (fun i => RegEncoding.bit (qAt A i) b₁)) ∧
      (∀ j, k ≤ j → j < anc.width →
        RegEncoding.bit (qAt anc j) (listB ((List.range k).map (chainStep A anc)) b₁) = false)
  | 0, _ => ⟨fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ hj => h0 j hj⟩
  | k + 1, hk => by
    obtain ⟨ha, hb, hc⟩ := chain_inv A anc hAanc hw b₁ h0 k (by omega)
    have hsucc : listB ((List.range (k + 1)).map (chainStep A anc)) b₁ =
        toffoliBasis (chainCtrl A anc k) (qAt A (k + 1)) (qAt anc k)
          (listB ((List.range k).map (chainStep A anc)) b₁) := by
      rw [List.range_succ, List.map_append, listB_append]; rfl
    rw [hsucc]
    generalize listB ((List.range k).map (chainStep A anc)) b₁ = s at ha hb hc ⊢
    have hkA : k + 1 < A.width := by omega
    have hkanc : k < anc.width := by omega
    have hA1 : qAt A (k + 1) ∉ anc.qubits := fun h => hAanc (qAt_mem A hkA) h
    have hT : qAt anc k ∈ anc.qubits := qAt_mem anc hkanc
    have hctrl_bit : RegEncoding.bit (chainCtrl A anc k) s =
        (List.range (k + 1)).all (fun i => RegEncoding.bit (qAt A i) b₁) := by
      cases k with
      | zero =>
        simp only [chainCtrl, zero_add, List.range_one, List.all_cons, List.all_nil, Bool.and_true]
        exact ha _ (fun h => hAanc (qAt_mem A (by omega)) h)
      | succ k' => exact hb k' (by omega)
    have h1t : chainCtrl A anc k ≠ qAt anc k := by
      cases k with
      | zero => intro h; exact hAanc (qAt_mem A (by omega)) (h ▸ hT)
      | succ k' => intro h; have := qAt_inj anc (by omega) hkanc h; omega
    have h12 : chainCtrl A anc k ≠ qAt A (k + 1) := by
      cases k with
      | zero => intro h; have := qAt_inj A (by omega) hkA h; omega
      | succ k' => intro h; exact hA1 (h ▸ qAt_mem anc (by omega))
    have h2t : qAt A (k + 1) ≠ qAt anc k := fun h => hA1 (h ▸ hT)
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [bit_toffoliBasis h12 h1t h2t, ite_eq_right (fun (h : p = qAt anc k) => hp (h ▸ hT))]
      exact ha p hp
    · intro j hj
      rw [bit_toffoliBasis h12 h1t h2t]
      by_cases hjk : j = k
      · rw [hjk, ite_eq_left rfl, hc k le_rfl hkanc, hctrl_bit, ha _ hA1,
          List.range_succ (n := k + 1), List.all_append]
        simp
      · rw [ite_eq_right (fun h => hjk (qAt_inj anc (by omega) hkanc h)), hb j (by omega)]
    · intro j hj hjw
      rw [bit_toffoliBasis h12 h1t h2t,
        ite_eq_right (fun h => by have := qAt_inj anc hjw hkanc h; omega), hc j (by omega) hjw]

/-- Bitwise comparison over `w` bits decides equality of two numbers below `2^w`. -/
theorem all_testBit_eq (w x y : ℕ) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    (List.range w).all (fun i => (x.testBit i ^^ !y.testBit i)) = decide (x = y) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < w
    · have := h i (List.mem_range.2 hi)
      revert this; cases x.testBit i <;> cases y.testBit i <;> simp
    · have hle : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
  · rintro rfl i -
    cases x.testBit i <;> simp

/-- The flips followed by the AND chain. -/
def computeGates (A anc : Reg) (a : ℕ) : List Gate :=
  (flipTargets A a).map Gate.X ++ chainGates A anc

/-- After the compute half, the AND qubit is set iff the address equals `a`. -/
theorem bit_andQubit_compute (A anc : Reg) (hAanc : A.qubits.Disjoint anc.qubits)
    (hw : A.width ≤ anc.width + 1) (hw1 : 1 ≤ A.width) {a : ℕ} (ha : a < 2 ^ A.width)
    (b : Basis) (hanc : RegEncoding.toNat anc b = 0) :
    RegEncoding.bit (andQubit A anc) (listB (computeGates A anc a) b) =
      decide (RegEncoding.toNat A b = a) := by
  rw [computeGates, listB_append]
  generalize hb₁ : listB ((flipTargets A a).map Gate.X) b = b₁
  have hA : ∀ i < A.width, RegEncoding.bit (qAt A i) b₁ =
      ((RegEncoding.toNat A b).testBit i ^^ !a.testBit i) := by
    intro i hi
    rw [← hb₁, bit_flip_A A a b hi, bit_qAt A b hi]
  have h0 : ∀ j < anc.width, RegEncoding.bit (qAt anc j) b₁ = false := by
    intro j hj
    rw [← hb₁, bit_listB_X (flipTargets_nodup A a), bit_qAt anc b hj, hanc, Nat.zero_testBit]
    simp only [Bool.false_xor, decide_eq_false_iff_not]
    intro hmem
    exact hAanc (flipTargets_sub A a hmem) (qAt_mem anc hj)
  have hall : RegEncoding.bit (andQubit A anc) (listB (chainGates A anc) b₁) =
      (List.range A.width).all (fun i => RegEncoding.bit (qAt A i) b₁) := by
    by_cases hw2 : A.width ≤ 1
    · have hw' : A.width = 1 := by omega
      have hnil : chainGates A anc = [] := by simp [chainGates, hw']
      rw [andQubit, ite_eq_left hw2, hnil, listB_nil, hw']
      simp
    · rw [andQubit, ite_eq_right hw2, chainGates]
      have := (chain_inv A anc hAanc hw b₁ h0 (A.width - 1) le_rfl).2.1 (A.width - 2) (by omega)
      rw [this]
      congr 2
      omega
  have hlt : RegEncoding.toNat A b < 2 ^ A.width := by
    simpa [ASize, regSize] using RegEncoding.toNat_lt_ASize A b
  rw [hall, ← all_testBit_eq A.width _ a hlt ha]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [hA i (List.mem_range.1 hi)]

/-! ### Blocks and the whole lookup -/

/-- One lookup block for address value `a`: flip, compute the AND chain, fan the AND qubit out by
`CNOT`s into the set bits of `T a` in `L`, uncompute the chain, unflip. -/
def blockGates (A L anc : Reg) (T : ℕ → ℕ) (a : ℕ) : List Gate :=
  computeGates A anc a ++ (xorTargets L (T a)).map (Gate.CNOT (andQubit A anc)) ++
    (computeGates A anc a).reverse

/-- The blocks for all address values `a < 2 ^ A.width`, in increasing order. -/
def lookupGates (A L anc : Reg) (T : ℕ → ℕ) : List Gate :=
  (List.range (2 ^ A.width)).flatMap (blockGates A L anc T)

theorem chainCtrl_mem (A anc : Reg) (hw : A.width ≤ anc.width + 1) {j : ℕ}
    (hj : j < A.width - 1) : chainCtrl A anc j ∈ A.qubits ∨ chainCtrl A anc j ∈ anc.qubits := by
  cases j with
  | zero => exact Or.inl (qAt_mem A (by omega))
  | succ j' => exact Or.inr (qAt_mem anc (by omega))

theorem andQubit_mem (A anc : Reg) (hw : A.width ≤ anc.width + 1) (hw1 : 1 ≤ A.width) :
    andQubit A anc ∈ A.qubits ∨ andQubit A anc ∈ anc.qubits := by
  unfold andQubit
  split_ifs with h
  · exact Or.inl (qAt_mem A (by omega))
  · exact Or.inr (qAt_mem anc (by omega))

theorem not_mem_L {A L anc : Reg} (hAL : A.qubits.Disjoint L.qubits)
    (hLanc : L.qubits.Disjoint anc.qubits) {p : ℕ} (hp : p ∈ A.qubits ∨ p ∈ anc.qubits) :
    p ∉ L.qubits := by
  intro hL
  rcases hp with h | h
  · exact hAL h hL
  · exact hLanc hL h

theorem computeGates_avoids (A L anc : Reg) (hAL : A.qubits.Disjoint L.qubits)
    (hLanc : L.qubits.Disjoint anc.qubits) (hw : A.width ≤ anc.width + 1) (a : ℕ) :
    ∀ g ∈ computeGates A anc a, Avoids L.qubits g := by
  intro g hg
  simp only [computeGates, chainGates, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨q, hq, rfl⟩ | ⟨j, hj, rfl⟩
  · exact not_mem_L hAL hLanc (Or.inl (flipTargets_sub A a hq))
  · refine ⟨not_mem_L hAL hLanc (chainCtrl_mem A anc hw hj),
      not_mem_L hAL hLanc (Or.inl (qAt_mem A (by omega))),
      not_mem_L hAL hLanc (Or.inr (qAt_mem anc (by omega)))⟩

theorem lookupGates_elem (A L anc : Reg) (T : ℕ → ℕ) :
    ∀ g ∈ lookupGates A L anc T, Avoids [] g := by
  intro g hg
  simp only [lookupGates, blockGates, computeGates, chainGates, List.mem_flatMap,
    List.mem_append, List.mem_reverse, List.mem_map] at hg
  obtain ⟨_, _, hg⟩ := hg
  rcases hg with ((⟨q, -, rfl⟩ | ⟨j, -, rfl⟩) | ⟨q, -, rfl⟩) | (⟨q, -, rfl⟩ | ⟨j, -, rfl⟩) <;>
    simp [Avoids, chainStep]

/-- One block XORs `T a` into `L` exactly when the address equals `a`; ancillas stay clean. -/
theorem listB_block (A L anc : Reg) (T : ℕ → ℕ) (hAL : A.qubits.Disjoint L.qubits)
    (hAanc : A.qubits.Disjoint anc.qubits) (hLanc : L.qubits.Disjoint anc.qubits)
    (hw : A.width ≤ anc.width + 1) (hw1 : 1 ≤ A.width) {a : ℕ} (ha : a < 2 ^ A.width)
    (hTa : T a < ASize L) (b : Basis) (hanc : RegEncoding.toNat anc b = 0) :
    listB (blockGates A L anc T a) b =
      if RegEncoding.toNat A b = a then xorWrite L (T a) b else b := by
  have hU := computeGates_avoids A L anc hAL hLanc hw a
  have hUr : ∀ g ∈ (computeGates A anc a).reverse, Avoids L.qubits g :=
    fun g hg => hU g (List.mem_reverse.1 hg)
  have hc : andQubit A anc ∉ xorTargets L (T a) := fun h =>
    not_mem_L hAL hLanc (andQubit_mem A anc hw hw1) (xorTargets_sub L _ h)
  have hbit := bit_andQubit_compute A anc hAanc hw hw1 ha b hanc
  have hL : RegEncoding.toNat L (listB (computeGates A anc a) b) = RegEncoding.toNat L b := by
    have h1 := listB_writeNat_comm L (RegEncoding.toNat L b) hU b
    rw [RegEncoding.writeNat_toNat] at h1
    rw [h1, RegEncoding.toNat_writeNat_of_lt _ _ _ (RegEncoding.toNat_lt_ASize L b)]
  rw [blockGates, listB_append, listB_append, listB_map_CNOT hc]
  generalize hb' : listB (computeGates A anc a) b = b' at hbit hL
  by_cases h : RegEncoding.toNat A b = a
  · simp only [hbit, h, decide_true, ite_true]
    rw [show listB ((xorTargets L (T a)).map Gate.X) b' = xorWrite L (T a) b' from
      listB_xorGates L hTa b', xorWrite, hL, listB_writeNat_comm L _ hUr, ← hb',
      listB_reverse_listB]
    rfl
  · simp only [hbit, h, decide_false, Bool.false_eq_true, ite_false]
    rw [← hb', listB_reverse_listB]

theorem listB_lookup_prefix (A L anc : Reg) (T : ℕ → ℕ) (hAL : A.qubits.Disjoint L.qubits)
    (hAanc : A.qubits.Disjoint anc.qubits) (hLanc : L.qubits.Disjoint anc.qubits)
    (hw : A.width ≤ anc.width + 1) (hw1 : 1 ≤ A.width)
    (hT : ∀ a < 2 ^ A.width, T a < ASize L) (b : Basis) (hanc : RegEncoding.toNat anc b = 0) :
    ∀ n, n ≤ 2 ^ A.width →
      listB ((List.range n).flatMap (blockGates A L anc T)) b =
        if RegEncoding.toNat A b < n then xorWrite L (T (RegEncoding.toNat A b)) b else b
  | 0, _ => by simp [listB]
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, listB_append,
      listB_lookup_prefix A L anc T hAL hAanc hLanc hw hw1 hT b hanc n (by omega)]
    have hsingle : List.flatMap (blockGates A L anc T) [n] = blockGates A L anc T n := by simp
    rw [hsingle]
    have hblock := listB_block (Basis := Basis) A L anc T hAL hAanc hLanc hw hw1 (a := n)
      (by omega) (hT n (by omega))
    by_cases hlt : RegEncoding.toNat A b < n
    · rw [ite_eq_left hlt, hblock _ (by rw [toNat_xorWrite_disjoint hLanc.symm]; exact hanc),
        toNat_xorWrite_disjoint hAL,
        ite_eq_right (show ¬ RegEncoding.toNat A b = n by omega),
        ite_eq_left (show RegEncoding.toNat A b < n + 1 by omega)]
    · rw [ite_eq_right hlt, hblock b hanc]
      by_cases heq : RegEncoding.toNat A b = n
      · rw [ite_eq_left heq, ite_eq_left (show RegEncoding.toNat A b < n + 1 by omega), heq]
      · rw [ite_eq_right heq, ite_eq_right (show ¬ RegEncoding.toNat A b < n + 1 by omega)]

theorem listB_lookupGates (A L anc : Reg) (T : ℕ → ℕ) (hAL : A.qubits.Disjoint L.qubits)
    (hAanc : A.qubits.Disjoint anc.qubits) (hLanc : L.qubits.Disjoint anc.qubits)
    (hw : A.width ≤ anc.width + 1) (hw1 : 1 ≤ A.width)
    (hT : ∀ a < 2 ^ A.width, T a < ASize L) (b : Basis) (hanc : RegEncoding.toNat anc b = 0) :
    listB (lookupGates A L anc T) b = xorWrite L (T (RegEncoding.toNat A b)) b := by
  have hlt : RegEncoding.toNat A b < 2 ^ A.width := by
    simpa [ASize, regSize] using RegEncoding.toNat_lt_ASize A b
  rw [lookupGates, listB_lookup_prefix A L anc T hAL hAanc hLanc hw hw1 hT b hanc _ le_rfl,
    ite_eq_left hlt]

/-! ### XOR algebra on basis states -/

theorem lookup_xor_cancel (L : Reg) (m : ℕ) {m' : ℕ} (hm' : m' < ASize L)
    (b : Basis) : xorWrite L m (xorWrite L m' b) = xorWrite L (m ^^^ m') b := by
  unfold xorWrite
  rw [RegEncoding.toNat_writeNat_of_lt _ _ _ (xor_lt_ASize L (RegEncoding.toNat_lt_ASize L b) hm'),
    writeNat_overwrite_same_reg, Nat.xor_assoc, Nat.xor_comm m' m]

theorem xorWrite_zero (L : Reg) (b : Basis) : xorWrite L 0 b = b := by
  unfold xorWrite
  rw [Nat.xor_zero, RegEncoding.writeNat_toNat]

end Basis

/-! ## Gates -/

/-- `L ^= m`: an `X (L.get i)` for every set bit `i < L.width` of `m`, then `Gate.id`. -/
def xorConst (L : Reg) (m : ℕ) : Gate := seqList (xorGates L m)

/-- The table lookup `L ^= T(A)` with the AND-chain ancillas `anc`, made of `X`, `CNOT`,
`Toffoli`, `seq`, `id` only. For `A.width = 0` it is `xorConst L (T 0)`. -/
def lookupGate (A L anc : Reg) (T : ℕ → ℕ) : Gate :=
  if A.width = 0 then xorConst L (T 0) else seqList (lookupGates A L anc T)

theorem xorConst_zero (L : Reg) : xorConst L 0 = Gate.id := by
  simp [xorConst, xorGates, xorTargets, seqList]

/-- `xorConst L m` only reads the low `L.width` bits of `m`. -/
theorem xorConst_mod (L : Reg) (m : ℕ) : xorConst L m = xorConst L (m % 2 ^ L.width) := by
  unfold xorConst xorGates xorTargets
  congr 3
  apply List.filter_congr
  intro i hi
  rw [Nat.testBit_mod_two_pow]
  simp [List.mem_range.1 hi]

theorem xor_mod_two_pow (w m m' : ℕ) :
    (m ^^^ m') % 2 ^ w = (m % 2 ^ w) ^^^ (m' % 2 ^ w) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor]
  by_cases h : i < w <;> simp [h]

section Eval
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem eval_elem_ket {S : List ℕ} {g : Gate} (hg : Avoids S g) (b : qs.Basis) :
    qs.eval g (qs.ket b) = qs.ket (elemB g b) := by
  cases g with
  | X q => exact PauliXSemantics.eval_X_ket q b
  | CNOT c t => exact ClassicalReversibleSemantics.eval_CNOT_ket c t b
  | Toffoli c₁ c₂ t => exact ClassicalReversibleSemantics.eval_Toffoli_ket c₁ c₂ t b
  | _ => exact hg.elim

theorem eval_seqList_ket {S : List ℕ} {l : List Gate} (hl : ∀ g ∈ l, Avoids S g)
    (b : qs.Basis) : qs.eval (seqList l) (qs.ket b) = qs.ket (listB l b) := by
  induction l generalizing b with
  | nil => exact QSemantics.eval_id qs _
  | cons g l ih =>
    rw [seqList, QSemantics.eval_seq, eval_elem_ket (hl g (by simp)) b,
      ih (fun g' hg' => hl g' (by simp [hg']))]
    rfl

theorem eval_xorConst_ket (L : Reg) {m : ℕ} (hm : m < ASize L) (b : qs.Basis) :
    qs.eval (xorConst L m) (qs.ket b) = qs.ket (xorWrite L m b) := by
  rw [xorConst, eval_seqList_ket (S := []) (fun g hg => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hg
      simp [Avoids]),
    listB_xorGates L hm]

/-- **Lookup on a basis state.** The ancillas return to zero, the address is unchanged, and
`L ^= T(address)`. -/
theorem eval_lookupGate_ket (A L anc : Reg) (T : ℕ → ℕ)
    (hAL : A.qubits.Disjoint L.qubits) (hAanc : A.qubits.Disjoint anc.qubits)
    (hLanc : L.qubits.Disjoint anc.qubits) (hw : A.width ≤ anc.width + 1)
    (hT : ∀ a < 2 ^ A.width, T a < ASize L)
    (b : qs.Basis) (hanc : RegEncoding.toNat anc b = 0) :
    qs.eval (lookupGate A L anc T) (qs.ket b) =
      qs.ket (xorWrite L (T (RegEncoding.toNat A b)) b) := by
  unfold lookupGate
  split_ifs with h0
  · have hA : RegEncoding.toNat A b = 0 := by
      have := RegEncoding.toNat_lt_ASize A b
      simp only [ASize, regSize, h0, pow_zero] at this
      omega
    rw [hA]
    exact eval_xorConst_ket L (hT 0 (by simp [h0])) b
  · rw [eval_seqList_ket (lookupGates_elem A L anc T),
      listB_lookupGates A L anc T hAL hAanc hLanc hw (by omega) hT b hanc]

/-- **Lookup on a clean block.** On states supported on basis states with address `v` and clean
ancillas, the lookup acts as the constant XOR `L ^= T v`. -/
theorem eval_lookupGate_block (A L anc : Reg) (T : ℕ → ℕ)
    (hAL : A.qubits.Disjoint L.qubits) (hAanc : A.qubits.Disjoint anc.qubits)
    (hLanc : L.qubits.Disjoint anc.qubits) (hw : A.width ≤ anc.width + 1)
    (hT : ∀ a < 2 ^ A.width, T a < ASize L) (v : ℕ) {ψ : qs.State}
    (hψ : Shor.CleanClosure
      (fun b => RegEncoding.toNat A b = v ∧ RegEncoding.toNat anc b = 0) ψ) :
    qs.eval (lookupGate A L anc T) ψ = qs.eval (xorConst L (T v)) ψ := by
  induction hψ with
  | zero => rw [QSemantics.eval_zero, QSemantics.eval_zero]
  | ket b hb =>
    obtain ⟨hv, hanc⟩ := hb
    have hlt : v < 2 ^ A.width := by
      rw [← hv]; simpa [ASize, regSize] using RegEncoding.toNat_lt_ASize A b
    rw [eval_lookupGate_ket A L anc T hAL hAanc hLanc hw hT b hanc, hv,
      eval_xorConst_ket L (hT v hlt)]
  | add _ _ ih₁ ih₂ => rw [QSemantics.eval_add, QSemantics.eval_add, ih₁, ih₂]
  | smul a _ ih => rw [QSemantics.eval_smul, QSemantics.eval_smul, ih]

/-- `xorConst L 0` is the identity. -/
theorem eval_xorConst_zero (L : Reg) (ψ : qs.State) : qs.eval (xorConst L 0) ψ = ψ := by
  rw [xorConst_zero, QSemantics.eval_id]

/-- Two constant XORs compose to one. -/
theorem eval_xorConst_xorConst_of_lt (L : Reg) {m m' : ℕ} (hm : m < ASize L)
    (hm' : m' < ASize L) (ψ : qs.State) :
    qs.eval (xorConst L m) (qs.eval (xorConst L m') ψ) = qs.eval (xorConst L (m ^^^ m')) ψ := by
  refine qs.state_induction
    (fun ψ => qs.eval (xorConst L m) (qs.eval (xorConst L m') ψ) =
      qs.eval (xorConst L (m ^^^ m')) ψ) ?_ ?_ ?_ ?_ ψ
  · simp only [QSemantics.eval_zero]
  · intro ψ φ hψ hφ
    simp only [QSemantics.eval_add, hψ, hφ]
  · intro a ψ hψ
    simp only [QSemantics.eval_smul, hψ]
  · intro b
    rw [eval_xorConst_ket L hm', eval_xorConst_ket L hm,
      eval_xorConst_ket L (xor_lt_ASize L hm hm'), lookup_xor_cancel L m hm']

/-- Two constant XORs compose to one (no range hypothesis: only the low `L.width` bits act). -/
theorem eval_xorConst_xorConst (L : Reg) (m m' : ℕ) (ψ : qs.State) :
    qs.eval (xorConst L m) (qs.eval (xorConst L m') ψ) = qs.eval (xorConst L (m ^^^ m')) ψ := by
  have hlt : ∀ x : ℕ, x % 2 ^ L.width < ASize L := fun x => by
    simp only [ASize, regSize]
    exact Nat.mod_lt _ (by positivity)
  rw [xorConst_mod L m, xorConst_mod L m', xorConst_mod L (m ^^^ m'), xor_mod_two_pow]
  exact eval_xorConst_xorConst_of_lt L (hlt m) (hlt m') ψ

/-- Three lookups with tables `T₁`, `T₁ xor T₂` and `T₂` cancel on a clean basis state. -/
theorem eval_lookup_three_cancel_ket (A L anc : Reg) (T₁ T₂ : ℕ → ℕ)
    (hAL : A.qubits.Disjoint L.qubits) (hAanc : A.qubits.Disjoint anc.qubits)
    (hLanc : L.qubits.Disjoint anc.qubits) (hw : A.width ≤ anc.width + 1)
    (hT₁ : ∀ a < 2 ^ A.width, T₁ a < ASize L) (hT₂ : ∀ a < 2 ^ A.width, T₂ a < ASize L)
    (b : qs.Basis) (hanc : RegEncoding.toNat anc b = 0) :
    qs.eval (lookupGate A L anc T₂)
        (qs.eval (lookupGate A L anc (fun a => T₁ a ^^^ T₂ a))
          (qs.eval (lookupGate A L anc T₁) (qs.ket b))) = qs.ket b := by
  have hT₁₂ : ∀ a < 2 ^ A.width, T₁ a ^^^ T₂ a < ASize L :=
    fun a ha => xor_lt_ASize L (hT₁ a ha) (hT₂ a ha)
  have hv : RegEncoding.toNat A b < 2 ^ A.width := by
    simpa [ASize, regSize] using RegEncoding.toNat_lt_ASize A b
  have hA : ∀ (m : ℕ) (b' : qs.Basis),
      RegEncoding.toNat A (xorWrite L m b') = RegEncoding.toNat A b' :=
    fun m b' => toNat_xorWrite_disjoint hAL m b'
  have hN : ∀ (m : ℕ) (b' : qs.Basis),
      RegEncoding.toNat anc (xorWrite L m b') = RegEncoding.toNat anc b' :=
    fun m b' => toNat_xorWrite_disjoint hLanc.symm m b'
  rw [eval_lookupGate_ket A L anc T₁ hAL hAanc hLanc hw hT₁ b hanc,
    eval_lookupGate_ket A L anc _ hAL hAanc hLanc hw hT₁₂ _ (by rw [hN]; exact hanc), hA,
    eval_lookupGate_ket A L anc T₂ hAL hAanc hLanc hw hT₂ _ (by rw [hN, hN]; exact hanc), hA, hA,
    lookup_xor_cancel L _ (hT₁ _ hv), lookup_xor_cancel L _
      (xor_lt_ASize L (hT₁₂ _ hv) (hT₁ _ hv))]
  have hzero : T₂ (RegEncoding.toNat A b) ^^^ ((T₁ (RegEncoding.toNat A b) ^^^
      T₂ (RegEncoding.toNat A b)) ^^^ T₁ (RegEncoding.toNat A b)) = 0 := by
    rw [Nat.xor_comm (T₁ _) (T₂ _), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_self]
  rw [hzero, xorWrite_zero]

end Eval

/-- info: 'Shor.W1.Lookup.eval_xorConst_ket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_xorConst_ket

/-- info: 'Shor.W1.Lookup.eval_lookupGate_ket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_lookupGate_ket

/-- info: 'Shor.W1.Lookup.eval_lookupGate_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_lookupGate_block

/-- info: 'Shor.W1.Lookup.eval_xorConst_xorConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_xorConst_xorConst

/-- info: 'Shor.W1.Lookup.eval_lookup_three_cancel_ket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval_lookup_three_cancel_ket

/-! ## Joint lookup (new for W1)

W1 loads both table words of a window with one lookup: `A1 v` (step 1) in the low word `L1` and `A5 v` (step 5)
in the high word `L5` of the appended register `jointReg L1 L5`, table `jointTable`. The coherent erase is the
same lookup again (`lookup_xor_cancel`). The lemmas below read the two halves back. -/

section Joint

variable {Basis : Type u} [RegEncoding Basis]

/-- The joint word: `L1` first (low bits), then `L5`. -/
def jointReg (L1 L5 : Reg) (h : Disjoint L1 L5) : Reg := Reg.append L1 L5 h

/-- The joint table: `T₁ v` in the low `w` bits, `T₂ v` above them. -/
def jointTable (w : ℕ) (T₁ T₂ : ℕ → ℕ) (v : ℕ) : ℕ := T₁ v + 2 ^ w * T₂ v

theorem jointReg_qubits (L1 L5 : Reg) (h : Disjoint L1 L5) :
    (jointReg L1 L5 h).qubits = L1.qubits ++ L5.qubits := rfl

theorem ASize_jointReg (L1 L5 : Reg) (h : Disjoint L1 L5) :
    ASize (jointReg L1 L5 h) = 2 ^ (L1.width + L5.width) := by
  simp [ASize, regSize, jointReg, Reg.append, Reg.width]

theorem jointTable_lt {w w' : ℕ} {T₁ T₂ : ℕ → ℕ} {v : ℕ} (h1 : T₁ v < 2 ^ w) (h2 : T₂ v < 2 ^ w') :
    jointTable w T₁ T₂ v < 2 ^ (w + w') := by
  unfold jointTable
  have h2' : T₂ v + 1 ≤ 2 ^ w' := h2
  calc T₁ v + 2 ^ w * T₂ v < 2 ^ w + 2 ^ w * T₂ v := by omega
    _ = 2 ^ w * (T₂ v + 1) := by ring
    _ ≤ 2 ^ w * 2 ^ w' := Nat.mul_le_mul_left _ h2'
    _ = 2 ^ (w + w') := (pow_add 2 w w').symm

/-- **Reading the halves.** A joint word holding `a + 2^|L1| · c` with `a < 2^|L1|` holds `a` in `L1` and `c` in
`L5`. -/
theorem toNat_halves (L1 L5 : Reg) (h : Disjoint L1 L5) (b : Basis) {a c : ℕ} (ha : a < 2 ^ L1.width)
    (hb : RegEncoding.toNat (jointReg L1 L5 h) b = a + 2 ^ L1.width * c) :
    RegEncoding.toNat L1 b = a ∧ RegEncoding.toNat L5 b = c := by
  rw [jointReg, RegEncoding.toNat_append] at hb
  have h1 : RegEncoding.toNat L1 b < 2 ^ L1.width := by
    simpa [ASize, regSize] using RegEncoding.toNat_lt_ASize L1 b
  have hA : ASize L1 = 2 ^ L1.width := rfl
  rw [hA] at hb
  have hpos : 0 < 2 ^ L1.width := by positivity
  have e1 := congrArg (· % 2 ^ L1.width) hb
  have e2 := congrArg (· / 2 ^ L1.width) hb
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt ha] at e1
  simp only [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt ha, zero_add] at e2
  exact ⟨e1, e2⟩

/-- A word that is zero holds `m` after `^= m`. -/
theorem toNat_xorWrite_of_zero (L : Reg) {m : ℕ} (hm : m < ASize L) {b : Basis}
    (h0 : RegEncoding.toNat L b = 0) : RegEncoding.toNat L (xorWrite L m b) = m := by
  unfold xorWrite
  rw [RegEncoding.toNat_writeNat_of_lt _ _ _ (by rw [h0, Nat.zero_xor]; exact hm), h0, Nat.zero_xor]

/-- **Joint lookup, halves.** From a zero joint word, the joint table entry puts `T₁ v` in `L1` and `T₂ v` in
`L5`. -/
theorem halves_xorWrite_jointTable (L1 L5 : Reg) (h : Disjoint L1 L5) {T₁ T₂ : ℕ → ℕ} {v : ℕ}
    (h1 : T₁ v < 2 ^ L1.width) (h2 : T₂ v < 2 ^ L5.width) {b : Basis}
    (h0 : RegEncoding.toNat (jointReg L1 L5 h) b = 0) :
    RegEncoding.toNat L1 (xorWrite (jointReg L1 L5 h) (jointTable L1.width T₁ T₂ v) b) = T₁ v ∧
      RegEncoding.toNat L5 (xorWrite (jointReg L1 L5 h) (jointTable L1.width T₁ T₂ v) b) = T₂ v := by
  have hlt : jointTable L1.width T₁ T₂ v < ASize (jointReg L1 L5 h) := by
    rw [ASize_jointReg]; exact jointTable_lt h1 h2
  exact toNat_halves L1 L5 h _ h1 (toNat_xorWrite_of_zero _ hlt h0)

end Joint

/-- info: 'Shor.W1.Lookup.halves_xorWrite_jointTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms halves_xorWrite_jointTable

end Lookup
end Shor.W1
