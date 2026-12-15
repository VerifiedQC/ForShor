/-
Provenance (VE-P13 promotion, lane ve2). `sf_runs/VE-P13/run1/lean/Final.lean`: route B v2 sketch-first run on
`wb-frozen-VE2h`, $6.16. check-final PASS 1/1, kernel-checked, axioms [propext, Classical.choice, Quot.sound]. The
run has 51 nodes, no sorry and a non-vacuity witness; the sf-judge and both reference judges found it faithful. Claim
C1: `U4C.U4CircuitClaim`, IF's signed-U4 circuit `u4Gate` meets `U4.SignedU4Spec` on kets with acc, pad and
carries zero. Verbatim, except for the reference-name alias in `Shor.VE2.Reference`
(`packages/VE-P13/_judge/Reference.lean`) and the pinned `#guard_msgs` axiom check appended. Helpers carry the
`sf_` prefix in `Shor.VE2.U4C`.
-/
import ForShor.Extensions.VE2.U4Circuit
import Mathlib

/-!
# Skeleton for VE-P13 C1 (`U4CircuitClaim`)

All helper definitions are `sf_`-prefixed and only *analyse* the workbench objects
(`Op`, `opsGate`, `opQ`, `opList`, `adderOps`, `xAll`, `rowOps`, `computeOps`, `u4Gate`, `U4.Bg`, `U4.u4Pred`,
`U4.SignedU4Spec`); the circuit/spec objects themselves are never re-defined.
The only "bodies" appearing in helpers are the three pieces of `adderOps` (`sf_fwdBlock`, `sf_topOps`, `sf_bwdBlock`),
tied back to `adderOps` by the decomposition lemma `sf_N7z`.

Dependency order:  N1 -> N2 -> N3 -> N4 ; N8 ; N6 ; N7r,N7z -> N7a,N7b,N7c -> N7m -> N7d ; N9 ; N5 ; N10 ; N11 ;
N13 ; N12 ; N14 ; N15 ; N16 ; N17 ; C1.
-/

namespace Shor.VE2.U4C

open Shor Shor.W1 Shor.Cma

/-! ## Helper definitions (view level) -/

/-- Pure Boolean maj. -/
def sf_maj (x y z : Bool) : Bool := (x && y) || (xor x y && z)

/-- Carry sequence of `A + B`: `cy 0 = false`, `cy (i+1) = maj (A_i, B_i, cy i)`. -/
def sf_cy (A B : ℕ) : ℕ → Bool
  | 0 => false
  | i + 1 => sf_maj (A.testBit i) (B.testBit i) (sf_cy A B i)

/-- One op acting on a bit-assignment (mirrors `xB`, `cnotBasis_eq`, `toffoliBasis_eq`). -/
def sf_stepF : Op → (ℕ → Bool) → (ℕ → Bool)
  | .x q, f => Function.update f q (!f q)
  | .cx c t, f => if c = t then f else Function.update f t (xor (f t) (f c))
  | .ccx c₁ c₂ t, f =>
      if c₁ = c₂ ∨ c₁ = t ∨ c₂ = t then f else Function.update f t (xor (f t) (f c₁ && f c₂))

/-- Run an op list (left to right) on a bit-assignment. -/
def sf_runF (l : List Op) (f : ℕ → Bool) : ℕ → Bool := l.foldl (fun g o => sf_stepF o g) f

/-- The bit-assignment of a basis state. -/
def sf_view {Bs : Type*} [RegEncoding Bs] (b : Bs) : ℕ → Bool := fun q => RegEncoding.bit q b

/-- Basis action of an op list (through the workbench `Lookup.listB`). -/
def sf_runB {Bs : Type*} [RegEncoding Bs] (l : List Op) (b : Bs) : Bs := Lookup.listB (l.map Op.gate) b

/-- Value of a little-endian qubit list under a bit-assignment. -/
def sf_val (f : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | q :: l => (f q).toNat + 2 * sf_val f l

/-- `⌊v · 2^s⌋` for integer `s` (shift left for `s ≥ 0`, floor-shift right for `s < 0`). -/
def sf_shiftNat (v : ℕ) (s : ℤ) : ℕ := if 0 ≤ s then v * 2 ^ s.toNat else v / 2 ^ (-s).toNat

/-- Qubits touched by an op. -/
def sf_opQubits : Op → List ℕ
  | .x q => [q]
  | .cx c t => [c, t]
  | .ccx c₁ c₂ t => [c₁, c₂, t]

/-- Qubits touched by an op list. -/
def sf_qubits (l : List Op) : List ℕ := l.flatMap sf_opQubits

/-- Forward block `i` of `adderOps` (pieces named only to state the loop invariants; see `sf_N7z`). -/
def sf_fwdBlock (a b c : List ℕ) (i : ℕ) : List Op :=
  (if 0 < i then [.cx (c.getD (i - 1) 0) (a.getD i 0), .cx (c.getD (i - 1) 0) (b.getD i 0)] else []) ++
    [.ccx (a.getD i 0) (b.getD i 0) (c.getD i 0)] ++
    (if 0 < i then [.cx (c.getD (i - 1) 0) (c.getD i 0)] else [])

/-- The two top ops of `adderOps`. -/
def sf_topOps (a b c : List ℕ) : List Op :=
  [.cx (c.getD (a.length - 2) 0) (b.getD (a.length - 1) 0), .cx (a.getD (a.length - 1) 0) (b.getD (a.length - 1) 0)]

/-- Backward block `i` of `adderOps`. -/
def sf_bwdBlock (a b c : List ℕ) (i : ℕ) : List Op :=
  (if 0 < i then [.cx (c.getD (i - 1) 0) (c.getD i 0)] else []) ++
    [.ccx (a.getD i 0) (b.getD i 0) (c.getD i 0)] ++
    (if 0 < i then [.cx (c.getD (i - 1) 0) (a.getD i 0)] else []) ++
    [.cx (a.getD i 0) (b.getD i 0)]

/-! ## N1-N4: view-level semantics of op lists -/

/-- **N1 (view step).** -/
theorem sf_N1 {Bs : Type*} [RegEncoding Bs] (o : Op) (b : Bs) (p : ℕ) :
    RegEncoding.bit p (Lookup.elemB (Op.gate o) b) = sf_stepF o (sf_view b) p := by
  show _ = sf_stepF o (fun q => RegEncoding.bit q b) p
  cases o with
  | x q =>
    simp only [Op.gate, Lookup.elemB, sf_stepF, Lookup.bit_xB]
    by_cases h : p = q <;> simp [h, Function.update]
  | cx c t =>
    simp only [Op.gate, Lookup.elemB, Lookup.cnotBasis_eq, sf_stepF]
    by_cases hct : c = t
    · simp [hct]
    · simp only [hct, ite_false]
      by_cases hc : RegEncoding.bit c b
      · rw [ite_eq_left hc, Lookup.bit_xB]
        by_cases h : p = t
        · subst h; simp [Function.update, hc]
        · simp [h, Function.update]
      · rw [ite_eq_right hc]
        by_cases h : p = t
        · subst h; simp [Function.update, hc]
        · simp [h, Function.update]
  | ccx c d t =>
    simp only [Op.gate, Lookup.elemB, Lookup.toffoliBasis_eq, sf_stepF]
    by_cases hct : c = d ∨ c = t ∨ d = t
    · simp [hct]
    · simp only [hct, ite_false]
      by_cases hc : RegEncoding.bit c b ∧ RegEncoding.bit d b
      · rw [ite_eq_left hc, Lookup.bit_xB]
        by_cases h : p = t
        · subst h; simp [Function.update, hc]
        · simp [h, Function.update]
      · rw [ite_eq_right hc]
        by_cases h : p = t
        · subst h
          have : ¬ (RegEncoding.bit c b = true ∧ RegEncoding.bit d b = true) := hc
          simp only [Function.update_self]
          by_cases h1 : RegEncoding.bit c b = true <;> by_cases h2 : RegEncoding.bit d b = true <;> simp_all
        · simp [h, Function.update]

/-- **N2a (view of a run).** Induction on `l` with N1 and `Lookup.listB_cons`, `RegEncoding.basis_ext` not needed. -/
theorem sf_N2a {Bs : Type*} [RegEncoding Bs] (l : List Op) (b : Bs) :
    sf_view (sf_runB l b) = sf_runF l (sf_view b) := by
  induction l generalizing b with
  | nil => rfl
  | cons o l ih =>
    have h : sf_runB (o :: l) b = sf_runB l (Lookup.elemB (Op.gate o) b) := by
      simp [sf_runB, Lookup.listB_cons]
    have h2 : sf_view (Lookup.elemB (Op.gate o) b) = sf_stepF o (sf_view b) := by
      funext p; exact sf_N1 o b p
    rw [h, ih, h2]
    rfl

/-- **N2b (ket law of `opsGate`).** `Lookup.eval_seqList_ket` with `Avoids []` for every `Op.gate`. -/
theorem sf_N2b (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (l : List Op) (b : qs.Basis) :
    qs.eval (opsGate l) (qs.ket b) = qs.ket (sf_runB l b) := by
  unfold opsGate sf_runB
  exact Lookup.eval_seqList_ket (S := []) (fun g hg => by
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 hg
    cases o <;> simp [Lookup.Avoids, Op.gate]) b

/-- **N3a (append).** -/
theorem sf_N3a (l l' : List Op) (f : ℕ → Bool) : sf_runF (l ++ l') f = sf_runF l' (sf_runF l f) := by
  simp [sf_runF, List.foldl_append]

/-- **N3b (involution at view level).** Each `sf_stepF o` is an involution; induction with N3a. -/
theorem sf_N3b_aux (o : Op) (f : ℕ → Bool) : sf_stepF o (sf_stepF o f) = f := by
  funext p
  cases o with
  | x q => by_cases h : p = q <;> simp [sf_stepF, Function.update, h]
  | cx c t =>
    by_cases hct : c = t
    · simp [sf_stepF, hct]
    · by_cases h : p = t
      · subst h; simp [sf_stepF, hct, Function.update]
      · simp [sf_stepF, hct, Function.update, h]
  | ccx c d t =>
    by_cases hct : c = d ∨ c = t ∨ d = t
    · simp [sf_stepF, hct]
    · have h0 : c ≠ d := fun h => hct (Or.inl h)
      have h1 : c ≠ t := fun h => hct (Or.inr (Or.inl h))
      have h2 : d ≠ t := fun h => hct (Or.inr (Or.inr h))
      by_cases h : p = t
      · subst h; simp [sf_stepF, h0, h1, h2, Function.update]
      · simp [sf_stepF, h0, h1, h2, Function.update, h]

theorem sf_N3b (l : List Op) (f : ℕ → Bool) : sf_runF l.reverse (sf_runF l f) = f := by
  induction l generalizing f with
  | nil => rfl
  | cons o l ih =>
    have h : sf_runF (o :: l) f = sf_runF l (sf_stepF o f) := rfl
    rw [h, List.reverse_cons]
    have h3 := ih (sf_stepF o f)
    rw [sf_N3a, h3]
    exact sf_N3b_aux o f

/-- **N3c (frame).** -/
theorem sf_N3c_aux (o : Op) (f : ℕ → Bool) {q : ℕ} (hq : q ∉ sf_opQubits o) : sf_stepF o f q = f q := by
  cases o with
  | x p => simp [sf_opQubits] at hq; simp [sf_stepF, Function.update, hq]
  | cx c t =>
    simp [sf_opQubits] at hq
    by_cases hct : c = t
    · simp [sf_stepF, hct]
    · simp [sf_stepF, hct, Function.update, hq.2]
  | ccx c d t =>
    simp [sf_opQubits] at hq
    by_cases hct : c = d ∨ c = t ∨ d = t
    · simp [sf_stepF, hct]
    · simp [sf_stepF, hct, Function.update, hq.2.2]

theorem sf_N3c (l : List Op) (f : ℕ → Bool) {q : ℕ} (hq : q ∉ sf_qubits l) : sf_runF l f q = f q := by
  induction l generalizing f with
  | nil => rfl
  | cons o l ih =>
    have h : sf_runF (o :: l) f = sf_runF l (sf_stepF o f) := rfl
    have hq' : q ∉ sf_qubits l ∧ q ∉ sf_opQubits o := by
      simp only [sf_qubits, List.flatMap_cons, List.mem_append, not_or] at hq
      exact ⟨hq.2, hq.1⟩
    rw [h, ih _ hq'.1]
    exact sf_N3c_aux o f hq'.2

/-- **N3d (commutes with updates off the support).** -/
theorem sf_N3d_aux (o : Op) (f : ℕ → Bool) {q : ℕ} (hq : q ∉ sf_opQubits o) (v : Bool) :
    sf_stepF o (Function.update f q v) = Function.update (sf_stepF o f) q v := by
  funext p
  cases o with
  | x r =>
    simp [sf_opQubits] at hq
    by_cases hp : p = q
    · subst hp; simp [sf_stepF, Function.update, hq]
    · by_cases hr : p = r
      · subst hr; simp [sf_stepF, Function.update, hp]
      · simp [sf_stepF, Function.update, hp, hr]
  | cx c t =>
    simp [sf_opQubits] at hq
    by_cases hct : c = t
    · simp [sf_stepF, hct]
    · by_cases hp : p = q
      · subst hp; simp [sf_stepF, Function.update, hct, hq.2]
      · by_cases hr : p = t
        · subst hr; simp [sf_stepF, Function.update, hp, hct, Ne.symm hq.1]
        · simp [sf_stepF, Function.update, hp, hr, hct]
  | ccx c d t =>
    simp [sf_opQubits] at hq
    by_cases hct : c = d ∨ c = t ∨ d = t
    · simp [sf_stepF, hct]
    · by_cases hp : p = q
      · subst hp; simp [sf_stepF, Function.update, hct, hq.2.2]
      · by_cases hr : p = t
        · subst hr; simp [sf_stepF, Function.update, hp, hct, Ne.symm hq.1, Ne.symm hq.2.1]
        · simp [sf_stepF, Function.update, hp, hr, hct]

theorem sf_N3d (l : List Op) (f : ℕ → Bool) {q : ℕ} (hq : q ∉ sf_qubits l) (v : Bool) :
    sf_runF l (Function.update f q v) = Function.update (sf_runF l f) q v := by
  induction l generalizing f with
  | nil => rfl
  | cons o l ih =>
    have h : ∀ g, sf_runF (o :: l) g = sf_runF l (sf_stepF o g) := fun g => rfl
    have hq' : q ∉ sf_qubits l ∧ q ∉ sf_opQubits o := by
      simp only [sf_qubits, List.flatMap_cons, List.mem_append, not_or] at hq
      exact ⟨hq.2, hq.1⟩
    rw [h, h, sf_N3d_aux o f hq'.2 v]
    exact ih _ hq'.1

/-- **N3e (basis-level inverse).** `Lookup.listB_reverse_listB` on `(l.map Op.gate).reverse`. -/
theorem sf_N3e {Bs : Type*} [RegEncoding Bs] (l : List Op) (b : Bs) : sf_runB l (sf_runB l.reverse b) = b := by
  unfold sf_runB
  have := Lookup.listB_reverse_listB (l.map Op.gate).reverse b
  simpa [List.map_reverse] using this

/-- **N3f (support of the reverse).** -/
theorem sf_N3f (l : List Op) (q : ℕ) : q ∈ sf_qubits l.reverse ↔ q ∈ sf_qubits l := by
  simp [sf_qubits, List.mem_flatMap]

/-- **N4 (the `u4Gate` shape reduces to the compute list).**
Derivation: `eval_seq` twice, N2b; write `ket b₂ = eval (opsGate ops) (ket b₃)` with `b₃ = sf_runB ops.reverse b₂`
(N2b + N3e), apply `eval_adj_apply`. For the view: `b' = sf_runB ops.reverse (cnotBasis c flag (sf_runB ops b))`;
by N2a, N1 (cnot), N3d (flag off the support of `ops.reverse`, N3f) and N3b. -/
theorem sf_N4 (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (ops : List Op) (c flag : ℕ)
    (hf : flag ∉ sf_qubits ops) (hcf : c ≠ flag) (b : qs.Basis) :
    ∃ b' : qs.Basis,
      qs.eval (opsGate ops ;; Gate.CNOT c flag ;; Gate.adj (opsGate ops)) (qs.ket b) = qs.ket b' ∧
      sf_view b' = Function.update (sf_view b) flag (xor (sf_view b flag) (sf_runF ops (sf_view b) c)) := by
  set b1 := sf_runB ops b with hb1
  set b2 := Lookup.elemB (Op.gate (Op.cx c flag)) b1 with hb2
  set b3 := sf_runB ops.reverse b2 with hb3
  refine ⟨b3, ?_, ?_⟩
  · have hket : qs.ket b2 = qs.eval (opsGate ops) (qs.ket b3) := by
      rw [sf_N2b qs ops b3, hb3, sf_N3e]
    rw [QSemantics.eval_seq, QSemantics.eval_seq, sf_N2b qs ops b]
    have hc : qs.eval (Gate.CNOT c flag) (qs.ket b1) = qs.ket b2 :=
      Lookup.eval_elem_ket (S := []) (g := Gate.CNOT c flag) (by simp [Lookup.Avoids]) b1
    rw [hc, hket, QSemantics.eval_adj_apply]
  · have hv2 : sf_view b2 = sf_stepF (Op.cx c flag) (sf_view b1) := by
      funext p; exact sf_N1 (Op.cx c flag) b1 p
    have hv1 : sf_view b1 = sf_runF ops (sf_view b) := sf_N2a ops b
    have hF : sf_runF ops (sf_view b) flag = sf_view b flag := sf_N3c ops (sf_view b) hf
    have hrev : flag ∉ sf_qubits ops.reverse := fun h => hf ((sf_N3f ops flag).1 h)
    have hv3 : sf_view b3 = sf_runF ops.reverse (sf_view b2) := sf_N2a ops.reverse b2
    have h2 : sf_view b2 = Function.update (sf_runF ops (sf_view b)) flag
        (xor (sf_view b flag) (sf_runF ops (sf_view b) c)) := by
      rw [hv2, hv1]
      simp [sf_stepF, hcf, hF]
    rw [hv3, h2, sf_N3d ops.reverse _ hrev, sf_N3b]

/-! ## N8: values of qubit lists -/

/-- **N8a.** -/
theorem sf_N8a (f : ℕ → Bool) (l : List ℕ) : sf_val f l < 2 ^ l.length := by
  induction l with
  | nil => simp [sf_val]
  | cons q l ih =>
    simp only [sf_val, List.length_cons, pow_succ]
    have := Bool.toNat_le (f q)
    omega

/-- **N8b (bits of a value).** -/
theorem sf_N8b (f : ℕ → Bool) (l : List ℕ) (i : ℕ) :
    (sf_val f l).testBit i = (decide (i < l.length) && f (l.getD i 0)) := by
  induction l generalizing i with
  | nil => simp [sf_val]
  | cons q l ih =>
    have e : sf_val f (q :: l) = (f q).toNat + 2 * sf_val f l := rfl
    cases i with
    | zero =>
      rw [e]
      cases h : f q <;> simp [h, Nat.testBit_zero]
    | succ i =>
      rw [e, Nat.testBit_succ]
      have h2 : ((f q).toNat + 2 * sf_val f l) / 2 = sf_val f l := by
        cases f q <;> simp
        omega
      rw [h2, ih]
      simp

/-- **N8c (`toNat` is `val` of the view).** `Nat.eq_of_testBit_eq` with `bit_eq_testBit_toNat`, `toNat_lt_ASize`. -/
theorem sf_N8c {Bs : Type*} [RegEncoding Bs] (r : Reg) (b : Bs) :
    RegEncoding.toNat r b = sf_val (sf_view b) r.qubits := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [sf_N8b]
  by_cases hi : i < r.qubits.length
  · have h := RegEncoding.bit_eq_testBit_toNat r b ⟨i, hi⟩
    have e : r.get ⟨i, hi⟩ = r.qubits.getD i 0 := by
      rw [List.getD_eq_getElem _ _ hi]; rfl
    have h' : RegEncoding.bit (r.qubits.getD i 0) b = (RegEncoding.toNat r b).testBit i := by
      rw [← e]; exact h
    simp only [hi, decide_true, Bool.true_and, sf_view]
    exact h'.symm
  · have hlt := RegEncoding.toNat_lt_ASize r b
    have hw : ASize r = 2 ^ r.qubits.length := rfl
    rw [hw] at hlt
    have : 2 ^ r.qubits.length ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega)]
    simp [hi]

/-- **N8d (`val` only reads `l`).** -/
theorem sf_N8d (f g : ℕ → Bool) (l : List ℕ) (h : ∀ q ∈ l, f q = g q) : sf_val f l = sf_val g l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [sf_val]
    rw [h q (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- **N8e (update off `l`).** -/
theorem sf_N8e (f : ℕ → Bool) (l : List ℕ) {q : ℕ} (hq : q ∉ l) (v : Bool) :
    sf_val (Function.update f q v) l = sf_val f l := by
  apply sf_N8d
  intro x hx
  have : x ≠ q := fun h => hq (h ▸ hx)
  simp [Function.update_of_ne this]

/-- **N8f (zero value gives zero bits).** -/
theorem sf_N8f (f : ℕ → Bool) (l : List ℕ) (h : sf_val f l = 0) : ∀ q ∈ l, f q = false := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [sf_val] at h
    have h1 : (f q).toNat = 0 := by omega
    have h2 : sf_val f l = 0 := by omega
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simpa using h1
    · exact ih h2 x hx

/-- **N8g (zero bits give zero value).** -/
theorem sf_N8g (f : ℕ → Bool) (l : List ℕ) (h : ∀ q ∈ l, f q = false) : sf_val f l = 0 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [sf_val]
    rw [h q (by simp), ih (fun x hx => h x (by simp [hx]))]
    rfl

/-- `getD` in range is a member. -/
theorem sf_getD_mem (l : List ℕ) {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-! ## N6: carries -/

/-- **N6.** Sum bit = `A_i xor B_i xor carry`. Route: `BitVec.getLsbD_add`/`carry_succ`, or induction on `i`
generalizing `A B` with `Nat.testBit_succ`. -/
theorem sf_N6_aux (A B w : ℕ) : ∀ j, j ≤ w →
    sf_cy A B j = BitVec.carry j (BitVec.ofNat w A) (BitVec.ofNat w B) false := by
  intro j
  induction j with
  | zero => intro _; simp [sf_cy]
  | succ j ih =>
    intro hj
    rw [BitVec.carry_succ, ← ih (by omega)]
    simp only [sf_cy, sf_maj, Bool.atLeastTwo, BitVec.getLsbD_ofNat, show j < w by omega, decide_true, Bool.true_and]
    cases A.testBit j <;> cases B.testBit j <;> cases sf_cy A B j <;> rfl

theorem sf_N6 (A B i : ℕ) :
    (A + B).testBit i = xor (xor (A.testBit i) (B.testBit i)) (sf_cy A B i) := by
  have h := BitVec.getLsbD_add (i := i) (w := i + 1) (by omega) (BitVec.ofNat (i+1) A) (BitVec.ofNat (i+1) B)
  rw [← sf_N6_aux A B (i+1) i (by omega), ← BitVec.ofNat_add] at h
  simp only [BitVec.getLsbD_ofNat, show i < i + 1 by omega, decide_true, Bool.true_and] at h
  rw [h]
  cases A.testBit i <;> cases B.testBit i <;> cases sf_cy A B i <;> rfl

/-! ## N7: the ripple adder -/

/-- **N7r (roles are disjoint and injective in range).** From `Nodup (a ++ b ++ c)`; all indices in range. -/
theorem sf_N7r (a b c : List ℕ) (hb : b.length = a.length) (hc : c.length = a.length - 1)
    (hnd : (a ++ b ++ c).Nodup) :
    (∀ i j, i < a.length → j < a.length → a.getD i 0 = a.getD j 0 → i = j) ∧
    (∀ i j, i < b.length → j < b.length → b.getD i 0 = b.getD j 0 → i = j) ∧
    (∀ i j, i < c.length → j < c.length → c.getD i 0 = c.getD j 0 → i = j) ∧
    (∀ i j, i < a.length → j < b.length → a.getD i 0 ≠ b.getD j 0) ∧
    (∀ i j, i < a.length → j < c.length → a.getD i 0 ≠ c.getD j 0) ∧
    (∀ i j, i < b.length → j < c.length → b.getD i 0 ≠ c.getD j 0) := by
  -- The role lengths are part of the adder interface; nodup alone gives disjointness.
  have _ := hb
  have _ := hc
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨ha, hb', hab⟩, hc', habc⟩ := hnd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj h
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
    exact (ha.getElem_inj_iff).1 h
  · intro i j hi hj h
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
    exact (hb'.getElem_inj_iff).1 h
  · intro i j hi hj h
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
    exact (hc'.getElem_inj_iff).1 h
  · intro i j hi hj
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact hab _ (List.getElem_mem hi) _ (List.getElem_mem hj)
  · intro i j hi hj
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact habc _ (List.mem_append_left _ (List.getElem_mem hi)) _ (List.getElem_mem hj)
  · intro i j hi hj
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact habc _ (List.mem_append_right _ (List.getElem_mem hi)) _ (List.getElem_mem hj)

/-- **N7z (decomposition of `adderOps`).** -/
theorem sf_N7z (a b c : List ℕ) (hw : 2 ≤ a.length) :
    adderOps a b c =
      (List.range (a.length - 1)).flatMap (sf_fwdBlock a b c) ++ sf_topOps a b c ++
        (List.range (a.length - 1)).reverse.flatMap (sf_bwdBlock a b c) := by
  unfold adderOps sf_fwdBlock sf_topOps sf_bwdBlock
  have h0 : a.length ≠ 0 := by omega
  have h1 : a.length ≠ 1 := by omega
  simp only [h0, h1, ite_false]

/-- **N7a (forward invariant).** After blocks `0..k-1` (`k ≤ w-1`), with an abstract carry sequence `cyv`:
`c_i = cy(i+1)`, `a_i,b_i = (orig xor cy i)`, everything else unchanged. One iteration is 4 ops computing
`c_i := (A^cy)(B^cy)^cy = maj`. -/
theorem sf_N7a_stepP (G : ℕ → Bool) (g0 A B C : ℕ) (h1 : g0 ≠ A) (h2 : g0 ≠ B) (h3 : g0 ≠ C)
    (h4 : A ≠ B) (h5 : A ≠ C) (h6 : B ≠ C) (hC : G C = false) :
    sf_runF [.cx g0 A, .cx g0 B, .ccx A B C, .cx g0 C] G =
      Function.update (Function.update (Function.update G A (xor (G A) (G g0))) B (xor (G B) (G g0))) C
        (sf_maj (G A) (G B) (G g0)) := by
  simp only [sf_runF, List.foldl, sf_stepF, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
    h4, h5, h6, or_self, ite_false]
  funext q
  by_cases hqC : q = C
  · subst hqC
    simp [h1, h2, h3, h4, h5.symm, h6.symm, hC, h4.symm]
    cases G q <;> cases G A <;> cases G B <;> cases G g0 <;> rfl
  · by_cases hqB : q = B
    · subst hqB
      simp [h1, h2, h3, h4, h6, h5.symm, h6.symm, hC, h4.symm]
    · by_cases hqA : q = A
      · subst hqA
        simp [Function.update_apply, h1, h2, h3, h4, h5, h5.symm, h6.symm, hC]
      · simp [Function.update_apply, hqA, hqB, hqC]

theorem sf_N7a_step0 (G : ℕ → Bool) (A B C : ℕ) (h4 : A ≠ B) (h5 : A ≠ C) (h6 : B ≠ C) (hC : G C = false) :
    sf_runF [.ccx A B C] G = Function.update G C (sf_maj (G A) (G B) false) := by
  simp only [sf_runF, List.foldl, sf_stepF, h4, h5, h6, or_self, ite_false, hC]
  cases G A <;> cases G B <;> simp [sf_maj]

theorem sf_N7a (a b c : List ℕ) (f : ℕ → Bool) (cyv : ℕ → Bool)
    (hw : 2 ≤ a.length) (hb : b.length = a.length) (hc : c.length = a.length - 1)
    (hnd : (a ++ b ++ c).Nodup) (hcz : ∀ q ∈ c, f q = false)
    (hcy0 : cyv 0 = false)
    (hcy : ∀ i, i < a.length - 1 →
      cyv (i + 1) = sf_maj (f (a.getD i 0)) (f (b.getD i 0)) (cyv i))
    (k : ℕ) (hk : k ≤ a.length - 1) (G : ℕ → Bool)
    (hG : G = sf_runF ((List.range k).flatMap (sf_fwdBlock a b c)) f) :
    (∀ i < k, G (c.getD i 0) = cyv (i + 1)) ∧
    (∀ i < k, G (a.getD i 0) = xor (f (a.getD i 0)) (cyv i) ∧
              G (b.getD i 0) = xor (f (b.getD i 0)) (cyv i)) ∧
    (∀ q, (∀ i < k, q ≠ c.getD i 0 ∧ q ≠ a.getD i 0 ∧ q ≠ b.getD i 0) → G q = f q) := by
  obtain ⟨hαi, hβi, hγi, hαβ, hαγ, hβγ⟩ := sf_N7r a b c hb hc hnd
  subst hG
  induction k with
  | zero => simp [sf_runF]
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
    set G := sf_runF ((List.range k).flatMap (sf_fwdBlock a b c)) f with hGdef
    have hsplit : sf_runF ((List.range (k+1)).flatMap (sf_fwdBlock a b c)) f
        = sf_runF (sf_fwdBlock a b c k) G := by
      rw [List.range_succ, List.flatMap_append, sf_N3a]
      simp [hGdef]
    rw [hsplit]
    have hkw : k < a.length - 1 := by omega
    -- distinctness of the three qubits of block k
    have dAB : a.getD k 0 ≠ b.getD k 0 := hαβ k k (by omega) (by omega)
    have dAC : a.getD k 0 ≠ c.getD k 0 := hαγ k k (by omega) (by omega)
    have dBC : b.getD k 0 ≠ c.getD k 0 := hβγ k k (by omega) (by omega)
    have hCk : G (c.getD k 0) = false := by
      rw [ih3 _ (fun i hi => ⟨fun h => by have := hγi _ _ (by omega) (by omega) h; omega,
        fun h => hαγ i k (by omega) (by omega) h.symm, fun h => hβγ i k (by omega) (by omega) h.symm⟩)]
      exact hcz _ (sf_getD_mem c (by omega))
    have hAk : G (a.getD k 0) = f (a.getD k 0) :=
      ih3 _ (fun i hi => ⟨fun h => hαγ k i (by omega) (by omega) h,
        fun h => by have := hαi _ _ (by omega) (by omega) h; omega,
        fun h => hαβ k i (by omega) (by omega) h⟩)
    have hBk : G (b.getD k 0) = f (b.getD k 0) :=
      ih3 _ (fun i hi => ⟨fun h => hβγ k i (by omega) (by omega) h,
        fun h => hαβ i k (by omega) (by omega) h.symm,
        fun h => by have := hβi _ _ (by omega) (by omega) h; omega⟩)
    have hblock : sf_runF (sf_fwdBlock a b c k) G =
        Function.update (Function.update (Function.update G (a.getD k 0) (xor (f (a.getD k 0)) (cyv k)))
          (b.getD k 0) (xor (f (b.getD k 0)) (cyv k))) (c.getD k 0) (cyv (k + 1)) := by
      rw [hcy k hkw]
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0
        have : sf_fwdBlock a b c 0 = [.ccx (a.getD 0 0) (b.getD 0 0) (c.getD 0 0)] := by
          simp [sf_fwdBlock]
        rw [this, sf_N7a_step0 _ _ _ _ dAB dAC dBC hCk, hcy0, hAk, hBk]
        simp only [Bool.xor_false]
        rw [← hAk, ← hBk]
        simp only [Function.update_eq_self]
      · have hx : G (c.getD (k - 1) 0) = cyv k := by
          have := ih1 (k - 1) (by omega)
          rwa [show k - 1 + 1 = k by omega] at this
        have e : sf_fwdBlock a b c k = [.cx (c.getD (k - 1) 0) (a.getD k 0), .cx (c.getD (k - 1) 0) (b.getD k 0),
            .ccx (a.getD k 0) (b.getD k 0) (c.getD k 0), .cx (c.getD (k - 1) 0) (c.getD k 0)] := by
          simp [sf_fwdBlock, hpos]
        rw [e, sf_N7a_stepP G _ _ _ _
          (fun h => hαγ k (k-1) (by omega) (by omega) h.symm)
          (fun h => hβγ k (k-1) (by omega) (by omega) h.symm)
          (fun h => by have := hγi _ _ (by omega) (by omega) h; omega)
          dAB dAC dBC hCk, hx, hAk, hBk]
    rw [hblock]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      by_cases hik : i = k
      · subst hik; simp
      · have hlt : i < k := by omega
        rw [Function.update_of_ne (fun h => by have := hγi _ _ (by omega) (by omega) h; omega),
          Function.update_of_ne (fun h => hβγ k i (by omega) (by omega) h.symm),
          Function.update_of_ne (fun h => hαγ k i (by omega) (by omega) h.symm)]
        exact ih1 i hlt
    · intro i hi
      by_cases hik : i = k
      · subst hik
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne dAC, Function.update_of_ne dAB, Function.update_self]
        · rw [Function.update_of_ne dBC.symm.symm, Function.update_self]
      · have hlt : i < k := by omega
        obtain ⟨e1, e2⟩ := ih2 i hlt
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (hαγ i k (by omega) (by omega)),
            Function.update_of_ne (hαβ i k (by omega) (by omega)),
            Function.update_of_ne (fun h => by have := hαi _ _ (by omega) (by omega) h; omega)]
          exact e1
        · rw [Function.update_of_ne (hβγ i k (by omega) (by omega)),
            Function.update_of_ne (fun h => by have := hβi _ _ (by omega) (by omega) h; omega),
            Function.update_of_ne (fun h => hαβ k i (by omega) (by omega) h.symm)]
          exact e2
    · intro q hq
      obtain ⟨q1, q2, q3⟩ := hq k (by omega)
      rw [Function.update_of_ne q1, Function.update_of_ne q3, Function.update_of_ne q2]
      exact ih3 q (fun i hi => hq i (by omega))

/-- **N7b (top).** -/
theorem sf_N7b (a b c : List ℕ) (g : ℕ → Bool)
    (hw : 2 ≤ a.length) (hb : b.length = a.length) (hc : c.length = a.length - 1)
    (hnd : (a ++ b ++ c).Nodup) (q : ℕ) :
    sf_runF (sf_topOps a b c) g q =
      if q = b.getD (a.length - 1) 0 then
        xor (xor (g (b.getD (a.length - 1) 0)) (g (c.getD (a.length - 2) 0))) (g (a.getD (a.length - 1) 0))
      else g q := by
  obtain ⟨-, -, -, hab, -, hbc⟩ := sf_N7r a b c hb hc hnd
  have h1 : c.getD (a.length - 2) 0 ≠ b.getD (a.length - 1) 0 :=
    fun h => hbc (a.length - 1) (a.length - 2) (by omega) (by omega) h.symm
  have h2 : a.getD (a.length - 1) 0 ≠ b.getD (a.length - 1) 0 :=
    hab (a.length - 1) (a.length - 1) (by omega) (by omega)
  simp only [sf_topOps, sf_runF, List.foldl, sf_stepF, ite_eq_right h1, ite_eq_right h2]
  generalize b.getD (a.length - 1) 0 = B at *
  generalize c.getD (a.length - 2) 0 = C at *
  generalize a.getD (a.length - 1) 0 = A at *
  by_cases hq : q = B
  · subst hq
    simp [Function.update_self, Function.update_of_ne h2]
  · simp [hq]

/-- **N7c (backward = uncompute + sum).** From a state `S` of the shape produced by N7a on blocks `< k`
(the frame outside the touched positions is arbitrary), the backward loop over `(range k).reverse` clears the
carries, restores `a`, writes the sum bits into `b`, and leaves all other qubits untouched. -/
theorem sf_N7c_blk0 (pa pb pc : ℕ) (hab : pa ≠ pb) (hac : pa ≠ pc) (hbc : pb ≠ pc) (G : ℕ → Bool) :
    sf_runF [.ccx pa pb pc, .cx pa pb] G =
      Function.update (Function.update (Function.update G pc
        (xor (xor (G pc) false) (G pa && G pb)))
        pa (xor (G pa) false)) pb (xor (G pb) (xor (G pa) false)) := by
  funext q
  simp [sf_runF, sf_stepF, hab, hac, hbc, Function.update_apply]
  split_ifs <;> simp_all

theorem sf_N7c_blk1 (pp pa pb pc : ℕ) (hab : pa ≠ pb) (hac : pa ≠ pc) (hbc : pb ≠ pc)
    (hpa : pp ≠ pa) (hpb : pp ≠ pb) (hpc : pp ≠ pc) (G : ℕ → Bool) :
    sf_runF [.cx pp pc, .ccx pa pb pc, .cx pp pa, .cx pa pb] G =
      Function.update (Function.update (Function.update G pc (xor (xor (G pc) (G pp)) (G pa && G pb)))
        pa (xor (G pa) (G pp))) pb (xor (G pb) (xor (G pa) (G pp))) := by
  -- This block never reads pp after writing pb.
  have _ := hpb
  funext q
  simp [sf_runF, sf_stepF, hab, hac, hbc, hpa, hpc, hab.symm, Function.update_apply]

theorem sf_N7c_bool1 (A B x : Bool) :
    xor (xor (sf_maj A B x) x) (xor A x && xor B x) = false := by
  cases A <;> cases B <;> cases x <;> decide

theorem sf_N7c_bool2 (A x : Bool) : xor (xor A x) x = A := by
  cases A <;> cases x <;> decide

theorem sf_N7c_bool3 (A B x : Bool) : xor (xor B x) (xor (xor A x) x) = xor (xor A B) x := by
  cases A <;> cases B <;> cases x <;> decide

theorem sf_N7c_blk (a b c : List ℕ) (hb : b.length = a.length) (hc : c.length = a.length - 1)
    (hnd : (a ++ b ++ c).Nodup) (i : ℕ) (hi : i < a.length - 1) (G : ℕ → Bool) (x : Bool)
    (hx : 0 < i → G (c.getD (i - 1) 0) = x) (hx0 : i = 0 → x = false) :
    sf_runF (sf_bwdBlock a b c i) G =
      Function.update (Function.update (Function.update G (c.getD i 0)
        (xor (xor (G (c.getD i 0)) x) (G (a.getD i 0) && G (b.getD i 0))))
        (a.getD i 0) (xor (G (a.getD i 0)) x)) (b.getD i 0) (xor (G (b.getD i 0)) (xor (G (a.getD i 0)) x)) := by
  obtain ⟨hαi, hβi, hγi, hαβ, hαγ, hβγ⟩ := sf_N7r a b c hb hc hnd
  have hiw : i < a.length := by omega
  have e1 := hαβ i i hiw (by omega)
  have e2 := hαγ i i hiw (by omega)
  have e3 := hβγ i i (by omega) (by omega)
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    have hx' := hx0 rfl
    subst hx'
    have : sf_bwdBlock a b c 0 = [.ccx (a.getD 0 0) (b.getD 0 0) (c.getD 0 0), .cx (a.getD 0 0) (b.getD 0 0)] := by
      simp [sf_bwdBlock]
    rw [this, sf_N7c_blk0 _ _ _ e1 e2 e3]
  · have : sf_bwdBlock a b c i = [.cx (c.getD (i-1) 0) (c.getD i 0), .ccx (a.getD i 0) (b.getD i 0) (c.getD i 0),
        .cx (c.getD (i-1) 0) (a.getD i 0), .cx (a.getD i 0) (b.getD i 0)] := by
      simp [sf_bwdBlock, h0]
    have f1 := hαγ i (i-1) hiw (by omega)
    have f2 := hβγ i (i-1) (by omega) (by omega)
    have f3 : c.getD (i-1) 0 ≠ c.getD i 0 := fun h => by
      have := hγi _ _ (by omega) (by omega) h; omega
    rw [this, sf_N7c_blk1 _ _ _ _ e1 e2 e3 (Ne.symm f1) (Ne.symm f2) f3, hx h0]

theorem sf_N7c (a b c : List ℕ) (f : ℕ → Bool) (cyv : ℕ → Bool)
    (hw : 2 ≤ a.length) (hb : b.length = a.length) (hc : c.length = a.length - 1)
    (hnd : (a ++ b ++ c).Nodup)
    (hcy0 : cyv 0 = false)
    (hcy : ∀ i, i < a.length - 1 →
      cyv (i + 1) = sf_maj (f (a.getD i 0)) (f (b.getD i 0)) (cyv i))
    (k : ℕ) (hk : k ≤ a.length - 1) (S R : ℕ → Bool)
    (h1 : ∀ i < k, S (c.getD i 0) = cyv (i + 1))
    (h2 : ∀ i < k, S (a.getD i 0) = xor (f (a.getD i 0)) (cyv i) ∧
                   S (b.getD i 0) = xor (f (b.getD i 0)) (cyv i))
    (hR : R = sf_runF ((List.range k).reverse.flatMap (sf_bwdBlock a b c)) S) :
    (∀ i < k, R (c.getD i 0) = false) ∧
    (∀ i < k, R (a.getD i 0) = f (a.getD i 0)) ∧
    (∀ i < k, R (b.getD i 0) = xor (xor (f (a.getD i 0)) (f (b.getD i 0))) (cyv i)) ∧
    (∀ q, (∀ i < k, q ≠ c.getD i 0 ∧ q ≠ a.getD i 0 ∧ q ≠ b.getD i 0) → R q = S q) := by
  obtain ⟨hαi, hβi, hγi, hαβ, hαγ, hβγ⟩ := sf_N7r a b c hb hc hnd
  induction k generalizing S R with
  | zero =>
    subst hR
    simp
  | succ k ih =>
    have hkw : k < a.length - 1 := by omega
    have hrange : (List.range (k+1)).reverse.flatMap (sf_bwdBlock a b c) =
        sf_bwdBlock a b c k ++ (List.range k).reverse.flatMap (sf_bwdBlock a b c) := by
      simp [List.range_succ]
    set G1 := sf_runF (sf_bwdBlock a b c k) S with hG1
    have hRG : R = sf_runF ((List.range k).reverse.flatMap (sf_bwdBlock a b c)) G1 := by
      rw [hR, hrange, sf_N3a]
    have hx : 0 < k → S (c.getD (k - 1) 0) = cyv k := by
      intro hk0
      have := h1 (k-1) (by omega)
      rwa [show k - 1 + 1 = k by omega] at this
    have hblk := sf_N7c_blk a b c hb hc hnd k hkw S (cyv k) hx (fun h => by subst h; exact hcy0)
    obtain ⟨s1, s2, s3⟩ : S (c.getD k 0) = cyv (k+1) ∧ S (a.getD k 0) = xor (f (a.getD k 0)) (cyv k) ∧
        S (b.getD k 0) = xor (f (b.getD k 0)) (cyv k) :=
      ⟨h1 k (by omega), (h2 k (by omega)).1, (h2 k (by omega)).2⟩
    have hmaj := hcy k hkw
    have hkw' : k < a.length := by omega
    have e1 := hαβ k k hkw' (by omega)
    have e2 := hαγ k k hkw' (by omega)
    have e3 := hβγ k k (by omega) (by omega)
    -- values of G1 at roles k
    have g1 : G1 (c.getD k 0) = false := by
      rw [hG1, hblk, Function.update_of_ne (Ne.symm e3), Function.update_of_ne (Ne.symm e2),
        Function.update_self, s1, s2, s3, hmaj]
      exact sf_N7c_bool1 _ _ _
    have g2 : G1 (a.getD k 0) = f (a.getD k 0) := by
      rw [hG1, hblk, Function.update_of_ne e1, Function.update_self, s2]
      exact sf_N7c_bool2 _ _
    have g3 : G1 (b.getD k 0) = xor (xor (f (a.getD k 0)) (f (b.getD k 0))) (cyv k) := by
      rw [hG1, hblk, Function.update_self, s2, s3]
      exact sf_N7c_bool3 _ _ _
    -- frame for G1
    have gfr : ∀ q, q ≠ c.getD k 0 → q ≠ a.getD k 0 → q ≠ b.getD k 0 → G1 q = S q := by
      intro q hq1 hq2 hq3
      rw [hG1, hblk, Function.update_of_ne hq3, Function.update_of_ne hq2, Function.update_of_ne hq1]
    -- hypotheses for IH
    have hik : ∀ i, i < k → c.getD i 0 ≠ c.getD k 0 ∧ c.getD i 0 ≠ a.getD k 0 ∧ c.getD i 0 ≠ b.getD k 0 ∧
        a.getD i 0 ≠ c.getD k 0 ∧ a.getD i 0 ≠ a.getD k 0 ∧ a.getD i 0 ≠ b.getD k 0 ∧
        b.getD i 0 ≠ c.getD k 0 ∧ b.getD i 0 ≠ a.getD k 0 ∧ b.getD i 0 ≠ b.getD k 0 := by
      intro i hi
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
        fun h => ?_, fun h => ?_⟩
      · have := hγi _ _ (by omega) (by omega) h; omega
      · exact hαγ k i hkw' (by omega) h.symm
      · exact hβγ k i (by omega) (by omega) h.symm
      · exact hαγ i k (by omega) (by omega) h
      · have := hαi _ _ (by omega) (by omega) h; omega
      · exact hαβ i k (by omega) (by omega) h
      · exact hβγ i k (by omega) (by omega) h
      · exact hαβ k i hkw' (by omega) h.symm
      · have := hβi _ _ (by omega) (by omega) h; omega
    have ih' := ih (hk := by omega) G1 R
      (fun i hi => by
        rw [gfr _ (hik i hi).1.symm.symm (hik i hi).2.1 (hik i hi).2.2.1]
        exact h1 i (by omega))
      (fun i hi => by
        have := h2 i (by omega)
        rw [gfr _ (hik i hi).2.2.2.1 (hik i hi).2.2.2.2.1 (hik i hi).2.2.2.2.2.1,
          gfr _ (hik i hi).2.2.2.2.2.2.1 (hik i hi).2.2.2.2.2.2.2.1 (hik i hi).2.2.2.2.2.2.2.2]
        exact this)
      hRG
    obtain ⟨r1, r2, r3, r4⟩ := ih'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact r1 i hi
      · subst hi
        rw [r4 _ (fun j hj => by obtain ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9⟩ := hik j hj; exact ⟨c1.symm, c4.symm, c7.symm⟩)]
        exact g1
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact r2 i hi
      · subst hi
        rw [r4 _ (fun j hj => by obtain ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9⟩ := hik j hj; exact ⟨c2.symm, c5.symm, c8.symm⟩)]
        exact g2
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact r3 i hi
      · subst hi
        rw [r4 _ (fun j hj => by obtain ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9⟩ := hik j hj; exact ⟨c3.symm, c6.symm, c9.symm⟩)]
        exact g3
    · intro q hq
      rw [r4 q (fun i hi => hq i (by omega))]
      obtain ⟨q1, q2, q3⟩ := hq k (by omega)
      exact gfr q q1 q2 q3

/-- **N7m (adder, abstract carries).** Assembly of N7z, N7a (`k = w-1`), N7b, N7c (`S` = top-applied state,
`k = w-1`; `b_{w-1}` is outside the touched positions of N7c). -/
theorem sf_N7m_bool (A B x : Bool) : xor (xor B x) A = xor (xor A B) x := by
  cases A <;> cases B <;> cases x <;> decide

theorem sf_N7m (a b c : List ℕ) (f : ℕ → Bool) (cyv : ℕ → Bool)
    (hw : 2 ≤ a.length) (hb : b.length = a.length) (hc : c.length = a.length - 1)
    (hnd : (a ++ b ++ c).Nodup) (hcz : ∀ q ∈ c, f q = false)
    (hcy0 : cyv 0 = false)
    (hcy : ∀ i, i < a.length - 1 →
      cyv (i + 1) = sf_maj (f (a.getD i 0)) (f (b.getD i 0)) (cyv i)) :
    (∀ i < a.length, sf_runF (adderOps a b c) f (b.getD i 0) =
        xor (xor (f (a.getD i 0)) (f (b.getD i 0))) (cyv i)) ∧
    (∀ q, q ∉ b → sf_runF (adderOps a b c) f q = f q) := by
  obtain ⟨hαi, hβi, hγi, hαβ, hαγ, hβγ⟩ := sf_N7r a b c hb hc hnd
  have hz := sf_N7z a b c hw
  obtain ⟨A1, A2, A3⟩ := sf_N7a a b c f cyv hw hb hc hnd hcz hcy0 hcy (a.length - 1) le_rfl _ rfl
  have hN7b := sf_N7b a b c (sf_runF ((List.range (a.length - 1)).flatMap (sf_fwdBlock a b c)) f) hw hb hc hnd
  set G1 := sf_runF ((List.range (a.length - 1)).flatMap (sf_fwdBlock a b c)) f with hG1
  set G2 := sf_runF (sf_topOps a b c) G1 with hG2
  have hF : sf_runF (adderOps a b c) f =
      sf_runF ((List.range (a.length - 1)).reverse.flatMap (sf_bwdBlock a b c)) G2 := by
    rw [hz, sf_N3a, sf_N3a]
  have hwa : a.length - 1 < a.length := by omega
  have hwb : a.length - 1 < b.length := by omega
  -- G2 values
  have hG2ne : ∀ q, q ≠ b.getD (a.length - 1) 0 → G2 q = G1 q := by
    intro q hq
    rw [hN7b, ite_eq_right hq]
  have hG2β : G2 (b.getD (a.length - 1) 0) =
      xor (xor (f (b.getD (a.length - 1) 0)) (cyv (a.length - 1))) (f (a.getD (a.length - 1) 0)) := by
    rw [hN7b, ite_eq_left rfl]
    have hfrB : G1 (b.getD (a.length - 1) 0) = f (b.getD (a.length - 1) 0) := by
      apply A3
      intro j hj
      exact ⟨fun h => hβγ _ _ hwb (by omega) h |>.elim, fun h => hαβ j _ (by omega) hwb h.symm |>.elim,
        fun h => by have := hβi _ _ hwb (by omega) h; omega⟩
    have hfrA : G1 (a.getD (a.length - 1) 0) = f (a.getD (a.length - 1) 0) := by
      apply A3
      intro j hj
      exact ⟨fun h => hαγ _ _ hwa (by omega) h |>.elim, fun h => by have := hαi _ _ hwa (by omega) h; omega,
        fun h => hαβ _ _ hwa (by omega) h |>.elim⟩
    have hγ : G1 (c.getD (a.length - 2) 0) = cyv (a.length - 1) := by
      have := A1 (a.length - 2) (by omega)
      rwa [show a.length - 2 + 1 = a.length - 1 by omega] at this
    rw [hfrB, hfrA, hγ]
  have key := sf_N7c a b c f cyv hw hb hc hnd hcy0 hcy (a.length - 1) le_rfl G2 _
    (fun i hi => by
      rw [hG2ne _ (fun h => hβγ _ _ hwb (by omega) h.symm)]
      exact A1 i hi)
    (fun i hi => by
      refine ⟨?_, ?_⟩
      · rw [hG2ne _ (fun h => hαβ _ _ (by omega) hwb h)]
        exact (A2 i hi).1
      · rw [hG2ne _ (fun h => by have := hβi _ _ (by omega) hwb h; omega)]
        exact (A2 i hi).2)
    rfl
  obtain ⟨k1, k2, k3, k4⟩ := key
  rw [hF]
  refine ⟨?_, ?_⟩
  · intro i hi
    by_cases hi' : i < a.length - 1
    · exact k3 i hi'
    · have hi'' : i = a.length - 1 := by omega
      subst hi''
      rw [k4 _ (fun j hj => ⟨fun h => hβγ _ _ hwb (by omega) h |>.elim,
        fun h => hαβ j _ (by omega) hwb h.symm |>.elim,
        fun h => by have := hβi _ _ hwb (by omega) h; omega⟩), hG2β]
      exact sf_N7m_bool _ _ _
  · intro q hq
    by_cases h : ∀ i < a.length - 1, q ≠ c.getD i 0 ∧ q ≠ a.getD i 0 ∧ q ≠ b.getD i 0
    · rw [k4 q h]
      have hqb : q ≠ b.getD (a.length - 1) 0 := fun h' => hq (h' ▸ sf_getD_mem b hwb)
      rw [hG2ne q hqb]
      exact A3 q h
    · obtain ⟨i, hi'⟩ := not_forall.mp h
      obtain ⟨hi, hq'⟩ := Classical.not_imp.mp hi'
      simp only [not_and_or, ne_eq, not_not] at hq'
      rcases hq' with h1 | h1 | h1
      · rw [h1, k1 i hi]
        exact (hcz _ (sf_getD_mem c (by omega))).symm
      · rw [h1]
        exact k2 i hi
      · exact (hq (h1 ▸ sf_getD_mem b (by omega))).elim

/-- **N7d (adder, value level).** `cyv := sf_cy (val f a) (val f b)` in N7m (recurrence by `sf_cy` and N8b),
then N6 and N8b. -/
theorem sf_N7d (a b c : List ℕ) (f : ℕ → Bool)
    (hw : 2 ≤ a.length) (hb : b.length = a.length) (hc : c.length = a.length - 1)
    (hnd : (a ++ b ++ c).Nodup) (hcz : ∀ q ∈ c, f q = false) :
    (∀ i < a.length, sf_runF (adderOps a b c) f (b.getD i 0) = (sf_val f a + sf_val f b).testBit i) ∧
    (∀ q, q ∉ b → sf_runF (adderOps a b c) f q = f q) := by
  have key := sf_N7m a b c f (sf_cy (sf_val f a) (sf_val f b)) hw hb hc hnd hcz rfl (by
    intro i hi
    have hia : i < a.length := by omega
    have hib : i < b.length := by omega
    show sf_maj ((sf_val f a).testBit i) ((sf_val f b).testBit i) (sf_cy (sf_val f a) (sf_val f b) i) = _
    rw [sf_N8b, sf_N8b]
    simp [hia, hib])
  refine ⟨fun i hi => ?_, key.2⟩
  rw [key.1 i hi, sf_N6, sf_N8b, sf_N8b]
  simp [hi, hb ▸ hi]

/-! ## N9: shifted operand lists -/

/-- **N9a.** -/
theorem sf_N9a (src pad : List ℕ) (s : ℤ) (wc : ℕ) : (opList src pad s wc).length = wc := by
  simp [opList]

/-- **N9b (value of a shifted operand).** Pad indices read are `< wc ≤ |pad|`, so `getD` never defaults. -/
theorem sf_N9b_aux1 (f : ℕ → Bool) (src pad : List ℕ) (s : ℤ) (wc j : ℕ) (hj : j < wc)
    (hp : wc ≤ pad.length) (hz : ∀ q ∈ pad, f q = false) :
    f (opQ src pad s j) = (sf_shiftNat (sf_val f src) s).testBit j := by
  have hv := sf_N8a f src
  have hpad : f (pad.getD j 0) = false := hz _ (sf_getD_mem pad (by omega))
  have hbit : ∀ k, k < src.length → f (src.getD k 0) = (sf_val f src).testBit k := by
    intro k hk
    rw [sf_N8b]; simp [hk]
  have hbig : ∀ k, src.length ≤ k → (sf_val f src).testBit k = false := by
    intro k hk
    apply Nat.testBit_lt_two_pow
    have : 2 ^ src.length ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  by_cases hs : 0 ≤ s
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = n := ⟨s.toNat, (Int.toNat_of_nonneg hs).symm⟩
    simp only [sf_shiftNat, Int.toNat_natCast, Nat.cast_nonneg, ite_true]
    rw [Nat.testBit_mul_two_pow]
    unfold opQ
    by_cases c : 0 ≤ (j : ℤ) - n ∧ (j : ℤ) - n < src.length
    · rw [ite_eq_left c]
      have hk : ((j : ℤ) - n).toNat = j - n := by omega
      rw [hk]
      have hnj : n ≤ j := by omega
      have hkl : j - n < src.length := by omega
      rw [hbit _ hkl]
      simp [hnj]
    · rw [ite_eq_right c, hpad]
      by_cases hnj : n ≤ j
      · have : src.length ≤ j - n := by omega
        rw [hbig _ this]; simp
      · simp [hnj]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = -(n : ℤ) := ⟨(-s).toNat, by omega⟩
    have hs' : ¬ (0 ≤ -(n : ℤ)) ∨ n = 0 := by omega
    have hn : 0 < n := by omega
    simp only [sf_shiftNat, hs, ite_false, neg_neg, Int.toNat_natCast]
    rw [Nat.testBit_div_two_pow]
    unfold opQ
    by_cases c : 0 ≤ (j : ℤ) - -(n : ℤ) ∧ (j : ℤ) - -(n : ℤ) < src.length
    · rw [ite_eq_left c]
      have hk : ((j : ℤ) - -(n : ℤ)).toNat = j + n := by omega
      rw [hk]
      exact hbit _ (by omega)
    · rw [ite_eq_right c, hpad]
      have : src.length ≤ j + n := by omega
      rw [hbig _ this]

theorem sf_N9b (f : ℕ → Bool) (src pad : List ℕ) (s : ℤ) (wc : ℕ)
    (hp : wc ≤ pad.length) (hz : ∀ q ∈ pad, f q = false) :
    sf_val f (opList src pad s wc) = sf_shiftNat (sf_val f src) s % 2 ^ wc := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [sf_N8b, Nat.testBit_mod_two_pow, sf_N9a]
  by_cases hj : j < wc
  · have e : (opList src pad s wc).getD j 0 = opQ src pad s j := by
      rw [List.getD_eq_getElem _ _ (by rw [sf_N9a]; exact hj)]
      simp [opList]
    rw [e, sf_N9b_aux1 f src pad s wc j hj hp hz]
  · simp [hj]

/-- **N9c.** -/
theorem sf_N9c (src pad : List ℕ) (s : ℤ) (wc : ℕ) (hp : wc ≤ pad.length) :
    ∀ q ∈ opList src pad s wc, q ∈ src ++ pad := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
  rw [List.mem_range] at hj
  unfold opQ
  split_ifs with c
  · exact List.mem_append_left _ (sf_getD_mem src (by omega))
  · exact List.mem_append_right _ (sf_getD_mem pad (by omega))

/-- **N9d.** -/
theorem sf_N9d (src pad : List ℕ) (s : ℤ) (wc : ℕ) (hp : wc ≤ pad.length) (hnd : (src ++ pad).Nodup) :
    (opList src pad s wc).Nodup := by
  rw [List.nodup_append] at hnd
  obtain ⟨hs, hpd, hdis⟩ := hnd
  unfold opList
  apply List.Nodup.map_on _ List.nodup_range
  intro j hj j' hj' he
  rw [List.mem_range] at hj hj'
  unfold opQ at he
  by_cases c : 0 ≤ (j : ℤ) - s ∧ (j : ℤ) - s < src.length <;>
  by_cases c' : 0 ≤ (j' : ℤ) - s ∧ (j' : ℤ) - s < src.length
  · rw [ite_eq_left c, ite_eq_left c'] at he
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
    have := (hs.getElem_inj_iff).1 he
    omega
  · rw [ite_eq_left c, ite_eq_right c'] at he
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
    exact absurd he (hdis _ (List.getElem_mem _) _ (List.getElem_mem _))
  · rw [ite_eq_right c, ite_eq_left c'] at he
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
    exact absurd he.symm (hdis _ (List.getElem_mem _) _ (List.getElem_mem _))
  · rw [ite_eq_right c, ite_eq_right c'] at he
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
    exact (hpd.getElem_inj_iff).1 he

/-! ## N5: supports of the op lists (length hypotheses are needed: `getD` defaults to qubit `0`) -/

/-- **N5a.** -/
theorem sf_N5a (a b c : List ℕ) (hb : b.length = a.length) (hc : c.length = a.length - 1) :
    ∀ q ∈ sf_qubits (adderOps a b c), q ∈ a ++ b ++ c := by
  have ha : ∀ i, i < a.length → a.getD i 0 ∈ a ++ b ++ c := fun i hi =>
    List.mem_append_left _ (List.mem_append_left _ (sf_getD_mem a hi))
  have hb' : ∀ i, i < a.length → b.getD i 0 ∈ a ++ b ++ c := fun i hi =>
    List.mem_append_left _ (List.mem_append_right _ (sf_getD_mem b (by omega)))
  have hc' : ∀ i, i < a.length - 1 → c.getD i 0 ∈ a ++ b ++ c := fun i hi =>
    List.mem_append_right _ (sf_getD_mem c (by omega))
  intro q hq
  by_cases h0 : a.length = 0
  · simp [adderOps, h0, sf_qubits] at hq
  by_cases h1 : a.length = 1
  · simp [adderOps, h1, sf_qubits, sf_opQubits] at hq
    rcases hq with rfl | rfl
    · simp
    · simpa using hb' 0 (by omega)
  have hw : 2 ≤ a.length := by omega
  rw [sf_N7z a b c hw] at hq
  simp only [sf_qubits, List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_reverse] at hq
  rcases hq with (⟨o, ⟨i, hi, ho⟩, hq⟩ | ⟨o, ho, hq⟩) | ⟨o, ⟨i, hi, ho⟩, hq⟩
  · unfold sf_fwdBlock at ho
    by_cases hi0 : 0 < i <;> simp [hi0] at ho <;> rcases ho with rfl | rfl | rfl | rfl <;>
      simp [sf_opQubits] at hq <;> rcases hq with rfl | rfl | rfl <;>
      first | exact ha _ (by omega) | exact hb' _ (by omega) | exact hc' _ (by omega)
  · unfold sf_topOps at ho
    simp at ho
    rcases ho with rfl | rfl <;>
      simp [sf_opQubits] at hq <;> rcases hq with rfl | rfl | rfl <;>
      first | exact ha _ (by omega) | exact hb' _ (by omega) | exact hc' _ (by omega)
  · unfold sf_bwdBlock at ho
    by_cases hi0 : 0 < i <;> simp [hi0] at ho <;> rcases ho with rfl | rfl | rfl | rfl <;>
      simp [sf_opQubits] at hq <;> rcases hq with rfl | rfl | rfl <;>
      first | exact ha _ (by omega) | exact hb' _ (by omega) | exact hc' _ (by omega)

/-- **N5b.** -/
theorem sf_N5b (l : List ℕ) : sf_qubits (xAll l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : xAll (a :: l) = Op.x a :: xAll l := rfl
    rw [this]
    simp only [sf_qubits, List.flatMap_cons, sf_opQubits] at ih ⊢
    rw [ih]; rfl

/-- **N5c.** -/
theorem sf_N5c (m g : ℕ) (work acc pad car : List ℕ) (x : ℕ × ℤ)
    (hpad : acc.length ≤ pad.length) (hcar : car.length = acc.length - 1) :
    ∀ q ∈ sf_qubits (rowOps m g work acc pad car x), q ∈ work ++ pad ++ acc ++ car := by
  have hA : ∀ q ∈ sf_qubits (adderOps (opList work pad ((x.1 : ℤ) + g - m) acc.length) acc car),
      q ∈ work ++ pad ++ acc ++ car := by
    intro q hq
    have h := sf_N5a (opList work pad ((x.1 : ℤ) + g - m) acc.length) acc car
      (by rw [sf_N9a]) (by rw [sf_N9a]; exact hcar) q hq
    simp only [List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · have := sf_N9c work pad _ acc.length hpad q h
      simp only [List.mem_append] at this
      tauto
    · tauto
    · tauto
  intro q hq
  unfold rowOps at hq
  simp only [] at hq
  split_ifs at hq
  · simp only [sf_qubits, List.flatMap_append, List.mem_append] at hq
    have hX : ∀ q ∈ sf_qubits (xAll acc), q ∈ work ++ pad ++ acc ++ car := by
      intro q hq
      rw [sf_N5b] at hq
      simp [hq]
    rcases hq with (hq | hq) | hq
    · exact hX q (by simpa [sf_qubits] using hq)
    · exact hA q hq
    · exact hX q (by simpa [sf_qubits] using hq)
  · exact hA q hq

/-- **N5d.** -/
theorem sf_N5d (N m g : ℕ) (work dc acc pad car : List ℕ)
    (hpad : acc.length ≤ pad.length) (hcar : car.length = acc.length - 1) :
    ∀ q ∈ sf_qubits (computeOps N m g work dc acc pad car), q ∈ work ++ dc ++ acc ++ pad ++ car := by
  intro q hq
  unfold computeOps at hq
  simp only [sf_qubits, List.flatMap_append, List.mem_append, List.mem_flatMap] at hq
  rcases hq with ⟨o, ho, hq⟩ | ⟨o, ⟨x, hx, ho⟩, hq⟩
  · have h := sf_N5a (opList dc pad (g : ℤ) acc.length) acc car
      (by rw [sf_N9a]) (by rw [sf_N9a]; exact hcar) q (by simp only [sf_qubits, List.mem_flatMap]; exact ⟨o, ho, hq⟩)
    simp only [List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · have := sf_N9c dc pad _ acc.length hpad q h
      simp only [List.mem_append] at this
      tauto
    · tauto
    · tauto
  · have h := sf_N5c m g work acc pad car x hpad hcar q
      (by simp only [sf_qubits, List.mem_flatMap]; exact ⟨o, ho, hq⟩)
    simp only [List.mem_append] at h ⊢
    tauto

/-! ## N10-N11: adder with a shifted operand; complement -/

/-- **N10.** Value-level effect of `acc += (src·2^s mod 2^wc)`. From N9a-d (nodup of `a ++ acc ++ car`),
N7d, N8a/b and `Nat.eq_of_testBit_eq`. -/
theorem sf_N10 (src pad acc car : List ℕ) (s : ℤ) (wc : ℕ) (f : ℕ → Bool)
    (hwc : 3 ≤ wc) (hacc : acc.length = wc) (hpad : pad.length = wc) (hcar : car.length = wc - 1)
    (hnd : (src ++ pad ++ acc ++ car).Nodup)
    (hpz : ∀ q ∈ pad, f q = false) (hcz : ∀ q ∈ car, f q = false) :
    sf_val (sf_runF (adderOps (opList src pad s wc) acc car) f) acc
        = (sf_shiftNat (sf_val f src) s % 2 ^ wc + sf_val f acc) % 2 ^ wc ∧
    (∀ q, q ∉ acc → sf_runF (adderOps (opList src pad s wc) acc car) f q = f q) := by
  have hpad' : wc ≤ pad.length := by omega
  have hnd' := hnd
  simp only [List.nodup_append, List.mem_append] at hnd'
  obtain ⟨⟨⟨hsn, hpn, hsp⟩, hacn, hspa⟩, hcn, hspac⟩ := hnd'
  have hsp' : (src ++ pad).Nodup := by
    rw [List.nodup_append]; exact ⟨hsn, hpn, hsp⟩
  have ha := sf_N9a src pad s wc
  have hsub := sf_N9c src pad s wc hpad'
  have hanod := sf_N9d src pad s wc hpad' hsp'
  have hsub' : ∀ q ∈ opList src pad s wc, q ∈ src ∨ q ∈ pad := fun q hq => by
    simpa [List.mem_append] using hsub q hq
  have hnd2 : (opList src pad s wc ++ acc ++ car).Nodup := by
    simp only [List.nodup_append, List.mem_append]
    refine ⟨⟨hanod, hacn, ?_⟩, hcn, ?_⟩
    · intro x hx y hy; exact hspa x (hsub' x hx) y hy
    · intro x hx y hy
      rcases hx with hx | hx
      · exact hspac x (Or.inl (hsub' x hx)) y hy
      · exact hspac x (Or.inr hx) y hy
  have h7 := sf_N7d (opList src pad s wc) acc car f (by omega) (by omega) (by omega) hnd2 hcz
  have hval := sf_N9b f src pad s wc hpad' hpz
  refine ⟨?_, h7.2⟩
  rw [← hval]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [sf_N8b, Nat.testBit_mod_two_pow]
  by_cases hi : i < wc
  · have := h7.1 i (by omega)
    simp [hi, hacc] at this ⊢
    rw [this]
  · simp [hi, hacc]

/-- **N11a.** -/
theorem sf_N11a (l : List ℕ) (hnd : l.Nodup) (f : ℕ → Bool) (q : ℕ) :
    sf_runF (xAll l) f q = if q ∈ l then !f q else f q := by
  induction l generalizing f with
  | nil => simp [xAll, sf_runF]
  | cons x l ih =>
    have hx : x ∉ l := (List.nodup_cons.1 hnd).1
    have hl : l.Nodup := (List.nodup_cons.1 hnd).2
    have e : sf_runF (xAll (x :: l)) f = sf_runF (xAll l) (Function.update f x (!f x)) := by
      simp [xAll, sf_runF, sf_stepF]
    rw [e, ih hl]
    by_cases hq : q = x
    · subst hq
      simp [hx]
    · by_cases hql : q ∈ l
      · simp [hql, Function.update_of_ne hq]
      · simp [hql, hq]

/-- **N11b (complement of the value).** -/
theorem sf_N11b_aux (l : List ℕ) (f : ℕ → Bool) :
    sf_val (fun q => !f q) l = 2 ^ l.length - 1 - sf_val f l := by
  induction l with
  | nil => simp [sf_val]
  | cons q l ih =>
    have h1 := sf_N8a f l
    simp only [sf_val, List.length_cons, pow_succ, ih]
    cases f q <;> simp <;> omega

theorem sf_N11b (l : List ℕ) (hnd : l.Nodup) (f : ℕ → Bool) :
    sf_val (sf_runF (xAll l) f) l = 2 ^ l.length - 1 - sf_val f l := by
  rw [← sf_N11b_aux]
  apply sf_N8d
  intro q hq
  rw [sf_N11a l hnd f q, ite_eq_left hq]

/-! ## N13-N14: pure arithmetic -/

/-- **N13a.** -/
theorem sf_N13a (t i g m : ℕ) : sf_shiftNat t ((i : ℤ) + g - m) = t * 2 ^ (i + g) / 2 ^ m := by
  unfold sf_shiftNat
  by_cases h : m ≤ i + g
  · have h0 : (0 : ℤ) ≤ (i : ℤ) + g - m := by omega
    rw [ite_eq_left h0]
    have h1 : ((i : ℤ) + g - m).toNat = i + g - m := by omega
    rw [h1]
    have : t * 2 ^ (i + g) = t * 2 ^ (i + g - m) * 2 ^ m := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    rw [this, Nat.mul_div_cancel _ (by positivity)]
  · have h0 : ¬ (0 : ℤ) ≤ (i : ℤ) + g - m := by omega
    rw [ite_eq_right h0]
    have h1 : (-((i : ℤ) + g - m)).toNat = m - (i + g) := by omega
    rw [h1]
    have : (2 : ℕ) ^ m = 2 ^ (i + g) * 2 ^ (m - (i + g)) := by
      rw [← pow_add]; congr 1; omega
    rw [this, mul_comm t, Nat.mul_div_mul_left _ _ (by positivity)]

/-- **N13b (sign bit of a two's-complement residue).** -/
theorem sf_N13b (v w : ℕ) (x : ℤ) (hw : 1 ≤ w) (hv : v < 2 ^ w)
    (hx1 : -(2 : ℤ) ^ (w - 1) < x) (hx2 : x < (2 : ℤ) ^ (w - 1)) (hmod : (v : ℤ) ≡ x [ZMOD 2 ^ w]) :
    v.testBit (w - 1) = decide (x < 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hx1 hx2 ⊢
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hp : (0 : ℤ) < 2 ^ k := by positivity
  have h2 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h2' : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  rw [h2] at hmod
  rw [h2'] at hv
  have hpn : 0 < 2 ^ k := by positivity
  have hPn : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
  have hmod' : (v : ℤ) % (2 * 2 ^ k) = x % (2 * 2 ^ k) := hmod
  have hvz : (v : ℤ) < 2 * 2 ^ k := by
    have : (v : ℤ) < ((2 * 2 ^ k : ℕ) : ℤ) := by exact_mod_cast hv
    push_cast at this; exact this
  rw [Int.emod_eq_of_lt (by positivity) hvz] at hmod'
  by_cases hx : x < 0
  · have h5 : x % (2 * 2 ^ k) = x + 2 * 2 ^ k := by
      have := Int.add_mul_emod_self_left x (2 * 2 ^ k) 1
      rw [mul_one] at this
      rw [← this, Int.emod_eq_of_lt (by omega) (by omega)]
    have h3 : 2 ^ k ≤ v := by
      have : (2 : ℤ) ^ k ≤ v := by omega
      have h6 : ((2 ^ k : ℕ) : ℤ) ≤ v := by rw [hPn]; exact this
      exact_mod_cast h6
    have h4 : v / 2 ^ k = 1 := by
      apply le_antisymm
      · have : v / 2 ^ k < 2 := by rw [Nat.div_lt_iff_lt_mul hpn]; omega
        omega
      · exact (Nat.le_div_iff_mul_le hpn).2 (by omega)
    simp [h4, hx]
  · have h5 : x % (2 * 2 ^ k) = x := Int.emod_eq_of_lt (by omega) (by omega)
    have h4 : v / 2 ^ k = 0 := by
      apply Nat.div_eq_of_lt
      have : (v : ℤ) < ((2 ^ k : ℕ) : ℤ) := by rw [hPn]; omega
      exact_mod_cast this
    simp [h4, hx]

/-- **N14a (NAF position sum; `n` generalised in the induction, strong induction on `k`).
Case split as `Budget.length_nafFrom_le`; for `k ≡ 3 mod 4` use `(k+1)/2 ≤ 2^(n-1)`. -/
theorem sf_N14a_aux (k : ℕ) : ∀ (n j : ℕ), k ≤ 2 ^ n →
    ((nafFrom j k).map fun x => (2 : ℕ) ^ x.1).sum + 2 ^ j ≤ 2 ^ j * 2 ^ (n + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n j hk
    have hj : 0 < 2 ^ j := by positivity
    by_cases h0 : k = 0
    · subst h0
      rw [nafFrom]; simp
      have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      omega
    rcases n with _ | m
    · have hk1 : k = 1 := by simp at hk; omega
      subst hk1
      rw [nafFrom]; simp [nafFrom]
      omega
    have hp : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [hp] at hk
    have hP : 0 < 2 ^ m := by positivity
    by_cases h2 : k % 2 = 1
    · by_cases h4 : k % 4 = 1
      · have e : nafFrom j k = (j, 1) :: nafFrom (j + 1) (k / 2) := by rw [nafFrom]; simp [h0, h2, h4]
        rw [e]
        have := ih (k / 2) (by omega) m (j + 1) (by omega)
        simp only [List.map_cons, List.sum_cons] at this ⊢
        rw [pow_succ, pow_succ] at *
        have e2 : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := hp
        nlinarith
      · have e : nafFrom j k = (j, -1) :: nafFrom (j + 1) ((k + 1) / 2) := by rw [nafFrom]; simp [h0, h2, h4]
        rw [e]
        have := ih ((k + 1) / 2) (by omega) m (j + 1) (by omega)
        simp only [List.map_cons, List.sum_cons] at this ⊢
        rw [pow_succ, pow_succ] at *
        have e2 : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := hp
        nlinarith
    · have e : nafFrom j k = nafFrom (j + 1) (k / 2) := by rw [nafFrom]; simp [h0, h2]
      rw [e]
      have := ih (k / 2) (by omega) m (j + 1) (by omega)
      rw [pow_succ, pow_succ] at *
      have e2 : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := hp
      nlinarith

theorem sf_N14a : ∀ (n j k : ℕ), k ≤ 2 ^ n →
    ((nafFrom j k).map fun x => (2 : ℕ) ^ x.1).sum ≤ 2 ^ j * (2 ^ (n + 1) - 1) := by
  intro n j k hk
  have := sf_N14a_aux k n j hk
  have h2 : 2 ^ j * (2 ^ (n + 1) - 1) = 2 ^ j * 2 ^ (n + 1) - 2 ^ j := by
    rw [Nat.mul_sub_one]
  omega

/-- **N14b.** -/
theorem sf_N14b (t m a : ℕ) (ht : t < 2 ^ m) : t * 2 ^ a / 2 ^ m < 2 ^ a := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm (2 ^ a)]
  exact Nat.mul_lt_mul_of_pos_right ht (by positivity)

/-- **N14c (digit-weighted sum, abstract).** -/
theorem sf_N14c (xs : List (ℕ × ℤ)) (hxs : ∀ x ∈ xs, x.2 = 1 ∨ x.2 = -1) (v : ℕ × ℤ → ℕ) :
    |(xs.map fun x => x.2 * ((v x : ℕ) : ℤ)).sum| ≤ (((xs.map v).sum : ℕ) : ℤ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.cast_add]
    have hx := hxs x (List.mem_cons_self ..)
    refine (abs_add_le _ _).trans ?_
    rcases hx with h | h
    · rw [h]; simp only [one_mul, Nat.abs_cast]; linarith
    · rw [h]; simp only [neg_mul, one_mul, abs_neg, Nat.abs_cast]; linarith

/-- **N14c'.** `|B_g(t)| ≤ 2^g (2^(n+1) - 1)`; from N14a (`j = 0`), N14b (`a = i + g`), N14c, `digit_of_mem_naf`. -/
theorem sf_N14c' (N n m g t : ℕ) (hN : N ≤ 2 ^ n) (ht : t < 2 ^ m) :
    |U4.Bg N m g t| ≤ (2 : ℤ) ^ g * (2 ^ (n + 1) - 1) := by
  have h1 := sf_N14c (naf N) (fun x hx => digit_of_mem_naf hx)
    (fun x => t * 2 ^ (x.1 + g) / 2 ^ m)
  have h2 : ((naf N).map fun x => t * 2 ^ (x.1 + g) / 2 ^ m).sum ≤
      ((naf N).map fun x => 2 ^ g * 2 ^ x.1).sum := by
    apply List.sum_le_sum
    intro x _
    have := sf_N14b t m (x.1 + g) ht
    rw [mul_comm (2 ^ g)]
    rw [pow_add] at this ⊢
    exact this.le
  have h3 : ((naf N).map fun x => 2 ^ g * 2 ^ x.1).sum = 2 ^ g * ((naf N).map fun x => 2 ^ x.1).sum := by
    rw [List.sum_map_mul_left]
  have h4 := sf_N14a n 0 N hN
  simp only [pow_zero, one_mul] at h4
  have h5 : ((naf N).map fun x => 2 ^ x.1).sum ≤ 2 ^ (n + 1) - 1 := h4
  have h6 : (2 : ℕ) ^ g * ((naf N).map fun x => 2 ^ x.1).sum ≤ 2 ^ g * (2 ^ (n + 1) - 1) :=
    Nat.mul_le_mul_left _ h5
  have h7 : (1 : ℕ) ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  have h8 : (((2 : ℕ) ^ g * (2 ^ (n + 1) - 1) : ℕ) : ℤ) = (2 : ℤ) ^ g * (2 ^ (n + 1) - 1) := by
    push_cast [Nat.cast_sub h7]; ring
  have h9 : ((((naf N).map fun x => t * 2 ^ (x.1 + g) / 2 ^ m).sum : ℕ) : ℤ) ≤ (2 : ℤ) ^ g * (2 ^ (n + 1) - 1) := by
    rw [← h8]
    exact_mod_cast h2.trans (h3 ▸ h6)
  unfold U4.Bg
  refine h1.trans ?_
  have : (((naf N).map fun x => t * 2 ^ (x.1 + g) / 2 ^ m).sum : ℕ) = (((naf N).map fun x => t * 2 ^ (x.1 + g) / 2 ^ m).sum : ℕ) := rfl
  exact_mod_cast h9

/-- **N14d.** -/
theorem sf_N14d (N n m g dc t : ℕ) (hN : N ≤ 2 ^ n) (hdc : dc < 2 ^ (n + 1)) (ht : t < 2 ^ m) :
    -(2 : ℤ) ^ (n + g + 1) < (dc : ℤ) * 2 ^ g - U4.Bg N m g t ∧
    (dc : ℤ) * 2 ^ g - U4.Bg N m g t < (2 : ℤ) ^ (n + g + 2) := by
  have h := sf_N14c' N n m g t hN ht
  rw [abs_le] at h
  have hP : (0 : ℤ) < 2 ^ g := by positivity
  have hQ : (2 : ℤ) ^ (n + g + 1) = 2 ^ g * 2 ^ (n + 1) := by ring
  have hQ2 : (2 : ℤ) ^ (n + g + 2) = 2 * (2 ^ g * 2 ^ (n + 1)) := by ring
  have hdc' : (dc : ℤ) ≤ 2 ^ (n + 1) - 1 := by
    have : (dc : ℤ) < 2 ^ (n + 1) := by exact_mod_cast hdc
    omega
  have hdc0 : (0 : ℤ) ≤ dc := by positivity
  have h1 : (dc : ℤ) * 2 ^ g ≤ (2 ^ (n + 1) - 1) * 2 ^ g := mul_le_mul_of_nonneg_right hdc' hP.le
  have h2 : (0 : ℤ) ≤ (dc : ℤ) * 2 ^ g := by positivity
  rw [hQ, hQ2]
  constructor <;> nlinarith [h.1, h.2]

/-! ## N12: one NAF row -/

/-- **N12.** `d = 1`: `X^⊗; add; X^⊗` (N11a/b, N10, N13a); `d = -1`: N10 directly. -/
theorem sf_N12_modcast (y wc : ℕ) : ((y % 2 ^ wc : ℕ) : ℤ) ≡ (y : ℤ) [ZMOD 2 ^ wc] := by
  have := Int.mod_modEq (y : ℤ) ((2 : ℤ) ^ wc)
  push_cast
  exact this

theorem sf_N12_sub (M v : ℕ) (h : v < M) : ((M - 1 - v : ℕ) : ℤ) = (M : ℤ) - 1 - v := by omega

theorem sf_N12 (m g wc : ℕ) (work acc pad car : List ℕ) (x : ℕ × ℤ) (f : ℕ → Bool)
    (hx : x.2 = 1 ∨ x.2 = -1) (hwc : 3 ≤ wc) (hacc : acc.length = wc) (hpad : pad.length = wc)
    (hcar : car.length = wc - 1) (hnd : (work ++ pad ++ acc ++ car).Nodup)
    (hpz : ∀ q ∈ pad, f q = false) (hcz : ∀ q ∈ car, f q = false) :
    (∀ q, q ∉ acc → sf_runF (rowOps m g work acc pad car x) f q = f q) ∧
    ((sf_val (sf_runF (rowOps m g work acc pad car x) f) acc : ℤ) ≡
      (sf_val f acc : ℤ) - x.2 * ((sf_val f work * 2 ^ (x.1 + g) / 2 ^ m : ℕ) : ℤ) [ZMOD 2 ^ wc]) := by
  subst hacc
  have hnd' := hnd
  simp only [List.nodup_append, List.mem_append] at hnd'
  obtain ⟨⟨⟨⟨hwn, hpn, hwp⟩, hacn, hwpa⟩, hcn, hwpac⟩⟩ := (⟨hnd'⟩ : Nonempty _)
  have hwa : ∀ q ∈ work, q ∉ acc := fun q hq hq' => hwpa q (Or.inl hq) q hq' rfl
  have hpa : ∀ q ∈ pad, q ∉ acc := fun q hq hq' => hwpa q (Or.inr hq) q hq' rfl
  have hca : ∀ q ∈ car, q ∉ acc := fun q hq hq' => hwpac q (Or.inr hq') q hq rfl
  set W := acc.length with hW
  set e : ℕ := sf_val f work * 2 ^ (x.1 + g) / 2 ^ m with he
  have hshift : sf_shiftNat (sf_val f work) ((x.1 : ℤ) + g - m) = e := sf_N13a _ _ _ _
  set A := adderOps (opList work pad ((x.1 : ℤ) + g - m) W) acc car with hA
  have P : ∀ f₀ : ℕ → Bool, (∀ q ∈ pad, f₀ q = false) → (∀ q ∈ car, f₀ q = false) →
      sf_val f₀ work = sf_val f work →
      sf_val (sf_runF A f₀) acc = (e % 2 ^ W + sf_val f₀ acc) % 2 ^ W ∧
        ∀ q, q ∉ acc → sf_runF A f₀ q = f₀ q := by
    intro f₀ h1 h2 h3
    have := sf_N10 work pad acc car ((x.1 : ℤ) + g - m) W f₀ hwc rfl hpad hcar hnd h1 h2
    rw [h3, hshift] at this
    exact this
  have hev : (((e % 2 ^ W : ℕ)) : ℤ) ≡ (e : ℤ) [ZMOD 2 ^ W] := sf_N12_modcast e W
  have hx0 : sf_val f acc < 2 ^ W := sf_N8a f acc
  rcases hx with hx | hx
  · -- d = 1
    have hrow : rowOps m g work acc pad car x = xAll acc ++ A ++ xAll acc := by
      unfold rowOps
      dsimp only
      rw [ite_eq_left (by rw [hx]; norm_num)]
    rw [hrow, sf_N3a, sf_N3a]
    set f₁ := sf_runF (xAll acc) f with hf₁
    have hf₁q : ∀ q, q ∉ acc → f₁ q = f q := by
      intro q hq
      rw [hf₁, sf_N11a acc hacn f q, ite_eq_right hq]
    have hf₁v : sf_val f₁ acc = 2 ^ W - 1 - sf_val f acc := sf_N11b acc hacn f
    have hf₁w : sf_val f₁ work = sf_val f work :=
      sf_N8d _ _ _ (fun q hq => hf₁q q (hwa q hq))
    obtain ⟨P1, P2⟩ := P f₁ (fun q hq => by rw [hf₁q q (hpa q hq)]; exact hpz q hq)
      (fun q hq => by rw [hf₁q q (hca q hq)]; exact hcz q hq) hf₁w
    set f₂ := sf_runF A f₁ with hf₂
    have hf₂q : ∀ q, q ∉ acc → sf_runF (xAll acc) f₂ q = f q := by
      intro q hq
      rw [sf_N11a acc hacn f₂ q, ite_eq_right hq, P2 q hq, hf₁q q hq]
    have hy : sf_val f₂ acc < 2 ^ W := by rw [P1]; exact Nat.mod_lt _ (by positivity)
    have hfin : sf_val (sf_runF (xAll acc) f₂) acc = 2 ^ W - 1 - sf_val f₂ acc := sf_N11b acc hacn f₂
    refine ⟨hf₂q, ?_⟩
    rw [hfin]
    have hyc : ((sf_val f₂ acc : ℕ) : ℤ) ≡ ((e % 2 ^ W + (2 ^ W - 1 - sf_val f acc) : ℕ) : ℤ) [ZMOD 2 ^ W] := by
      rw [P1, hf₁v]
      exact (sf_N12_modcast _ W)
    have hcast1 : ((2 ^ W - 1 - sf_val f acc : ℕ) : ℤ) = 2 ^ W - 1 - (sf_val f acc : ℤ) := by
      have := sf_N12_sub (2 ^ W) _ hx0
      push_cast at this
      exact this
    have hcast2 : ((2 ^ W - 1 - sf_val f₂ acc : ℕ) : ℤ) = 2 ^ W - 1 - (sf_val f₂ acc : ℤ) := by
      have := sf_N12_sub (2 ^ W) _ hy
      push_cast at this
      exact this
    rw [hcast2]
    push_cast at hyc
    rw [hcast1] at hyc
    have hy2 : (sf_val f₂ acc : ℤ) ≡ (e : ℤ) + (2 ^ W - 1 - (sf_val f acc : ℤ)) [ZMOD 2 ^ W] :=
      hyc.trans (Int.ModEq.add hev (Int.ModEq.refl _))
    have h3 := Int.ModEq.sub (Int.ModEq.refl ((2 : ℤ) ^ W - 1)) hy2
    refine h3.trans ?_
    rw [hx]
    exact congrArg (· % (2 : ℤ) ^ W) (by ring)
  · -- d = -1
    have hrow : rowOps m g work acc pad car x = A := by
      unfold rowOps
      dsimp only
      rw [ite_eq_right (by rw [hx]; norm_num)]
    rw [hrow]
    obtain ⟨P1, P2⟩ := P f hpz hcz rfl
    refine ⟨P2, ?_⟩
    rw [P1]
    have h1 := sf_N12_modcast (e % 2 ^ W + sf_val f acc) W
    have h2 : ((e % 2 ^ W + sf_val f acc : ℕ) : ℤ) ≡ (e : ℤ) + (sf_val f acc : ℤ) [ZMOD 2 ^ W] := by
      push_cast
      exact Int.ModEq.add hev (Int.ModEq.refl _)
    refine (h1.trans h2).trans ?_
    rw [hx]
    exact congrArg (· % (2 : ℤ) ^ W) (by ring)

/-! ## N15: the compute list -/

/-- **N15a (rows over a NAF prefix list).** Induction on `xs` generalizing `f` (N12, N3a, N8d, frame). -/
theorem sf_N15a (m g wc : ℕ) (work acc pad car : List ℕ) (xs : List (ℕ × ℤ))
    (hxs : ∀ x ∈ xs, x.2 = 1 ∨ x.2 = -1) (f : ℕ → Bool)
    (hwc : 3 ≤ wc) (hacc : acc.length = wc) (hpad : pad.length = wc) (hcar : car.length = wc - 1)
    (hnd : (work ++ pad ++ acc ++ car).Nodup)
    (hpz : ∀ q ∈ pad, f q = false) (hcz : ∀ q ∈ car, f q = false) :
    (∀ q, q ∉ acc → sf_runF (xs.flatMap (rowOps m g work acc pad car)) f q = f q) ∧
    ((sf_val (sf_runF (xs.flatMap (rowOps m g work acc pad car)) f) acc : ℤ) ≡
      (sf_val f acc : ℤ) -
        (xs.map fun x => x.2 * ((sf_val f work * 2 ^ (x.1 + g) / 2 ^ m : ℕ) : ℤ)).sum [ZMOD 2 ^ wc]) := by
  induction xs generalizing f with
  | nil =>
    simp only [List.flatMap_nil, List.map_nil, List.sum_nil, sub_zero]
    exact ⟨fun q _ => rfl, Int.ModEq.refl _⟩
  | cons x xs ih =>
    have hnd' := hnd
    simp only [List.nodup_append, List.mem_append] at hnd'
    obtain ⟨⟨⟨⟨hwn, hpn, hwp⟩, hacn, hwpa⟩, hcn, hwpac⟩⟩ := (⟨hnd'⟩ : Nonempty _)
    have hwa : ∀ q ∈ work, q ∉ acc := fun q hq hq' => hwpa q (Or.inl hq) q hq' rfl
    have hpa : ∀ q ∈ pad, q ∉ acc := fun q hq hq' => hwpa q (Or.inr hq) q hq' rfl
    have hca : ∀ q ∈ car, q ∉ acc := fun q hq hq' => hwpac q (Or.inr hq') q hq rfl
    have hx : x.2 = 1 ∨ x.2 = -1 := hxs x (List.mem_cons_self)
    have hxs' : ∀ y ∈ xs, y.2 = 1 ∨ y.2 = -1 := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    obtain ⟨N1, N2⟩ := sf_N12 m g wc work acc pad car x f hx hwc hacc hpad hcar hnd hpz hcz
    set f₁ := sf_runF (rowOps m g work acc pad car x) f with hf₁
    have hw1 : sf_val f₁ work = sf_val f work := sf_N8d _ _ _ (fun q hq => N1 q (hwa q hq))
    obtain ⟨I1, I2⟩ := ih hxs' f₁ (fun q hq => by rw [N1 q (hpa q hq)]; exact hpz q hq)
      (fun q hq => by rw [N1 q (hca q hq)]; exact hcz q hq)
    rw [hw1] at I2
    rw [List.flatMap_cons, sf_N3a]
    refine ⟨fun q hq => by rw [I1 q hq, N1 q hq], ?_⟩
    rw [List.map_cons, List.sum_cons]
    refine I2.trans ?_
    have := Int.ModEq.sub_right
      ((xs.map fun x => x.2 * ((sf_val f work * 2 ^ (x.1 + g) / 2 ^ m : ℕ) : ℤ)).sum) N2
    refine this.trans ?_
    exact congrArg (· % (2 : ℤ) ^ wc) (by ring)

/-- **N15b (compute invariant).** First adder: N10 with `src = dc`, `s = g`, `acc` zero, `sf_shiftNat v g = v * 2^g`;
then N15a on `naf N` (`digit_of_mem_naf`); `U4.Bg` is exactly the signed sum. -/
theorem sf_computeOps_split (N m g : ℕ) (work dc acc pad car : List ℕ) :
    computeOps N m g work dc acc pad car =
      adderOps (opList dc pad (g : ℤ) acc.length) acc car ++ (naf N).flatMap (rowOps m g work acc pad car) := rfl

theorem sf_N15b_modcast (y wc : ℕ) : ((y % 2 ^ wc : ℕ) : ℤ) ≡ (y : ℤ) [ZMOD 2 ^ wc] := by
  have := Int.mod_modEq (y : ℤ) ((2 : ℤ) ^ wc)
  push_cast
  exact this

theorem sf_N15b (N m g wc : ℕ) (work dc acc pad car : List ℕ) (f : ℕ → Bool)
    (hwc : 3 ≤ wc) (hacc : acc.length = wc) (hpad : pad.length = wc) (hcar : car.length = wc - 1)
    (hnd : (work ++ dc ++ acc ++ pad ++ car).Nodup)
    (haz : sf_val f acc = 0) (hpz : ∀ q ∈ pad, f q = false) (hcz : ∀ q ∈ car, f q = false) :
    (∀ q, q ∉ acc → sf_runF (computeOps N m g work dc acc pad car) f q = f q) ∧
    ((sf_val (sf_runF (computeOps N m g work dc acc pad car) f) acc : ℤ) ≡
      (sf_val f dc : ℤ) * 2 ^ g - U4.Bg N m g (sf_val f work) [ZMOD 2 ^ wc]) := by
  subst hacc
  have hnd' := hnd
  simp only [List.nodup_append, List.mem_append] at hnd'
  obtain ⟨⟨⟨⟨⟨hWn, hDn, hWD⟩, hAn, hWDA⟩, hPn, hWDAP⟩, hCn, hWDAPC⟩⟩ := (⟨hnd'⟩ : Nonempty _)
  have dWA : ∀ q ∈ work, q ∉ acc := fun q hq hq' => hWDA q (Or.inl hq) q hq' rfl
  have dDA : ∀ q ∈ dc, q ∉ acc := fun q hq hq' => hWDA q (Or.inr hq) q hq' rfl
  have dWP : ∀ q ∈ work, q ∉ pad := fun q hq hq' => hWDAP q (Or.inl (Or.inl hq)) q hq' rfl
  have dDP : ∀ q ∈ dc, q ∉ pad := fun q hq hq' => hWDAP q (Or.inl (Or.inr hq)) q hq' rfl
  have dAP : ∀ q ∈ acc, q ∉ pad := fun q hq hq' => hWDAP q (Or.inr hq) q hq' rfl
  have dWC : ∀ q ∈ work, q ∉ car := fun q hq hq' => hWDAPC q (Or.inl (Or.inl (Or.inl hq))) q hq' rfl
  have dDC : ∀ q ∈ dc, q ∉ car := fun q hq hq' => hWDAPC q (Or.inl (Or.inl (Or.inr hq))) q hq' rfl
  have dAC : ∀ q ∈ acc, q ∉ car := fun q hq hq' => hWDAPC q (Or.inl (Or.inr hq)) q hq' rfl
  have dPC : ∀ q ∈ pad, q ∉ car := fun q hq hq' => hWDAPC q (Or.inr hq) q hq' rfl
  have hnd4 : (work ++ pad ++ acc ++ car).Nodup := by
    simp only [List.nodup_append, List.mem_append]
    refine ⟨⟨⟨hWn, hPn, ?_⟩, hAn, ?_⟩, hCn, ?_⟩
    · intro a ha b hb hab; subst hab; exact dWP a ha hb
    · intro a ha b hb hab; subst hab
      rcases ha with ha | ha
      · exact dWA a ha hb
      · exact dAP a hb ha
    · intro a ha b hb hab; subst hab
      rcases ha with (ha | ha) | ha
      · exact dWC a ha hb
      · exact dPC a ha hb
      · exact dAC a ha hb
  have hnd4' : (dc ++ pad ++ acc ++ car).Nodup := by
    simp only [List.nodup_append, List.mem_append]
    refine ⟨⟨⟨hDn, hPn, ?_⟩, hAn, ?_⟩, hCn, ?_⟩
    · intro a ha b hb hab; subst hab; exact dDP a ha hb
    · intro a ha b hb hab; subst hab
      rcases ha with ha | ha
      · exact dDA a ha hb
      · exact dAP a hb ha
    · intro a ha b hb hab; subst hab
      rcases ha with (ha | ha) | ha
      · exact dDC a ha hb
      · exact dPC a ha hb
      · exact dAC a ha hb
  have hwa := dWA
  have hpa : ∀ q ∈ pad, q ∉ acc := fun q hq hq' => dAP q hq' hq
  have hca : ∀ q ∈ car, q ∉ acc := fun q hq hq' => dAC q hq' hq
  have hpad' : acc.length ≤ pad.length := by omega
  have hcar' : car.length = acc.length - 1 := hcar
  have hz : ∀ q ∈ acc, f q = false := sf_N8f f acc haz
  have hc1 := sf_computeOps_split N m g work dc acc pad car
  rw [hc1, sf_N3a]
  obtain ⟨N1, N2⟩ := sf_N10 dc pad acc car (g : ℤ) acc.length f hwc rfl hpad hcar hnd4' hpz hcz
  set f₁ := sf_runF (adderOps (opList dc pad (g : ℤ) acc.length) acc car) f with hf₁
  have hw1 : sf_val f₁ work = sf_val f work := sf_N8d _ _ _ (fun q hq => N2 q (hwa q hq))
  have hv1 : sf_val f₁ acc = sf_val f dc * 2 ^ g % 2 ^ acc.length := by
    rw [N1, haz]
    simp [sf_shiftNat]
  obtain ⟨R1, R2⟩ := sf_N15a m g acc.length work acc pad car (naf N)
    (fun x hx => digit_of_mem_naf hx) f₁ hwc rfl hpad hcar hnd4
    (fun q hq => by rw [N2 q (hpa q hq)]; exact hpz q hq)
    (fun q hq => by rw [N2 q (hca q hq)]; exact hcz q hq)
  rw [hw1] at R2
  refine ⟨fun q hq => by rw [R1 q hq, N2 q hq], ?_⟩
  have hB : U4.Bg N m g (sf_val f work) =
      ((naf N).map fun x => x.2 * ((sf_val f work * 2 ^ (x.1 + g) / 2 ^ m : ℕ) : ℤ)).sum := rfl
  rw [hB]
  refine R2.trans ?_
  rw [hv1]
  have h1 := sf_N15b_modcast (sf_val f dc * 2 ^ g) acc.length
  have h2 : (((sf_val f dc * 2 ^ g % 2 ^ acc.length : ℕ)) : ℤ) ≡ (sf_val f dc : ℤ) * 2 ^ g [ZMOD 2 ^ acc.length] := by
    refine h1.trans ?_
    push_cast
    exact Int.ModEq.refl _
  exact Int.ModEq.sub_right _ h2

/-! ## N16: the sign bit is the predicate -/

/-- **N16.** From N13b with `x = dc 2^g - B_g`, bounded by N14d (`wc - 1 ≥ n + g + 2`). -/
theorem sf_N16 (N n m g wc dc t v : ℕ) (hN : N < 2 ^ n) (hdc : dc < 2 ^ (n + 1)) (ht : t < 2 ^ m)
    (hwc : n + g + 3 ≤ wc) (hv : v < 2 ^ wc)
    (hmod : (v : ℤ) ≡ (dc : ℤ) * 2 ^ g - U4.Bg N m g t [ZMOD 2 ^ wc]) :
    v.testBit (wc - 1) = U4.u4Pred N m g dc t := by
  have hd := sf_N14d N n m g dc t hN.le hdc ht
  have hle : (2 : ℤ) ^ (n + g + 2) ≤ 2 ^ (wc - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hle2 : (2 : ℤ) ^ (n + g + 1) ≤ 2 ^ (n + g + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have := sf_N13b v wc ((dc : ℤ) * 2 ^ g - U4.Bg N m g t) (by omega) hv
    (by linarith [hd.1]) (by linarith [hd.2]) hmod
  rw [this]
  unfold U4.u4Pred
  simp [sub_neg]

/-! ## N17: assembly at the gate level -/

/-- **N17.** From N4 (`ops := computeOps ..`, `c := acc.getD (|acc|-1) 0`, `flag ∉ sf_qubits` by N5d, `c ∈ acc` by
`sf_getD_mem`), N15b (hyps: `haz`, bit-zero), N8a/b, N16. -/
theorem sf_N17 (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    (N n m g : ℕ) (work dc acc pad car : List ℕ) (flag : ℕ) (b : qs.Basis)
    (hN : N < 2 ^ n) (hwork : work.length = m) (hdc : dc.length = n + 1) (hacc : n + g + 3 ≤ acc.length)
    (hpad : pad.length = acc.length) (hcar : car.length = acc.length - 1)
    (hnd : (work ++ dc ++ acc ++ pad ++ car).Nodup)
    (hflag : flag ∉ work ++ dc ++ acc ++ pad ++ car)
    (haz : sf_val (sf_view b) acc = 0) (hpz : ∀ q ∈ pad, sf_view b q = false)
    (hcz : ∀ q ∈ car, sf_view b q = false) :
    ∃ b' : qs.Basis,
      qs.eval (u4Gate N m g work dc acc pad car flag) (qs.ket b) = qs.ket b' ∧
      sf_view b' = Function.update (sf_view b) flag
        (xor (sf_view b flag) (U4.u4Pred N m g (sf_val (sf_view b) dc) (sf_val (sf_view b) work))) := by
  have hflag' : flag ∉ sf_qubits (computeOps N m g work dc acc pad car) := fun h =>
    hflag (sf_N5d N m g work dc acc pad car (by omega) hcar flag h)
  have hlen : 0 < acc.length := by omega
  have hcmem : acc.getD (acc.length - 1) 0 ∈ acc := sf_getD_mem acc (by omega)
  have hcf : acc.getD (acc.length - 1) 0 ≠ flag := by
    intro h
    apply hflag
    rw [← h]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr hcmem))
  obtain ⟨b', hb1, hb2⟩ := sf_N4 qs (computeOps N m g work dc acc pad car) (acc.getD (acc.length - 1) 0) flag
    hflag' hcf b
  refine ⟨b', hb1, ?_⟩
  rw [hb2]
  have hF := sf_N15b N m g acc.length work dc acc pad car (sf_view b) (by omega) rfl hpad hcar hnd haz hpz hcz
  have hdcv : sf_val (sf_view b) dc < 2 ^ (n + 1) := by
    have := sf_N8a (sf_view b) dc; rwa [hdc] at this
  have htv : sf_val (sf_view b) work < 2 ^ m := by
    have := sf_N8a (sf_view b) work; rwa [hwork] at this
  have hvl : sf_val (sf_runF (computeOps N m g work dc acc pad car) (sf_view b)) acc < 2 ^ acc.length :=
    sf_N8a _ acc
  have h16 := sf_N16 N n m g acc.length _ _ _ hN hdcv htv hacc hvl hF.2
  have h8 := sf_N8b (sf_runF (computeOps N m g work dc acc pad car) (sf_view b)) acc (acc.length - 1)
  rw [h16] at h8
  rw [h8]
  simp [show acc.length - 1 < acc.length by omega]

/-- **N17b (the spec's right-hand side at the view level).** `v ∈ {0,1}` is
`if bit flag b then (if P then 0 else 1) else (if P then 1 else 0)`; use `bit_writeNat_qubitReg_zero/one`,
`RegEncoding.bit_writeNat_out`. -/
theorem sf_N17b {Bs : Type*} [RegEncoding Bs] (flag : ℕ) (P : Bool) (b : Bs) :
    sf_view (RegEncoding.writeNat (qubitReg flag)
        (if RegEncoding.bit flag b then (if P then 0 else 1) else (if P then 1 else 0)) b) =
      Function.update (sf_view b) flag (xor (sf_view b flag) P) := by
  funext p
  by_cases hp : p = flag
  · subst hp
    have hv : (if RegEncoding.bit p b then (if P then 0 else 1) else (if P then 1 else 0)) < 2 := by
      split <;> split <;> norm_num
    unfold sf_view
    rw [bit_writeNat_qubitReg p _ b hv]
    simp only [Function.update_self]
    cases h : RegEncoding.bit p b <;> cases P <;> simp
  · unfold sf_view
    rw [RegEncoding.bit_writeNat_out _ _ _ _ (by simp [qubitReg, Reg.singleton, hp])]
    simp [Function.update, hp]

/-- **C1.** `Clean b` gives `haz,hpz,hcz` (N8c, N8f); `Reg` widths/nodup give the list hypotheses (`Reg.nodup`);
`ExtReg.ofReg` unfolds to `active`; N17 then N17b and `RegEncoding.basis_ext` identify `b'` with the written basis
(`congrArg qs.ket`); `toNat = val` by N8c. -/
theorem sf_C1 (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] :
    Shor.VE2.U4C.U4CircuitClaim qs := by
  intro N n m g work dc acc pad car flag hN hwork hdc hacc hpad hcar hnd hflag b hclean
  obtain ⟨ha, hp, hc⟩ := hclean
  have haz : sf_val (sf_view b) acc.qubits = 0 := by rw [← sf_N8c]; exact ha
  have hpz : ∀ q ∈ pad.qubits, sf_view b q = false := sf_N8f _ _ (by rw [← sf_N8c]; exact hp)
  have hcz : ∀ q ∈ car.qubits, sf_view b q = false := sf_N8f _ _ (by rw [← sf_N8c]; exact hc)
  obtain ⟨b', hb1, hb2⟩ := sf_N17 qs N n m g work.qubits dc.qubits acc.qubits pad.qubits car.qubits flag b hN hwork hdc
    hacc hpad hcar hnd hflag haz hpz hcz
  have hdcv : RegEncoding.toNat (ExtReg.ofReg dc).active b = sf_val (sf_view b) dc.qubits := sf_N8c dc b
  have hwv : RegEncoding.toNat (ExtReg.ofReg work).active b = sf_val (sf_view b) work.qubits := sf_N8c work b
  rw [hdcv, hwv]
  rw [hb1]
  congr 1
  apply RegEncoding.basis_ext
  intro q
  have h1 := congrFun hb2 q
  have h2 := congrFun (sf_N17b (Bs := qs.Basis) flag
    (U4.u4Pred N m g (sf_val (sf_view b) dc.qubits) (sf_val (sf_view b) work.qubits)) b) q
  exact h1.trans h2.symm

end Shor.VE2.U4C

namespace Shor.VE2.Reference

open Shor Shor.VE2.U4C

/-- Reference-name alias (`packages/VE-P13/_judge/Reference.lean`). -/
theorem ve_p13_main (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] : U4CircuitClaim qs :=
  Shor.VE2.U4C.sf_C1 qs

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p13_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p13_main
