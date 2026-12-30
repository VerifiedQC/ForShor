import ForShor.Lowering.Construct.Basic
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.Offset
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.CensusSupport

/-!
# The dirty-borrow constant modular adder (Häner–Roetteler–Svore)

The in-place constant modular adder `x ↦ (x + c) mod N` of Häner–Roetteler–Svore
(arXiv:1611.07995: carry Fig. 2/3, recursive constant offset Fig. 5, modular addition section),
every temporary of which is **borrowed dirty** from idle qubits, and whose ancilla-free in-place
adder is Takahashi–Tani–Kunihiro (arXiv:0910.2530).

The construction is the paper's, over the library's gate language (`Shor.AF.Quotient.QOp`,
lowered by `toLow`):

```
geConst  x (N - c) flag   -- flag ^= [ctrl] [x ≥ N - c]   (the modular overflow test)
offset   x c       ctrl   -- x += [ctrl] c                mod 2^n
offset   x (-N)    flag   -- x -= [flag] N                mod 2^n
ctrlGate ctrl (X flag)    -- flag ^= [ctrl]
geConst  x c       flag   -- flag ^= [ctrl] [x ≥ c]       (the overflow test, uncomputed)
```

Layout: the `n`-qubit register `x` (least significant first), one **clean** borrowed `flag`, a
pool `g :: pool` of exactly `n` **dirty** borrowed qubits (`g` is the offset's carry bit and
`pool` its recursion pool), and an optional coherent control. The borrow requirement is exact:
`geConst` needs `n - 2 + 1` dirty bits and `offset` needs `g` and at least one more, so the
construction borrows `n` idle qubits and no fewer — the condition the Rust provider refuses when
fewer than `n` qubits are idle. Every borrowed qubit is returned exactly as it was found, for
every state of the pool, and the flag is returned clean.

What is proved here:

* `run_ctrlModAddConst`: the classical action, by composition of the library's `geConstStmt`
  and `offsetStmt`; `bits_ctrlModAddConst` and `evalL_ctrlModAddConst` carry it to every
  `LowerGateClass qs` through `Basic`'s `bits_runQ` / `evalL_toLow_ket`;
* `toffoli_ctrlModAddConst`: the exact Toffoli count is `census N c n ctrl.isSome`, and
  `census_le_ctrlModAddUB` bounds it by the modulus-free census
  `ctrlModAddUB n = 2 * carryUB n true + 2 * offsetUB n true` (the Rust kernel's closed form),
  whose reference numerals at `n = 128, 2048, 16384` are checked by kernel evaluation;
* `toffoli_takahashiAdd` (`2n - 2`) and `toffoli_increment` (`4n - 4`): standalone contracts of
  the bare TTK in-place adder and of the dirty incrementer;
* `rotationAngles_ctrlModAddConst`: the construction has no rotation at all, so it is exact;
* `wires_ctrlModAddConst`, `card_liveSet`, `peak_ctrlModAddConst`, `honours_ctrlModAddConst`:
  wires inside the live set, peak `= 2n + 1 + [ctrl]`, and the validator obligation `Honours`.

The T price of a Toffoli depends on the dirty-target Toffoli variant and is not stated here.
-/

namespace ForShor.Lowering.Construct.TakahashiDirty

open Shor Shor.AF.Quotient Shor.Model ForShor.Lowering.Tree

/-! ## The construction -/

/-- `x ← (x + [ctrl] c) mod N`, in place, with one clean borrowed `flag` and `n` dirty borrowed
qubits `g :: pool` (HRS, arXiv:1611.07995). `x` is little-endian, `c < N` and the input `x < N`. -/
def ctrlModAddConst (N c : ℕ) (x : List ℕ) (flag g : ℕ) (pool : List ℕ)
    (ctrl : Option ℕ) : List QOp :=
  geConst x (N - c) flag (g :: pool) ctrl ++
  offset x c g pool ctrl ++
  offset x (Census.negMod x.length N) g pool (some flag) ++
  ctrlGate ctrl (g :: pool) (QOp.x flag) ++
  geConst x c flag (g :: pool) ctrl

/-- The uncontrolled instance `x ← (x + c) mod N`. -/
def modAddConst (N c : ℕ) (x : List ℕ) (flag g : ℕ) (pool : List ℕ) : List QOp :=
  ctrlModAddConst N c x flag g pool none

/-- The layout: every qubit distinct, exactly `n = x.length` borrowed dirty qubits, `n ≥ 2`. -/
structure Layout (x : List ℕ) (flag g : ℕ) (pool : List ℕ) (ctrl : Option ℕ) : Prop where
  /-- register, flag, dirty pool and control are pairwise distinct qubits. -/
  nodup : (x ++ flag :: g :: pool ++ ctrl.toList).Nodup
  /-- exactly `n` qubits are borrowed dirty. -/
  borrow : pool.length + 1 = x.length
  /-- the construction's minimum width. -/
  wide : 2 ≤ x.length

namespace Layout

variable {x : List ℕ} {flag g : ℕ} {pool : List ℕ} {ctrl : Option ℕ}

theorem geNodup (L : Layout x flag g pool ctrl) :
    (x ++ flag :: (g :: pool) ++ ctrl.toList).Nodup := L.nodup

theorem geLen (L : Layout x flag g pool ctrl) :
    x.length - 2 + (if ctrl.isSome then 1 else 0) ≤ (g :: pool).length := by
  have h1 := L.borrow
  have h2 := L.wide
  simp only [List.length_cons]
  split <;> omega

theorem poolLen (L : Layout x flag g pool ctrl) : 1 ≤ pool.length := by
  have h1 := L.borrow; have h2 := L.wide; omega

theorem noFlagNodup (L : Layout x flag g pool ctrl) :
    (x ++ flag :: g :: pool).Nodup := (List.sublist_append_left _ _).nodup L.nodup

theorem offNodup (L : Layout x flag g pool ctrl) :
    (x ++ g :: pool ++ ctrl.toList).Nodup := by
  have h1 : (g :: pool) <+ (flag :: g :: pool) := List.sublist_cons_self _ _
  exact (((h1.append_left x).append_right ctrl.toList)).nodup L.nodup

theorem offFlagNodup (L : Layout x flag g pool ctrl) :
    (x ++ g :: pool ++ [flag]).Nodup := by
  have h1 : ((x ++ g :: pool) ++ [flag]).Perm (flag :: (x ++ g :: pool)) :=
    List.perm_append_singleton _ _
  have h2 : (flag :: (x ++ g :: pool)).Perm (x ++ flag :: (g :: pool)) := List.perm_middle.symm
  exact (h1.trans h2).nodup_iff.mpr L.noFlagNodup

theorem xNodup (L : Layout x flag g pool ctrl) : x.Nodup :=
  (List.nodup_append.1 L.noFlagNodup).1

theorem flag_not_mem (L : Layout x flag g pool ctrl) : flag ∉ x := fun h =>
  (List.nodup_append.1 L.noFlagNodup).2.2 flag h flag (List.mem_cons_self ..) rfl

theorem pool_not_mem_flag (L : Layout x flag g pool ctrl) : flag ∉ g :: pool :=
  (List.nodup_cons.1 (List.nodup_append.1 L.noFlagNodup).2.1).1

theorem ctrl_ne_flag (L : Layout x flag g pool ctrl) {k : ℕ} (hk : ctrl = some k) : k ≠ flag := by
  subst hk
  intro h
  exact (List.nodup_append.1 L.nodup).2.2 k (by simp [h]) k (by simp) rfl

theorem ctrl_not_mem (L : Layout x flag g pool ctrl) {k : ℕ} (hk : ctrl = some k) : k ∉ x := by
  subst hk
  intro h
  exact (List.nodup_append.1 L.nodup).2.2 k (by simp [h]) k (by simp) rfl

end Layout

/-! ## Correctness

The three intermediate values of the register and the overflow flag, named so that each stage
is a closed statement.
-/

/-- The overflow flag after the comparison: `[ctrl] ∧ [x + c ≥ N]`. -/
def overflow (N c A : ℕ) (X : Bool) : Bool := X && decide (N ≤ A + c)

/-- The register after the constant addition. -/
def valAdd (n A c : ℕ) (X : Bool) : ℕ := (A + (if X then c else 0)) % 2 ^ n

/-- The register after the conditional subtraction of the modulus. -/
def valSub (n N c A : ℕ) (X : Bool) : ℕ :=
  (valAdd n A c X + (if overflow N c A X then Census.negMod n N else 0)) % 2 ^ n

section Correctness

open Shor.AF.Quotient.PQ1a

variable {N c : ℕ} {x : List ℕ} {flag g : ℕ} {pool : List ℕ} {ctrl : Option ℕ}

/-- `writeList` commutes past an update outside the register. -/
private theorem writeList_update (l : List ℕ) (v : ℕ) (b : ModelBasis) (q : ℕ) (z : Bool)
    (hq : q ∉ l) :
    writeList l v (Function.update b q z) = Function.update (writeList l v b) q z := by
  funext r
  by_cases hr : r = q
  · subst hr
    rw [sf_writeList_of_not_mem l v _ r hq, Function.update_self, Function.update_self]
  · rw [sf_T_wl_update l v b q z r hr, Function.update_of_ne hr]

/-- **The arithmetic core.** The register's value after the two offsets is `(x + [ctrl] c) mod N`
and the flag returns to zero. -/
theorem valSub_eq_and_flag_clean (N c A n : ℕ) (X : Bool) (hc : c < N) (hA : A < N)
    (hN : N ≤ 2 ^ n) :
    valSub n N c A X = (A + (if X then c else 0)) % N
      ∧ xor (xor (overflow N c A X) X)
          (X && decide (c ≤ (A + (if X then c else 0)) % N)) = false := by
  have hNpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  have hPpos : 0 < 2 ^ n := Nat.lt_of_lt_of_le hNpos hN
  have hmod : ∀ k : ℕ, 2 ^ n ≤ k → k < 2 * 2 ^ n → k % 2 ^ n = k - 2 ^ n := by
    intro k h1 h2
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
  cases X with
  | false =>
    constructor
    · simp only [valSub, valAdd, overflow, Bool.false_and]
      simp
      rw [Nat.mod_eq_of_lt (show A < 2 ^ n by omega), Nat.mod_eq_of_lt hA]
    · simp [overflow]
  | true =>
    by_cases hlt : A + c < N
    · constructor
      · simp [valSub, valAdd, overflow]
        rw [ite_eq_right_of_eq_false _ _ (by simp; omega), Nat.add_zero,
          Nat.mod_eq_of_lt (show A + c < 2 ^ n by omega), Nat.mod_eq_of_lt hlt]
      · have hov : overflow N c A true = false := by
          simp only [overflow, Bool.true_and, decide_eq_false_iff_not]
          omega
        have hval : (A + c) % N = A + c := Nat.mod_eq_of_lt hlt
        simp [hov, hval]
    · have hge : N ≤ A + c := by omega
      have hov : overflow N c A true = true := by
        simp only [overflow, Bool.true_and, decide_eq_true_eq]
        omega
      have hval : (A + c) % N = A + c - N := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (show A + c - N < N by omega)]
      have hsmall : A + c - N < c := by omega
      have hmain : (A + c + Census.negMod n N) % 2 ^ n = A + c - N := by
        unfold Census.negMod
        by_cases hNP : N = 2 ^ n
        · rw [hNP, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.add_zero,
            hmod (A + c) (by omega) (by omega)]
        · have hNltP : N < 2 ^ n := by omega
          rw [Nat.mod_eq_of_lt hNltP, Nat.mod_eq_of_lt (show 2 ^ n - N < 2 ^ n by omega),
            show A + c + (2 ^ n - N) = 2 ^ n + (A + c - N) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (show A + c - N < 2 ^ n by omega)]
      constructor
      · simp [valSub, valAdd, overflow]
        rw [ite_eq_left_of_eq_true _ _ (by simp [hge]), hmain, hval]
      · simp [hov, hval]
        omega

/-- One `ctrlGate` on the flag: `flag ^= [ctrl]`. -/
private theorem run_ctrlGate_x (s : ModelBasis) (spare : List ℕ)
    (h : ∀ k, ctrl = some k → k ≠ flag) :
    run (ctrlGate ctrl spare (QOp.x flag)) s
      = Function.update s flag (xor (s flag) (ctrl.all s)) := by
  cases hcc : ctrl with
  | none =>
    show run [QOp.x flag] s = _
    have : run [QOp.x flag] s = Function.update s flag (!s flag) := rfl
    rw [this]
    cases hs : s flag <;> simp [Option.all]
  | some k =>
    have hk : k ≠ flag := h k hcc
    show run [QOp.cnot k flag] s = _
    have : run [QOp.cnot k flag] s = Function.update s flag (xor (s flag) (s k)) := by
      simp [run, QOp.apply, hk]
    rw [this]
    simp [Option.all]

/-- **The classical action of the adder.** For `x < N`, `c < N` and every state of the dirty
pool: the register becomes `(x + [ctrl] c) mod N`, the flag returns clean, every borrowed dirty
qubit is restored, and no other qubit moves. -/
theorem run_ctrlModAddConst (L : Layout x flag g pool ctrl) (b : ModelBasis)
    (hb : b flag = false) (hN : N ≤ 2 ^ x.length) (hc : c < N) (hx : toNatList x b < N) :
    run (ctrlModAddConst N c x flag g pool ctrl) b
      = writeList x ((toNatList x b + (if ctrl.all b then c else 0)) % N) b := by
  have hrun : ∀ (l₁ l₂ : List QOp) (s : ModelBasis), run (l₁ ++ l₂) s = run l₂ (run l₁ s) :=
    fun l₁ l₂ s => sf_run_append l₁ l₂ s
  have htn_upd : ∀ (v : Bool) (s : ModelBasis),
      toNatList x (Function.update s flag v) = toNatList x s := fun v s =>
    toNatList_congr (fun q hq =>
      Function.update_of_ne (fun h => L.flag_not_mem (by rw [← h]; exact hq)) _ _)
  have hctrl_upd : ∀ (v : Bool) (s : ModelBasis),
      ctrl.all (Function.update s flag v) = ctrl.all s := by
    intro v s
    cases hcc : ctrl with
    | none => rfl
    | some k => simp [Option.all, Function.update_of_ne (L.ctrl_ne_flag hcc)]
  have hctrl_wl : ∀ (w : ℕ) (s : ModelBasis), ctrl.all (writeList x w s) = ctrl.all s := by
    intro w s
    cases hcc : ctrl with
    | none => rfl
    | some k => simp [Option.all, sf_writeList_of_not_mem x w s k (L.ctrl_not_mem hcc)]
  have hflag_wl : ∀ (w : ℕ) (s : ModelBasis), writeList x w s flag = s flag := fun w s =>
    sf_writeList_of_not_mem x w s flag L.flag_not_mem
  have hread : ∀ (w : ℕ) (s : ModelBasis),
      toNatList x (writeList x w s) = w % 2 ^ x.length := fun w s =>
    sf_toNatList_writeList x L.xNodup w s
  -- stage 1: the overflow test
  have e1 : run (geConst x (N - c) flag (g :: pool) ctrl) b
      = Function.update b flag (overflow N c (toNatList x b) (ctrl.all b)) := by
    rw [Shor.AF.Quotient.geConstStmt x (N - c) flag (g :: pool) ctrl b L.geNodup L.geLen, hb]
    have hdec : decide (N - c ≤ toNatList x b) = decide (N ≤ toNatList x b + c) := by
      have h : (N - c ≤ toNatList x b) ↔ (N ≤ toNatList x b + c) := by omega
      simp [h]
    rw [Bool.false_xor, hdec]
    rfl
  -- stage 2: the constant addition
  have e2 : run (offset x c g pool ctrl)
        (Function.update b flag (overflow N c (toNatList x b) (ctrl.all b)))
      = writeList x (valAdd x.length (toNatList x b) c (ctrl.all b))
          (Function.update b flag (overflow N c (toNatList x b) (ctrl.all b))) := by
    rw [Shor.AF.Quotient.offsetStmt x c g pool ctrl _ L.offNodup L.poolLen, htn_upd, hctrl_upd]
    rfl
  -- stage 3: the conditional subtraction of the modulus
  have e3 : run (offset x (Census.negMod x.length N) g pool (some flag))
        (writeList x (valAdd x.length (toNatList x b) c (ctrl.all b))
          (Function.update b flag (overflow N c (toNatList x b) (ctrl.all b))))
      = writeList x (valSub x.length N c (toNatList x b) (ctrl.all b))
          (Function.update b flag (overflow N c (toNatList x b) (ctrl.all b))) := by
    have hall : ∀ (w : ℕ) (v : Bool),
        Option.all (writeList x w (Function.update b flag v)) (some flag) = v := by
      intro w v
      show (writeList x w (Function.update b flag v)) flag = v
      rw [hflag_wl, Function.update_self]
    rw [Shor.AF.Quotient.offsetStmt x (Census.negMod x.length N) g pool (some flag) _
      L.offFlagNodup L.poolLen, sf_writeList_writeList, hread, hall]
    congr 1
    simp [valSub, valAdd]
  -- stage 4: the control's own contribution to the flag
  have e4 : run (ctrlGate ctrl (g :: pool) (QOp.x flag))
        (writeList x (valSub x.length N c (toNatList x b) (ctrl.all b))
          (Function.update b flag (overflow N c (toNatList x b) (ctrl.all b))))
      = writeList x (valSub x.length N c (toNatList x b) (ctrl.all b))
          (Function.update b flag
            (xor (overflow N c (toNatList x b) (ctrl.all b)) (ctrl.all b))) := by
    rw [run_ctrlGate_x _ (g :: pool) (fun k hk => L.ctrl_ne_flag hk), hflag_wl,
      Function.update_self, hctrl_wl, hctrl_upd,
      writeList_update x _ b flag _ L.flag_not_mem,
      writeList_update x _ b flag _ L.flag_not_mem, Function.update_idem]
  -- stage 5: the overflow test, uncomputed
  have e5 : run (geConst x c flag (g :: pool) ctrl)
        (writeList x (valSub x.length N c (toNatList x b) (ctrl.all b))
          (Function.update b flag
            (xor (overflow N c (toNatList x b) (ctrl.all b)) (ctrl.all b))))
      = Function.update (writeList x (valSub x.length N c (toNatList x b) (ctrl.all b)) b) flag
          (xor (xor (overflow N c (toNatList x b) (ctrl.all b)) (ctrl.all b))
            (ctrl.all b && decide (c ≤ valSub x.length N c (toNatList x b) (ctrl.all b)))) := by
    rw [Shor.AF.Quotient.geConstStmt x c flag (g :: pool) ctrl _ L.geNodup L.geLen, hflag_wl,
      Function.update_self, hctrl_wl, hctrl_upd, hread,
      writeList_update x _ b flag _ L.flag_not_mem, Function.update_idem,
      show valSub x.length N c (toNatList x b) (ctrl.all b) % 2 ^ x.length
          = valSub x.length N c (toNatList x b) (ctrl.all b) from by simp [valSub]]
  -- the arithmetic
  obtain ⟨hvalue, hflag⟩ :=
    valSub_eq_and_flag_clean N c (toNatList x b) x.length (ctrl.all b) hc hx hN
  show run (ctrlModAddConst N c x flag g pool ctrl) b = _
  rw [ctrlModAddConst, hrun, hrun, hrun, hrun, e1, e2, e3, e4, e5, hvalue, hflag]
  have hz : (writeList x ((toNatList x b + (if ctrl.all b then c else 0)) % N) b) flag = false := by
    rw [hflag_wl, hb]
  rw [← hz, Function.update_eq_self]

/-- The uncontrolled instance: `x ← (x + c) mod N`. -/
theorem run_modAddConst (L : Layout x flag g pool none) (b : ModelBasis)
    (hb : b flag = false) (hN : N ≤ 2 ^ x.length) (hc : c < N) (hx : toNatList x b < N) :
    run (modAddConst N c x flag g pool) b
      = writeList x ((toNatList x b + c) % N) b := by
  rw [modAddConst, run_ctrlModAddConst L b hb hN hc hx]
  rfl

end Correctness

/-! ## Correctness at every semantics -/

section Semantics

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
variable {N c : ℕ} {x : List ℕ} {flag g : ℕ} {pool : List ℕ} {ctrl : Option ℕ}

/-- The bits after the adder, at every `QSemantics`. -/
theorem bits_ctrlModAddConst (L : Layout x flag g pool ctrl) (b : qs.Basis)
    (hb : bits b flag = false) (hN : N ≤ 2 ^ x.length) (hc : c < N)
    (hx : toNatList x (bits b) < N) :
    bits (runQ (ctrlModAddConst N c x flag g pool ctrl) b)
      = writeList x ((toNatList x (bits b) + (if ctrl.all (bits b) then c else 0)) % N)
          (bits b) := by
  rw [bits_runQ]
  exact run_ctrlModAddConst L (bits b) hb hN hc hx

/-- **The ket law at every `LowerGateClass qs`**: the lowered adder maps a basis ket to the basis
ket whose register holds `(x + [ctrl] c) mod N`, with the flag and every dirty borrow restored. -/
theorem evalL_ctrlModAddConst (L : Layout x flag g pool ctrl) (b : qs.Basis)
    (hb : bits b flag = false) (hN : N ≤ 2 ^ x.length) (hc : c < N)
    (hx : toNatList x (bits b) < N) :
    LowerGateClass.evalL (qs := qs) (toLow (ctrlModAddConst N c x flag g pool ctrl)) (qs.ket b)
      = qs.ket (runQ (ctrlModAddConst N c x flag g pool ctrl) b)
    ∧ bits (runQ (ctrlModAddConst N c x flag g pool ctrl) b)
      = writeList x ((toNatList x (bits b) + (if ctrl.all (bits b) then c else 0)) % N)
          (bits b) :=
  ⟨evalL_toLow_ket _ _, bits_ctrlModAddConst L b hb hN hc hx⟩

end Semantics

/-! ## The exact Toffoli census -/

open Shor.AF.Quotient.PQ3

/-- The Toffoli census of the adder: two constant comparisons and two constant offsets. -/
def census (N c n : ℕ) (controlled : Bool) : ℕ :=
  Census.geConst n (N - c) controlled + Census.offset n c controlled
    + Census.offset n (Census.negMod n N) true + Census.geConst n c controlled

/-- The modulus-free census (every constant bit set): the Rust kernel's `ctrl_mod_add_ub n`,
`2 * carry_ub n true + 2 * offset_ub n true`. -/
def ctrlModAddUB (n : ℕ) : ℕ := 2 * Census.carryUB n true + 2 * Census.offsetUB n true

/-- The modulus-free census is the Rust kernel's closed form, verbatim. -/
theorem ctrlModAddUB_eq (n : ℕ) :
    ctrlModAddUB n = 2 * Census.carryUB n true + 2 * Census.offsetUB n true := rfl

/-- The Toffoli count of a constant comparison, with or without a control. -/
private theorem T_geConst (x : List ℕ) (C t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ)
    (ha : ∀ j, j < x.length → x.getD j 0 ≠ t)
    (hd : ∀ j, j + 3 ≤ x.length → dirty.getD j 0 ≠ t) :
    (geConst x C t dirty ctrl).countP QOp.isTof = Census.geConst x.length C ctrl.isSome := by
  unfold geConst Census.geConst
  by_cases h0 : C = 0
  · simp only [h0, ite_true, true_or]
    cases ctrl <;> rfl
  · by_cases h1 : 2 ^ x.length ≤ C
    · simp [h0, h1]
    · simp only [h0, h1, ite_false, or_false]
      exact T_carry x _ t dirty ctrl ha hd

/-- **The exact Toffoli count of the adder.** -/
theorem toffoli_ctrlModAddConst {N c : ℕ} {x : List ℕ} {flag g : ℕ} {pool : List ℕ}
    {ctrl : Option ℕ} (L : Layout x flag g pool ctrl) :
    (ctrlModAddConst N c x flag g pool ctrl).countP QOp.isTof
      = census N c x.length ctrl.isSome := by
  have hax : ∀ j, j < x.length → x.getD j 0 ≠ flag := by
    intro j hj h
    exact L.flag_not_mem (by rw [← h]; exact getD_mem x j hj)
  have hdx : ∀ j, j + 3 ≤ x.length → (g :: pool).getD j 0 ≠ flag := by
    intro j hj h
    have hlen : j < (g :: pool).length := by
      have := L.borrow; simp only [List.length_cons]; omega
    exact L.pool_not_mem_flag (by rw [← h]; exact getD_mem _ j hlen)
  have hgate : (ctrlGate ctrl (g :: pool) (QOp.x flag)).countP QOp.isTof = 0 := by
    cases ctrl <;> rfl
  have ho₁ : (offset x c g pool ctrl).countP QOp.isTof = Census.offset x.length c ctrl.isSome :=
    T_offset x c g pool ctrl L.offNodup L.poolLen
  have ho₂ : (offset x (Census.negMod x.length N) g pool (some flag)).countP QOp.isTof
      = Census.offset x.length (Census.negMod x.length N) true :=
    T_offset x _ g pool (some flag) L.offFlagNodup L.poolLen
  rw [ctrlModAddConst]
  simp only [List.countP_append, hgate, Nat.add_zero, ho₁, ho₂,
    T_geConst x (N - c) flag (g :: pool) ctrl hax hdx,
    T_geConst x c flag (g :: pool) ctrl hax hdx]
  unfold census
  omega

/-! ### The modulus-free bound and the reference numerals -/

private theorem carryUB_mono (n : ℕ) : Census.carryUB n false ≤ Census.carryUB n true := by
  unfold Census.carryUB
  dsimp only
  split_ifs <;> simp [Census.ctrlTof, Census.mcx] <;> omega

private theorem offsetUBAux_mono (fuel : ℕ) :
    ∀ n, Census.offsetUBAux fuel n false ≤ Census.offsetUBAux fuel n true := by
  induction fuel with
  | zero => intro n; exact Nat.le_refl _
  | succ fuel ih =>
    intro n
    simp only [Census.offsetUBAux]
    split_ifs with h
    · exact Nat.le_refl _
    · have h1 := ih ((n + 1) / 2)
      have h2 := ih (n - (n + 1) / 2)
      have h3 := carryUB_mono ((n + 1) / 2)
      omega

private theorem offsetUB_mono (n : ℕ) : Census.offsetUB n false ≤ Census.offsetUB n true :=
  offsetUBAux_mono n n

/-- **The modulus-free bound**: for every modulus `N` and constant `c`, with or without a
control, the adder's Toffoli count is at most the Rust kernel's `ctrl_mod_add_ub n`. -/
theorem census_le_ctrlModAddUB (N c n : ℕ) (controlled : Bool) :
    census N c n controlled ≤ ctrlModAddUB n := by
  have h1 : Census.geConst n (N - c) controlled ≤ Census.carryUB n true := by
    refine Nat.le_trans (geConst_le n (N - c) controlled) ?_
    cases controlled
    · exact carryUB_mono n
    · exact Nat.le_refl _
  have h2 : Census.geConst n c controlled ≤ Census.carryUB n true := by
    refine Nat.le_trans (geConst_le n c controlled) ?_
    cases controlled
    · exact carryUB_mono n
    · exact Nat.le_refl _
  have h3 : Census.offset n c controlled ≤ Census.offsetUB n true := by
    refine Nat.le_trans (offset_le n c controlled) ?_
    cases controlled
    · exact offsetUB_mono n
    · exact Nat.le_refl _
  have h4 : Census.offset n (Census.negMod n N) true ≤ Census.offsetUB n true :=
    offset_le n _ true
  unfold census ctrlModAddUB
  omega

/-- The adder's Toffoli count at every width, modulus and constant. -/
theorem toffoli_le_ctrlModAddUB {N c : ℕ} {x : List ℕ} {flag g : ℕ} {pool : List ℕ}
    {ctrl : Option ℕ} (L : Layout x flag g pool ctrl) :
    (ctrlModAddConst N c x flag g pool ctrl).countP QOp.isTof ≤ ctrlModAddUB x.length := by
  rw [toffoli_ctrlModAddConst L]
  exact census_le_ctrlModAddUB _ _ _ _

/-! ### Standalone contracts of the two in-place pieces -/

/-- **The bare TTK in-place adder** (arXiv:0910.2530): exactly `2n - 2` Toffolis, every `n ≥ 2`.
Its action is the library's `takahashiStmt`: `b ← a + b mod 2^n`, with `a` restored and no
ancilla. -/
theorem toffoli_takahashiAdd (a b : List ℕ) (h : 2 ≤ a.length) :
    (takahashiAdd a b).countP QOp.isTof = 2 * a.length - 2 := by
  have := T_takahashiAdd a b
  rw [show (takahashiAdd a b).countP QOp.isTof = Census.takahashi a.length from this]
  unfold Census.takahashi
  rw [ite_eq_right_of_eq_false _ _ (by simp; omega)]

/-- **The dirty incrementer** (HRS, arXiv:1611.07995): exactly `4n - 4` Toffolis, every `n ≥ 2`,
with a pool of at least `n` dirty qubits restored. Its action is the library's `incrementStmt`. -/
theorem toffoli_increment (x dirty : List ℕ) (hd : x.length ≤ dirty.length) (h : 2 ≤ x.length) :
    (increment x dirty).countP QOp.isTof = 4 * x.length - 4 := by
  have := T_increment x dirty hd
  rw [show (increment x dirty).countP QOp.isTof = Census.increment x.length from this]
  unfold Census.increment Census.takahashi
  rw [ite_eq_right_of_eq_false _ _ (by simp; omega), ite_eq_right_of_eq_false _ _ (by simp; omega)]
  omega

/-! ## Exactness, wires, peak and the validator obligation -/

/-- The construction is exact: being classical, it carries no rotation at all. -/
theorem rotationAngles_ctrlModAddConst (N c : ℕ) (x : List ℕ) (flag g : ℕ) (pool : List ℕ)
    (ctrl : Option ℕ) :
    rotationAngles (toLow (ctrlModAddConst N c x flag g pool ctrl)) = 0 :=
  rotationAngles_toLow _

/-- The construction's qubits: register, flag, dirty pool and control. -/
def liveList (x : List ℕ) (flag g : ℕ) (pool : List ℕ) (ctrl : Option ℕ) : List ℕ :=
  x ++ flag :: g :: pool ++ ctrl.toList

/-- The live set. The flag is live because it is clean-borrowed, and the dirty pool is live
because its qubits are borrowed, not allocated. -/
def liveSet (x : List ℕ) (flag g : ℕ) (pool : List ℕ) (ctrl : Option ℕ) : Finset ℕ :=
  (liveList x flag g pool ctrl).toFinset

private theorem wiresOf_subset_of_Sup {S : List ℕ} {ops : List QOp} (h : Sup S ops) :
    wiresOf ops ⊆ S.toFinset := by
  intro q hq
  simp only [wiresOf, List.mem_toFinset, List.mem_flatMap] at hq
  obtain ⟨o, ho, hqo⟩ := hq
  exact List.mem_toFinset.2 (h o ho q hqo)

theorem sup_ctrlModAddConst {N c : ℕ} {x : List ℕ} {flag g : ℕ} {pool : List ℕ}
    {ctrl : Option ℕ} (L : Layout x flag g pool ctrl) :
    Sup (liveList x flag g pool ctrl) (ctrlModAddConst N c x flag g pool ctrl) := by
  have hmono₁ : ∀ q ∈ x ++ flag :: (g :: pool) ++ ctrl.toList,
      q ∈ liveList x flag g pool ctrl := fun q hq => hq
  have hmono₂ : ∀ q ∈ x ++ g :: pool ++ ctrl.toList, q ∈ liveList x flag g pool ctrl := by
    intro q hq
    simp only [liveList, List.mem_append, List.mem_cons] at hq ⊢
    tauto
  have hmono₃ : ∀ q ∈ x ++ g :: pool ++ [flag], q ∈ liveList x flag g pool ctrl := by
    intro q hq
    simp only [liveList, List.mem_append, List.mem_cons] at hq ⊢
    tauto
  have hgate : Sup (liveList x flag g pool ctrl) (ctrlGate ctrl (g :: pool) (QOp.x flag)) := by
    cases hcc : ctrl with
    | none => exact Sup_cons.2 ⟨wires1 (by simp [liveList]), Sup_nil _⟩
    | some k => exact Sup_cons.2 ⟨wires2 (by simp [liveList]) (by simp [liveList]), Sup_nil _⟩
  rw [ctrlModAddConst]
  refine Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨?_, ?_⟩, ?_⟩, hgate⟩, ?_⟩
  · exact Sup_mono hmono₁ (Sup_geConst x (N - c) flag (g :: pool) ctrl L.geLen)
  · exact Sup_mono hmono₂ (Sup_offset x c g pool ctrl)
  · exact Sup_mono hmono₃ (Sup_offset x (Census.negMod x.length N) g pool (some flag))
  · exact Sup_mono hmono₁ (Sup_geConst x c flag (g :: pool) ctrl L.geLen)

theorem wires_ctrlModAddConst {N c : ℕ} {x : List ℕ} {flag g : ℕ} {pool : List ℕ}
    {ctrl : Option ℕ} (L : Layout x flag g pool ctrl) :
    wiresOf (ctrlModAddConst N c x flag g pool ctrl) ⊆ liveSet x flag g pool ctrl :=
  wiresOf_subset_of_Sup (sup_ctrlModAddConst L)

/-- **The live-set size**: register `n`, clean flag `1`, dirty pool `n`, plus the control. -/
theorem card_liveSet {x : List ℕ} {flag g : ℕ} {pool : List ℕ} {ctrl : Option ℕ}
    (L : Layout x flag g pool ctrl) :
    (liveSet x flag g pool ctrl).card
      = 2 * x.length + 1 + (if ctrl.isSome then 1 else 0) := by
  unfold liveSet liveList
  rw [List.toFinset_card_of_nodup L.nodup]
  have hb := L.borrow
  simp only [List.length_append, List.length_cons]
  cases ctrl <;> simp <;> omega

/-- **The exact peak**: the construction allocates nothing, so its peak is the live-set size,
`2n + 1 + [ctrl]`. -/
theorem peak_ctrlModAddConst (E : CostEnv) {N c : ℕ} {x : List ℕ} {flag g : ℕ} {pool : List ℕ}
    {ctrl : Option ℕ} (L : Layout x flag g pool ctrl) :
    (classicalContract E (ctrlModAddConst N c x flag g pool ctrl)
        (liveSet x flag g pool ctrl)).cost.peakQubits
      = 2 * x.length + 1 + (if ctrl.isSome then 1 else 0) := by
  rw [classicalContract_peak E _ _ (wires_ctrlModAddConst L), card_liveSet L]

/-- **The validator obligation**: the adder's contract honours its construction — exact cost,
exact peak, clean, coherent, adjointable, well formed — so it composes with the connector
lemmas, given that the environment accepts the empty error ledger for this gate list. -/
theorem honours_ctrlModAddConst (E : CostEnv) {N c : ℕ} {x : List ℕ} {flag g : ℕ}
    {pool : List ℕ} {ctrl : Option ℕ} (L : Layout x flag g pool ctrl)
    (hE : E.errSound [] (.unitary (toLow (ctrlModAddConst N c x flag g pool ctrl)))) :
    Honours E (classicalContract E (ctrlModAddConst N c x flag g pool ctrl)
      (liveSet x flag g pool ctrl)) :=
  honours_classicalContract E _ _ (wires_ctrlModAddConst L) hE

/-! ## Witnesses -/

/-- The reference numerals of the modulus-free census at `n = 128`. -/
theorem ctrlModAddUB_128 : ctrlModAddUB 128 = 14082 := by decide

/-- The reference numeral at `n = 2048`. -/
theorem ctrlModAddUB_2048 : ctrlModAddUB 2048 = 356354 := by decide

/-- The reference numeral at `n = 16384`. -/
theorem ctrlModAddUB_16384 : ctrlModAddUB 16384 = 3637250 := by decide

/-- The bare TTK adder at `n = 2048`. -/
theorem takahashi_2048 (a b : List ℕ) (h : a.length = 2048) :
    (takahashiAdd a b).countP QOp.isTof = 4094 := by
  rw [toffoli_takahashiAdd a b (by omega), h]

/-- The dirty incrementer at `n = 2048`. -/
theorem increment_2048 (x dirty : List ℕ) (h : x.length = 2048) (hd : x.length ≤ dirty.length) :
    (increment x dirty).countP QOp.isTof = 8188 := by
  rw [toffoli_increment x dirty hd (by omega), h]

/-- A layout exists at every width `n ≥ 2`, controlled: the hypotheses are not vacuous. -/
theorem layout_nonvacuous (n : ℕ) (h : 2 ≤ n) :
    Layout (List.range n) n (n + 1) ((List.range (n - 1)).map (fun i => n + 2 + i))
      (some (2 * n + 1)) := by
  have hpool : ∀ q ∈ (List.range (n - 1)).map (fun i => n + 2 + i), n + 2 ≤ q ∧ q ≤ 2 * n := by
    intro q hq
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    omega
  refine ⟨?_, by simp; omega, by simp [h]⟩
  rw [List.nodup_append]
  refine ⟨?_, by simp, ?_⟩
  · rw [List.nodup_append]
    refine ⟨List.nodup_range, ?_, ?_⟩
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, List.Nodup.map (fun a b hab => by omega) List.nodup_range⟩
      · intro hm
        simp only [List.mem_cons] at hm
        rcases hm with hm | hm
        · omega
        · have := hpool _ hm; omega
      · intro hm
        have := hpool _ hm
        omega
    · intro a ha b hb hab
      simp only [List.mem_range] at ha
      simp only [List.mem_cons] at hb
      rcases hb with hb | hb | hb
      · omega
      · omega
      · have := hpool _ hb; omega
  · intro a ha b hb hab
    simp only [Option.toList, List.mem_singleton] at hb
    simp only [List.mem_append, List.mem_cons, List.mem_range] at ha
    rcases ha with (ha | ha | ha | ha)
    · omega
    · omega
    · omega
    · have := hpool _ ha; omega

/-- A concrete controlled layout at width 4, by kernel evaluation. -/
example : Layout [0, 1, 2, 3] 4 5 [6, 7, 8] (some 9) := ⟨by decide, by decide, by decide⟩

end ForShor.Lowering.Construct.TakahashiDirty
