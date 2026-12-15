/-
Provenance (VE-P6 promotion). `sf_runs/VE-P6/run1/lean/Final.lean` (route B v2 sketch-first run on `wb-frozen-VE2a`
at 5be614020; check-final PASS, every target kernel-checked, axioms [propext, Classical.choice, Quot.sound]; sf-judge
and the sonnet/opus reference judges faithful; transcript clean). Claims: EraseBlock (measured bank erase = coherent uncompute, branch by branch). Verbatim except: reference-name
aliases in `Shor.VE2.Reference` (`packages/VE-P6/_judge/Reference.lean`) and pinned `#guard_msgs` axiom checks
appended.
-/
import ForShor.Extensions.VE2.Erase

/-!
# Skeleton for VE-P6: `Shor.VE2.EraseBlock qs`

All definitions of the problem (`EraseBlock`, `eraseX`, `measureList`, `lastBits`, `dotSign`, `UncomputeSpec`,
`FixSpec`, `H_reg`, `measureResetBranch`, `CleanClosure`, ...) are the workbench ones. New names carry `sf_`.

Deviation from SKETCH N1/N2: `H_reg r = foldl (fun acc q => H q ;; acc) id r.qubits`, so the LAST qubit of the
list acts first. Hence `sf_Hlist (l ++ [q])` applies `H q` first, and the expansion `sf_HS l` (head expanded first)
models `sf_Hlist l.reverse`.
-/

open Shor Shor.W1.Lowered Shor.W1.Low

namespace Shor.VE2

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-! ## New definitions -/

/-- Set qubit `q` to the value `v` (0 or 1). -/
def sf_setq (q v : ℕ) (b : qs.Basis) : qs.Basis := RegEncoding.writeNat (qubitReg q) v b

/-- The Hadamard layer of `H_reg`, as a function of the qubit list. -/
def sf_Hlist (l : List ℕ) : Gate := l.foldl (fun acc q => (Gate.H q) ;; acc) Gate.id

/-- The constant `1/sqrt 2`. -/
noncomputable def sf_c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

/-- Hadamard expansion of a ket, one qubit at a time (head expanded first). -/
noncomputable def sf_HS : List ℕ → qs.Basis → qs.State
  | [], b => qs.ket b
  | q :: l, b => sf_c • (sf_HS l (sf_setq q 0 b) +
      (if RegEncoding.bit q b then (-1 : ℂ) else 1) • sf_HS l (sf_setq q 1 b))

/-- Chain of measure-reset branches along a list of qubits with a list of outcomes. -/
noncomputable def sf_Mchain : List ℕ → List Bool → qs.State → qs.State
  | [], _, φ => φ
  | _ :: _, [], _ => 0
  | q :: l, b :: z, φ => sf_Mchain l z (measureResetBranch q b φ)

/-- Clear all qubits of the list. -/
def sf_clrL : List ℕ → qs.Basis → qs.Basis
  | [], b => b
  | q :: l, b => sf_setq q 0 (sf_clrL l b)

/-- Accumulated sign of the outcomes. -/
def sf_sigma : List ℕ → List Bool → qs.Basis → ℂ
  | [], _, _ => 1
  | _ :: _, [], _ => 1
  | q :: l, z :: zs, b => (if z && RegEncoding.bit q b then (-1 : ℂ) else 1) * sf_sigma l zs b


/-! ## N0: qubit-set primitives -/

theorem sf_bit_setq_ne {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    {p q : ℕ} (h : p ≠ q) (v : ℕ) (b : qs.Basis) :
    RegEncoding.bit p (sf_setq q v b) = RegEncoding.bit p b :=
  RegEncoding.bit_writeNat_out _ _ _ _ (by simpa [qubitReg, Reg.singleton] using h)

theorem sf_bit_setq_self {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    (q v : ℕ) (hv : v < 2) (b : qs.Basis) :
    RegEncoding.bit q (sf_setq q v b) = decide (v = 1) := by
  have h1 : RegEncoding.bit q (sf_setq q v b) = (RegEncoding.toNat (qubitReg q) (sf_setq q v b)).testBit 0 :=
    RegEncoding.bit_eq_testBit_toNat (qubitReg q) (sf_setq q v b) ⟨0, by simp [qubitReg, Reg.singleton, regSize, Reg.width]⟩
  have h2 := RegEncoding.toNat_writeNat_of_lt (qubitReg q) v b (by simpa [ASize, regSize, qubitReg, Reg.singleton, Reg.width] using hv)
  unfold sf_setq at h1 ⊢
  rw [h1, h2]
  interval_cases v <;> simp

theorem sf_toNat_qubitReg {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    (q : ℕ) (b : qs.Basis) :
    RegEncoding.toNat (qubitReg q) b = if RegEncoding.bit q b then 1 else 0 := by
  have h1 : RegEncoding.bit q b = (RegEncoding.toNat (qubitReg q) b).testBit 0 :=
    RegEncoding.bit_eq_testBit_toNat (qubitReg q) b ⟨0, by simp [qubitReg, Reg.singleton, regSize, Reg.width]⟩
  have h4 := RegEncoding.toNat_lt_ASize (qubitReg q) b
  have h5 : ASize (qubitReg q) = 2 := by simp [ASize, regSize, qubitReg, Reg.singleton, Reg.width]
  rw [h5] at h4
  rw [h1]
  interval_cases hn : RegEncoding.toNat (qubitReg q) b <;> simp

theorem sf_setq_comm {p q : ℕ} (h : p ≠ q) (u v : ℕ) (b : qs.Basis) :
    sf_setq p u (sf_setq q v b) = sf_setq q v (sf_setq p u b) := by
  apply RegEncoding.basis_ext
  intro r
  by_cases hp : r = p
  · subst hp
    rw [sf_bit_setq_ne h]
    exact RegEncoding.bit_writeNat_in _ _ _ _ _ (by simp [qubitReg, Reg.singleton])
  by_cases hq : r = q
  · subst hq
    rw [sf_bit_setq_ne h.symm]
    exact (RegEncoding.bit_writeNat_in _ _ _ _ _ (by simp [qubitReg, Reg.singleton])).symm
  rw [sf_bit_setq_ne hp, sf_bit_setq_ne hq, sf_bit_setq_ne hq, sf_bit_setq_ne hp]

theorem sf_setq_setq' (q u v : ℕ) (b : qs.Basis) :
    sf_setq q u (sf_setq q v b) = sf_setq q u b := by
  apply RegEncoding.basis_ext
  intro r
  by_cases hq : r = q
  · subst hq
    exact RegEncoding.bit_writeNat_in _ _ _ _ _ (by simp [qubitReg, Reg.singleton])
  rw [sf_bit_setq_ne hq, sf_bit_setq_ne hq, sf_bit_setq_ne hq]

theorem sf_setq_setq (q v : ℕ) (b : qs.Basis) :
    sf_setq q 0 (sf_setq q v b) = sf_setq q 0 b := sf_setq_setq' q 0 v b

/-! ## N1: `H_reg` unfolds -/

theorem sf_H_reg_eq (r : Reg) : H_reg r = sf_Hlist r.qubits := rfl

theorem sf_eval_Hlist_snoc {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    (l : List ℕ) (q : ℕ) (ψ : qs.State) :
    qs.eval (sf_Hlist (l ++ [q])) ψ = qs.eval (sf_Hlist l) (qs.eval (Gate.H q) ψ) := by
  simp only [sf_Hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [QSemantics.eval_seq]

/-! ## N2 -/

theorem sf_c_eq : sf_c = (1 / Real.sqrt 2 : ℂ) := by simp [sf_c]

theorem sf_HK (l : List ℕ) (b : qs.Basis) :
    qs.eval (sf_Hlist l.reverse) (qs.ket b) = sf_HS l b := by
  induction l generalizing b with
  | nil => simp [sf_Hlist, sf_HS, QSemantics.eval_id]
  | cons q l ih =>
    rw [List.reverse_cons, sf_eval_Hlist_snoc, HadamardSemantics.eval_H_ket, QSemantics.eval_smul,
      QSemantics.eval_add, QSemantics.eval_smul, ih, ih, sf_HS, sf_c_eq]
    rfl

theorem sf_HS_snoc (l : List ℕ) (q : ℕ) (b : qs.Basis) :
    sf_HS (l ++ [q]) b = sf_c • (sf_HS l (sf_setq q 0 b) +
      (if RegEncoding.bit q b then (-1 : ℂ) else 1) • sf_HS l (sf_setq q 1 b)) := by
  induction l generalizing b with
  | nil => simp [sf_HS]
  | cons p l ih =>
    by_cases hpq : p = q
    · subst hpq
      simp only [List.cons_append, sf_HS, ih, sf_setq_setq', 
        sf_bit_setq_self _ 0 (by norm_num), sf_bit_setq_self _ 1 (by norm_num)]
    · simp only [List.cons_append, sf_HS, ih, sf_bit_setq_ne hpq, sf_bit_setq_ne (Ne.symm hpq),
        sf_setq_comm hpq]
      generalize (if RegEncoding.bit q b = true then (-1:ℂ) else 1) = sq
      generalize (if RegEncoding.bit p b = true then (-1:ℂ) else 1) = sp
      module


/-! ## Group B -/


theorem sf_mrb_ket (q : ℕ) (z : Bool) (b : qs.Basis) :
    measureResetBranch q z (qs.ket b) =
      if RegEncoding.bit q b = z then qs.ket (sf_setq q 0 b) else 0 := by
  have hb : ∀ (h : RegEncoding.bit q b = false), sf_setq q 0 b = b := by
    intro h
    apply RegEncoding.basis_ext; intro p
    by_cases hp : p = q
    · subst hp; rw [sf_bit_setq_self _ _ (by norm_num)]; simp [h]
    · exact sf_bit_setq_ne hp _ _
  cases z
  · simp only [measureResetBranch, Bool.false_eq_true, ite_false, MeasureClass.measProj_ket, sf_toNat_qubitReg]
    by_cases h : RegEncoding.bit q b = false
    · simp [h, hb h]
    · simp [h]
  · simp only [measureResetBranch, ite_true, MeasureClass.measProj_ket, sf_toNat_qubitReg]
    by_cases h : RegEncoding.bit q b = true
    · simp [h, PauliXSemantics.eval_X_ket, sf_setq]
    · simp [h]

theorem sf_mrb_HS {q : ℕ} {l : List ℕ} (hq : q ∉ l) (z : Bool) (b : qs.Basis) :
    measureResetBranch q z (sf_HS l b) =
      if RegEncoding.bit q b = z then sf_HS l (sf_setq q 0 b) else 0 := by
  induction l generalizing b with
  | nil => exact sf_mrb_ket q z b
  | cons p l ih =>
    have hpq : p ≠ q := fun h => hq (by simp [h])
    have hql : q ∉ l := fun h => hq (by simp [h])
    simp only [sf_HS, Shor.Readout.measureResetBranch_smul_loc, Shor.Readout.measureResetBranch_add_loc, ih hql,
      sf_bit_setq_ne hpq.symm]
    by_cases h : RegEncoding.bit q b = z
    · simp only [h, ite_true, sf_bit_setq_ne hpq, sf_setq_comm hpq.symm]
    · simp [h]

theorem sf_eval_measureReset_append (q : ℕ) (Φ : MState qs) (r : Record) (b : Bool) :
    (MGateX.measureReset q).eval Φ (r ++ [b]) = measureResetBranch q b (Φ r) := by
  simp [MGateX.eval]

theorem sf_eval_measureList (l : List ℕ) (Φ : MState qs) (r z : Record) (hz : z.length = l.length) :
    (measureList l).eval Φ (r ++ z) = sf_Mchain l z (Φ r) := by
  induction l generalizing Φ r z with
  | nil =>
    have : z = [] := List.length_eq_zero_iff.mp (by simpa using hz)
    subst this
    simp [measureList, sf_Mchain]
    exact GateSemanticsCore.eval_id _
  | cons q l ih =>
    cases z with
    | nil => simp at hz
    | cons b z' =>
      have hz' : z'.length = l.length := by simpa using hz
      have e : r ++ b :: z' = (r ++ [b]) ++ z' := by simp
      rw [e]
      show (measureList l).eval ((MGateX.measureReset q).eval Φ) ((r ++ [b]) ++ z') = _
      rw [ih _ _ _ hz', sf_eval_measureReset_append]
      rfl

theorem sf_Mchain_add {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    (l : List ℕ) (z : List Bool) (φ χ : qs.State) :
    sf_Mchain l z (φ + χ) = sf_Mchain l z φ + sf_Mchain l z χ := by
  induction l generalizing z φ χ with
  | nil => simp [sf_Mchain]
  | cons q l ih =>
    cases z with
    | nil => simp [sf_Mchain]
    | cons b z => simp only [sf_Mchain, Shor.Readout.measureResetBranch_add_loc, ih]

theorem sf_Mchain_smul {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    (l : List ℕ) (z : List Bool) (a : ℂ) (φ : qs.State) :
    sf_Mchain l z (a • φ) = a • sf_Mchain l z φ := by
  induction l generalizing z φ with
  | nil => simp [sf_Mchain]
  | cons q l ih =>
    cases z with
    | nil => simp [sf_Mchain]
    | cons b z => simp only [sf_Mchain, Shor.Readout.measureResetBranch_smul_loc, ih]

theorem sf_Mchain_zero (l : List ℕ) (z : List Bool) :
    sf_Mchain l z (0 : qs.State) = 0 := by
  simpa using sf_Mchain_smul (qs := qs) l z 0 0

theorem sf_step {q : ℕ} {l : List ℕ} (hq : q ∉ l) (z : Bool) (b : qs.Basis) :
    measureResetBranch q z (sf_HS (q :: l) b) =
      (sf_c * (if z && RegEncoding.bit q b then (-1 : ℂ) else 1)) • sf_HS l (sf_setq q 0 b) := by
  simp only [sf_HS, Shor.Readout.measureResetBranch_smul_loc, Shor.Readout.measureResetBranch_add_loc,
    sf_mrb_HS hq, sf_bit_setq_self _ _ (by norm_num : 0 < 2), sf_bit_setq_self _ _ (by norm_num : 1 < 2),
    sf_setq_setq]
  cases z <;> cases h : RegEncoding.bit q b <;> simp

theorem sf_sigma_setq {q : ℕ} {l : List ℕ} (hq : q ∉ l) (zs : List Bool) (b : qs.Basis) :
    sf_sigma l zs (sf_setq q 0 b) = sf_sigma l zs b := by
  induction l generalizing zs with
  | nil => simp [sf_sigma]
  | cons p l ih =>
    have hpq : p ≠ q := fun h => hq (by simp [h])
    have hql : q ∉ l := fun h => hq (by simp [h])
    cases zs with
    | nil => simp [sf_sigma]
    | cons z zs => simp only [sf_sigma, ih hql, sf_bit_setq_ne hpq]

theorem sf_clrL_setq {q : ℕ} {l : List ℕ} (hq : q ∉ l) (v : ℕ) (b : qs.Basis) :
    sf_clrL l (sf_setq q v b) = sf_setq q v (sf_clrL l b) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hpq : p ≠ q := fun h => hq (by simp [h])
    have hql : q ∉ l := fun h => hq (by simp [h])
    simp only [sf_clrL, ih hql, sf_setq_comm hpq]

theorem sf_chain {l : List ℕ} (hl : l.Nodup) (z : List Bool) (hz : z.length = l.length) (b : qs.Basis) :
    sf_Mchain l z (sf_HS l.reverse b) =
      (sf_c ^ l.length * sf_sigma l z b) • qs.ket (sf_clrL l b) := by
  induction l generalizing z b with
  | nil =>
    have : z = [] := List.length_eq_zero_iff.mp (by simpa using hz)
    subst this
    simp [sf_Mchain, sf_HS, sf_sigma, sf_clrL]
  | cons q l ih =>
    obtain ⟨hql, hl'⟩ := List.nodup_cons.mp hl
    cases z with
    | nil => simp at hz
    | cons z0 zs =>
      have hz' : zs.length = l.length := by simpa using hz
      have hqr : q ∉ l.reverse := by simpa using hql
      have e : sf_HS (q :: l).reverse b = sf_HS (q :: l.reverse) b := by
        rw [List.reverse_cons, sf_HS_snoc]; rfl
      rw [e, sf_Mchain, sf_step hqr, sf_Mchain_smul, ih hl' zs hz', smul_smul,
        sf_sigma, sf_clrL, sf_sigma_setq hql, sf_clrL_setq hql]
      congr 1
      simp only [List.length_cons, pow_succ]; ring


/-! ## N7: sign link -/

theorem sf_dotSign_nil (n : ℕ) : dotSign [] n = 1 := by
  simp [dotSign, dotParity]

theorem sf_dotParity_cons (z : Bool) (zs : Record) (n : ℕ) :
    dotParity (z :: zs) n = xor (z && n.testBit 0) (dotParity zs (n / 2)) := by
  unfold dotParity
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
  simp only [List.filter_map]
  have h1 : ((fun i : ℕ => ((z :: zs).getD i false && n.testBit i)) ∘ Nat.succ)
      = fun i => (zs.getD i false && (n / 2).testBit i) := by
    funext i; simp [Nat.testBit_succ]
  rw [h1]
  generalize hm : (List.filter (fun i => zs.getD i false && (n / 2).testBit i) (List.range zs.length)).length = m
  have hg : (z :: zs).getD 0 false = z := rfl
  rw [hg]
  split_ifs with hp
  · have hp' : (z && n.testBit 0) = true := hp
    simp only [List.length_cons, List.length_map, hm, hp']
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h, Nat.add_mod]
  · have hp' : (z && n.testBit 0) = false := by simpa using hp
    simp only [List.length_map, hm, hp']
    simp

theorem sf_dotSign_cons (z : Bool) (zs : Record) (n : ℕ) :
    dotSign (z :: zs) n = (if z && n.testBit 0 then (-1 : ℂ) else 1) * dotSign zs (n / 2) := by
  unfold dotSign
  rw [sf_dotParity_cons]
  cases z && n.testBit 0 <;> cases dotParity zs (n/2) <;> simp

theorem sf_sigma_eq_dotSign {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    (l : List ℕ) (z : Record) (hz : z.length = l.length) (b : qs.Basis) (n : ℕ)
    (hn : ∀ (i : ℕ) (h : i < l.length), RegEncoding.bit (l[i]) b = n.testBit i) :
    sf_sigma l z b = dotSign z n := by
  induction l generalizing z n with
  | nil =>
    have : z = [] := List.length_eq_zero_iff.mp (by simpa using hz)
    subst this
    simp [sf_sigma, sf_dotSign_nil]
  | cons q l ih =>
    cases z with
    | nil => simp at hz
    | cons z0 zs =>
      have hz' : zs.length = l.length := by simpa using hz
      have h0 : RegEncoding.bit q b = n.testBit 0 := by
        exact hn 0 (by simp)
      have hn' : ∀ (i : ℕ) (h : i < l.length), RegEncoding.bit (l[i]) b = (n / 2).testBit i := by
        intro i hi
        have := hn (i+1) (by simpa using hi)
        simpa [Nat.testBit_succ] using this
      rw [sf_sigma, sf_dotSign_cons, ih (z := zs) (n := n/2) hz' hn', h0]

theorem sf_bit_qubits_get {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    (Bk : Reg) (b : qs.Basis) (i : ℕ) (h : i < Bk.qubits.length) :
    RegEncoding.bit (Bk.qubits[i]) b = (RegEncoding.toNat Bk b).testBit i := by
  exact RegEncoding.bit_eq_testBit_toNat Bk b ⟨i, h⟩

theorem sf_dotSign_mul_self (z : Record) (m : ℕ) : dotSign z m * dotSign z m = 1 := by
  unfold dotSign; split_ifs <;> simp

/-! ## N8: bank cleared, `A` untouched -/

theorem sf_bit_clrL (l : List ℕ) (b : qs.Basis) (q : ℕ) :
    RegEncoding.bit q (sf_clrL l b) = if q ∈ l then false else RegEncoding.bit q b := by
  induction l with
  | nil => simp [sf_clrL]
  | cons p l ih =>
    by_cases hqp : q = p
    · subst hqp
      simp only [sf_clrL, List.mem_cons, true_or, ite_true]
      rw [sf_bit_setq_self _ 0 (by norm_num)]; simp
    · simp only [sf_clrL, List.mem_cons, hqp, false_or]
      rw [sf_bit_setq_ne hqp, ih]

theorem sf_clrL_eq_writeNat (Bk : Reg) (b : qs.Basis) :
    sf_clrL Bk.qubits b = RegEncoding.writeNat Bk 0 b := by
  apply RegEncoding.basis_ext
  intro q
  rw [sf_bit_clrL]
  by_cases hq : q ∈ Bk.qubits
  · rw [ite_eq_left hq]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
    rw [sf_bit_qubits_get Bk _ i hi,
      RegEncoding.toNat_writeNat_of_lt Bk 0 b (by simp [ASize])]
    simp
  · rw [ite_eq_right hq, RegEncoding.bit_writeNat_out _ _ _ _ hq]

theorem sf_toNat_writeNat_disjoint {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] [MeasureClass qs]
    {A Bk : Reg} (hAB : A.qubits.Disjoint Bk.qubits) (v : ℕ) (b : qs.Basis) :
    RegEncoding.toNat A (RegEncoding.writeNat Bk v b) = RegEncoding.toNat A b := by
  exact Shor.W1.Lookup.toNat_writeNat_disjoint hAB v b

/-! ## N9: the ket case -/

theorem sf_ket_case {A Bk : Reg} {B : ℕ → ℕ} {U : Gate} {fix : Record → Gate}
    (hAB : A.qubits.Disjoint Bk.qubits)
    (hU : UncomputeSpec (qs := qs) A Bk B U) (hfix : FixSpec (qs := qs) A B fix)
    (b : qs.Basis) (hb : RegEncoding.toNat Bk b = B (RegEncoding.toNat A b))
    (z : Record) (hz : z.length = Bk.width) :
    qs.eval (fix z) (sf_Mchain Bk.qubits z (qs.eval (H_reg Bk) (qs.ket b))) =
      sf_c ^ Bk.width • qs.eval U (qs.ket b) := by
  have hl : Bk.qubits.Nodup := Bk.nodup
  have hz' : z.length = Bk.qubits.length := hz
  have hH : qs.eval (H_reg Bk) (qs.ket b) = sf_HS Bk.qubits.reverse b := by
    have := sf_HK Bk.qubits.reverse b
    rw [List.reverse_reverse] at this
    rw [sf_H_reg_eq]; exact this
  rw [hH, sf_chain hl z hz' b]
  have hσ : sf_sigma Bk.qubits z b = dotSign z (B (RegEncoding.toNat A b)) := by
    rw [← hb]
    exact sf_sigma_eq_dotSign Bk.qubits z hz' b _ (fun i h => sf_bit_qubits_get Bk b i h)
  have hx : Nat.xor (B (RegEncoding.toNat A b)) (B (RegEncoding.toNat A b)) = 0 := Nat.xor_self _
  rw [hσ, sf_clrL_eq_writeNat, QSemantics.eval_smul, hfix, hU, hb, hx,
    sf_toNat_writeNat_disjoint hAB]
  rw [smul_smul, mul_assoc, sf_dotSign_mul_self]
  simp [Reg.width]

/-! ## N10: last bits -/

theorem sf_lastBits_append (ℓ : ℕ) (r z : Record) (hz : z.length = ℓ) : lastBits ℓ (r ++ z) = z := by
  subst hz
  simp [lastBits]

/-! ## N11: linearity reduction via `CleanClosure` -/

theorem sf_cleanClosure_case {A Bk : Reg} {B : ℕ → ℕ} {U : Gate} {fix : Record → Gate}
    (hAB : A.qubits.Disjoint Bk.qubits)
    (hU : UncomputeSpec (qs := qs) A Bk B U) (hfix : FixSpec (qs := qs) A B fix)
    (z : Record) (hz : z.length = Bk.width) (φ : qs.State)
    (hφ : CleanClosure (fun b => RegEncoding.toNat Bk b = B (RegEncoding.toNat A b)) φ) :
    qs.eval (fix z) (sf_Mchain Bk.qubits z (qs.eval (H_reg Bk) φ)) =
      sf_c ^ Bk.width • qs.eval U φ := by
  induction hφ with
  | zero =>
    simp [sf_Mchain_zero]
  | ket b h => exact sf_ket_case hAB hU hfix b h z hz
  | add hψ hχ ihψ ihχ =>
    rw [QSemantics.eval_add, sf_Mchain_add, QSemantics.eval_add, ihψ, ihχ,
      QSemantics.eval_add, smul_add]
  | smul a hψ ih =>
    rw [QSemantics.eval_smul, sf_Mchain_smul, QSemantics.eval_smul, ih,
      QSemantics.eval_smul, smul_comm]

/-! ## N13: the constant -/

theorem sf_c_pow (w : ℕ) : sf_c ^ w = ((1 / Real.sqrt (2 ^ w) : ℝ) : ℂ) := by
  unfold sf_c
  rw [← Complex.ofReal_pow]
  congr 1
  rw [one_div_pow]
  congr 1
  have h2 : (2:ℝ)^w = (√2^w)^2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [h2, Real.sqrt_sq (by positivity)]

/-! ## N12: assembly, for any lowerer etc. (the erase's branch formula) -/

theorem sf_erase_branch (L : PhaseProductLowerer) (hL : L.policy.Admissible)
    (A Bk : Reg) (B : ℕ → ℕ) (U : Gate) (fix : Record → Gate) (hc : ∀ z, Classical (fix z))
    (hAB : A.qubits.Disjoint Bk.qubits)
    (hU : UncomputeSpec (qs := qs) A Bk B U) (hfix : FixSpec (qs := qs) A B fix)
    (ψ : MState qs)
    (hbank : ∀ r, CleanClosure (fun b => RegEncoding.toNat Bk b = B (RegEncoding.toNat A b)) (ψ r))
    (r z : Record) (hz : z.length = Bk.width) :
    (eraseX L Bk fix hc).eval ψ (r ++ z) = ((1 / Real.sqrt (2 ^ Bk.width) : ℝ) : ℂ) • qs.eval U (ψ r) := by
  have hz' : z.length = Bk.qubits.length := hz
  simp only [eraseX, MGateX.eval]
  rw [evalL_lowC hL, sf_lastBits_append _ r z hz]
  have := sf_eval_measureList (qs := qs) Bk.qubits ((MGateX.unitary (H_reg Bk)).eval ψ) r z hz'
  simp only [MGateX.eval] at this
  rw [this, sf_cleanClosure_case hAB hU hfix z hz _ (hbank r), sf_c_pow]

end Shor.VE2

/-! ## C1 -/

theorem sf_erase_block (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    [MeasureClass qs] : Shor.VE2.EraseBlock qs := by
  intro L hL A Bk B U fix hc hAB _hB hU hfix k ψ _hψ hbank r z _hr hz
  exact Shor.VE2.sf_erase_branch L hL A Bk B U fix hc hAB hU hfix ψ hbank r z hz


namespace Shor.VE2.Reference
open Shor Shor.VE2

/-- Reference-name alias (`packages/VE-P6/_judge/Reference.lean`). -/
theorem ve_p6_main (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    [MeasureClass qs] : EraseBlock qs :=
  sf_erase_block qs

end Shor.VE2.Reference

/-- info: 'Shor.VE2.Reference.ve_p6_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Reference.ve_p6_main
