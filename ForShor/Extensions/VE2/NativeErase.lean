import ForShor.Extensions.VE2.LoweredErase
import ForShor.Extensions.VE2.LoweredPure
import ForShor.Extensions.VE2.LoweredPureOps
import ForShor.Extensions.VE2.Proofs.Erase

/-!
# Native measured bank erase (VE-Q1b)

Adapted from `sf_runs/VE-Q1b/run1/lean/Final.lean`. The bank measurement contributes
a sign which the one-hot and unary trees cancel before the one-hot tree is undone.
-/

set_option warningAsError true

open Shor Shor.W1

namespace Shor.VE2.Native

namespace EraseProof

section SF

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-! ## New helper definitions (sf_) -/

/-- Value of a list of qubits read most-significant first. -/
def sf_msbVal (bits : List ℕ) (b : qs.Basis) : ℕ :=
  bits.foldl (fun acc q => 2 * acc + (RegEncoding.bit q b).toNat) 0

/-- Basis-level action of the permutation-type primitives (x, cx, and, andAdj); identity on the rest. -/
def sf_stepB : NOp → qs.Basis → qs.Basis
  | .x q, b => flipB q b
  | .cx c t, b => if RegEncoding.bit c b then flipB t b else b
  | .and c₁ c₂ t v₁ v₂, b => andB c₁ c₂ t v₁ v₂ b
  | .andAdj c₁ c₂ t v₁ v₂, b => andB c₁ c₂ t v₁ v₂ b
  | _, b => b

/-- Basis-level run of a program (head first). -/
def sf_runB : NProg → qs.Basis → qs.Basis
  | [], b => b
  | o :: p, b => sf_runB p (sf_stepB o b)

/-- Only x, cx, and. -/
def sf_PermOnly (p : NProg) : Prop :=
  ∀ o ∈ p, (∃ q, o = NOp.x q) ∨ (∃ c t, o = NOp.cx c t) ∨ (∃ c₁ c₂ t v₁ v₂, o = NOp.and c₁ c₂ t v₁ v₂)

/-- Every `and` of `p` has distinct qubits and a clear target when reached from `b`; every `cx` has `c ≠ t`. -/
def sf_Good : NProg → qs.Basis → Prop
  | [], _ => True
  | o :: p, b =>
      (match o with
        | .and c₁ c₂ t _ _ => c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t ∧ RegEncoding.bit t b = false
        | .cx c t => c ≠ t
        | _ => True) ∧ sf_Good p (sf_stepB o b)

/-- The undo of a program: reversed, each primitive inverted. -/
def sf_undo (p : NProg) : NProg := p.reverse.map NOp.inv

/-- Resolve record-controlled `ffz` at a fixed record `r`: a CZ if it fires, nothing otherwise. -/
def sf_resolve (r : Record) : NProg → NProg
  | [] => []
  | o :: p => (match o with
      | .ffz f a b => if f r then [NOp.cz a b] else []
      | o => [o]) ++ sf_resolve r p

/-- All non-pure operations are `ffz` constant on extensions of records of length `k`. -/
def sf_FFOnly (k : ℕ) (p : NProg) : Prop :=
  ∀ o ∈ p, o.Pure ∨ ∃ f a b, o = NOp.ffz f a b ∧ ∀ r y : Record, r.length = k → f (r ++ y) = f r

/-- The erase after the bank measurement. -/
def sf_tail (A bank oh anc : Reg) (B : ℕ → ℕ) (o : ℕ) : NProg :=
  oneHotOps oh (loBits A) ++
    unaryIter (eraseLeaf oh (A.width / 2) o bank.width B) (hiBits A) anc.qubits ++ oneHotUndo oh (loBits A)

/-! ## N1: program algebra -/

theorem sf_N1_eval_append (p q : NProg) (ψ : MState qs) :
    (NProg.toX (p ++ q)).eval ψ = (NProg.toX q).eval ((NProg.toX p).eval ψ) := by
  induction p generalizing ψ with
  | nil =>
    show (NProg.toX q).eval ψ = (NProg.toX q).eval (fun r => LowerGateClass.evalL LowGate.id (ψ r))
    simp only [LowerGateClass.evalL_id]
  | cons o p ih =>
    show (NProg.toX (p ++ q)).eval (o.toX.eval ψ) = (NProg.toX q).eval ((NProg.toX p).eval (o.toX.eval ψ))
    exact ih _

theorem sf_numMeas_zero (p : NProg) (h : ∀ o ∈ p, o.numMeas = 0) : p.numMeas = 0 := by
  induction p with
  | nil => rfl
  | cons o p ih =>
    rw [numMeas_cons, h o (by simp), ih (fun o' h' => h o' (by simp [h']))]

theorem sf_N1_numMeas_oneHotOps (oh : Reg) (bits : List ℕ) : (oneHotOps oh bits).numMeas = 0 := by
  apply sf_numMeas_zero
  intro o ho
  cases bits with
  | nil => simp [oneHotOps] at ho
  | cons b₀ rest =>
    simp only [oneHotOps, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
      List.not_mem_nil, or_false] at ho
    rcases ho with (rfl | rfl | rfl) | ⟨d, _, i, _, (rfl | rfl | rfl)⟩ <;> rfl

theorem sf_numMeas_revinv (p : NProg) :
    NProg.numMeas (p.reverse.map NOp.inv) = (p.map fun o => (NOp.inv o).numMeas).sum := by
  simp [NProg.numMeas, List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def]

theorem sf_count_inner (oh : Reg) (rest : List ℕ) (d m : ℕ) :
    (((List.range m).flatMap fun i =>
        [NOp.and (ohQ oh (d + 1) i) (rest.getD d 0) (ohQ oh (d + 2) (2 * i + 1)) true true,
          NOp.cx (ohQ oh (d + 1) i) (ohQ oh (d + 2) (2 * i)),
          NOp.cx (ohQ oh (d + 2) (2 * i + 1)) (ohQ oh (d + 2) (2 * i))]).map
        fun o => (NOp.inv o).numMeas).sum = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih]
    simp [NOp.inv, NOp.numMeas]

theorem sf_count_outer (oh : Reg) (rest : List ℕ) (n : ℕ) :
    (((List.range n).flatMap fun d' =>
        (List.range (2 ^ (d' + 1))).flatMap fun i =>
          [NOp.and (ohQ oh (d' + 1) i) (rest.getD d' 0) (ohQ oh (d' + 2) (2 * i + 1)) true true,
            NOp.cx (ohQ oh (d' + 1) i) (ohQ oh (d' + 2) (2 * i)),
            NOp.cx (ohQ oh (d' + 2) (2 * i + 1)) (ohQ oh (d' + 2) (2 * i))]).map
        fun o => (NOp.inv o).numMeas).sum = 2 ^ (n + 1) - 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [sf_count_inner]
    have h1 : 2 ≤ 2 ^ (n + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
    omega

theorem sf_N1_numMeas_oneHotUndo (oh : Reg) (bits : List ℕ) (h : 1 ≤ bits.length) :
    (oneHotUndo oh bits).numMeas = 2 ^ bits.length - 2 := by
  cases bits with
  | nil => simp at h
  | cons b₀ rest =>
    rw [oneHotUndo, sf_numMeas_revinv, oneHotOps, List.map_append, List.sum_append, sf_count_outer,
      List.length_cons]
    simp [NOp.inv, NOp.numMeas]

theorem sf_numMeas_segtree (act : ℕ → ℕ → NProg) (hact : ∀ l c, (act l c).numMeas = 0) :
    ∀ (sel anc : List ℕ) (ctl l : ℕ), sel.length ≤ anc.length →
      (segtree act ctl sel anc l).numMeas = 2 ^ sel.length - 1
  | [], anc, ctl, l, _ => by simp [segtree, hact]
  | sq :: sel, [], ctl, l, h => by simp at h
  | sq :: sel, a :: anc, ctl, l, h => by
    have h' : sel.length ≤ anc.length := by simpa using h
    simp only [segtree, NProg.numMeas_append, sf_numMeas_segtree act hact sel anc _ _ h']
    have h1 : 1 ≤ 2 ^ sel.length := Nat.one_le_two_pow
    have h2 : 2 ^ (sel.length + 1) = 2 * 2 ^ sel.length := by rw [pow_succ]; ring
    simp only [NProg.numMeas, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, NOp.numMeas,
      List.length_cons, h2]
    omega

/-- Skeleton fix: added `hlen` (without it `unaryIter` drops the subtrees when `anc` is too short, e.g.
`sel = [a,b,c]`, `anc = []` gives `numMeas = 0 ≠ 6`). -/
theorem sf_N1_numMeas_unaryIter (act : ℕ → ℕ → NProg) (hact : ∀ l c, (act l c).numMeas = 0)
    (sel anc : List ℕ) (h : 1 ≤ sel.length) (hlen : sel.length ≤ anc.length + 1) :
    (unaryIter act sel anc).numMeas = 2 ^ sel.length - 2 := by
  cases sel with
  | nil => simp at h
  | cons s₀ sel =>
    have h' : sel.length ≤ anc.length := by simpa using hlen
    simp only [unaryIter, NProg.numMeas_append, sf_numMeas_segtree act hact sel anc _ _ h']
    have h1 : 1 ≤ 2 ^ sel.length := Nat.one_le_two_pow
    have h2 : 2 ^ (sel.length + 1) = 2 * 2 ^ sel.length := by rw [pow_succ]; ring
    simp only [NProg.numMeas, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, NOp.numMeas,
      List.length_cons, h2]
    omega

theorem sf_N1_eraseN (A bank oh anc : Reg) (B : ℕ → ℕ) (o : ℕ) :
    eraseN A bank oh anc B o =
      (bank.qubits.map NOp.h ++ bank.qubits.map NOp.meas) ++ sf_tail A bank oh anc B o := by
  simp [eraseN, sf_tail, List.append_assoc]

theorem sf_N1_tail_numMeas (A bank oh anc : Reg) (B : ℕ → ℕ) (o : ℕ) (hA : 2 ≤ A.width)
    (hanc : anc.width + 1 = A.width - A.width / 2) :
    (sf_tail A bank oh anc B o).numMeas = eraseAndSlots A.width := by
  have hw : A.qubits.length = A.width := rfl
  have hlo : (loBits A).length = A.width / 2 := by
    simp only [loBits, List.length_reverse, List.length_take, hw]; omega
  have hhi : (hiBits A).length = A.width - A.width / 2 := by
    simp only [hiBits, List.length_reverse, List.length_drop, hw]
  have hleaf : ∀ l c, (eraseLeaf oh (A.width / 2) o bank.width B l c).numMeas = 0 := by
    intro l c
    apply sf_numMeas_zero
    intro x hx
    simp only [eraseLeaf, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx
    rfl
  have hancl : anc.qubits.length = anc.width := rfl
  rw [sf_tail, NProg.numMeas_append, NProg.numMeas_append, sf_N1_numMeas_oneHotOps,
    sf_N1_numMeas_unaryIter _ hleaf _ _ (by omega) (by omega), sf_N1_numMeas_oneHotUndo _ _ (by omega),
    hhi, hlo, eraseAndSlots]
  omega

/-! ## N2: the bank part -/

theorem sf_toX_map_h (l : List ℕ) (ψ : MState qs) (r : Record) :
    (NProg.toX (l.map NOp.h)).eval ψ r = LowerGateClass.evalL (NProg.coh (l.map NOp.h)) (ψ r) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons q l ih =>
    show (NProg.toX (l.map NOp.h)).eval (fun r => LowerGateClass.evalL (LowGate.H q) (ψ r)) r =
      LowerGateClass.evalL (LowGate.H q ;; NProg.coh (l.map NOp.h)) (ψ r)
    rw [ih, LowerGateClass.evalL_seq]

omit [MeasureClass qs] in
theorem sf_HN_ket (l : List ℕ) (b : qs.Basis) :
    LowerGateClass.evalL (NProg.coh (l.map NOp.h)) (qs.ket b) = sf_HS l b := by
  induction l generalizing b with
  | nil => simp [NProg.coh, sf_HS, LowerGateClass.evalL_id]
  | cons q l ih =>
    show LowerGateClass.evalL (LowGate.H q ;; NProg.coh (l.map NOp.h)) (qs.ket b) = _
    rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_H_ket, LowerGateClass.evalL_smul,
      LowerGateClass.evalL_add, LowerGateClass.evalL_smul, ih, ih, sf_HS, sf_c_eq]
    rfl

variable [GateSemanticsFacts qs]

theorem sf_HS_reverse (l : List ℕ) (b : qs.Basis) : sf_HS l.reverse b = sf_HS l b := by
  induction l generalizing b with
  | nil => rfl
  | cons q l ih => rw [List.reverse_cons, sf_HS_snoc, ih, ih, sf_HS]

theorem sf_mrbL_ket (q : ℕ) (z : Bool) (b : qs.Basis) :
    measureResetBranchL q z (qs.ket b) =
      if RegEncoding.bit q b = z then qs.ket (sf_setq q 0 b) else 0 := by
  have hb : ∀ (h : RegEncoding.bit q b = false), sf_setq q 0 b = b := by
    intro h
    apply RegEncoding.basis_ext; intro p
    by_cases hp : p = q
    · subst hp; rw [sf_bit_setq_self _ _ (by norm_num)]; simp [h]
    · exact sf_bit_setq_ne hp _ _
  cases z
  · simp only [measureResetBranchL, Bool.false_eq_true, ite_false, MeasureClass.measProj_ket, sf_toNat_qubitReg]
    by_cases h : RegEncoding.bit q b = false
    · simp [h, hb h]
    · simp [h]
  · simp only [measureResetBranchL, ite_true, MeasureClass.measProj_ket, sf_toNat_qubitReg]
    by_cases h : RegEncoding.bit q b = true
    · simp [h, LowerGateClass.evalL_X_ket, sf_setq]
    · simp [h]

theorem sf_mrbL_ket_eq (q : ℕ) (z : Bool) (b : qs.Basis) :
    measureResetBranchL q z (qs.ket b) = measureResetBranch q z (qs.ket b) := by
  rw [sf_mrbL_ket, sf_mrb_ket]

section
omit [GateSemanticsFacts qs]

/-- Measure chain with the lowered measure-reset branch (the native semantics). -/
noncomputable def sf_MchainL : List ℕ → List Bool → qs.State → qs.State
  | [], _, φ => φ
  | _ :: _, [], _ => 0
  | q :: l, b :: z, φ => sf_MchainL l z (measureResetBranchL q b φ)

theorem sf_MchainL_add (l : List ℕ) (z : List Bool) (φ χ : qs.State) :
    sf_MchainL l z (φ + χ) = sf_MchainL l z φ + sf_MchainL l z χ := by
  induction l generalizing z φ χ with
  | nil => simp [sf_MchainL]
  | cons q l ih =>
    cases z with
    | nil => simp [sf_MchainL]
    | cons b z => simp only [sf_MchainL, measureResetBranchL_add, ih]

theorem sf_MchainL_smul (l : List ℕ) (z : List Bool) (a : ℂ) (φ : qs.State) :
    sf_MchainL l z (a • φ) = a • sf_MchainL l z φ := by
  induction l generalizing z φ with
  | nil => simp [sf_MchainL]
  | cons q l ih =>
    cases z with
    | nil => simp [sf_MchainL]
    | cons b z => simp only [sf_MchainL, measureResetBranchL_smul, ih]

theorem sf_MchainL_zero (l : List ℕ) (z : List Bool) :
    sf_MchainL l z (0 : qs.State) = 0 := by
  simpa using sf_MchainL_smul (qs := qs) l z 0 0

end

theorem sf_MchainL_ket (l : List ℕ) (z : List Bool) (b : qs.Basis) :
    sf_MchainL l z (qs.ket b) = sf_Mchain l z (qs.ket b) := by
  induction l generalizing z b with
  | nil => rfl
  | cons q l ih =>
    cases z with
    | nil => rfl
    | cons zz z =>
      simp only [sf_MchainL, sf_Mchain, sf_mrbL_ket, sf_mrb_ket]
      split_ifs
      · exact ih _ _
      · rw [sf_MchainL_zero, sf_Mchain_zero]

theorem sf_MchainL_HS (l : List ℕ) (z : List Bool) (l' : List ℕ) (b : qs.Basis) :
    sf_MchainL l z (sf_HS l' b) = sf_Mchain l z (sf_HS l' b) := by
  induction l' generalizing b with
  | nil => exact sf_MchainL_ket l z b
  | cons q l' ih =>
    simp only [sf_HS, sf_MchainL_smul, sf_MchainL_add, sf_Mchain_smul, sf_Mchain_add, ih]

/-- On the clean closure (span of kets) the lowered and the gate-level chains agree. -/
theorem sf_N2_bridge (l : List ℕ) (z : List Bool) (P : qs.Basis → Prop) (φ : qs.State)
    (hφ : CleanClosure P φ) :
    sf_MchainL l z (LowerGateClass.evalL (NProg.coh (l.map NOp.h)) φ) =
      sf_Mchain l z (LowerGateClass.evalL (NProg.coh (l.map NOp.h)) φ) := by
  induction hφ with
  | zero => rw [MGate.lowGate_evalL_zero_state, sf_MchainL_zero, sf_Mchain_zero]
  | ket b _ => rw [sf_HN_ket, sf_MchainL_HS]
  | add _ _ ih1 ih2 =>
    rw [LowerGateClass.evalL_add, sf_MchainL_add, sf_Mchain_add, ih1, ih2]
  | smul a _ ih => rw [LowerGateClass.evalL_smul, sf_MchainL_smul, sf_Mchain_smul, ih]

section
omit [GateSemanticsFacts qs]

theorem sf_eval_measN (l : List ℕ) (Φ : MState qs) (r z : Record) (hz : z.length = l.length) :
    (NProg.toX (l.map NOp.meas)).eval Φ (r ++ z) = sf_MchainL l z (Φ r) := by
  induction l generalizing Φ r z with
  | nil =>
    have : z = [] := List.length_eq_zero_iff.mp (by simpa using hz)
    subst this
    show LowerGateClass.evalL LowGate.id (Φ (r ++ [])) = _
    simp [sf_MchainL, LowerGateClass.evalL_id]
  | cons q l ih =>
    cases z with
    | nil => simp at hz
    | cons b z' =>
      have hz' : z'.length = l.length := by simpa using hz
      have e : r ++ b :: z' = (r ++ [b]) ++ z' := by simp
      rw [e]
      show (NProg.toX (l.map NOp.meas)).eval ((MLowGateX.measureReset q).eval Φ) ((r ++ [b]) ++ z') = _
      rw [ih _ _ _ hz']
      show sf_MchainL l z' (if h : r ++ [b] = [] then 0 else
        measureResetBranchL q ((r ++ [b]).getLast h) (Φ (r ++ [b]).dropLast)) = _
      rw [dite_eq_right (by simp)]
      simp [sf_MchainL]

theorem sf_measN_other (l : List ℕ) :
    ∀ (k : ℕ) (Φ : MState qs), (∀ r : Record, r.length ≠ k → Φ r = 0) →
      ∀ x : Record, x.length ≠ k + l.length → (NProg.toX (l.map NOp.meas)).eval Φ x = 0 := by
  induction l with
  | nil =>
    intro k Φ hΦ x hx
    show LowerGateClass.evalL LowGate.id (Φ x) = 0
    rw [LowerGateClass.evalL_id]; exact hΦ x (by simpa using hx)
  | cons q l ih =>
    intro k Φ hΦ x hx
    show (NProg.toX (l.map NOp.meas)).eval ((MLowGateX.measureReset q).eval Φ) x = 0
    apply ih (k + 1)
    · intro y hy
      show (if h : y = [] then 0 else measureResetBranchL q (y.getLast h) (Φ y.dropLast)) = 0
      by_cases h0 : y = []
      · rw [dite_eq_left h0]
      · rw [dite_eq_right h0]
        have hl : y.dropLast.length ≠ k := by
          rw [List.length_dropLast]
          have : y.length ≠ 0 := fun h' => h0 (List.eq_nil_of_length_eq_zero h')
          omega
        rw [hΦ _ hl, measureResetBranchL_zero]
    · simp only [List.length_cons] at hx; omega

/-- Skeleton fix: the right side uses the lowered chain `sf_MchainL` (the native measure-reset is
`measureResetBranchL`, which agrees with `measureResetBranch` only on the span of kets; see `sf_N2_bridge` and
`sf_N2_branch` for the gate-level form under a `CleanClosure` hypothesis). -/
theorem sf_N2_branchL (bank : Reg) (ψ : MState qs) (r z : Record) (hz : z.length = bank.width) :
    ((NProg.toX (bank.qubits.map NOp.meas)).eval ((NProg.toX (bank.qubits.map NOp.h)).eval ψ)) (r ++ z) =
      sf_MchainL bank.qubits z (LowerGateClass.evalL (NProg.coh (bank.qubits.map NOp.h)) (ψ r)) := by
  rw [sf_eval_measN _ _ _ _ hz, sf_toX_map_h]

end

/-- Skeleton fix: added `hP : CleanClosure P (ψ r)` (needed to pass from `measureResetBranchL` to
`measureResetBranch`, which the abstract classes relate only on kets). -/
theorem sf_N2_branch (bank : Reg) (ψ : MState qs) (r z : Record) (hz : z.length = bank.width)
    (P : qs.Basis → Prop) (hP : CleanClosure P (ψ r)) :
    ((NProg.toX (bank.qubits.map NOp.meas)).eval ((NProg.toX (bank.qubits.map NOp.h)).eval ψ)) (r ++ z) =
      sf_Mchain bank.qubits z (LowerGateClass.evalL (NProg.coh (bank.qubits.map NOp.h)) (ψ r)) := by
  rw [sf_N2_branchL _ _ _ _ hz, sf_N2_bridge _ _ P _ hP]

theorem sf_N2_ket (A bank : Reg) (B : ℕ → ℕ) (_hAB : A.qubits.Disjoint bank.qubits) (z : Record)
    (hz : z.length = bank.width) (b : qs.Basis) (hb : RegEncoding.toNat bank b = B (RegEncoding.toNat A b)) :
    sf_Mchain bank.qubits z (LowerGateClass.evalL (NProg.coh (bank.qubits.map NOp.h)) (qs.ket b)) =
      sf_c ^ bank.width • (dotSign z (B (RegEncoding.toNat A b)) • qs.ket (sf_clrL bank.qubits b)) := by
  have hz' : z.length = bank.qubits.length := hz
  rw [sf_HN_ket, ← sf_HS_reverse, sf_chain bank.nodup z hz' b, smul_smul]
  have hσ : sf_sigma bank.qubits z b = dotSign z (B (RegEncoding.toNat A b)) := by
    rw [← hb]
    exact sf_sigma_eq_dotSign bank.qubits z hz' b _ (fun i h => sf_bit_qubits_get bank b i h)
  rw [hσ]; rfl

omit [GateSemanticsFacts qs] in
theorem sf_N2_other (bank : Reg) (o : ℕ) (ψ : MState qs) (x : Record)
    (hψ : ∀ r : Record, r.length ≠ o → ψ r = 0)
    (hx : x.length ≠ o + bank.width) :
    ((NProg.toX (bank.qubits.map NOp.meas)).eval ((NProg.toX (bank.qubits.map NOp.h)).eval ψ)) x = 0 := by
  apply sf_measN_other bank.qubits o _ _ x hx
  intro r hr
  rw [sf_toX_map_h, hψ r hr, MGate.lowGate_evalL_zero_state]

section
omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-! ## N8: address arithmetic -/

theorem sf_msbVal_snoc (l : List ℕ) (q : ℕ) (b : qs.Basis) :
    sf_msbVal (l ++ [q]) b = 2 * sf_msbVal l b + (RegEncoding.bit q b).toNat := by
  simp [sf_msbVal, List.foldl_append]

theorem sf_msbVal_rev (b : qs.Basis) (l : List ℕ) :
    ∀ (m : ℕ), (∀ (i : ℕ) (hi : i < l.length), RegEncoding.bit (l[i]) b = m.testBit i) →
      sf_msbVal l.reverse b = m % 2 ^ l.length := by
  induction l with
  | nil => intro m _; simp [sf_msbVal, Nat.mod_one]
  | cons q l ih =>
    intro m h
    have h0 : RegEncoding.bit q b = m.testBit 0 := h 0 (by simp)
    have h' : ∀ (i : ℕ) (hi : i < l.length), RegEncoding.bit (l[i]) b = (m / 2).testBit i := by
      intro i hi
      have := h (i + 1) (by simpa using hi)
      simpa [Nat.testBit_succ] using this
    rw [List.reverse_cons, sf_msbVal_snoc, ih (m / 2) h', h0, List.length_cons, pow_succ, mul_comm _ 2,
      Nat.mod_mul]
    have : (m.testBit 0).toNat = m % 2 := by
      rcases Nat.mod_two_eq_zero_or_one m with h2 | h2 <;> simp [Nat.testBit_zero, h2]
    rw [this]; ring

end

theorem sf_lo_val (A : Reg) (b : qs.Basis) :
    sf_msbVal (loBits A) b = RegEncoding.toNat A b % 2 ^ (A.width / 2) := by
  have hw : A.qubits.length = A.width := rfl
  have hlen : (A.qubits.take (A.width / 2)).length = A.width / 2 := by
    simp only [List.length_take, hw]; omega
  rw [loBits, sf_msbVal_rev b _ (RegEncoding.toNat A b), hlen]
  intro i hi
  rw [List.getElem_take]
  exact sf_bit_qubits_get A b i (by omega)

theorem sf_hi_val (A : Reg) (b : qs.Basis) :
    sf_msbVal (hiBits A) b = RegEncoding.toNat A b / 2 ^ (A.width / 2) := by
  have hw : A.qubits.length = A.width := rfl
  have hlen : (A.qubits.drop (A.width / 2)).length = A.width - A.width / 2 := by
    simp only [List.length_drop, hw]
  rw [hiBits, sf_msbVal_rev b _ (RegEncoding.toNat A b / 2 ^ (A.width / 2)), hlen]
  · apply Nat.mod_eq_of_lt
    have hlt : RegEncoding.toNat A b < 2 ^ A.width := by
      have := RegEncoding.toNat_lt_ASize A b
      simpa [ASize, regSize, Reg.width] using this
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    have : A.width - A.width / 2 + A.width / 2 = A.width := by omega
    rw [this]; exact hlt
  · intro i hi
    rw [List.getElem_drop, sf_bit_qubits_get A b _ (by omega), Nat.testBit_div_two_pow, Nat.add_comm]

theorem sf_N8_addr (A : Reg) (b : qs.Basis) :
    RegEncoding.toNat A b = sf_msbVal (loBits A) b + 2 ^ (A.width / 2) * sf_msbVal (hiBits A) b := by
  rw [sf_lo_val, sf_hi_val, Nat.mod_add_div]

theorem sf_N8_bounds (A : Reg) (b : qs.Basis) : sf_msbVal (loBits A) b < 2 ^ (A.width / 2) := by
  rw [sf_lo_val]; exact Nat.mod_lt _ (by positivity)

end SF

/-- coherent reading of an op on the branch with record `r`: `ffz` becomes the CZ iff its flag holds at `r`. -/
def opCohAt (r : Record) : NOp → LowGate
  | .ffz f a b => if f r then czL a b else LowGate.id
  | o => o.coh

def progCohAt (r : Record) : NProg → LowGate
  | [] => LowGate.id
  | o :: p => opCohAt r o ;; progCohAt r p

/-- allowed ops: Pure, or `ffz f` with `f` constant on extensions of records of length >= k. -/
def PureFF (k : ℕ) : NOp → Prop
  | .ffz f _ _ => ∀ r y : Record, k ≤ r.length → f (r ++ y) = f r
  | o => o.Pure

section PFF

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

def AndOKAt (r : Record) : NProg → qs.State → Prop
  | [], _ => True
  | o :: p, φ => (match o with
        | .andAdj c₁ c₂ t v₁ v₂ => c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t ∧ CleanClosure (AndHolds (qs := qs) c₁ c₂ t v₁ v₂) φ
        | _ => True) ∧ AndOKAt r p (LowerGateClass.evalL (opCohAt r o) φ)

theorem sf_pureFF_mono {k k' : ℕ} (hk : k ≤ k') : ∀ o : NOp, PureFF k o → PureFF k' o
  | .ffz _ _ _, h => fun r y hr => h r y (le_trans hk hr)
  | .x _, h => h
  | .cx _ _, h => h
  | .cz _ _, h => h
  | .h _, h => h
  | .rot _ _ _, h => h
  | .and _ _ _ _ _, h => h
  | .andAdj _ _ _ _ _, h => h
  | .meas _, h => h
  | .ffrot _ _ _ _, h => h
  | .When _ _, h => h

theorem sf_cohAt_ext {k : ℕ} {r : Record} (hr : k ≤ r.length) (z : Record) :
    ∀ o : NOp, PureFF k o → opCohAt (r ++ z) o = opCohAt r o := by
  intro o ho
  cases o with
  | ffz f a b => simp only [opCohAt, ho r z hr]
  | _ => rfl

theorem sf_andOKAt_ext {k : ℕ} {r : Record} (hr : k ≤ r.length) (z : Record) :
    ∀ (p : NProg), (∀ o ∈ p, PureFF k o) → ∀ {φ : qs.State}, AndOKAt r p φ → AndOKAt (r ++ z) p φ
  | [], _, _, _ => trivial
  | o :: p, hp, φ, ⟨h1, h2⟩ => by
    refine ⟨h1, ?_⟩
    rw [sf_cohAt_ext hr z o (hp o (by simp))]
    exact sf_andOKAt_ext hr z p (fun o' h' => hp o' (by simp [h'])) h2

theorem sf_andOKAt_smul (r : Record) : ∀ (p : NProg) (a : ℂ) {φ : qs.State}, AndOKAt r p φ → AndOKAt r p (a • φ)
  | [], _, _, _ => trivial
  | o :: p, a, φ, ⟨h1, h2⟩ => by
    refine ⟨?_, ?_⟩
    · cases o <;> try trivial
      case andAdj c₁ c₂ t v₁ v₂ =>
        exact ⟨h1.1, h1.2.1, h1.2.2.1, CleanClosure.smul a h1.2.2.2⟩
    · rw [LowerGateClass.evalL_smul]
      exact sf_andOKAt_smul r p a h2

theorem sf_andOKAt_zero_of (r r' : Record) :
    ∀ (p : NProg) {φ : qs.State}, AndOKAt r p φ → AndOKAt r' p (0 : qs.State)
  | [], _, _ => trivial
  | o :: p, φ, ⟨h1, h2⟩ => by
    refine ⟨?_, ?_⟩
    · cases o <;> try trivial
      case andAdj c₁ c₂ t v₁ v₂ => exact ⟨h1.1, h1.2.1, h1.2.2.1, CleanClosure.zero⟩
    · rw [MGate.lowGate_evalL_zero_state]
      exact sf_andOKAt_zero_of r r' p h2

theorem sf_andOK_single {r : Record} {o : NOp} {φ : qs.State} (h : AndOKAt r [o] φ) : AndOK [o] φ := by
  refine ⟨?_, trivial⟩
  cases o <;> first | trivial | exact h.1

variable [MeasureClass qs]

theorem sf_step (o : NOp) (k : ℕ) (ho : PureFF k o) (ψ : MState qs)
    (hsupp : ∀ r : Record, r.length ≠ k → ψ r = 0)
    (hAnd : ∀ r : Record, r.length = k → AndOKAt r [o] (ψ r)) :
    (∀ r z : Record, r.length = k → z.length = o.numMeas →
      o.toX.eval ψ (r ++ z) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ o.numMeas • LowerGateClass.evalL (opCohAt r o) (ψ r)) ∧
    (∀ x : Record, x.length ≠ k + o.numMeas → o.toX.eval ψ x = 0) := by
  have gen : o.Pure → (∀ r, opCohAt r o = o.coh) →
      (∀ r z : Record, r.length = k → z.length = o.numMeas →
        o.toX.eval ψ (r ++ z) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ o.numMeas • LowerGateClass.evalL (opCohAt r o) (ψ r)) ∧
      (∀ x : Record, x.length ≠ k + o.numMeas → o.toX.eval ψ x = 0) := by
    intro hpure hc
    have hA' : ∀ r, AndOK [o] (ψ r) := by
      intro r
      by_cases hr : r.length = k
      · exact sf_andOK_single (hAnd r hr)
      · have h0 := hAnd (List.replicate k false) (by simp)
        rw [hsupp r hr, show (0 : qs.State) = (0 : ℂ) • ψ (List.replicate k false) by rw [zero_smul]]
        exact andOK_smul [o] 0 (sf_andOK_single h0)
    obtain ⟨hA, hB⟩ := pure_step o hpure k ψ hsupp hA'
    refine ⟨fun r z hr hz => ?_, hB⟩
    rw [hc r]; exact hA r z hr hz
  cases o with
  | ffz f a b =>
    have e : ∀ x : Record, (NOp.ffz f a b).toX.eval ψ x =
        LowerGateClass.evalL (if f x then czL a b else LowGate.id) (ψ x) := fun _ => rfl
    refine ⟨fun r z _ hz => ?_, fun x hx => ?_⟩
    · have hz' : z = [] := List.length_eq_zero_iff.1 hz
      subst hz'
      rw [e, List.append_nil, show (NOp.ffz f a b).numMeas = 0 from rfl, pow_zero, one_smul]
      rfl
    · rw [e, hsupp x (by simpa [NOp.numMeas] using hx), MGate.lowGate_evalL_zero_state]
  | x q => exact gen ho (fun _ => rfl)
  | cx c t => exact gen ho (fun _ => rfl)
  | cz a b => exact gen ho (fun _ => rfl)
  | h q => exact gen ho (fun _ => rfl)
  | rot q j ng => exact gen ho (fun _ => rfl)
  | and c₁ c₂ t v₁ v₂ => exact gen ho (fun _ => rfl)
  | andAdj c₁ c₂ t v₁ v₂ => exact gen ho (fun _ => rfl)
  | meas q => exact gen ho (fun _ => rfl)
  | ffrot f q j ng => exact gen ho (fun _ => rfl)
  | When f o => exact gen ho (fun _ => rfl)

theorem pureAndFF (p : NProg) (k : ℕ) (hp : ∀ o ∈ p, PureFF k o) (ψ : MState qs)
    (hsupp : ∀ r : Record, r.length ≠ k → ψ r = 0)
    (hAnd : ∀ r : Record, r.length = k → AndOKAt r p (ψ r)) :
    (∀ r z : Record, r.length = k → z.length = p.numMeas →
      (p.toX).eval ψ (r ++ z) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ p.numMeas • LowerGateClass.evalL (progCohAt r p) (ψ r)) ∧
    (∀ x : Record, x.length ≠ k + p.numMeas → (p.toX).eval ψ x = 0) := by
  induction p generalizing k ψ with
  | nil =>
    refine ⟨fun r z _ hz => ?_, fun x hx => ?_⟩
    · have hz' : z = [] := List.length_eq_zero_iff.1 hz
      subst hz'
      show LowerGateClass.evalL LowGate.id (ψ (r ++ [])) = _
      simp [NProg.numMeas, progCohAt, LowerGateClass.evalL_id]
    · show LowerGateClass.evalL LowGate.id (ψ x) = 0
      rw [LowerGateClass.evalL_id]
      exact hsupp x (by simpa [NProg.numMeas] using hx)
  | cons o p ih =>
    have ho : PureFF k o := hp o (by simp)
    have hpk : ∀ o' ∈ p, PureFF k o' := fun o' h' => hp o' (by simp [h'])
    have hpn : ∀ o' ∈ p, PureFF (k + o.numMeas) o' :=
      fun o' h' => sf_pureFF_mono (Nat.le_add_right _ _) o' (hpk o' h')
    obtain ⟨hA, hB⟩ := sf_step o k ho ψ hsupp (fun r hr => ⟨(hAnd r hr).1, trivial⟩)
    set ψ1 := o.toX.eval ψ with hψ1
    have hAnd1 : ∀ r', r'.length = k + o.numMeas → AndOKAt r' p (ψ1 r') := by
      intro r' hl
      have hsplit : r' = r'.take k ++ r'.drop k := (List.take_append_drop k r').symm
      have hk : (r'.take k).length = k := by simp; omega
      rw [hsplit, hA _ _ hk (by simp; omega)]
      exact sf_andOKAt_ext (by omega) _ p hpk (sf_andOKAt_smul _ p _ (hAnd _ hk).2)
    obtain ⟨iA, iB⟩ := ih (k + o.numMeas) hpn ψ1 hB hAnd1
    have eval_cons : ∀ x, (NProg.toX (o :: p)).eval ψ x = (NProg.toX p).eval ψ1 x := fun _ => rfl
    refine ⟨fun r z hr hz => ?_, fun x hx => ?_⟩
    · rw [numMeas_cons] at hz ⊢
      have hsplit : z = z.take o.numMeas ++ z.drop o.numMeas := (List.take_append_drop _ z).symm
      rw [eval_cons, hsplit, ← List.append_assoc,
        iA (r ++ z.take o.numMeas) (z.drop o.numMeas) (by simp; omega) (by simp; omega),
        hA r _ hr (by simp; omega), LowerGateClass.evalL_smul, smul_smul, ← pow_add, Nat.add_comm (NProg.numMeas p)]
      rw [show progCohAt r (o :: p) = (opCohAt r o ;; progCohAt r p) from rfl, LowerGateClass.evalL_seq]
      have hc : ∀ q : NProg, (∀ o' ∈ q, PureFF k o') →
          progCohAt (r ++ z.take o.numMeas) q = progCohAt r q := by
        intro q hq
        induction q with
        | nil => rfl
        | cons o' q ihq =>
          show opCohAt _ o' ;; _ = opCohAt _ o' ;; _
          rw [sf_cohAt_ext (le_of_eq hr.symm) _ o' (hq o' (by simp)),
            ihq (fun o'' h'' => hq o'' (by simp [h'']))]
      rw [hc p hpk]
    · rw [eval_cons]
      exact iB x (by rw [numMeas_cons] at hx; omega)

end PFF

section SF

variable {qs : QSemantics} [RegEncoding qs.Basis]
/-! ## N5: undo of a permutation-type program -/

theorem sf_runB_append (p q : NProg) (b : qs.Basis) : sf_runB (p ++ q) b = sf_runB q (sf_runB p b) := by
  induction p generalizing b with
  | nil => rfl
  | cons o p ih => exact ih _

theorem sf_Good_append (p q : NProg) (b : qs.Basis) :
    sf_Good (p ++ q) b ↔ sf_Good p b ∧ sf_Good q (sf_runB p b) := by
  induction p generalizing b with
  | nil => simp [sf_Good, sf_runB]
  | cons o p ih =>
    simp only [List.cons_append, sf_Good, ih, sf_runB]
    tauto

variable [LowerGateClass qs]

theorem sf_coh_append (p q : NProg) (φ : qs.State) :
    LowerGateClass.evalL (NProg.coh (p ++ q)) φ =
      LowerGateClass.evalL (NProg.coh q) (LowerGateClass.evalL (NProg.coh p) φ) := by
  induction p generalizing φ with
  | nil => simp [NProg.coh, LowerGateClass.evalL_id]
  | cons o p ih => simp only [List.cons_append, NProg.coh, LowerGateClass.evalL_seq, ih]

theorem sf_andOK_append (p q : NProg) (φ : qs.State) :
    AndOK (p ++ q) φ ↔ AndOK p φ ∧ AndOK q (LowerGateClass.evalL (NProg.coh p) φ) := by
  induction p generalizing φ with
  | nil => simp [AndOK, NProg.coh, LowerGateClass.evalL_id]
  | cons o p ih =>
    simp only [List.cons_append, AndOK, ih, NProg.coh, LowerGateClass.evalL_seq]
    tauto

/-- The head condition of `sf_Good`. -/
def sf_GoodHead (o : NOp) (b : qs.Basis) : Prop :=
  match o with
  | .and c₁ c₂ t _ _ => c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t ∧ RegEncoding.bit t b = false
  | .cx c t => c ≠ t
  | _ => True

omit [LowerGateClass qs] in
theorem sf_Good_cons (o : NOp) (p : NProg) (b : qs.Basis) :
    sf_Good (o :: p) b ↔ sf_GoodHead o b ∧ sf_Good p (sf_stepB o b) := Iff.rfl

/-- One step: the coherent gate acts as `sf_stepB` on kets. -/
theorem sf_step_ket (o : NOp)
    (hp : (∃ q, o = NOp.x q) ∨ (∃ c t, o = NOp.cx c t) ∨ (∃ c₁ c₂ t v₁ v₂, o = NOp.and c₁ c₂ t v₁ v₂))
    (hg : sf_GoodHead o b) :
    LowerGateClass.evalL o.coh (qs.ket b) = qs.ket (sf_stepB o b) := by
  rcases hp with ⟨q, rfl⟩ | ⟨c, t, rfl⟩ | ⟨c₁, c₂, t, v₁, v₂, rfl⟩
  · exact evalL_X_flip q b
  · exact evalL_CNOT_flip (show c ≠ t from hg) b
  · have hg : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t ∧ RegEncoding.bit t b = false := hg
    exact evalL_andL_ket hg.1 hg.2.1 hg.2.2.1 v₁ v₂ b

/-- One step inverted. -/
theorem sf_step_inv (o : NOp)
    (hp : (∃ q, o = NOp.x q) ∨ (∃ c t, o = NOp.cx c t) ∨ (∃ c₁ c₂ t v₁ v₂, o = NOp.and c₁ c₂ t v₁ v₂))
    (hg : sf_GoodHead o b) :
    AndOK [o.inv] (qs.ket (sf_stepB o b)) ∧
      LowerGateClass.evalL o.inv.coh (qs.ket (sf_stepB o b)) = qs.ket b := by
  rcases hp with ⟨q, rfl⟩ | ⟨c, t, rfl⟩ | ⟨c₁, c₂, t, v₁, v₂, rfl⟩
  · refine ⟨by simp [AndOK, NOp.inv], ?_⟩
    show LowerGateClass.evalL (LowGate.X q) (qs.ket (flipB q b)) = _
    rw [evalL_X_flip, flipB_flipB]
  · refine ⟨by simp [AndOK, NOp.inv], ?_⟩
    have hct : c ≠ t := hg
    show LowerGateClass.evalL (LowGate.CNOT c t) (qs.ket (if RegEncoding.bit c b then flipB t b else b)) = _
    rw [evalL_CNOT_flip hct]
    congr 1
    cases hc : RegEncoding.bit c b
    · simp [hc]
    · simp [bit_flipB_ne hct, hc, flipB_flipB]
  · obtain ⟨h₁₂, h₁, h₂, ht⟩ : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t ∧ RegEncoding.bit t b = false := hg
    have e1 : RegEncoding.bit c₁ (flipB t b) = RegEncoding.bit c₁ b := bit_flipB_ne h₁ b
    have e2 : RegEncoding.bit c₂ (flipB t b) = RegEncoding.bit c₂ b := bit_flipB_ne h₂ b
    refine ⟨⟨⟨h₁₂, h₁, h₂, CleanClosure.ket _ ?_⟩, trivial⟩, ?_⟩
    · show RegEncoding.bit t (andB c₁ c₂ t v₁ v₂ b) = (decide (RegEncoding.bit c₁ (andB c₁ c₂ t v₁ v₂ b) = v₁) &&
        decide (RegEncoding.bit c₂ (andB c₁ c₂ t v₁ v₂ b) = v₂))
      unfold andB
      cases h1 : RegEncoding.bit c₁ b <;> cases h2 : RegEncoding.bit c₂ b <;> cases v₁ <;> cases v₂ <;>
        simp [h1, h2, e1, e2, ht]
    · show LowerGateClass.evalL (andL c₁ c₂ t v₁ v₂) (qs.ket (andB c₁ c₂ t v₁ v₂ b)) = _
      rw [evalL_andL_ket h₁₂ h₁ h₂]
      congr 1
      unfold andB
      cases h1 : RegEncoding.bit c₁ b <;> cases h2 : RegEncoding.bit c₂ b <;> cases v₁ <;> cases v₂ <;>
        simp [h1, h2, e1, e2, flipB_flipB]

theorem sf_N5_run (p : NProg) (hp : sf_PermOnly p) (b : qs.Basis) (hg : sf_Good p b) :
    LowerGateClass.evalL (NProg.coh p) (qs.ket b) = qs.ket (sf_runB p b) := by
  induction p generalizing b with
  | nil => simp [NProg.coh, LowerGateClass.evalL_id, sf_runB]
  | cons o p ih =>
    have hpo := hp o (List.mem_cons_self ..)
    have hpp : sf_PermOnly p := fun o' h' => hp o' (List.mem_cons_of_mem _ h')
    rw [sf_Good_cons] at hg
    simp only [NProg.coh, LowerGateClass.evalL_seq, sf_runB]
    rw [sf_step_ket o hpo hg.1, ih hpp _ hg.2]

theorem sf_N5_undo (p : NProg) (hp : sf_PermOnly p) (b : qs.Basis) (hg : sf_Good p b) :
    AndOK (sf_undo p) (qs.ket (sf_runB p b)) ∧
    LowerGateClass.evalL (NProg.coh (sf_undo p)) (qs.ket (sf_runB p b)) = qs.ket b := by
  induction p generalizing b with
  | nil => simp [sf_undo, AndOK, NProg.coh, LowerGateClass.evalL_id, sf_runB]
  | cons o p ih =>
    have hpo := hp o (List.mem_cons_self ..)
    have hpp : sf_PermOnly p := fun o' h' => hp o' (List.mem_cons_of_mem _ h')
    rw [sf_Good_cons] at hg
    have hu : sf_undo (o :: p) = sf_undo p ++ [o.inv] := by simp [sf_undo]
    have hr : sf_runB (o :: p) b = sf_runB p (sf_stepB o b) := rfl
    obtain ⟨ih1, ih2⟩ := ih hpp _ hg.2
    obtain ⟨s1, s2⟩ := sf_step_inv o hpo hg.1
    rw [hu, hr, sf_andOK_append, sf_coh_append, ih2]
    refine ⟨⟨ih1, s1⟩, ?_⟩
    simp only [NProg.coh, LowerGateClass.evalL_seq, LowerGateClass.evalL_id, s2]

/-! ## N4: one-hot tree on a ket -/

theorem sf_bit_cx (c t q : ℕ) (b : qs.Basis) :
    RegEncoding.bit q (sf_stepB (NOp.cx c t) b) =
      if q = t then xor (RegEncoding.bit t b) (RegEncoding.bit c b) else RegEncoding.bit q b := by
  show RegEncoding.bit q (if RegEncoding.bit c b then flipB t b else b) = _
  cases hc : RegEncoding.bit c b <;> by_cases hq : q = t
  · subst hq; simp
  · simp [hq]
  · subst hq; simp
  · simp [hq, bit_flipB_ne hq]

theorem sf_bit_and11 (c₁ c₂ t q : ℕ) (b : qs.Basis) :
    RegEncoding.bit q (sf_stepB (NOp.and c₁ c₂ t true true) b) =
      if q = t then xor (RegEncoding.bit t b) (RegEncoding.bit c₁ b && RegEncoding.bit c₂ b)
      else RegEncoding.bit q b := by
  show RegEncoding.bit q (andB c₁ c₂ t true true b) = _
  unfold andB
  cases h1 : RegEncoding.bit c₁ b <;> cases h2 : RegEncoding.bit c₂ b <;> by_cases hq : q = t <;>
    simp [hq, bit_flipB_ne]

theorem sf_bit_x (t q : ℕ) (b : qs.Basis) :
    RegEncoding.bit q (sf_stepB (NOp.x t) b) =
      if q = t then !RegEncoding.bit t b else RegEncoding.bit q b := bit_flipB q t b

theorem sf_ix_lt {n d i : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (hi : i < 2 ^ d) : 2 ^ d - 2 + i < 2 ^ (n + 1) - 2 := by
  have h1 : 2 ^ (d + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
  rw [pow_succ] at h1
  simp at h2
  omega

theorem sf_ix_inj {d i d' i' : ℕ} (hd : 1 ≤ d) (hd' : 1 ≤ d') (hi : i < 2 ^ d) (hi' : i' < 2 ^ d')
    (h : 2 ^ d - 2 + i = 2 ^ d' - 2 + i') : d = d' ∧ i = i' := by
  have h2 : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have h2' : 2 ^ 1 ≤ 2 ^ d' := Nat.pow_le_pow_right (by norm_num) hd'
  simp at h2 h2'
  rcases lt_trichotomy d d' with hlt | heq | hgt
  · have h1 : 2 ^ (d + 1) ≤ 2 ^ d' := Nat.pow_le_pow_right (by norm_num) hlt
    rw [pow_succ] at h1
    omega
  · subst heq; omega
  · have h1 : 2 ^ (d' + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hgt
    rw [pow_succ] at h1
    omega

theorem sf_ohQ_mem {oh : Reg} {n d i : ℕ} (hoh : oh.width = 2 ^ (n + 1) - 2) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hi : i < 2 ^ d) : ohQ oh d i ∈ oh.qubits :=
  Lookup.qAt_mem oh (by rw [hoh]; exact sf_ix_lt hd1 hdn hi)

theorem sf_ohQ_inj {oh : Reg} {n d i d' i' : ℕ} (hoh : oh.width = 2 ^ (n + 1) - 2) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hi : i < 2 ^ d) (hd1' : 1 ≤ d') (hdn' : d' ≤ n) (hi' : i' < 2 ^ d') :
    ohQ oh d i = ohQ oh d' i' ↔ d = d' ∧ i = i' := by
  constructor
  · intro h
    exact sf_ix_inj hd1 hd1' hi hi' (Lookup.qAt_inj oh (by rw [hoh]; exact sf_ix_lt hd1 hdn hi)
      (by rw [hoh]; exact sf_ix_lt hd1' hdn' hi') h)
  · rintro ⟨rfl, rfl⟩; rfl

omit [LowerGateClass qs] in
theorem sf_msbVal_take_succ (bits : List ℕ) (b : qs.Basis) {d : ℕ} (hd : d < bits.length) :
    sf_msbVal (bits.take (d + 1)) b = 2 * sf_msbVal (bits.take d) b + (RegEncoding.bit (bits.getD d 0) b).toNat := by
  rw [List.take_add_one, List.getElem?_eq_getElem hd, Option.toList_some, sf_msbVal, sf_msbVal, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hd]

/-- Invariant of the one-hot construction: non-`oh` bits unchanged; node `(d, i)` holds
`F d i && [i = value of the first d bits]`. -/
def sf_OHInv (oh : Reg) (bits : List ℕ) (b : qs.Basis) (F : ℕ → ℕ → Bool) (c : qs.Basis) : Prop :=
  (∀ q, q ∉ oh.qubits → RegEncoding.bit q c = RegEncoding.bit q b) ∧
  ∀ d i, 1 ≤ d → d ≤ bits.length → i < 2 ^ d →
    RegEncoding.bit (ohQ oh d i) c = (F d i && decide (i = sf_msbVal (bits.take d) b))

omit [LowerGateClass qs] in
theorem sf_OHInv_congr {oh : Reg} {bits : List ℕ} {b : qs.Basis} {F G : ℕ → ℕ → Bool} {c : qs.Basis}
    (hFG : ∀ d i, 1 ≤ d → d ≤ bits.length → i < 2 ^ d → F d i = G d i) (h : sf_OHInv oh bits b F c) :
    sf_OHInv oh bits b G c :=
  ⟨h.1, fun d i h1 h2 h3 => by rw [h.2 d i h1 h2 h3, hFG d i h1 h2 h3]⟩

/-- Filled nodes after `k` triples at level `m + 2`. -/
def sf_F (m k : ℕ) (d i : ℕ) : Bool := decide (d ≤ m + 1 ∨ (d = m + 2 ∧ i < 2 * k))

theorem sf_PermOnly_append {p q : NProg} (hp : sf_PermOnly p) (hq : sf_PermOnly q) : sf_PermOnly (p ++ q) :=
  fun o h => (List.mem_append.1 h).elim (hp o) (hq o)

omit [LowerGateClass qs] in
theorem sf_range_run (f : ℕ → NProg) (I : ℕ → qs.Basis → Prop) (N : ℕ) (c : qs.Basis) (h0 : I 0 c)
    (hs : ∀ k c, k < N → I k c → sf_PermOnly (f k) ∧ sf_Good (f k) c ∧ I (k + 1) (sf_runB (f k) c)) :
    sf_PermOnly ((List.range N).flatMap f) ∧ sf_Good ((List.range N).flatMap f) c ∧
      I N (sf_runB ((List.range N).flatMap f) c) := by
  induction N with
  | zero => exact ⟨by simp [sf_PermOnly], by simp [sf_Good], by simpa [sf_runB] using h0⟩
  | succ N ih =>
    obtain ⟨a1, a2, a3⟩ := ih (fun k c hk hI => hs k c (by omega) hI)
    obtain ⟨b1, b2, b3⟩ := hs N _ (by omega) a3
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ⟨sf_PermOnly_append a1 b1, (sf_Good_append _ _ _).2 ⟨a2, b2⟩, by rw [sf_runB_append]; exact b3⟩

theorem sf_arith (i v : ℕ) (x : Bool) : (decide (i = v) && !x) = decide (2 * i = 2 * v + x.toNat) ∧
    (decide (i = v) && x) = decide (2 * i + 1 = 2 * v + x.toNat) := by
  cases x <;> by_cases h : i = v <;> simp [h] <;> omega

theorem sf_triple_step (oh : Reg) (bits : List ℕ) (b : qs.Basis) (hoh : oh.width = 2 ^ (bits.length + 1) - 2)
    (m i x : ℕ) (hm : m + 2 ≤ bits.length) (hi : i < 2 ^ (m + 1)) (hx : x ∉ oh.qubits)
    (hxv : sf_msbVal (bits.take (m + 2)) b = 2 * sf_msbVal (bits.take (m + 1)) b + (RegEncoding.bit x b).toNat)
    (c : qs.Basis) (hc : sf_OHInv oh bits b (sf_F m i) c) :
    let T := [NOp.and (ohQ oh (m + 1) i) x (ohQ oh (m + 2) (2 * i + 1)) true true,
              NOp.cx (ohQ oh (m + 1) i) (ohQ oh (m + 2) (2 * i)),
              NOp.cx (ohQ oh (m + 2) (2 * i + 1)) (ohQ oh (m + 2) (2 * i))]
    sf_PermOnly T ∧ sf_Good T c ∧ sf_OHInv oh bits b (sf_F m (i + 1)) (sf_runB T c) := by
  intro T
  set n := bits.length with hn
  set P := ohQ oh (m + 1) i with hP
  set T1 := ohQ oh (m + 2) (2 * i + 1) with hT1
  set T0 := ohQ oh (m + 2) (2 * i) with hT0
  have hi2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
  have vP : 1 ≤ m + 1 ∧ m + 1 ≤ n ∧ i < 2 ^ (m + 1) := ⟨by omega, by omega, hi⟩
  have v1 : 1 ≤ m + 2 ∧ m + 2 ≤ n ∧ 2 * i + 1 < 2 ^ (m + 2) := ⟨by omega, hm, by omega⟩
  have v0 : 1 ≤ m + 2 ∧ m + 2 ≤ n ∧ 2 * i < 2 ^ (m + 2) := ⟨by omega, hm, by omega⟩
  have mP := sf_ohQ_mem hoh vP.1 vP.2.1 vP.2.2
  have m1 := sf_ohQ_mem hoh v1.1 v1.2.1 v1.2.2
  have m0 := sf_ohQ_mem hoh v0.1 v0.2.1 v0.2.2
  have hPT1 : P ≠ T1 := fun h => by
    have := (sf_ohQ_inj hoh vP.1 vP.2.1 vP.2.2 v1.1 v1.2.1 v1.2.2).1 h; omega
  have hPT0 : P ≠ T0 := fun h => by
    have := (sf_ohQ_inj hoh vP.1 vP.2.1 vP.2.2 v0.1 v0.2.1 v0.2.2).1 h; omega
  have hT10 : T1 ≠ T0 := fun h => by
    have := (sf_ohQ_inj hoh v1.1 v1.2.1 v1.2.2 v0.1 v0.2.1 v0.2.2).1 h; omega
  have hPx : P ≠ x := fun h => hx (h ▸ mP)
  have hxT1 : x ≠ T1 := fun h => hx (h ▸ m1)
  have cT1 : RegEncoding.bit T1 c = false := by
    rw [hc.2 _ _ v1.1 v1.2.1 v1.2.2]; simp [sf_F]
  have cT0 : RegEncoding.bit T0 c = false := by
    rw [hc.2 _ _ v0.1 v0.2.1 v0.2.2]; simp [sf_F]
  have cP : RegEncoding.bit P c = decide (i = sf_msbVal (bits.take (m + 1)) b) := by
    rw [hc.2 _ _ vP.1 vP.2.1 vP.2.2]; simp [sf_F]
  have cx' : RegEncoding.bit x c = RegEncoding.bit x b := hc.1 x hx
  have key : ∀ q, RegEncoding.bit q (sf_runB T c) =
      if q = T0 then (RegEncoding.bit P c && !RegEncoding.bit x c)
      else if q = T1 then (RegEncoding.bit P c && RegEncoding.bit x c) else RegEncoding.bit q c := by
    intro q
    show RegEncoding.bit q (sf_stepB (NOp.cx T1 T0) (sf_stepB (NOp.cx P T0)
      (sf_stepB (NOp.and P x T1 true true) c))) = _
    simp only [sf_bit_cx, sf_bit_and11]
    simp only [ite_eq_right hT10.symm, ite_eq_right hPT1, ite_eq_right hT10, cT1, cT0]
    by_cases q0 : q = T0
    · simp only [ite_eq_left q0]
      cases RegEncoding.bit P c <;> cases RegEncoding.bit x c <;> rfl
    · by_cases q1 : q = T1
      · simp only [ite_eq_right q0, ite_eq_left q1]
        cases RegEncoding.bit P c <;> cases RegEncoding.bit x c <;> rfl
      · simp only [ite_eq_right q0, ite_eq_right q1]
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    simp only [T, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨_, _, _, _, _, rfl⟩)
    · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
    · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  · refine (sf_Good_cons _ _ _).2 ⟨⟨hPx, hPT1, hxT1, cT1⟩, (sf_Good_cons _ _ _).2 ⟨hPT0,
      (sf_Good_cons _ _ _).2 ⟨hT10, trivial⟩⟩⟩
  · refine ⟨fun q hq => ?_, fun d j hd1 hdn hj => ?_⟩
    · rw [key, ite_eq_right (fun h : q = T0 => hq (h ▸ m0)), ite_eq_right (fun h : q = T1 => hq (h ▸ m1))]
      exact hc.1 q hq
    · rw [key]
      by_cases e0 : ohQ oh d j = T0
      · obtain ⟨rfl, rfl⟩ := (sf_ohQ_inj hoh hd1 hdn hj v0.1 v0.2.1 v0.2.2).1 e0
        rw [ite_eq_left rfl, cP, cx', hxv]
        have hF : sf_F m (i + 1) (m + 2) (2 * i) = true := by simp [sf_F]
        rw [hF, Bool.true_and]
        exact (sf_arith _ _ _).1
      · rw [ite_eq_right e0]
        by_cases e1 : ohQ oh d j = T1
        · obtain ⟨rfl, rfl⟩ := (sf_ohQ_inj hoh hd1 hdn hj v1.1 v1.2.1 v1.2.2).1 e1
          rw [ite_eq_left rfl, cP, cx', hxv]
          have hF : sf_F m (i + 1) (m + 2) (2 * i + 1) = true := by
            simp [sf_F]; omega
          rw [hF, Bool.true_and]
          exact (sf_arith _ _ _).2
        · rw [ite_eq_right e1, hc.2 d j hd1 hdn hj]
          have ne0 : ¬ (d = m + 2 ∧ j = 2 * i) := fun h => e0 (by rw [h.1, h.2])
          have ne1 : ¬ (d = m + 2 ∧ j = 2 * i + 1) := fun h => e1 (by rw [h.1, h.2])
          have : sf_F m i d j = sf_F m (i + 1) d j := by
            simp only [sf_F, decide_eq_decide]; omega
          rw [this]

theorem sf_N4_oneHot (oh : Reg) (bits : List ℕ) (h1 : 1 ≤ bits.length) (hoh : oh.width = 2 ^ (bits.length + 1) - 2)
    (hnd : bits.Nodup) (hdis : ∀ q ∈ bits, q ∉ oh.qubits) (b : qs.Basis) (hb : RegEncoding.toNat oh b = 0) :
    sf_PermOnly (oneHotOps oh bits) ∧ sf_Good (oneHotOps oh bits) b ∧
    (∀ q, q ∉ oh.qubits → RegEncoding.bit q (sf_runB (oneHotOps oh bits) b) = RegEncoding.bit q b) ∧
    (∀ l, l < 2 ^ bits.length →
      RegEncoding.bit (ohQ oh bits.length l) (sf_runB (oneHotOps oh bits) b) = decide (l = sf_msbVal bits b)) := by
  have hclean : ∀ q ∈ oh.qubits, RegEncoding.bit q b = false := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have h := RegEncoding.bit_eq_testBit_toNat oh b ⟨i, hi⟩
    simp only [Reg.get, List.get_eq_getElem] at h
    rw [h, hb, Nat.zero_testBit]
  obtain ⟨b0, rest, rfl⟩ : ∃ b0 rest, bits = b0 :: rest := by
    cases bits with
    | nil => simp at h1
    | cons b0 rest => exact ⟨b0, rest, rfl⟩
  have hlen : (b0 :: rest).length = rest.length + 1 := rfl
  have hb0 : b0 ∉ oh.qubits := hdis b0 (List.mem_cons_self ..)
  have v10 : 1 ≤ 1 ∧ 1 ≤ (b0 :: rest).length ∧ 0 < 2 ^ 1 := ⟨le_rfl, by omega, by norm_num⟩
  have v11 : 1 ≤ 1 ∧ 1 ≤ (b0 :: rest).length ∧ 1 < 2 ^ 1 := ⟨le_rfl, by omega, by norm_num⟩
  have m10 := sf_ohQ_mem hoh v10.1 v10.2.1 v10.2.2
  have m11 := sf_ohQ_mem hoh v11.1 v11.2.1 v11.2.2
  have hN : ohQ oh 1 0 ≠ ohQ oh 1 1 := fun h => by
    have := (sf_ohQ_inj hoh v10.1 v10.2.1 v10.2.2 v11.1 v11.2.1 v11.2.2).1 h; omega
  have hb10 : b0 ≠ ohQ oh 1 0 := fun h => hb0 (h ▸ m10)
  have hb11 : b0 ≠ ohQ oh 1 1 := fun h => hb0 (h ▸ m11)
  -- base block
  let Bk : NProg := [NOp.cx b0 (ohQ oh 1 0), NOp.x (ohQ oh 1 0), NOp.cx b0 (ohQ oh 1 1)]
  have keyB : ∀ q, RegEncoding.bit q (sf_runB Bk b) =
      if q = ohQ oh 1 1 then RegEncoding.bit b0 b else if q = ohQ oh 1 0 then !RegEncoding.bit b0 b
      else RegEncoding.bit q b := by
    intro q
    show RegEncoding.bit q (sf_stepB (NOp.cx b0 (ohQ oh 1 1)) (sf_stepB (NOp.x (ohQ oh 1 0))
      (sf_stepB (NOp.cx b0 (ohQ oh 1 0)) b))) = _
    simp only [sf_bit_cx, sf_bit_x]
    simp only [ite_eq_right hN.symm, ite_eq_right hb10, hclean _ m10, hclean _ m11]
    by_cases q1 : q = ohQ oh 1 1
    · simp only [ite_eq_left q1]; cases RegEncoding.bit b0 b <;> rfl
    · by_cases q0 : q = ohQ oh 1 0
      · simp only [ite_eq_right q1, ite_eq_left q0]; cases RegEncoding.bit b0 b <;> rfl
      · simp only [ite_eq_right q1, ite_eq_right q0]
  have hv1 : sf_msbVal ((b0 :: rest).take 1) b = (RegEncoding.bit b0 b).toNat := by
    simp [sf_msbVal]
  have IB : sf_OHInv oh (b0 :: rest) b (sf_F 0 0) (sf_runB Bk b) := by
    refine ⟨fun q hq => ?_, fun d j hd1 hdn hj => ?_⟩
    · rw [keyB, ite_eq_right (fun h : q = ohQ oh 1 1 => hq (h ▸ m11)), ite_eq_right (fun h : q = ohQ oh 1 0 => hq (h ▸ m10))]
    · rw [keyB]
      by_cases e1 : ohQ oh d j = ohQ oh 1 1
      · obtain ⟨rfl, rfl⟩ := (sf_ohQ_inj hoh hd1 hdn hj v11.1 v11.2.1 v11.2.2).1 e1
        rw [ite_eq_left rfl, hv1]; simp only [sf_F]; cases RegEncoding.bit b0 b <;> simp
      · rw [ite_eq_right e1]
        by_cases e0 : ohQ oh d j = ohQ oh 1 0
        · obtain ⟨rfl, rfl⟩ := (sf_ohQ_inj hoh hd1 hdn hj v10.1 v10.2.1 v10.2.2).1 e0
          rw [ite_eq_left rfl, hv1]; simp only [sf_F]; cases RegEncoding.bit b0 b <;> simp
        · rw [ite_eq_right e0, hclean _ (sf_ohQ_mem hoh hd1 hdn hj)]
          have ne0 : ¬ (d = 1 ∧ j = 0) := fun h => e0 (by rw [h.1, h.2])
          have ne1 : ¬ (d = 1 ∧ j = 1) := fun h => e1 (by rw [h.1, h.2])
          have hj2 : d = 1 → j < 2 := by rintro rfl; simpa using hj
          have : sf_F 0 0 d j = false := by simp only [sf_F, decide_eq_false_iff_not]; omega
          rw [this, Bool.false_and]
  have hPB : sf_PermOnly Bk := by
    intro o ho
    simp only [Bk, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  have hGB : sf_Good Bk b :=
    (sf_Good_cons _ _ _).2 ⟨hb10, (sf_Good_cons _ _ _).2 ⟨trivial, (sf_Good_cons _ _ _).2 ⟨hb11, trivial⟩⟩⟩
  -- the levels
  have hR := sf_range_run (fun d' => (List.range (2 ^ (d' + 1))).flatMap fun i =>
      [NOp.and (ohQ oh (d' + 1) i) (rest.getD d' 0) (ohQ oh (d' + 2) (2 * i + 1)) true true,
        NOp.cx (ohQ oh (d' + 1) i) (ohQ oh (d' + 2) (2 * i)),
        NOp.cx (ohQ oh (d' + 2) (2 * i + 1)) (ohQ oh (d' + 2) (2 * i))])
    (fun m c => sf_OHInv oh (b0 :: rest) b (sf_F m 0) c) rest.length (sf_runB Bk b) IB (by
      intro m c hm hI
      have hxm : rest.getD m 0 ∈ b0 :: rest := by
        rw [List.getD_eq_getElem _ _ hm]; exact List.mem_cons_of_mem _ (List.getElem_mem _)
      have hx := hdis _ hxm
      have hxv : sf_msbVal ((b0 :: rest).take (m + 2)) b =
          2 * sf_msbVal ((b0 :: rest).take (m + 1)) b + (RegEncoding.bit (rest.getD m 0) b).toNat := by
        rw [sf_msbVal_take_succ (b0 :: rest) b (d := m + 1) (by simp; omega)]
        simp
      obtain ⟨a1, a2, a3⟩ := sf_range_run _ (fun k c => sf_OHInv oh (b0 :: rest) b (sf_F m k) c)
        (2 ^ (m + 1)) c hI (fun k c' hk hI' =>
          sf_triple_step oh (b0 :: rest) b hoh m k (rest.getD m 0) (by simp; omega) hk hx hxv c' hI')
      refine ⟨a1, a2, sf_OHInv_congr ?_ a3⟩
      intro d j _ _ hj
      have : d = m + 2 → j < 2 * 2 ^ (m + 1) := by rintro rfl; rw [pow_succ] at hj; omega
      simp only [sf_F, decide_eq_decide]
      omega)
  obtain ⟨r1, r2, r3⟩ := hR
  have hops : oneHotOps oh (b0 :: rest) = Bk ++ (List.range rest.length).flatMap (fun d' =>
      (List.range (2 ^ (d' + 1))).flatMap fun i =>
        [NOp.and (ohQ oh (d' + 1) i) (rest.getD d' 0) (ohQ oh (d' + 2) (2 * i + 1)) true true,
          NOp.cx (ohQ oh (d' + 1) i) (ohQ oh (d' + 2) (2 * i)),
          NOp.cx (ohQ oh (d' + 2) (2 * i + 1)) (ohQ oh (d' + 2) (2 * i))]) := rfl
  rw [hops, sf_runB_append]
  refine ⟨sf_PermOnly_append hPB r1, (sf_Good_append _ _ _).2 ⟨hGB, r2⟩, fun q hq => r3.1 q hq,
    fun l hl => ?_⟩
  rw [r3.2 _ l (by simp) le_rfl hl, List.take_length]
  simp [sf_F]
end SF

section SF

variable {qs : QSemantics} [RegEncoding qs.Basis]
/-! ## helpers -/

theorem sf_foldl_msb (b : qs.Basis) : ∀ (s : List ℕ) (acc : ℕ),
    s.foldl (fun acc q => 2 * acc + (RegEncoding.bit q b).toNat) acc =
      acc * 2 ^ s.length + s.foldl (fun acc q => 2 * acc + (RegEncoding.bit q b).toNat) 0
  | [], acc => by simp
  | q :: s, acc => by
    simp only [List.foldl_cons, List.length_cons]
    rw [sf_foldl_msb b s (2 * acc + _), sf_foldl_msb b s (2 * 0 + _)]
    rw [pow_succ]; ring

theorem sf_msbVal_cons (q : ℕ) (s : List ℕ) (b : qs.Basis) :
    sf_msbVal (q :: s) b = (RegEncoding.bit q b).toNat * 2 ^ s.length + sf_msbVal s b := by
  unfold sf_msbVal
  rw [List.foldl_cons, sf_foldl_msb]; simp

theorem sf_msbVal_congr {b b' : qs.Basis} : ∀ (s : List ℕ),
    (∀ q ∈ s, RegEncoding.bit q b = RegEncoding.bit q b') → sf_msbVal s b = sf_msbVal s b'
  | [], _ => rfl
  | q :: s, h => by
    rw [sf_msbVal_cons, sf_msbVal_cons, h q (by simp),
      sf_msbVal_congr s (fun q' hq' => h q' (by simp [hq']))]

variable [LowerGateClass qs]

theorem sf_coh_single (o : NOp) (φ : qs.State) :
    LowerGateClass.evalL (NProg.coh [o]) φ = LowerGateClass.evalL o.coh φ := by
  simp [NProg.coh, LowerGateClass.evalL_seq, LowerGateClass.evalL_id]

theorem sf_resolve_append (r : Record) (p q : NProg) :
    sf_resolve r (p ++ q) = sf_resolve r p ++ sf_resolve r q := by
  induction p with
  | nil => rfl
  | cons o p ih => simp only [List.cons_append, sf_resolve, ih, List.append_assoc]

variable [MeasureClass qs]

/-! ## N6 -/

theorem sf_N6_segtree (act : ℕ → ℕ → NProg) (σ : ℕ → qs.Basis → ℂ) (Cc : ℕ → Prop)
    (_hPure : ∀ l c, (act l c).Pure ∧ (act l c).numMeas = 0)
    (hact : ∀ l c b, Cc c →
      LowerGateClass.evalL (NProg.coh (act l c)) (qs.ket b) = (if RegEncoding.bit c b then σ l b else 1) • qs.ket b)
    (hOK : ∀ l c b, Cc c → AndOK (act l c) (qs.ket b))
    (hσ : ∀ l q b, Cc q → σ l (flipB q b) = σ l b)
    (sel anc : List ℕ) (ctl : ℕ) (hlen : sel.length ≤ anc.length) (hnd : (ctl :: sel ++ anc).Nodup)
    (hCc : ∀ q ∈ ctl :: sel ++ anc, Cc q) (l : ℕ) (b : qs.Basis)
    (hanc : ∀ q ∈ anc, RegEncoding.bit q b = false) :
    AndOK (segtree act ctl sel anc l) (qs.ket b) ∧
    LowerGateClass.evalL (NProg.coh (segtree act ctl sel anc l)) (qs.ket b) =
      (if RegEncoding.bit ctl b then σ (l + sf_msbVal sel b) b else 1) • qs.ket b := by
  induction sel generalizing ctl anc l b with
  | nil =>
    simp only [segtree, sf_msbVal, List.foldl_nil, add_zero]
    exact ⟨hOK l ctl b (hCc ctl (by simp)), hact l ctl b (hCc ctl (by simp))⟩
  | cons sq sel' ih =>
    obtain _ | ⟨a, anc'⟩ := anc
    · simp at hlen
    simp only [List.length_cons] at hlen
    have hnd' : (ctl :: sq :: (sel' ++ a :: anc')).Nodup := by simpa using hnd
    simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd'
    obtain ⟨⟨hcs, hcsel, hca, hcanc⟩, ⟨hsel, hsa, hsanc⟩, hnd3⟩ := hnd'
    have hnd4 := List.nodup_middle.mp hnd3
    have hnd5 : (a :: sel' ++ anc').Nodup := by simpa using hnd4
    have ha_notin : a ∉ sel' ++ anc' := (List.nodup_cons.mp hnd4).1
    simp only [List.mem_append, not_or] at ha_notin
    obtain ⟨hasel, haanc⟩ := ha_notin
    have hCc' : ∀ q ∈ a :: sel' ++ anc', Cc q := by
      intro q hq; apply hCc; simp only [List.cons_append, List.mem_cons, List.mem_append] at hq ⊢; tauto
    have hab : RegEncoding.bit a b = false := hanc a (by simp)
    -- the subtree on any basis state agreeing with `b` off `a`
    have key : ∀ b' : qs.Basis, (∀ q, q ≠ a → RegEncoding.bit q b' = RegEncoding.bit q b) → ∀ l',
        AndOK (segtree act a sel' anc' l') (qs.ket b') ∧
        LowerGateClass.evalL (NProg.coh (segtree act a sel' anc' l')) (qs.ket b') =
          (if RegEncoding.bit a b' then σ (l' + sf_msbVal sel' b) b else 1) • qs.ket b' := by
      intro b' hb' l'
      have hanc' : ∀ q ∈ anc', RegEncoding.bit q b' = false := by
        intro q hq
        rw [hb' q (by rintro rfl; exact haanc hq)]
        exact hanc q (by simp [hq])
      obtain ⟨h1, h2⟩ := ih anc' a (by omega) hnd5 hCc' l' b' hanc'
      refine ⟨h1, ?_⟩
      rw [h2, sf_msbVal_congr sel' (fun q hq => hb' q (by rintro rfl; exact hasel hq))]
      by_cases hba : RegEncoding.bit a b' = true
      · have : b' = flipB a b := by
          apply RegEncoding.basis_ext
          intro p
          by_cases hp : p = a
          · subst hp; rw [hba, bit_flipB_self, hab]; rfl
          · rw [bit_flipB_ne hp, hb' p hp]
        rw [ite_eq_left hba, ite_eq_left hba, this, hσ _ a b (hCc' a (by simp))]
      · rw [ite_eq_right hba, ite_eq_right hba]
    have hflip : ∀ q, q ≠ a → RegEncoding.bit q (flipB a b) = RegEncoding.bit q b := fun q hq => bit_flipB_ne hq b
    have hrefl : ∀ q, q ≠ a → RegEncoding.bit q b = RegEncoding.bit q b := fun _ _ => rfl
    have hbfa : RegEncoding.bit a (flipB a b) = true := by rw [bit_flipB_self, hab]; rfl
    simp only [segtree]
    rw [sf_msbVal_cons]
    simp only [sf_andOK_append, sf_coh_append, sf_coh_single, NOp.coh]
    rw [evalL_andL_ket hcs hca hsa]
    have hfc := bit_flipB_ne hca b
    have hfs := bit_flipB_ne hsa b
    have ffb := flipB_flipB a b
    have hadj : ∀ x : qs.Basis, ∀ c : ℂ, AndHolds (qs := qs) ctl sq a true true x →
        AndOK [NOp.andAdj ctl sq a true true] (c • qs.ket x) :=
      fun x c hx => ⟨⟨hcs, hca, hsa, CleanClosure.smul c (CleanClosure.ket x hx)⟩, trivial⟩
    have hadj' : ∀ x : qs.Basis, AndHolds (qs := qs) ctl sq a true true x →
        AndOK [NOp.andAdj ctl sq a true true] (qs.ket x) :=
      fun x hx => ⟨⟨hcs, hca, hsa, CleanClosure.ket x hx⟩, trivial⟩
    have hcx : ∀ φ : qs.State, AndOK [NOp.cx ctl a] φ := fun _ => ⟨trivial, trivial⟩
    have hnd' : ∀ φ : qs.State, AndOK [NOp.and ctl sq a true false] φ := fun _ => ⟨trivial, trivial⟩
    cases hc : RegEncoding.bit ctl b <;> cases hs : RegEncoding.bit sq b
    · have e1 : andB ctl sq a true false b = b := by simp [andB, hc]
      have e2 : andB ctl sq a true true b = b := by simp [andB, hc]
      obtain ⟨k1, k2⟩ := key b hrefl l
      obtain ⟨k3, k4⟩ := key b hrefl (l + 2 ^ sel'.length)
      simp only [e1, k2, hab, evalL_CNOT_flip hca, hc, Bool.false_eq_true, ite_false, one_smul, k4,
        evalL_andL_ket hcs hca hsa, e2]
      refine ⟨⟨⟨⟨⟨hnd' _, k1⟩, hcx _⟩, ?_⟩, ?_⟩, ?_⟩
      · exact k3
      · exact hadj' _ (by simp [AndHolds, hab, hc, hs])
      · simp
    · have e1 : andB ctl sq a true false b = b := by simp [andB, hc]
      have e2 : andB ctl sq a true true b = b := by simp [andB, hc]
      obtain ⟨k1, k2⟩ := key b hrefl l
      obtain ⟨k3, k4⟩ := key b hrefl (l + 2 ^ sel'.length)
      simp only [e1, k2, hab, evalL_CNOT_flip hca, hc, Bool.false_eq_true, ite_false, one_smul, k4,
        evalL_andL_ket hcs hca hsa, e2]
      refine ⟨⟨⟨⟨⟨hnd' _, k1⟩, hcx _⟩, ?_⟩, ?_⟩, ?_⟩
      · exact k3
      · exact hadj' _ (by simp [AndHolds, hab, hc, hs])
      · simp
    · have e1 : andB ctl sq a true false b = flipB a b := by simp [andB, hc, hs]
      have e2 : andB ctl sq a true true b = b := by simp [andB, hs]
      obtain ⟨k1, k2⟩ := key (flipB a b) hflip l
      obtain ⟨k3, k4⟩ := key b hrefl (l + 2 ^ sel'.length)
      simp only [e1, k2, hbfa, hab, evalL_CNOT_flip hca, hc, hfc, ffb, Bool.false_eq_true, ite_false, ite_true,
        one_smul, k4, evalL_andL_ket hcs hca hsa, e2, LowerGateClass.evalL_smul]
      refine ⟨⟨⟨⟨⟨hnd' _, k1⟩, hcx _⟩, ?_⟩, ?_⟩, ?_⟩
      · exact andOK_smul _ _ k3
      · exact hadj _ _ (by simp [AndHolds, hab, hc, hs])
      · simp
    · have e1 : andB ctl sq a true false b = b := by simp [andB, hs]
      have e2 : andB ctl sq a true true (flipB a b) = b := by simp [andB, hfc, hfs, hc, hs, ffb]
      obtain ⟨k1, k2⟩ := key b hrefl l
      obtain ⟨k3, k4⟩ := key (flipB a b) hflip (l + 2 ^ sel'.length)
      simp only [e1, k2, hbfa, hab, evalL_CNOT_flip hca, hc, Bool.false_eq_true, ite_false, ite_true,
        one_smul, k4, evalL_andL_ket hcs hca hsa, e2, LowerGateClass.evalL_smul]
      refine ⟨⟨⟨⟨⟨hnd' _, k1⟩, hcx _⟩, ?_⟩, ?_⟩, ?_⟩
      · exact k3
      · exact hadj _ _ (by simp [AndHolds, hbfa, hfc, hfs, hc, hs])
      · simp [add_assoc]

theorem sf_N6_unaryIter (act : ℕ → ℕ → NProg) (σ : ℕ → qs.Basis → ℂ) (Cc : ℕ → Prop)
    (hPure : ∀ l c, (act l c).Pure ∧ (act l c).numMeas = 0)
    (hact : ∀ l c b, Cc c →
      LowerGateClass.evalL (NProg.coh (act l c)) (qs.ket b) = (if RegEncoding.bit c b then σ l b else 1) • qs.ket b)
    (hOK : ∀ l c b, Cc c → AndOK (act l c) (qs.ket b))
    (hσ : ∀ l q b, Cc q → σ l (flipB q b) = σ l b)
    (sel anc : List ℕ) (h1 : 1 ≤ sel.length) (hlen : sel.length ≤ anc.length + 1) (hnd : (sel ++ anc).Nodup)
    (hCc : ∀ q ∈ sel ++ anc, Cc q) (b : qs.Basis) (hanc : ∀ q ∈ anc, RegEncoding.bit q b = false) :
    AndOK (unaryIter act sel anc) (qs.ket b) ∧
    LowerGateClass.evalL (NProg.coh (unaryIter act sel anc)) (qs.ket b) = σ (sf_msbVal sel b) b • qs.ket b := by
  obtain _ | ⟨s₀, sel'⟩ := sel
  · simp at h1
  simp only [List.length_cons] at hlen
  have hs0 : s₀ ∉ sel' ++ anc := (List.nodup_cons.mp (by simpa using hnd)).1
  simp only [List.mem_append, not_or] at hs0
  have hanc1 : ∀ q ∈ anc, RegEncoding.bit q (flipB s₀ b) = false := by
    intro q hq; rw [bit_flipB_ne (by rintro rfl; exact hs0.2 hq)]; exact hanc q hq
  obtain ⟨k1, k2⟩ := sf_N6_segtree act σ Cc hPure hact hOK hσ sel' anc s₀ (by omega) hnd hCc 0 (flipB s₀ b) hanc1
  obtain ⟨k3, k4⟩ :=
    sf_N6_segtree act σ Cc hPure hact hOK hσ sel' anc s₀ (by omega) hnd hCc (2 ^ sel'.length) b hanc
  have hv : sf_msbVal sel' (flipB s₀ b) = sf_msbVal sel' b :=
    sf_msbVal_congr sel' (fun q hq => bit_flipB_ne (by rintro rfl; exact hs0.1 hq) b)
  have hσ0 : ∀ l, σ l (flipB s₀ b) = σ l b := fun l => hσ l s₀ b (hCc s₀ (by simp))
  simp only [unaryIter, sf_andOK_append, sf_coh_append, sf_coh_single, NOp.coh, evalL_X_flip, k2,
    LowerGateClass.evalL_smul, flipB_flipB, k4, smul_smul, hv, hσ0, bit_flipB_self]
  refine ⟨⟨⟨⟨⟨trivial, trivial⟩, k1⟩, ⟨trivial, trivial⟩⟩, andOK_smul _ _ k3⟩, ?_⟩
  rw [sf_msbVal_cons]
  cases RegEncoding.bit s₀ b <;> simp

/-! ## N7 -/

theorem sf_N7_resolve_segtree (r : Record) (act : ℕ → ℕ → NProg) (ctl : ℕ) (sel anc : List ℕ) (l : ℕ) :
    sf_resolve r (segtree act ctl sel anc l) = segtree (fun l c => sf_resolve r (act l c)) ctl sel anc l := by
  induction sel generalizing ctl anc l with
  | nil => rfl
  | cons sq sel ih =>
    cases anc with
    | nil => rfl
    | cons a anc => simp only [segtree, sf_resolve_append, ih]; rfl

theorem sf_N7_resolve_unaryIter (r : Record) (act : ℕ → ℕ → NProg) (sel anc : List ℕ) :
    sf_resolve r (unaryIter act sel anc) = unaryIter (fun l c => sf_resolve r (act l c)) sel anc := by
  cases sel with
  | nil => rfl
  | cons s sel => simp only [unaryIter, sf_resolve_append, sf_N7_resolve_segtree]; rfl

/-- The resolved leaf on any ket: a product of CZ signs. -/
theorem sf_N7_leaf_gen (r : Record) (g : ℕ → Record → Bool) (ctl : ℕ) (w : ℕ → ℕ) (b : qs.Basis) :
    ∀ L : List ℕ, (∀ l ∈ L, ctl ≠ w l) →
    AndOK (sf_resolve r (L.map fun l => NOp.ffz (g l) ctl (w l))) (qs.ket b) ∧
    LowerGateClass.evalL (NProg.coh (sf_resolve r (L.map fun l => NOp.ffz (g l) ctl (w l)))) (qs.ket b) =
      (L.map fun l => if g l r then czSign (RegEncoding.bit ctl b) (RegEncoding.bit (w l) b) else 1).prod •
        qs.ket b
  | [], _ => ⟨trivial, by simp [sf_resolve, NProg.coh, LowerGateClass.evalL_id]⟩
  | l :: L, hw => by
    obtain ⟨k1, k2⟩ := sf_N7_leaf_gen r g ctl w b L (fun l' h' => hw l' (by simp [h']))
    simp only [List.map_cons, sf_resolve, sf_andOK_append, sf_coh_append, List.prod_cons]
    cases hg : g l r
    · simp only [Bool.false_eq_true, ite_false, one_mul]
      refine ⟨⟨trivial, ?_⟩, ?_⟩
      · simpa [NProg.coh, LowerGateClass.evalL_id] using k1
      · simp [NProg.coh, LowerGateClass.evalL_id, k2]
    · simp only [ite_true]
      have hc : LowerGateClass.evalL (NProg.coh [NOp.cz ctl (w l)]) (qs.ket b) =
          czSign (RegEncoding.bit ctl b) (RegEncoding.bit (w l) b) • qs.ket b := by
        rw [sf_coh_single]; exact evalL_czL_ket (hw l (by simp)) b
      rw [hc, LowerGateClass.evalL_smul, k2, smul_smul]
      exact ⟨⟨⟨trivial, trivial⟩, andOK_smul _ _ k1⟩, rfl⟩

theorem sf_prod_single (F : ℕ → ℂ) (lo : ℕ) : ∀ L : List ℕ, L.Nodup → (∀ l ∈ L, l ≠ lo → F l = 1) →
    (L.map F).prod = if lo ∈ L then F lo else 1
  | [], _, _ => by simp
  | l :: L, hnd, hF => by
    have ih := sf_prod_single F lo L (List.nodup_cons.mp hnd).2 (fun l' h' => hF l' (by simp [h']))
    rw [List.map_cons, List.prod_cons, ih]
    by_cases hl : l = lo
    · subst hl
      have : l ∉ L := (List.nodup_cons.mp hnd).1
      simp [this]
    · rw [hF l (by simp) hl, one_mul]
      simp [Ne.symm hl]

theorem sf_ohQ_mem7 (oh : Reg) (u l : ℕ) (hu : 1 ≤ u) (hw : 2 ^ (u + 1) - 2 ≤ oh.width) (hl : l < 2 ^ u) :
    ohQ oh u l ∈ oh.qubits := by
  apply Lookup.qAt_mem
  have h2 : 2 ^ 1 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
  have h3 : 2 ^ (u + 1) = 2 ^ u * 2 := pow_succ 2 u
  omega

theorem sf_N7_leaf (oh : Reg) (u o ℓ : ℕ) (B : ℕ → ℕ) (h ctl : ℕ) (r : Record) (hu : 1 ≤ u)
    (hw : 2 ^ (u + 1) - 2 ≤ oh.width) (hctl : ctl ∉ oh.qubits) (b : qs.Basis) (lo : ℕ) (hlo : lo < 2 ^ u)
    (hleaf : ∀ l, l < 2 ^ u → RegEncoding.bit (ohQ oh u l) b = decide (l = lo)) :
    AndOK (sf_resolve r (eraseLeaf oh u o ℓ B h ctl)) (qs.ket b) ∧
    LowerGateClass.evalL (NProg.coh (sf_resolve r (eraseLeaf oh u o ℓ B h ctl))) (qs.ket b) =
      (if RegEncoding.bit ctl b then dotSign (slotBlock o ℓ r) (B (h * 2 ^ u + lo)) else 1) • qs.ket b := by
  have hne : ∀ l ∈ List.range (2 ^ u), ctl ≠ ohQ oh u l := by
    intro l hl e
    exact hctl (e ▸ sf_ohQ_mem7 oh u l hu hw (List.mem_range.mp hl))
  obtain ⟨k1, k2⟩ := sf_N7_leaf_gen r (fun l r => dotParity (slotBlock o ℓ r) (B (h * 2 ^ u + l))) ctl
    (ohQ oh u) b (List.range (2 ^ u)) hne
  refine ⟨k1, ?_⟩
  unfold eraseLeaf
  rw [k2, sf_prod_single _ lo _ List.nodup_range]
  · rw [ite_eq_left (List.mem_range.mpr hlo), hleaf lo hlo]
    cases hc : RegEncoding.bit ctl b <;> cases hd : dotParity (slotBlock o ℓ r) (B (h * 2 ^ u + lo)) <;>
      simp [czSign, dotSign, hd]
  · intro l hl hl'
    rw [hleaf l (List.mem_range.mp hl), decide_eq_false hl']
    cases RegEncoding.bit ctl b <;> simp [czSign]

theorem sf_N7_slotBlock (o ℓ : ℕ) (r z y : Record) (hr : r.length = o) (hz : z.length = ℓ) :
    slotBlock o ℓ (r ++ z ++ y) = z := by
  unfold slotBlock
  rw [List.append_assoc, List.drop_left' hr, List.take_left' hz]

end SF

/-! ## N9, N10 and the claim C1 -/

section SFfinal

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

theorem sf_bit_of_toNat_zero (R : Reg) (b : qs.Basis) (h : RegEncoding.toNat R b = 0) :
    ∀ q ∈ R.qubits, RegEncoding.bit q b = false := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
  rw [sf_bit_qubits_get R b i hi, h, Nat.zero_testBit]

theorem sf_toNat_zero (R : Reg) : RegEncoding.toNat R (RegEncoding.zero : qs.Basis) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < R.qubits.length
  · rw [← sf_bit_qubits_get R _ i hi, RegEncoding.bit_zero]
  · apply Nat.testBit_lt_two_pow
    have h1 := RegEncoding.toNat_lt_ASize R (RegEncoding.zero : qs.Basis)
    have h2 : 2 ^ R.qubits.length ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [ASize, regSize, Reg.width] at h1
    omega

def sf_NoFF (p : NProg) : Prop := ∀ o ∈ p, ∀ f a b, o ≠ NOp.ffz f a b

theorem sf_resolve_noFF (r : Record) : ∀ p : NProg, sf_NoFF p → sf_resolve r p = p
  | [], _ => rfl
  | o :: p, h => by
    have ih := sf_resolve_noFF r p (fun o' h' => h o' (by simp [h']))
    cases o with
    | ffz f a b => exact absurd rfl (h _ (by simp) f a b)
    | _ => exact congrArg (List.cons _) ih

theorem sf_noFF_perm {p : NProg} (hp : sf_PermOnly p) : sf_NoFF p := by
  intro o ho f a b e
  rcases hp o ho with ⟨q, rfl⟩ | ⟨c, t, rfl⟩ | ⟨c₁, c₂, t, v₁, v₂, rfl⟩ <;> cases e

theorem sf_noFF_undo {p : NProg} (hp : sf_PermOnly p) : sf_NoFF (sf_undo p) := by
  intro o ho f a b e
  simp only [sf_undo, List.mem_map, List.mem_reverse] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  rcases hp o' ho' with ⟨q, rfl⟩ | ⟨c, t, rfl⟩ | ⟨c₁, c₂, t, v₁, v₂, rfl⟩ <;> cases e

omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem sf_andOK_perm : ∀ (p : NProg), sf_PermOnly p → ∀ φ : qs.State, AndOK p φ
  | [], _, _ => trivial
  | o :: p, h, φ => by
    refine ⟨?_, sf_andOK_perm p (fun o' h' => h o' (by simp [h'])) _⟩
    rcases h o (by simp) with ⟨q, rfl⟩ | ⟨c, t, rfl⟩ | ⟨c₁, c₂, t, v₁, v₂, rfl⟩ <;> trivial

theorem sf_resolve_leaf_cz (r : Record) (g : ℕ → Record → Bool) (ctl : ℕ) (w : ℕ → ℕ) :
    ∀ L : List ℕ, ∀ o ∈ sf_resolve r (L.map fun l => NOp.ffz (g l) ctl (w l)), ∃ a b, o = NOp.cz a b
  | [], o, h => by simp [sf_resolve] at h
  | l :: L, o, h => by
    simp only [List.map_cons, sf_resolve, List.mem_append] at h
    rcases h with h | h
    · split_ifs at h with hg
      · simp at h; exact ⟨_, _, h⟩
      · simp at h
    · exact sf_resolve_leaf_cz r g ctl w L o h

def sf_leafSig (oh : Reg) (u : ℕ) (G : ℕ → Record → Bool) (r : Record) (b : qs.Basis) : ℂ :=
  ((List.range (2 ^ u)).map fun l => if G l r then czSign true (RegEncoding.bit (ohQ oh u l) b) else 1).prod

theorem sf_prod_czfalse (F : ℕ → Prop) [DecidablePred F] (x : ℕ → Bool) :
    ∀ L : List ℕ, (L.map fun l => if F l then czSign false (x l) else 1).prod = 1
  | [] => rfl
  | l :: L => by simp [czSign]

theorem sf_N9_core (A bank oh anc : Reg) (B : ℕ → ℕ) (o : ℕ) (r : Record)
    (hA : 2 ≤ A.width) (hoh : oh.width = 2 ^ (A.width / 2 + 1) - 2)
    (hanc : anc.width + 1 = A.width - A.width / 2)
    (_h1 : A.qubits.Disjoint bank.qubits) (h2 : A.qubits.Disjoint oh.qubits) (h3 : A.qubits.Disjoint anc.qubits)
    (_h4 : bank.qubits.Disjoint oh.qubits) (_h5 : bank.qubits.Disjoint anc.qubits)
    (h6 : oh.qubits.Disjoint anc.qubits)
    (b : qs.Basis) (hb1 : RegEncoding.toNat oh b = 0) (hb2 : RegEncoding.toNat anc b = 0) :
    AndOK (sf_resolve r (sf_tail A bank oh anc B o)) (qs.ket b) ∧
    LowerGateClass.evalL (NProg.coh (sf_resolve r (sf_tail A bank oh anc B o))) (qs.ket b) =
      dotSign (slotBlock o bank.width r) (B (RegEncoding.toNat A b)) • qs.ket b := by
  have hAw : A.qubits.length = A.width := rfl
  have hu1 : 1 ≤ A.width / 2 := by omega
  have hloLen : (loBits A).length = A.width / 2 := by
    simp only [loBits, List.length_reverse, List.length_take, hAw]; omega
  have hhiLen : (hiBits A).length = A.width - A.width / 2 := by
    simp only [hiBits, List.length_reverse, List.length_drop, hAw]
  have hloSub : ∀ q ∈ loBits A, q ∈ A.qubits := fun q hq => List.mem_of_mem_take (List.mem_reverse.1 hq)
  have hhiSub : ∀ q ∈ hiBits A, q ∈ A.qubits := fun q hq => List.mem_of_mem_drop (List.mem_reverse.1 hq)
  have hloNd : (loBits A).Nodup := List.nodup_reverse.2 (A.nodup.sublist (List.take_sublist _ _))
  have hhiNd : (hiBits A).Nodup := List.nodup_reverse.2 (A.nodup.sublist (List.drop_sublist _ _))
  obtain ⟨hP, hG, hOut, hLeaf⟩ := sf_N4_oneHot oh (loBits A) (by omega) (by rw [hloLen]; exact hoh) hloNd
    (fun q hq hq' => h2 (hloSub q hq) hq') b hb1
  have hrun := sf_N5_run _ hP b hG
  obtain ⟨hUok, hUev⟩ := sf_N5_undo _ hP b hG
  rw [hloLen] at hLeaf
  generalize hb1def : sf_runB (oneHotOps oh (loBits A)) b = b1 at hrun hUok hUev hOut hLeaf
  generalize hu : A.width / 2 = u at hoh hu1 hLeaf hloLen
  have hw : 2 ^ (u + 1) - 2 ≤ oh.width := le_of_eq hoh.symm
  let g : ℕ → ℕ → Record → Bool := fun h l r => dotParity (slotBlock o bank.width r) (B (h * 2 ^ u + l))
  let σ : ℕ → qs.Basis → ℂ := fun h b' => sf_leafSig oh u (g h) r b'
  have hne : ∀ c, c ∉ oh.qubits → ∀ l ∈ List.range (2 ^ u), c ≠ ohQ oh u l := fun c hc l hl e =>
    hc (e ▸ sf_ohQ_mem7 oh u l hu1 hw (List.mem_range.mp hl))
  have hleafeq : ∀ h c, eraseLeaf oh u o bank.width B h c =
      (List.range (2 ^ u)).map fun l => NOp.ffz (g h l) c (ohQ oh u l) := fun _ _ => rfl
  have hact : ∀ h c b', c ∉ oh.qubits →
      LowerGateClass.evalL (NProg.coh (sf_resolve r (eraseLeaf oh u o bank.width B h c))) (qs.ket b') =
        (if RegEncoding.bit c b' then σ h b' else 1) • qs.ket b' := by
    intro h c b' hc
    rw [hleafeq, (sf_N7_leaf_gen r (g h) c (ohQ oh u) b' _ (hne c hc)).2]
    congr 1
    cases RegEncoding.bit c b'
    · simpa using sf_prod_czfalse (fun l => g h l r = true) (fun l => RegEncoding.bit (ohQ oh u l) b') _
    · rfl
  have hOK : ∀ h c b', c ∉ oh.qubits →
      AndOK (sf_resolve r (eraseLeaf oh u o bank.width B h c)) (qs.ket b') := by
    intro h c b' hc
    rw [hleafeq]; exact (sf_N7_leaf_gen r (g h) c (ohQ oh u) b' _ (hne c hc)).1
  have hσ : ∀ h q b', q ∉ oh.qubits → σ h (flipB q b') = σ h b' := by
    intro h q b' hq
    show sf_leafSig oh u (g h) r (flipB q b') = sf_leafSig oh u (g h) r b'
    unfold sf_leafSig
    congr 1
    apply List.map_congr_left
    intro l hl
    rw [bit_flipB_ne (by rintro rfl; exact hq (sf_ohQ_mem7 oh u l hu1 hw (List.mem_range.mp hl)))]
  have hPure : ∀ h c, (sf_resolve r (eraseLeaf oh u o bank.width B h c)).Pure ∧
      (sf_resolve r (eraseLeaf oh u o bank.width B h c)).numMeas = 0 := by
    intro h c
    rw [hleafeq]
    refine ⟨fun o' ho' => ?_, sf_numMeas_zero _ (fun o' ho' => ?_)⟩
    · obtain ⟨a, a', rfl⟩ := sf_resolve_leaf_cz r (g h) c (ohQ oh u) _ o' ho'; trivial
    · obtain ⟨a, a', rfl⟩ := sf_resolve_leaf_cz r (g h) c (ohQ oh u) _ o' ho'; rfl
  have hanc1 : ∀ q ∈ anc.qubits, RegEncoding.bit q b1 = false := by
    intro q hq; rw [hOut q (fun h' => h6 h' hq)]; exact sf_bit_of_toNat_zero anc b hb2 q hq
  have hCc : ∀ q ∈ hiBits A ++ anc.qubits, q ∉ oh.qubits := by
    intro q hq h'
    rcases List.mem_append.1 hq with hq | hq
    · exact h2 (hhiSub q hq) h'
    · exact h6 h' hq
  have hnd : (hiBits A ++ anc.qubits).Nodup :=
    List.Nodup.append hhiNd anc.nodup (fun a ha hb => h3 (hhiSub a ha) hb)
  have hancw : anc.qubits.length = anc.width := rfl
  obtain ⟨m1, m2⟩ := sf_N6_unaryIter (fun h c => sf_resolve r (eraseLeaf oh u o bank.width B h c)) σ
    (fun c => c ∉ oh.qubits) hPure hact hOK hσ (hiBits A) anc.qubits (by omega) (by omega) hnd hCc b1 hanc1
  have hres : sf_resolve r (sf_tail A bank oh anc B o) =
      (oneHotOps oh (loBits A) ++ unaryIter (fun h c => sf_resolve r (eraseLeaf oh u o bank.width B h c))
        (hiBits A) anc.qubits) ++ sf_undo (oneHotOps oh (loBits A)) := by
    rw [sf_tail, sf_resolve_append, sf_resolve_append, sf_resolve_noFF r _ (sf_noFF_perm hP),
      sf_N7_resolve_unaryIter, show oneHotUndo oh (loBits A) = sf_undo (oneHotOps oh (loBits A)) from rfl,
      sf_resolve_noFF r _ (sf_noFF_undo hP), hu]
  have hi1 : sf_msbVal (hiBits A) b1 = sf_msbVal (hiBits A) b :=
    sf_msbVal_congr _ (fun q hq => hOut q (fun h' => h2 (hhiSub q hq) h'))
  have hlo : sf_msbVal (loBits A) b < 2 ^ u := hu ▸ sf_N8_bounds A b
  have hval : σ (sf_msbVal (hiBits A) b1) b1 = dotSign (slotBlock o bank.width r) (B (RegEncoding.toNat A b)) := by
    rw [sf_N8_addr A b, hi1, hu]
    show sf_leafSig oh u (g _) r b1 = _
    unfold sf_leafSig
    rw [sf_prod_single _ (sf_msbVal (loBits A) b) _ List.nodup_range]
    · rw [ite_eq_left (List.mem_range.2 hlo), hLeaf _ hlo]
      simp only [g, decide_true]
      rw [show sf_msbVal (hiBits A) b * 2 ^ u + sf_msbVal (loBits A) b =
        sf_msbVal (loBits A) b + 2 ^ u * sf_msbVal (hiBits A) b by ring]
      unfold dotSign
      cases dotParity (slotBlock o bank.width r) (B (sf_msbVal (loBits A) b + 2 ^ u * sf_msbVal (hiBits A) b)) <;>
        simp [czSign]
    · intro l hl hl'
      rw [hLeaf l (List.mem_range.mp hl), decide_eq_false hl']
      simp [czSign]
  rw [hres, sf_andOK_append, sf_andOK_append, sf_coh_append, sf_coh_append, sf_coh_append, hrun, m2,
    LowerGateClass.evalL_smul, hUev, hval]
  exact ⟨⟨⟨sf_andOK_perm _ hP _, m1⟩, andOK_smul _ _ hUok⟩, rfl⟩

end SFfinal

section SFfinal2

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

theorem sf_N10_record (A bank oh anc : Reg) (B : ℕ → ℕ) (P : qs.Basis → Prop) (U : Gate)
    (hA : 2 ≤ A.width) (hoh : oh.width = 2 ^ (A.width / 2 + 1) - 2)
    (hanc : anc.width + 1 = A.width - A.width / 2)
    (h1 : A.qubits.Disjoint bank.qubits) (h2 : A.qubits.Disjoint oh.qubits) (h3 : A.qubits.Disjoint anc.qubits)
    (h4 : bank.qubits.Disjoint oh.qubits) (h5 : bank.qubits.Disjoint anc.qubits)
    (h6 : oh.qubits.Disjoint anc.qubits)
    (hU : ∀ b : qs.Basis, P b → RegEncoding.toNat bank b = B (RegEncoding.toNat A b) →
      qs.eval U (qs.ket b) = qs.ket (RegEncoding.writeNat bank 0 b))
    (o : ℕ) (r z : Record) (hr : r.length = o) (hz : z.length = bank.width) (φ : qs.State)
    (hφ : CleanClosure (fun b => RegEncoding.toNat bank b = B (RegEncoding.toNat A b) ∧
        RegEncoding.toNat oh b = 0 ∧ RegEncoding.toNat anc b = 0 ∧ P b) φ) :
    AndOK (sf_resolve (r ++ z) (sf_tail A bank oh anc B o))
        (sf_Mchain bank.qubits z (LowerGateClass.evalL (NProg.coh (bank.qubits.map NOp.h)) φ)) ∧
    LowerGateClass.evalL (NProg.coh (sf_resolve (r ++ z) (sf_tail A bank oh anc B o)))
        (sf_Mchain bank.qubits z (LowerGateClass.evalL (NProg.coh (bank.qubits.map NOp.h)) φ)) =
      sf_c ^ bank.width • qs.eval U φ := by
  induction hφ with
  | zero =>
    have k0 := (sf_N9_core A bank oh anc B o (r ++ z) hA hoh hanc h1 h2 h3 h4 h5 h6
      (RegEncoding.zero : qs.Basis) (sf_toNat_zero oh) (sf_toNat_zero anc)).1
    simp only [MGate.lowGate_evalL_zero_state, sf_Mchain_zero, QSemantics.eval_zero, smul_zero]
    exact ⟨andOK_zero_of _ k0, trivial⟩
  | ket b hb =>
    obtain ⟨hb1, hb2, hb3, hP⟩ := hb
    rw [sf_N2_ket A bank B h1 z hz b hb1]
    have hoh' : RegEncoding.toNat oh (sf_clrL bank.qubits b) = 0 := by
      rw [sf_clrL_eq_writeNat, sf_toNat_writeNat_disjoint (fun a ha hb => h4 hb ha)]; exact hb2
    have hanc' : RegEncoding.toNat anc (sf_clrL bank.qubits b) = 0 := by
      rw [sf_clrL_eq_writeNat, sf_toNat_writeNat_disjoint (fun a ha hb => h5 hb ha)]; exact hb3
    have hA' : RegEncoding.toNat A (sf_clrL bank.qubits b) = RegEncoding.toNat A b := by
      rw [sf_clrL_eq_writeNat, sf_toNat_writeNat_disjoint h1]
    obtain ⟨k1, k2⟩ := sf_N9_core A bank oh anc B o (r ++ z) hA hoh hanc h1 h2 h3 h4 h5 h6 _ hoh' hanc'
    have hsb : slotBlock o bank.width (r ++ z) = z := by
      simpa using sf_N7_slotBlock o bank.width r z [] hr hz
    refine ⟨andOK_smul _ _ (andOK_smul _ _ k1), ?_⟩
    rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_smul, k2, hsb, hA', smul_smul, smul_smul, mul_assoc,
      sf_dotSign_mul_self, mul_one, hU b hP hb1, sf_clrL_eq_writeNat]
  | add _ _ ih1 ih2 =>
    simp only [LowerGateClass.evalL_add, sf_Mchain_add, QSemantics.eval_add, smul_add]
    exact ⟨andOK_add _ ih1.1 ih2.1, by rw [ih1.2, ih2.2]⟩
  | smul a _ ih =>
    simp only [LowerGateClass.evalL_smul, sf_Mchain_smul, QSemantics.eval_smul]
    exact ⟨andOK_smul _ _ ih.1, by rw [ih.2, smul_comm]⟩

/-! ### bridge between `cohAt`/`AndOKAt` (N3) and `sf_resolve` -/

omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem sf_cohAt_resolve (r : Record) : ∀ (p : NProg) (φ : qs.State),
    LowerGateClass.evalL (progCohAt r p) φ = LowerGateClass.evalL (NProg.coh (sf_resolve r p)) φ
  | [], φ => rfl
  | o :: p, φ => by
    cases o with
    | ffz f a b =>
      show LowerGateClass.evalL (opCohAt r (.ffz f a b) ;; progCohAt r p) φ =
        LowerGateClass.evalL (NProg.coh ((if f r then [NOp.cz a b] else []) ++ sf_resolve r p)) φ
      rw [LowerGateClass.evalL_seq, sf_cohAt_resolve r p, sf_coh_append]
      by_cases hf : f r
      · simp only [opCohAt, hf, ite_true, sf_coh_single, NOp.coh]
      · simp only [opCohAt, hf, Bool.false_eq_true, ite_false, NProg.coh, LowerGateClass.evalL_id]
    | _ =>
      show LowerGateClass.evalL (_ ;; progCohAt r p) φ = LowerGateClass.evalL (_ ;; NProg.coh (sf_resolve r p)) φ
      rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_seq, sf_cohAt_resolve r p]; rfl

omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem sf_andOKAt_resolve (r : Record) : ∀ (p : NProg) (φ : qs.State),
    AndOK (sf_resolve r p) φ → AndOKAt r p φ
  | [], φ, _ => trivial
  | o :: p, φ, h => by
    cases o with
    | ffz f a b =>
      have h' : AndOK ((if f r then [NOp.cz a b] else []) ++ sf_resolve r p) φ := h
      rw [sf_andOK_append] at h'
      refine ⟨trivial, sf_andOKAt_resolve r p _ ?_⟩
      have e := sf_cohAt_resolve (qs := qs) r [NOp.ffz f a b] φ
      simp only [progCohAt, LowerGateClass.evalL_seq, LowerGateClass.evalL_id, sf_resolve, List.append_nil] at e
      rw [e]; exact h'.2
    | _ => exact ⟨h.1, sf_andOKAt_resolve r p _ h.2⟩

/-! ### the tail is `PureFF` -/

theorem sf_segtree_mem (act : ℕ → ℕ → NProg) (Q : NOp → Prop) (hact : ∀ l c, ∀ o ∈ act l c, Q o)
    (hQ : ∀ c₁ c₂ t v₁ v₂, Q (.and c₁ c₂ t v₁ v₂) ∧ Q (.andAdj c₁ c₂ t v₁ v₂)) (hcx : ∀ c t, Q (.cx c t)) :
    ∀ (sel : List ℕ) (ctl : ℕ) (anc : List ℕ) (l : ℕ), ∀ o ∈ segtree act ctl sel anc l, Q o
  | [], ctl, anc, l => fun o h => hact l ctl o h
  | sq :: sel, ctl, [], l => fun o h => by simp [segtree] at h
  | sq :: sel, ctl, a :: anc, l => fun o h => by
    simp only [segtree, List.mem_append, List.mem_singleton] at h
    rcases h with (((rfl | h) | rfl) | h) | rfl
    · exact (hQ _ _ _ _ _).1
    · exact sf_segtree_mem act Q hact hQ hcx sel a anc _ o h
    · exact hcx _ _
    · exact sf_segtree_mem act Q hact hQ hcx sel a anc _ o h
    · exact (hQ _ _ _ _ _).2

theorem sf_tail_pureFF (A bank oh anc : Reg) (B : ℕ → ℕ) (o : ℕ) :
    ∀ op ∈ sf_tail A bank oh anc B o, PureFF (o + bank.width) op := by
  have hQ : ∀ c₁ c₂ t v₁ v₂, PureFF (o + bank.width) (NOp.and c₁ c₂ t v₁ v₂) ∧
      PureFF (o + bank.width) (NOp.andAdj c₁ c₂ t v₁ v₂) := fun _ _ _ _ _ => ⟨trivial, trivial⟩
  have hcx : ∀ c t, PureFF (o + bank.width) (NOp.cx c t) := fun _ _ => trivial
  have hleaf : ∀ l c, ∀ op ∈ eraseLeaf oh (A.width / 2) o bank.width B l c, PureFF (o + bank.width) op := by
    intro l c op hop
    simp only [eraseLeaf, List.mem_map] at hop
    obtain ⟨l', _, rfl⟩ := hop
    intro r' y hr'
    show dotParity (slotBlock o bank.width (r' ++ y)) _ = dotParity (slotBlock o bank.width r') _
    unfold slotBlock
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  have hP : sf_PermOnly (oneHotOps oh (loBits A)) := by
    intro op hop
    simp only [oneHotOps] at hop
    split at hop
    · simp at hop
    · simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range] at hop
      rcases hop with ((rfl | rfl | rfl | h) | ⟨_, _, _, _, rfl | rfl | rfl | h⟩)
      all_goals first
        | (left; exact ⟨_, rfl⟩) | (right; left; exact ⟨_, _, rfl⟩) | (right; right; exact ⟨_, _, _, _, _, rfl⟩)
        | simp at h
  intro op hop
  simp only [sf_tail, List.mem_append] at hop
  rcases hop with (h | h) | h
  · rcases hP op h with ⟨q, rfl⟩ | ⟨c, t, rfl⟩ | ⟨c₁, c₂, t, v₁, v₂, rfl⟩ <;> trivial
  · cases hs : hiBits A with
    | nil => rw [hs] at h; exact hleaf 0 0 op h
    | cons s₀ sel =>
      rw [hs] at h
      simp only [unaryIter, List.mem_append, List.mem_singleton] at h
      rcases h with ((rfl | h) | rfl) | h
      · trivial
      · exact sf_segtree_mem _ _ hleaf hQ hcx sel s₀ anc.qubits 0 op h
      · trivial
      · exact sf_segtree_mem _ _ hleaf hQ hcx sel s₀ anc.qubits _ op h
  · simp only [oneHotUndo, List.mem_map, List.mem_reverse] at h
    obtain ⟨o', ho', rfl⟩ := h
    rcases hP o' ho' with ⟨q, rfl⟩ | ⟨c, t, rfl⟩ | ⟨c₁, c₂, t, v₁, v₂, rfl⟩ <;> trivial

end SFfinal2

end EraseProof

open EraseProof in
/-- VE-Q1b: the native measured erase block on the specified junk-holding span. -/

theorem nativeEraseBlock_proof (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    [MeasureClass qs] : NativeEraseBlock qs := by
  intro A bank oh anc B P U hA hoh hanc h1 h2 h3 h4 h5 h6 _hB hU o ψ hsupp hcc
  obtain ⟨ψ1, hψ1⟩ : ∃ ψ1 : MState qs, ψ1 =
      (NProg.toX (bank.qubits.map NOp.meas)).eval ((NProg.toX (bank.qubits.map NOp.h)).eval ψ) := ⟨_, rfl⟩
  have hE : ∀ x, (NProg.toX (eraseN A bank oh anc B o)).eval ψ x =
      (NProg.toX (sf_tail A bank oh anc B o)).eval ψ1 x := by
    intro x; rw [sf_N1_eraseN, sf_N1_eval_append, sf_N1_eval_append, hψ1]
  have hnum := sf_N1_tail_numMeas A bank oh anc B o hA hanc
  have hsupp1 : ∀ r : Record, r.length ≠ o + bank.width → ψ1 r = 0 := fun x hx => by
    rw [hψ1]; exact sf_N2_other bank o ψ x hsupp hx
  have hrec : ∀ r z : Record, r.length = o → z.length = bank.width →
      AndOK (sf_resolve (r ++ z) (sf_tail A bank oh anc B o)) (ψ1 (r ++ z)) ∧
      LowerGateClass.evalL (NProg.coh (sf_resolve (r ++ z) (sf_tail A bank oh anc B o))) (ψ1 (r ++ z)) =
        sf_c ^ bank.width • qs.eval U (ψ r) := by
    intro r z hr hz
    rw [hψ1, sf_N2_branch bank ψ r z hz _ (hcc r)]
    exact sf_N10_record A bank oh anc B P U hA hoh hanc h1 h2 h3 h4 h5 h6 hU o r z hr hz (ψ r) (hcc r)
  obtain ⟨hA1, hA2⟩ := pureAndFF (sf_tail A bank oh anc B o) (o + bank.width)
    (sf_tail_pureFF A bank oh anc B o) ψ1 hsupp1 (fun r' hr' => by
      have e : r' = r'.take o ++ r'.drop o := (List.take_append_drop o r').symm
      rw [e]
      exact sf_andOKAt_resolve _ _ _ (hrec _ _ (by simp; omega) (by simp; omega)).1)
  refine ⟨fun r z y hr hz hy => ?_, fun x hx => ?_⟩
  · rw [hE, List.append_assoc, ← List.append_assoc r z y,
      hA1 (r ++ z) y (by simp [hr, hz]) (by rw [hy, hnum]), sf_cohAt_resolve, (hrec r z hr hz).2, hnum,
      smul_smul, sf_c_pow]
  · rw [hE]; exact hA2 x (by rw [hnum]; omega)

end Shor.VE2.Native

#print axioms Shor.VE2.Native.nativeEraseBlock_proof
