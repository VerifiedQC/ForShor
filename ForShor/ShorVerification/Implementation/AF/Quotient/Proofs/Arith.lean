import ForShor.ShorVerification.Implementation.AF.Quotient.Statement

/-!
# P-Q1a: W1's primitives (lane Q; promoted from `sf_runs/P-Q1a/run1`, 7/7 on wb-frozen-DL13)

The run's declarations, verbatim, in namespace `Shor.AF.Quotient.PQ1a` (helpers `sf_*`); the reference names in
`Shor.AF.Quotient` below. sf-judge and both refjudges rated every claim faithful; axioms
`[propext, Classical.choice, Quot.sound]`.

| Claim | Reference name | Prop |
|---|---|---|
| thm:low | `lowStmt` | `LowStmt` (`toLow` / `run` agree with the gate semantics; `inv` undoes a list) |
| thm:mcx | `mcxStmt` | `McxStmt` (Barenco Lemma 7.2 with `k - 2` dirty bits) |
| thm:carry | `carryStmt` | `CarryStmt` (HRS dirty CARRY) |
| thm:ge | `geConstStmt` | `GeConstStmt` |
| thm:tak | `takahashiStmt` | `TakahashiStmt` (TTK ancilla-free adder) |
| thm:inc | `incrementStmt` | `IncrementStmt` |
| lem:nv | `pQ1a_nonvacuous` | the McxStmt / CarryStmt hypotheses are satisfiable |
-/

namespace Shor.AF.Quotient.PQ1a
open Model

/-! ## N1 (part): run toolkit, proved (from lean/nodes/Low.lean), and N0 `lowStmt`, proved -/

theorem sf_QOp_apply_apply (o : QOp) (b : ModelBasis) : o.apply (o.apply b) = b := by
  cases o with
  | x q => simp [QOp.apply]
  | cnot c t =>
    by_cases h : c = t
    · simp [QOp.apply, h]
    · simp [QOp.apply, h]
  | tof a c t =>
    by_cases h : a = c ∨ a = t ∨ c = t
    · simp [QOp.apply, h]
    · have h0 : a ≠ c := fun e => h (Or.inl e)
      have h1 : a ≠ t := fun e => h (Or.inr (Or.inl e))
      have h2 : c ≠ t := fun e => h (Or.inr (Or.inr e))
      simp [QOp.apply, h0, h1, h2]

theorem sf_run_nil (b : ModelBasis) : run [] b = b := rfl

theorem sf_run_cons (o : QOp) (os : List QOp) (b : ModelBasis) :
    run (o :: os) b = run os (o.apply b) := rfl

theorem sf_run_append (l1 l2 : List QOp) (b : ModelBasis) :
    run (l1 ++ l2) b = run l2 (run l1 b) := by
  simp [run, List.foldl_append]

theorem sf_run_inv_run (ops : List QOp) (b : ModelBasis) : run (inv ops) (run ops b) = b := by
  induction ops generalizing b with
  | nil => rfl
  | cons o os ih =>
    simp only [inv, List.reverse_cons] at ih ⊢
    have e : run (o :: os) b = run os (o.apply b) := rfl
    rw [sf_run_append, e, ih]
    show o.apply (o.apply b) = b
    exact sf_QOp_apply_apply o b

theorem sf_run_run_inv (ops : List QOp) (b : ModelBasis) : run ops (run (inv ops) b) = b := by
  have := sf_run_inv_run (inv ops) b
  simpa [inv] using this

theorem lowStmt : LowStmt := by
  intro ops
  induction ops with
  | nil => intro b; exact LowerGateClass.evalL_id _
  | cons o os ih =>
    intro b
    show LowerGateClass.evalL (qs := Model.qs) (LowGate.seq o.low (toLow os)) _ = _
    rw [LowerGateClass.evalL_seq]
    have h : LowerGateClass.evalL (qs := Model.qs) o.low (Model.qs.ket b) = Model.qs.ket (o.apply b) := by
      cases o with
      | x q =>
        show LowerGateClass.evalL (qs := Model.qs) (LowGate.X q) _ = _
        rw [LowerGateClass.evalL_X_ket]
        congr 1
        show xBasis q b = _
        rw [xBasis_eq]; rfl
      | cnot c t =>
        show LowerGateClass.evalL (qs := Model.qs) (LowGate.CNOT c t) _ = _
        rw [LowerGateClass.evalL_CNOT_ket]
        congr 1
        show cnotBasis c t b = _
        rw [cnotBasis_eq]
        by_cases hc : c = t
        · simp [QOp.apply, hc]
        · by_cases hb : b c
          · simp [QOp.apply, hc, hb]
          · have hb' : b c = false := by simpa using hb
            simp [QOp.apply, hc, hb']
      | tof a c t =>
        show LowerGateClass.evalL (qs := Model.qs) (LowGate.Toffoli a c t) _ = _
        rw [LowerGateClass.evalL_Toffoli_ket]
        congr 1
        show toffoliBasis a c t b = _
        rw [toffoliBasis_eq]
        by_cases hg : a = c ∨ a = t ∨ c = t
        · simp [QOp.apply, hg]
        · by_cases hb : b a ∧ b c
          · simp [QOp.apply, hg, hb]
          · have : (b a && b c) = false := by
              cases h1 : b a <;> cases h2 : b c <;> simp_all
            simp [QOp.apply, hg, hb, this]
    rw [h, ih]; rfl


/-! ## Shared definitions (all `sf_`; `Ops.lean`'s `at!` is private, so `sf_at` is its body `getD · · 0`) -/

/-- `at! l i` of `Ops.lean` (private there): default `0`. -/
abbrev sf_at (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

/-- The written wire of a gate. -/
def sf_tgt : QOp → ℕ
  | .x q => q
  | .cnot _ t => t
  | .tof _ _ t => t

def sf_maj (x y z : Bool) : Bool := (x && y) || (x && z) || (y && z)

/-- Carry sequence of a bit-pair stream: `cy 0 = false`, `cy (j+1) = maj (α j) (β j) (cy j)`. -/
def sf_cy (α β : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | j + 1 => sf_maj (α j) (β j) (sf_cy α β j)

/-- Sum-of-bits `val α n = Σ_{j<n} 2^j α j`. -/
def sf_val (α : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sf_val α n + 2 ^ n * (α n).toNat

/-- Sum bits of the stream pair. -/
def sf_sbit (α β : ℕ → Bool) (j : ℕ) : Bool := xor (xor (α j) (β j)) (sf_cy α β j)

/-- `Pre C b j` = AND of the controls `C 0 .. C j`. -/
def sf_Pre (C : ℕ → ℕ) (b : ModelBasis) : ℕ → Bool
  | 0 => b (C 0)
  | j + 1 => sf_Pre C b j && b (C (j + 1))

/-- Complement of the wires of `g`. -/
def sf_cpl (g : List ℕ) (b : ModelBasis) : ModelBasis := fun q => if q ∈ g then !b q else b q

/-- Carry chain value `cr`: carry sequence of the stream `(b (A j), kb j)`, `A = at! a`. -/
def sf_cr (a : List ℕ) (kb : ℕ → Bool) (b : ModelBasis) : ℕ → Bool :=
  sf_cy (fun j => b (sf_at a j)) kb

/-- The constant's bits in `carry`: `kb i = (k % 2^n).testBit i`. -/
def sf_kb (k n : ℕ) (i : ℕ) : Bool := (k % 2 ^ n).testBit i

/-! ## N1 (rest): frame and pointwise gate lemmas -/

theorem sf_apply_x (q : ℕ) (b : ModelBasis) : (QOp.x q).apply b = Function.update b q (!b q) := rfl

theorem sf_apply_cnot_of_ne (c t : ℕ) (h : c ≠ t) (b : ModelBasis) :
    (QOp.cnot c t).apply b = Function.update b t (xor (b t) (b c)) := by
  simp [QOp.apply, h]

theorem sf_apply_tof_of_ne (a c t : ℕ) (h1 : a ≠ c) (h2 : a ≠ t) (h3 : c ≠ t) (b : ModelBasis) :
    (QOp.tof a c t).apply b = Function.update b t (xor (b t) (b a && b c)) := by
  simp [QOp.apply, h1, h2, h3]

/-- Frame: a list none of whose gates writes `q` leaves `q` alone. -/
theorem sf_run_frame (ops : List QOp) (q : ℕ) (h : ∀ o ∈ ops, sf_tgt o ≠ q) (b : ModelBasis) :
    run ops b q = b q := by
  induction ops generalizing b with
  | nil => rfl
  | cons o os ih =>
    rw [sf_run_cons, ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    have ho := h o (List.mem_cons_self ..)
    cases o with
    | x p => simp only [sf_tgt] at ho; simp [QOp.apply, Function.update_of_ne (Ne.symm ho)]
    | cnot c t =>
      simp only [sf_tgt] at ho
      by_cases hc : c = t <;> simp [QOp.apply, hc, Function.update_of_ne (Ne.symm ho)]
    | tof a c t =>
      simp only [sf_tgt] at ho
      by_cases hc : a = c ∨ a = t ∨ c = t <;> simp [QOp.apply, hc, Function.update_of_ne (Ne.symm ho)]

/-! ## N2: list / `at!` toolkit -/

theorem sf_at_getElem (l : List ℕ) (i : ℕ) (h : i < l.length) : sf_at l i = l[i] := by
  simp [sf_at, List.getElem?_eq_getElem h]

theorem sf_at_mem (l : List ℕ) (i : ℕ) (h : i < l.length) : sf_at l i ∈ l := by
  rw [sf_at_getElem l i h]; exact List.getElem_mem h

theorem sf_at_inj (l : List ℕ) (hl : l.Nodup) (i j : ℕ) (hi : i < l.length) (hj : j < l.length)
    (h : sf_at l i = sf_at l j) : i = j := by
  rw [sf_at_getElem l i hi, sf_at_getElem l j hj] at h
  exact (List.Nodup.getElem_inj_iff hl).1 h

theorem sf_at_ne_of_append (l1 l2 : List ℕ) (hl : (l1 ++ l2).Nodup) (i j : ℕ) (hi : i < l1.length)
    (hj : j < l2.length) : sf_at l1 i ≠ sf_at l2 j := by
  intro h
  have := (List.nodup_append.1 hl).2.2 _ (sf_at_mem l1 i hi) _ (sf_at_mem l2 j hj)
  exact this h

/-- The `carry` hypothesis split into pairwise facts. -/
theorem sf_carry_nodup (a : List ℕ) (t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ)
    (h : (a ++ t :: dirty ++ ctrl.toList).Nodup) :
    a.Nodup ∧ dirty.Nodup ∧ t ∉ a ∧ t ∉ dirty ∧ (∀ x ∈ a, x ∉ dirty) ∧
      (∀ c, ctrl = some c → c ∉ a ∧ c ≠ t ∧ c ∉ dirty) := by
  rw [List.nodup_append] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [List.nodup_append] at h1
  obtain ⟨ha, hd, hdis⟩ := h1
  rw [List.nodup_cons] at hd
  refine ⟨ha, hd.2, ?_, hd.1, ?_, ?_⟩
  · intro ht; exact hdis _ ht _ (List.mem_cons_self ..) rfl
  · intro x hx hxd; exact hdis _ hx _ (List.mem_cons_of_mem _ hxd) rfl
  · intro c hc
    subst hc
    have hc' : c ∈ (some c).toList := by simp
    refine ⟨?_, ?_, ?_⟩
    · intro hca; exact h3 _ (by simp [hca]) _ hc' rfl
    · intro hct; exact h3 _ (by simp [hct]) _ hc' rfl
    · intro hcd; exact h3 _ (by simp [hcd]) _ hc' rfl

/-! ## N3: `writeList` and complement toolkit -/

theorem sf_writeList_of_not_mem (l : List ℕ) (v : ℕ) (b : ModelBasis) (q : ℕ) (h : q ∉ l) :
    writeList l v b q = b q := by
  induction l generalizing v with
  | nil => rfl
  | cons p ps ih =>
    have hp : q ≠ p := fun e => h (e ▸ List.mem_cons_self ..)
    have hps : q ∉ ps := fun e => h (List.mem_cons_of_mem _ e)
    simp only [writeList]
    rw [Function.update_of_ne hp, ih _ hps]

theorem sf_T_bit (v n : ℕ) :
    Nat.bit (decide (v % 2 = 1)) ((v / 2) % 2 ^ n) = v % 2 ^ (n + 1) := by
  rw [pow_succ', Nat.mod_mul]
  have h2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
  rcases h2 with h2 | h2 <;> simp [h2, Nat.bit]; omega

theorem sf_toNatList_writeList (l : List ℕ) (hl : l.Nodup) (v : ℕ) (b : ModelBasis) :
    toNatList l (writeList l v b) = v % 2 ^ l.length := by
  induction l generalizing v with
  | nil => simp [writeList, Nat.mod_one]
  | cons q qs ih =>
    rw [List.nodup_cons] at hl
    simp only [toNatList_cons, List.length_cons, writeList]
    rw [← sf_T_bit v qs.length, ← ih hl.2 (v / 2)]
    rw [Function.update_self]
    congr 1
    apply toNatList_congr
    intro r hr
    exact Function.update_of_ne (by rintro rfl; exact hl.1 hr) _ _

theorem sf_toNatList_writeList_of_disjoint (l l' : List ℕ) (h : ∀ q ∈ l', q ∉ l) (v : ℕ)
    (b : ModelBasis) : toNatList l' (writeList l v b) = toNatList l' b :=
  toNatList_congr (fun q hq => sf_writeList_of_not_mem l v b q (h q hq))

theorem sf_T_wl_update (l : List ℕ) (w : ℕ) (c : ModelBasis) (q : ℕ) (x : Bool) (r : ℕ)
    (hr : r ≠ q) : writeList l w (Function.update c q x) r = writeList l w c r := by
  induction l generalizing w with
  | nil => simp [writeList, Function.update_of_ne hr]
  | cons p ps ih =>
    simp only [writeList]
    by_cases hrp : r = p
    · subst hrp; simp
    · rw [Function.update_of_ne hrp, Function.update_of_ne hrp, ih]

theorem sf_writeList_writeList (l : List ℕ) (v v' : ℕ) (b : ModelBasis) :
    writeList l v' (writeList l v b) = writeList l v' b := by
  induction l generalizing v v' b with
  | nil => rfl
  | cons q qs ih =>
    funext r
    simp only [writeList]
    by_cases hr : r = q
    · subst hr; simp
    · rw [Function.update_of_ne hr, Function.update_of_ne hr, sf_T_wl_update _ _ _ _ _ _ hr, ih]

/-- Key: a state agreeing with `b` off `l` and reading `v % 2^|l|` on `l` is `writeList l v b`. -/
theorem sf_writeList_unique (l : List ℕ) (hl : l.Nodup) (v : ℕ) (b b' : ModelBasis)
    (hout : ∀ q, q ∉ l → b' q = b q) (hin : toNatList l b' = v % 2 ^ l.length) :
    b' = writeList l v b := by
  induction l generalizing v b b' with
  | nil => funext q; simpa [writeList] using hout q (by simp)
  | cons q qs ih =>
    rw [List.nodup_cons] at hl
    simp only [toNatList_cons, List.length_cons] at hin
    rw [← sf_T_bit v qs.length] at hin
    have hb : b' q = decide (v % 2 = 1) := by
      have := congrArg (fun n => n % 2) hin
      simp only [Nat.bit_mod_two] at this
      cases h : b' q <;> cases h2 : decide (v % 2 = 1) <;> simp_all
    have hr : toNatList qs b' = (v / 2) % 2 ^ qs.length := by
      have := congrArg (fun n => n / 2) hin
      simpa [Nat.bit_div_two] using this
    have key := ih hl.2 (v / 2) b (Function.update b' q (b q)) (by
      intro r hr'
      by_cases hrq : r = q
      · subst hrq; simp
      · rw [Function.update_of_ne hrq]
        exact hout r (by simp [hrq, hr'])) (by
      rw [← hr]
      apply toNatList_congr
      intro r hr'
      exact Function.update_of_ne (by rintro rfl; exact hl.1 hr') _ _)
    simp only [writeList]
    rw [← key, ← hb]
    funext r
    by_cases hrq : r = q
    · subst hrq; simp
    · simp [Function.update_of_ne hrq]

theorem sf_writeList_toNatList (l : List ℕ) (hl : l.Nodup) (b : ModelBasis) :
    writeList l (toNatList l b) b = b :=
  (sf_writeList_unique l hl _ b b (fun _ _ => rfl) (Nat.mod_eq_of_lt (toNatList_lt l b)).symm).symm

theorem sf_run_map_x (g : List ℕ) (hg : g.Nodup) (b : ModelBasis) :
    run (g.map QOp.x) b = sf_cpl g b := by
  induction g generalizing b with
  | nil => rfl
  | cons q qs ih =>
    rw [List.nodup_cons] at hg
    rw [List.map_cons, sf_run_cons, ih hg.2]
    funext r
    simp only [sf_cpl, QOp.apply]
    by_cases hr : r = q
    · subst hr; simp [hg.1]
    · by_cases hrs : r ∈ qs <;> simp [hr, hrs]

theorem sf_toNatList_cpl (g : List ℕ) (hg : g.Nodup) (b : ModelBasis) :
    toNatList g (sf_cpl g b) = 2 ^ g.length - 1 - toNatList g b := by
  induction g with
  | nil => simp
  | cons q qs ih =>
    rw [List.nodup_cons] at hg
    have h1 : toNatList qs (sf_cpl (q :: qs) b) = toNatList qs (sf_cpl qs b) := by
      apply toNatList_congr
      intro r hr
      simp [sf_cpl, hr]
    have hlt := toNatList_lt qs b
    simp only [toNatList_cons, List.length_cons, h1, ih hg.2]
    have hq : sf_cpl (q :: qs) b q = !b q := by simp [sf_cpl]
    rw [hq, pow_succ]
    cases b q <;> simp [Nat.bit] <;> omega

theorem sf_cpl_cpl (g : List ℕ) (b : ModelBasis) : sf_cpl g (sf_cpl g b) = b := by
  funext q
  by_cases h : q ∈ g <;> simp [sf_cpl, h]

/-! ## N4: full-adder arithmetic -/

theorem sf_val_lt (α : ℕ → Bool) (n : ℕ) : sf_val α n < 2 ^ n := by
  induction n with
  | zero => simp [sf_val]
  | succ n ih =>
    simp only [sf_val, pow_succ]
    cases α n <;> simp <;> omega

theorem sf_FA (α β : ℕ → Bool) (n : ℕ) :
    sf_val α n + sf_val β n = sf_val (sf_sbit α β) n + 2 ^ n * (sf_cy α β n).toNat := by
  induction n with
  | zero => simp [sf_val, sf_cy]
  | succ n ih =>
    simp only [sf_val, pow_succ, sf_cy, sf_sbit]
    cases ha : α n <;> cases hb : β n <;> cases hc : sf_cy α β n <;>
      simp [sf_maj, hc] at ih ⊢ <;> omega

theorem sf_cy_iff (α β : ℕ → Bool) (n : ℕ) :
    decide (2 ^ n ≤ sf_val α n + sf_val β n) = sf_cy α β n := by
  have h := sf_FA α β n
  have h2 := sf_val_lt (sf_sbit α β) n
  cases hc : sf_cy α β n <;> simp [hc] at h ⊢ <;> omega

theorem sf_sum_mod (α β : ℕ → Bool) (n : ℕ) :
    (sf_val α n + sf_val β n) % 2 ^ n = sf_val (sf_sbit α β) n := by
  rw [sf_FA, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (sf_val_lt _ _)

/-- B1 -/
theorem sf_T_val_succ (α : ℕ → Bool) (n : ℕ) :
    sf_val α (n + 1) = (α 0).toNat + 2 * sf_val (fun i => α (i + 1)) n := by
  induction n with
  | zero => simp [sf_val]
  | succ n ih =>
    rw [sf_val, ih, sf_val]
    simp only [pow_succ]
    ring

theorem sf_toNatList_val (l : List ℕ) (b : ModelBasis) :
    toNatList l b = sf_val (fun i => b (sf_at l i)) l.length := by
  induction l with
  | nil => simp [sf_val]
  | cons q qs ih =>
    rw [List.length_cons, sf_T_val_succ, toNatList_cons, ih]
    cases h : b q <;> simp [Nat.bit, sf_at, h]; omega

/-- B2 -/
theorem sf_val_testBit (K n : ℕ) (h : K < 2 ^ n) : sf_val (fun j => K.testBit j) n = K := by
  have key : ∀ m, sf_val (fun j => K.testBit j) m = K % 2 ^ m := by
    intro m
    induction m with
    | zero => simp [sf_val, Nat.mod_one]
    | succ m ih =>
      rw [sf_val, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      have : K / 2 ^ m % 2 = 0 ∨ K / 2 ^ m % 2 = 1 := by omega
      rcases this with h0 | h0 <;> simp [h0]
  rw [key, Nat.mod_eq_of_lt h]

theorem sf_prod_id (α β c : Bool) : ((xor α c) && (xor β α)) = xor α (sf_maj α β c) := by
  revert α β c; decide

theorem sf_prod_id_bot (α β : Bool) : (α && β) = sf_maj α β false := by
  revert α β; decide

/-! ## N5: `mcx` small cases and unfolding -/

/-- `top`, `down m`, `bottom`, `up m` of `mcx` for `k = m + 3` controls (`C = at! ctrls`, `A = at! dirty`). -/
def sf_mtop (C A : ℕ → ℕ) (t m : ℕ) : QOp := QOp.tof (C (m + 2)) (A m) t

def sf_mdown (C A : ℕ → ℕ) (m : ℕ) : List QOp :=
  (List.range m).map fun s => QOp.tof (C (m + 1 - s)) (A (m - 1 - s)) (A (m - s))

def sf_mbottom (C A : ℕ → ℕ) : QOp := QOp.tof (C 0) (C 1) (A 0)

def sf_mup (C A : ℕ → ℕ) (m : ℕ) : List QOp :=
  (List.range m).map fun s => QOp.tof (C (s + 2)) (A s) (A (s + 1))

/-- The D-block `down m ++ bottom :: up m`. -/
def sf_Dm (C A : ℕ → ℕ) (m : ℕ) : List QOp := sf_mdown C A m ++ sf_mbottom C A :: sf_mup C A m

theorem sf_mcx_small (ctrls : List ℕ) (t : ℕ) (dirty : List ℕ) (b : ModelBasis)
    (hn : (ctrls ++ t :: dirty).Nodup) (hk : ctrls.length ≤ 2) :
    run (mcx ctrls t dirty) b = Function.update b t (xor (b t) (ctrls.all b)) := by
  match ctrls, hn, hk with
  | [], _, _ =>
    simp [mcx, run, QOp.apply]
  | [c], hn, _ =>
    have h : c ≠ t := by
      intro e; subst e; simp at hn
    simp [mcx, run, QOp.apply, h]
  | [c0, c1], hn, _ =>
    have h01 : c0 ≠ c1 := by
      intro e; subst e; simp at hn
    have h0t : c0 ≠ t := by
      intro e; subst e; simp at hn
    have h1t : c1 ≠ t := by
      intro e; subst e; simp at hn
    simp [mcx, run, QOp.apply, h01, h0t, h1t]
  | _ :: _ :: _ :: _, _, hk => simp at hk

theorem sf_M_half (C A : ℕ → ℕ) (t m : ℕ) :
    QOp.tof (C (m + 3 - 1)) (A (m + 3 - 3)) t ::
        (List.map (fun s => QOp.tof (C (m + 3 - 2 - s)) (A (m + 3 - 2 - s - 2)) (A (m + 3 - 2 - s - 1)))
            (List.range (m + 3 - 3)) ++
          QOp.tof (C 0) (C 1) (A 0) ::
            List.map (fun s => QOp.tof (C (s + 2)) (A (s + 2 - 2)) (A (s + 2 - 1))) (List.range (m + 3 - 3))) =
      sf_mtop C A t m :: sf_Dm C A m := by
  have e1 : m + 3 - 3 = m := by omega
  have e2 : m + 3 - 1 = m + 2 := by omega
  rw [e1, e2]
  unfold sf_mtop sf_Dm sf_mdown sf_mbottom sf_mup
  have hd : List.map (fun s => QOp.tof (C (m + 3 - 2 - s)) (A (m + 3 - 2 - s - 2)) (A (m + 3 - 2 - s - 1)))
      (List.range m) = List.map (fun s => QOp.tof (C (m + 1 - s)) (A (m - 1 - s)) (A (m - s))) (List.range m) := by
    apply List.map_congr_left
    intro s hs
    simp only [List.mem_range] at hs
    have a1 : m + 3 - 2 - s = m + 1 - s := by omega
    have a2 : m + 3 - 2 - s - 2 = m - 1 - s := by omega
    have a3 : m + 3 - 2 - s - 1 = m - s := by omega
    rw [a2, a3, a1]
  have hu : List.map (fun s => QOp.tof (C (s + 2)) (A (s + 2 - 2)) (A (s + 2 - 1))) (List.range m) =
      List.map (fun s => QOp.tof (C (s + 2)) (A s) (A (s + 1))) (List.range m) := by
    apply List.map_congr_left
    intro s hs
    have a1 : s + 2 - 2 = s := by omega
    have a2 : s + 2 - 1 = s + 1 := by omega
    rw [a1, a2]
  rw [hd, hu]

theorem sf_mcx_unfold (ctrls : List ℕ) (t : ℕ) (dirty : List ℕ) (m : ℕ) (hk : ctrls.length = m + 3) :
    mcx ctrls t dirty =
      (sf_mtop (sf_at ctrls) (sf_at dirty) t m :: sf_Dm (sf_at ctrls) (sf_at dirty) m) ++
      (sf_mtop (sf_at ctrls) (sf_at dirty) t m :: sf_Dm (sf_at ctrls) (sf_at dirty) m) := by
  match ctrls, hk with
  | c0 :: c1 :: c2 :: rest, hk =>
    have hm : rest.length = m := by simp at hk; omega
    subst hm
    have hl : (c0 :: c1 :: c2 :: rest).length = rest.length + 3 := hk
    simp only [mcx]
    rw [hl]
    exact congrArg₂ (· ++ ·) (sf_M_half (sf_at (c0 :: c1 :: c2 :: rest)) (sf_at dirty) t rest.length)
      (sf_M_half (sf_at (c0 :: c1 :: c2 :: rest)) (sf_at dirty) t rest.length)

/-! ## N6: D-block invariant -/

theorem sf_M_Dm_succ (C A : ℕ → ℕ) (m : ℕ) :
    sf_Dm C A (m + 1) =
      QOp.tof (C (m + 2)) (A m) (A (m + 1)) :: (sf_Dm C A m ++ [QOp.tof (C (m + 2)) (A m) (A (m + 1))]) := by
  unfold sf_Dm sf_mdown sf_mbottom sf_mup
  have hd : List.map (fun s => QOp.tof (C (m + 1 + 1 - s)) (A (m + 1 - 1 - s)) (A (m + 1 - s)))
        (List.range (m + 1)) =
      QOp.tof (C (m + 2)) (A m) (A (m + 1)) ::
        List.map (fun s => QOp.tof (C (m + 1 - s)) (A (m - 1 - s)) (A (m - s))) (List.range m) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro s hs
    simp only [Function.comp]
    have a1 : m + 1 + 1 - (s + 1) = m + 1 - s := by omega
    have a2 : m + 1 - 1 - (s + 1) = m - 1 - s := by omega
    have a3 : m + 1 - (s + 1) = m - s := by omega
    rw [a1, a2, a3]
  have hu : List.map (fun s => QOp.tof (C (s + 2)) (A s) (A (s + 1))) (List.range (m + 1)) =
      List.map (fun s => QOp.tof (C (s + 2)) (A s) (A (s + 1))) (List.range m) ++
        [QOp.tof (C (m + 2)) (A m) (A (m + 1))] := by
    rw [List.range_succ]; simp
  rw [hd, hu]
  simp

theorem sf_M_Pre_congr (C : ℕ → ℕ) (b b' : ModelBasis) (j : ℕ) (h : ∀ i ≤ j, b' (C i) = b (C i)) :
    sf_Pre C b' j = sf_Pre C b j := by
  induction j with
  | zero => simp [sf_Pre, h 0 le_rfl]
  | succ j ih =>
    simp only [sf_Pre]
    rw [ih (fun i hi => h i (by omega)), h (j + 1) le_rfl]

theorem sf_mcx_D (C A : ℕ → ℕ) (m : ℕ)
    (h0 : C 0 ≠ C 1) (h1 : ∀ i ≤ m + 2, ∀ j ≤ m, C i ≠ A j)
    (h2 : ∀ j ≤ m, ∀ j' ≤ m, A j = A j' → j = j') (b : ModelBasis) :
    (∀ j ≤ m, run (sf_Dm C A m) b (A j) = xor (b (A j)) (sf_Pre C b (j + 1))) ∧
    (∀ q, (∀ j ≤ m, q ≠ A j) → run (sf_Dm C A m) b q = b q) := by
  induction m generalizing b with
  | zero =>
    have hD : sf_Dm C A 0 = [QOp.tof (C 0) (C 1) (A 0)] := by
      simp [sf_Dm, sf_mdown, sf_mbottom, sf_mup]
    have c0a : C 0 ≠ A 0 := h1 0 (by omega) 0 le_rfl
    have c1a : C 1 ≠ A 0 := h1 1 (by omega) 0 le_rfl
    have hr : run [QOp.tof (C 0) (C 1) (A 0)] b =
        Function.update b (A 0) (xor (b (A 0)) (b (C 0) && b (C 1))) :=
      sf_apply_tof_of_ne _ _ _ h0 c0a c1a b
    rw [hD, hr]
    constructor
    · intro j hj
      have : j = 0 := by omega
      subst this
      simp [sf_Pre]
    · intro q hq
      have := hq 0 le_rfl
      simp [this]
  | succ m ih =>
    have h1' : ∀ i ≤ m + 2, ∀ j ≤ m, C i ≠ A j := fun i hi j hj => h1 i (by omega) j (by omega)
    have h2' : ∀ j ≤ m, ∀ j' ≤ m, A j = A j' → j = j' := fun j hj j' hj' h => h2 j (by omega) j' (by omega) h
    have g1 : C (m + 2) ≠ A m := h1 (m + 2) (by omega) m (by omega)
    have g2 : C (m + 2) ≠ A (m + 1) := h1 (m + 2) (by omega) (m + 1) le_rfl
    have g3 : A m ≠ A (m + 1) := fun h => by have := h2 m (by omega) (m + 1) le_rfl h; omega
    have hA : ∀ j ≤ m, A j ≠ A (m + 1) := fun j hj h => by
      have := h2 j (by omega) (m + 1) le_rfl h; omega
    have step : ∀ s : ModelBasis, (QOp.tof (C (m + 2)) (A m) (A (m + 1))).apply s =
        Function.update s (A (m + 1)) (xor (s (A (m + 1))) (s (C (m + 2)) && s (A m))) :=
      fun s => sf_apply_tof_of_ne _ _ _ g1 g2 g3 s
    have hrun : run (sf_Dm C A (m + 1)) b =
        (QOp.tof (C (m + 2)) (A m) (A (m + 1))).apply
          (run (sf_Dm C A m) ((QOp.tof (C (m + 2)) (A m) (A (m + 1))).apply b)) := by
      rw [sf_M_Dm_succ, sf_run_cons, sf_run_append]; rfl
    obtain ⟨ih1, ih2⟩ := ih h1' h2' ((QOp.tof (C (m + 2)) (A m) (A (m + 1))).apply b)
    set b1 := (QOp.tof (C (m + 2)) (A m) (A (m + 1))).apply b with hb1
    set b2 := run (sf_Dm C A m) b1 with hb2
    have hb1A : ∀ j ≤ m, b1 (A j) = b (A j) := fun j hj => by
      rw [hb1, step]; simp [hA j hj]
    have hb1C : ∀ i ≤ m + 2, b1 (C i) = b (C i) := fun i hi => by
      rw [hb1, step]; simp [h1 i (by omega) (m + 1) le_rfl]
    have hb1new : b1 (A (m + 1)) = xor (b (A (m + 1))) (b (C (m + 2)) && b (A m)) := by
      rw [hb1, step]; simp
    have hb2A : ∀ j ≤ m, b2 (A j) = xor (b (A j)) (sf_Pre C b (j + 1)) := fun j hj => by
      rw [ih1 j hj, hb1A j hj, sf_M_Pre_congr C b b1 (j + 1) (fun i hi => hb1C i (by omega))]
    have hb2C : ∀ i ≤ m + 2, b2 (C i) = b (C i) := fun i hi => by
      rw [ih2 _ (fun j hj => h1' i hi j hj), hb1C i hi]
    have hb2new : b2 (A (m + 1)) = b1 (A (m + 1)) := by
      exact ih2 _ (fun j hj h => hA j hj h.symm)
    rw [hrun]
    constructor
    · intro j hj
      by_cases hjm : j = m + 1
      · subst hjm
        rw [step]
        simp only [Function.update_self]
        rw [hb2new, hb1new, hb2C (m + 2) le_rfl, hb2A m le_rfl]
        have hP : sf_Pre C b (m + 1 + 1) = (sf_Pre C b (m + 1) && b (C (m + 2))) := rfl
        rw [hP]
        generalize b (A (m + 1)) = x
        generalize b (C (m + 2)) = c
        generalize b (A m) = a
        generalize sf_Pre C b (m + 1) = p
        cases x <;> cases c <;> cases a <;> cases p <;> rfl
      · have hj' : j ≤ m := by omega
        rw [step]
        rw [Function.update_of_ne (hA j hj')]
        exact hb2A j hj'
    · intro q hq
      rw [step, Function.update_of_ne (hq (m + 1) le_rfl)]
      rw [ih2 q (fun j hj => hq j (by omega)), hb1, step,
        Function.update_of_ne (hq (m + 1) le_rfl)]

/-! ## N7: `mcx`, `k ≥ 3` -/

theorem sf_M_Pre_congrC (C C' : ℕ → ℕ) (b : ModelBasis) (j : ℕ) (h : ∀ i ≤ j, C' i = C i) :
    sf_Pre C' b j = sf_Pre C b j := by
  induction j with
  | zero => simp [sf_Pre, h 0 le_rfl]
  | succ j ih =>
    simp only [sf_Pre]
    rw [ih (fun i hi => h i (by omega)), h (j + 1) le_rfl]

theorem sf_all_eq_Pre (ctrls : List ℕ) (k : ℕ) (hk : ctrls.length = k + 1) (b : ModelBasis) :
    ctrls.all b = sf_Pre (sf_at ctrls) b k := by
  induction k generalizing ctrls with
  | zero =>
    match ctrls, hk with
    | [c], _ => simp [sf_Pre, sf_at]
  | succ k ih =>
    rcases List.eq_nil_or_concat ctrls with h | ⟨l, x, h⟩
    · subst h; simp at hk
    · subst h
      rw [List.concat_eq_append] at hk ⊢
      have hl : l.length = k + 1 := by simp at hk; omega
      have e1 : sf_Pre (sf_at (l ++ [x])) b k = sf_Pre (sf_at l) b k :=
        sf_M_Pre_congrC _ _ b k (fun i hi => by
          simp only [sf_at]
          exact List.getD_append _ _ _ _ (by omega))
      have e2 : sf_at (l ++ [x]) (k + 1) = x := by
        simp only [sf_at]
        rw [List.getD_append_right _ _ _ _ (by omega)]
        simp [hl]
      have hP : sf_Pre (sf_at (l ++ [x])) b (k + 1) =
          (sf_Pre (sf_at (l ++ [x])) b k && b (sf_at (l ++ [x]) (k + 1))) := rfl
      rw [hP, e1, e2, ← ih l hl]
      simp

theorem sf_mcx_big (ctrls : List ℕ) (t : ℕ) (dirty : List ℕ) (b : ModelBasis)
    (hn : (ctrls ++ t :: dirty).Nodup) (hl : ctrls.length - 2 ≤ dirty.length)
    (hk : 3 ≤ ctrls.length) :
    run (mcx ctrls t dirty) b = Function.update b t (xor (b t) (ctrls.all b)) := by
  obtain ⟨m, hm⟩ : ∃ m, ctrls.length = m + 3 := ⟨ctrls.length - 3, by omega⟩
  have hu := sf_mcx_unfold ctrls t dirty m hm
  have hdl : m + 1 ≤ dirty.length := by omega
  have hc : ctrls.Nodup := (List.nodup_append.1 hn).1
  have hrest := (List.nodup_append.1 hn).2.1
  have hdis := (List.nodup_append.1 hn).2.2
  have hdn : dirty.Nodup := (List.nodup_cons.1 hrest).2
  have htd : t ∉ dirty := (List.nodup_cons.1 hrest).1
  have htc : ∀ i ≤ m + 2, sf_at ctrls i ≠ t := fun i hi h =>
    hdis _ (sf_at_mem ctrls i (by omega)) t List.mem_cons_self h
  have hta : ∀ j ≤ m, sf_at dirty j ≠ t := fun j hj h => htd (by rw [← h]; exact sf_at_mem dirty j (by omega))
  have hca : ∀ i ≤ m + 2, ∀ j ≤ m, sf_at ctrls i ≠ sf_at dirty j := fun i hi j hj h =>
    hdis _ (sf_at_mem ctrls i (by omega)) _ (List.mem_cons_of_mem _ (sf_at_mem dirty j (by omega))) h
  have h0 : sf_at ctrls 0 ≠ sf_at ctrls 1 := fun h => by
    have := sf_at_inj ctrls hc 0 1 (by omega) (by omega) h; omega
  have h2 : ∀ j ≤ m, ∀ j' ≤ m, sf_at dirty j = sf_at dirty j' → j = j' := fun j hj j' hj' h =>
    sf_at_inj dirty hdn j j' (by omega) (by omega) h
  have hall : ctrls.all b = (sf_Pre (sf_at ctrls) b (m + 1) && b (sf_at ctrls (m + 2))) :=
    sf_all_eq_Pre ctrls (m + 2) hm b
  rw [hu]
  generalize sf_at ctrls = C at *
  generalize sf_at dirty = A at *
  have g1 : C (m + 2) ≠ A m := hca (m + 2) le_rfl m le_rfl
  have g2 : C (m + 2) ≠ t := htc (m + 2) le_rfl
  have g3 : A m ≠ t := hta m le_rfl
  have step : ∀ s : ModelBasis, (sf_mtop C A t m).apply s =
      Function.update s t (xor (s t) (s (C (m + 2)) && s (A m))) :=
    fun s => sf_apply_tof_of_ne _ _ _ g1 g2 g3 s
  rw [sf_run_append, sf_run_cons, sf_run_cons]
  obtain ⟨D1, D2⟩ := sf_mcx_D C A m h0 hca h2 ((sf_mtop C A t m).apply b)
  set b1 := (sf_mtop C A t m).apply b with hb1
  set b2 := run (sf_Dm C A m) b1 with hb2
  have f1 : ∀ q, q ≠ t → b1 q = b q := fun q hq => by
    rw [hb1, step]; simp [hq]
  have f1t : b1 t = xor (b t) (b (C (m + 2)) && b (A m)) := by
    rw [hb1, step]; simp
  have hP1 : ∀ j ≤ m + 2, sf_Pre C b1 j = sf_Pre C b j := fun j hj =>
    sf_M_Pre_congr C b b1 j (fun i hi => f1 _ (htc i (by omega)))
  have f2A : ∀ j ≤ m, b2 (A j) = xor (b (A j)) (sf_Pre C b (j + 1)) := fun j hj => by
    rw [D1 j hj, f1 _ (hta j hj), hP1 (j + 1) (by omega)]
  have f2C : ∀ i ≤ m + 2, b2 (C i) = b (C i) := fun i hi => by
    rw [D2 _ (fun j hj => hca i hi j hj), f1 _ (htc i hi)]
  have f2t : b2 t = b1 t := D2 t (fun j hj h => hta j hj h.symm)
  have f2q : ∀ q, q ≠ t → (∀ j ≤ m, q ≠ A j) → b2 q = b q := fun q hqt hq => by
    rw [D2 q hq, f1 q hqt]
  obtain ⟨E1, E2⟩ := sf_mcx_D C A m h0 hca h2 ((sf_mtop C A t m).apply b2)
  set b3 := (sf_mtop C A t m).apply b2 with hb3
  set b4 := run (sf_Dm C A m) b3 with hb4
  have f3 : ∀ q, q ≠ t → b3 q = b2 q := fun q hq => by
    rw [hb3, step]; simp [hq]
  have f3t : b3 t = xor (b2 t) (b2 (C (m + 2)) && b2 (A m)) := by
    rw [hb3, step]; simp
  have hP3 : ∀ j ≤ m + 2, sf_Pre C b3 j = sf_Pre C b j := fun j hj =>
    sf_M_Pre_congr C b b3 j (fun i hi => by rw [f3 _ (htc i (by omega)), f2C i (by omega)])
  have g4A : ∀ j ≤ m, b4 (A j) = b (A j) := fun j hj => by
    rw [E1 j hj, f3 _ (hta j hj), f2A j hj, hP3 (j + 1) (by omega)]
    generalize b (A j) = x
    generalize sf_Pre C b (j + 1) = p
    cases x <;> cases p <;> rfl
  funext q
  by_cases hq : q = t
  · subst hq
    rw [E2 q (fun j hj h => hta j hj h.symm), f3t, f2t, f1t, f2C (m + 2) le_rfl, f2A m le_rfl, hall,
      Function.update_self]
    have hP : sf_Pre C b (m + 1 + 1) = (sf_Pre C b (m + 1) && b (C (m + 2))) := rfl
    generalize b (A m) = a
    generalize b (C (m + 2)) = c
    generalize sf_Pre C b (m + 1) = p
    generalize b q = x
    cases x <;> cases a <;> cases c <;> cases p <;> rfl
  · rw [Function.update_of_ne hq]
    by_cases hj : ∃ j ≤ m, q = A j
    · obtain ⟨j, hj, rfl⟩ := hj
      exact g4A j hj
    · have hj' : ∀ j ≤ m, q ≠ A j := fun j hj' h => hj ⟨j, hj', h⟩
      rw [E2 q hj', f3 q hq, f2q q hq hj']

theorem mcxStmt : McxStmt := by
  intro ctrls t dirty b hn hl
  by_cases hk : ctrls.length ≤ 2
  · exact sf_mcx_small ctrls t dirty b hn hk
  · exact sf_mcx_big ctrls t dirty b hn hl (by omega)

/-! ## N8: the carry chain effect -/

theorem sf_C1_chain_succ (a : List ℕ) (kb : ℕ → Bool) (g : ℕ → ℕ) (i : ℕ) (hi : 1 ≤ i) :
    carryChain a kb g (i + 1) =
      (((if kb (i + 1) then [QOp.cnot (sf_at a (i + 1)) (g (i + 1)), QOp.x (sf_at a (i + 1))] else []) ++
          [QOp.tof (g i) (sf_at a (i + 1)) (g (i + 1))]) ++ carryChain a kb g i) ++
        (QOp.tof (g i) (sf_at a (i + 1)) (g (i + 1)) ::
          (if kb (i + 1) then [QOp.x (sf_at a (i + 1))] else [])) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  simp only [carryChain, Nat.add_sub_cancel]
  nth_rewrite 1 [List.range_succ_eq_map]
  rw [List.range_succ]
  simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_map,
    Nat.sub_zero, Nat.succ_eq_add_one, Nat.add_sub_add_right,
    List.flatMap_nil, List.append_nil, List.append_assoc, Nat.add_sub_cancel]
  rfl

theorem sf_C1_E (s : ModelBasis) (p G H : ℕ) (kj : Bool) (h1 : p ≠ G) (h2 : p ≠ H) (h3 : G ≠ H) :
    run ((if kj then [QOp.cnot p G, QOp.x p] else []) ++ [QOp.tof H p G]) s =
      Function.update (Function.update s G (xor (s G) ((kj && s p) ^^ (s H && xor (s p) kj)))) p
        (xor (s p) kj) := by
  cases kj
  · simp [run, QOp.apply, h1, h2.symm, h3.symm]
  · simp [run, QOp.apply, h1, h1.symm, h2.symm, h3.symm]
    funext q
    simp only [Function.update_apply]
    split_ifs <;> simp_all

theorem sf_C1_F (s : ModelBasis) (p G H : ℕ) (kj : Bool) (h1 : p ≠ G) (h2 : p ≠ H) (h3 : G ≠ H) :
    run (QOp.tof H p G :: (if kj then [QOp.x p] else [])) s =
      Function.update (Function.update s G (xor (s G) (s H && s p))) p (xor (s p) kj) := by
  cases kj
  · simp [run, QOp.apply, h1, h2.symm, h3.symm]
  · simp [run, QOp.apply, h1, h2.symm, h3.symm]

theorem sf_C1_chain_one (a : List ℕ) (kb : ℕ → Bool) (g : ℕ → ℕ) :
    carryChain a kb g 1 =
      ((if kb 1 then [QOp.cnot (sf_at a 1) (g 1), QOp.x (sf_at a 1)] else []) ++
        (if kb 0 then [QOp.tof (sf_at a 0) (sf_at a 1) (g 1)] else [])) ++
        (if kb 1 then [QOp.x (sf_at a 1)] else []) := by
  simp only [carryChain, Nat.sub_self, List.range_zero, List.flatMap_nil, List.nil_append, List.append_nil, List.append_assoc]
  rfl

theorem sf_C1_base (s : ModelBasis) (p0 p1 G : ℕ) (k0 k1 : Bool) (h1 : p0 ≠ p1) (h2 : p0 ≠ G)
    (h3 : p1 ≠ G) :
    run (((if k1 then [QOp.cnot p1 G, QOp.x p1] else []) ++
        (if k0 then [QOp.tof p0 p1 G] else [])) ++ (if k1 then [QOp.x p1] else [])) s =
      Function.update s G (xor (s G) ((k1 && s p1) ^^ (k0 && (s p0 && xor (s p1) k1)))) := by
  cases k0 <;> cases k1 <;>
  · simp [run, QOp.apply, h1, h2, h3, h3.symm]
    all_goals
      funext q
      simp only [Function.update_apply]
      split_ifs <;> simp_all

theorem sf_C1_cr_congr (a : List ℕ) (kb : ℕ → Bool) (s s' : ModelBasis) (m : ℕ)
    (h : ∀ l < m, s (sf_at a l) = s' (sf_at a l)) : sf_cr a kb s m = sf_cr a kb s' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show sf_maj (s (sf_at a m)) (kb m) (sf_cr a kb s m) = sf_maj (s' (sf_at a m)) (kb m) (sf_cr a kb s' m)
    rw [h m (by omega), ih (fun l hl => h l (by omega))]

theorem sf_carryChain_effect (a : List ℕ) (kb : ℕ → Bool) (g : ℕ → ℕ) (i : ℕ) (hi : 1 ≤ i)
    (hA : ∀ j ≤ i, ∀ j' ≤ i, sf_at a j = sf_at a j' → j = j')
    (hG : ∀ j, 1 ≤ j → j ≤ i → ∀ j', 1 ≤ j' → j' ≤ i → g j = g j' → j = j')
    (hAG : ∀ j ≤ i, ∀ j', 1 ≤ j' → j' ≤ i → sf_at a j ≠ g j') (b : ModelBasis) :
    (∀ j, 1 ≤ j → j ≤ i →
      run (carryChain a kb g i) b (g j) = xor (b (g j)) (sf_cr a kb b (j + 1))) ∧
    (∀ q, (∀ j, 1 ≤ j → j ≤ i → q ≠ g j) → run (carryChain a kb g i) b q = b q) := by
  induction i, hi using Nat.le_induction generalizing b with
  | base =>
    have h01 : sf_at a 0 ≠ sf_at a 1 := fun h => by have := hA 0 (by omega) 1 (by omega) h; omega
    have h0G : sf_at a 0 ≠ g 1 := hAG 0 (by omega) 1 le_rfl le_rfl
    have h1G : sf_at a 1 ≠ g 1 := hAG 1 le_rfl 1 le_rfl le_rfl
    rw [sf_C1_chain_one, sf_C1_base b _ _ _ _ _ h01 h0G h1G]
    constructor
    · intro j hj1 hj2
      have : j = 1 := by omega
      subst this
      simp only [Function.update_self]
      show _ = xor (b (g 1)) (sf_maj (b (sf_at a 1)) (kb 1) (sf_maj (b (sf_at a 0)) (kb 0) false))
      cases b (sf_at a 0) <;> cases b (sf_at a 1) <;> cases kb 0 <;> cases kb 1 <;> simp [sf_maj]
    · intro q hq
      exact Function.update_of_ne (hq 1 le_rfl le_rfl) _ _
  | succ i hi ih =>
    have hA' : ∀ j ≤ i, ∀ j' ≤ i, sf_at a j = sf_at a j' → j = j' :=
      fun j hj j' hj' h => hA j (by omega) j' (by omega) h
    have hG' : ∀ j, 1 ≤ j → j ≤ i → ∀ j', 1 ≤ j' → j' ≤ i → g j = g j' → j = j' :=
      fun j h1 h2 j' h3 h4 h => hG j h1 (by omega) j' h3 (by omega) h
    have hAG' : ∀ j ≤ i, ∀ j', 1 ≤ j' → j' ≤ i → sf_at a j ≠ g j' :=
      fun j hj j' h1 h2 => hAG j (by omega) j' h1 (by omega)
    have hpG : sf_at a (i + 1) ≠ g (i + 1) := hAG (i + 1) le_rfl (i + 1) (by omega) le_rfl
    have hpH : sf_at a (i + 1) ≠ g i := hAG (i + 1) le_rfl i hi (by omega)
    have hGH : g (i + 1) ≠ g i := fun h => by
      have := hG (i + 1) (by omega) le_rfl i hi (by omega) h
      omega
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = run ((if kb (i + 1) then [QOp.cnot (sf_at a (i + 1)) (g (i + 1)),
        QOp.x (sf_at a (i + 1))] else []) ++ [QOp.tof (g i) (sf_at a (i + 1)) (g (i + 1))]) b := ⟨_, rfl⟩
    have hs1v := sf_C1_E b (sf_at a (i + 1)) (g (i + 1)) (g i) (kb (i + 1)) hpG hpH hGH
    rw [← hs1] at hs1v
    have s1G : s1 (g (i + 1)) = xor (b (g (i + 1)))
        (((kb (i + 1) && b (sf_at a (i + 1))) ^^
          (b (g i) && xor (b (sf_at a (i + 1))) (kb (i + 1))))) := by
      rw [hs1v, Function.update_of_ne hpG.symm, Function.update_self]
    have s1p : s1 (sf_at a (i + 1)) = xor (b (sf_at a (i + 1))) (kb (i + 1)) := by
      rw [hs1v, Function.update_self]
    have s1o : ∀ q, q ≠ g (i + 1) → q ≠ sf_at a (i + 1) → s1 q = b q := by
      intro q h1 h2
      rw [hs1v, Function.update_of_ne h2, Function.update_of_ne h1]
    have hcr : ∀ m ≤ i + 1, sf_cr a kb s1 m = sf_cr a kb b m := by
      intro m hm
      refine sf_C1_cr_congr a kb s1 b m (fun l hl => s1o _ ?_ ?_)
      · exact hAG l (by omega) (i + 1) (by omega) le_rfl
      · intro h
        have := hA l (by omega) (i + 1) le_rfl h
        omega
    have hrun : run (carryChain a kb g (i + 1)) b =
        run (QOp.tof (g i) (sf_at a (i + 1)) (g (i + 1)) ::
          (if kb (i + 1) then [QOp.x (sf_at a (i + 1))] else [])) (run (carryChain a kb g i) s1) := by
      rw [hs1, sf_C1_chain_succ a kb g i hi, sf_run_append, sf_run_append]
    obtain ⟨ih1, ih2⟩ := ih hA' hG' hAG' s1
    have s2G : run (carryChain a kb g i) s1 (g (i + 1)) = s1 (g (i + 1)) :=
      ih2 _ (fun j h1 h2 h => by
        have := hG (i + 1) (by omega) le_rfl j h1 (by omega) h
        omega)
    have s2p : run (carryChain a kb g i) s1 (sf_at a (i + 1)) = s1 (sf_at a (i + 1)) :=
      ih2 _ (fun j h1 h2 h => hAG (i + 1) le_rfl j h1 (by omega) h)
    have s2H : run (carryChain a kb g i) s1 (g i) = xor (b (g i)) (sf_cr a kb b (i + 1)) := by
      rw [ih1 i hi le_rfl, hcr (i + 1) le_rfl, s1o _ hGH.symm hpH.symm]
    rw [hrun, sf_C1_F _ _ _ _ _ hpG hpH hGH]
    constructor
    · intro j hj1 hj2
      by_cases hj : j = i + 1
      · subst hj
        rw [Function.update_of_ne hpG.symm, Function.update_self, s2G, s2H, s2p, s1G, s1p]
        have : sf_cr a kb b (i + 1 + 1) =
            sf_maj (b (sf_at a (i + 1))) (kb (i + 1)) (sf_cr a kb b (i + 1)) := rfl
        rw [this]
        cases kb (i + 1) <;> cases b (sf_at a (i + 1)) <;> cases b (g i) <;> cases b (g (i + 1)) <;>
          cases sf_cr a kb b (i + 1) <;> simp [sf_maj]
      · have hjle : j ≤ i := by omega
        have h1 : g j ≠ g (i + 1) := fun h => by
          have := hG j hj1 hj2 (i + 1) (by omega) (by omega) h
          omega
        have h2 : g j ≠ sf_at a (i + 1) := fun h => hAG (i + 1) le_rfl j hj1 hj2 h.symm
        rw [Function.update_of_ne h2, Function.update_of_ne h1, ih1 j hj1 hjle, s1o _ h1 h2,
          hcr (j + 1) (by omega)]
    · intro q hq
      have hqG : q ≠ g (i + 1) := hq (i + 1) (by omega) le_rfl
      by_cases hqp : q = sf_at a (i + 1)
      · rw [hqp, Function.update_self, s2p, s1p]
        cases kb (i + 1) <;> cases b (sf_at a (i + 1)) <;> simp
      · rw [Function.update_of_ne hqp, Function.update_of_ne hqG,
          ih2 q (fun j h1 h2 => hq j h1 (by omega)), s1o q hqG hqp]

/-! ## N9: carry arithmetic -/

theorem sf_cr_arith (a : List ℕ) (k : ℕ) (b : ModelBasis) :
    sf_cr a (sf_kb k a.length) b a.length = decide (2 ^ a.length ≤ toNatList a b + k % 2 ^ a.length) := by
  have h1 := sf_val_testBit (k % 2 ^ a.length) a.length (Nat.mod_lt _ (by positivity))
  have h2 := sf_cy_iff (fun i => b (sf_at a i)) (fun j => (k % 2 ^ a.length).testBit j) a.length
  rw [h1] at h2
  rw [sf_toNatList_val]
  exact h2.symm

/-! ## N10: lift / ctrlGate lemmas (the local `lift` of `carry` named) -/

/-- Local `onT` of `carry`. -/
def sf_onT (t : ℕ) (o : QOp) : Bool := sf_tgt o == t

/-- Local `lift` of `carry`. -/
def sf_lift (t : ℕ) (ctrl : Option ℕ) (spare : List ℕ) (os : List QOp) : List QOp :=
  os.flatMap fun o => if sf_onT t o then ctrlGate ctrl spare o else [o]

theorem sf_ctrlGate_cnot (ctrl : Option ℕ) (spare : List ℕ) (x t : ℕ) (b : ModelBasis)
    (hn : (ctrl.toList ++ [x, t]).Nodup) :
    run (ctrlGate ctrl spare (QOp.cnot x t)) b = Function.update b t (xor (b t) (ctrl.all b && b x)) := by
  cases ctrl with
  | none =>
    have h1 : x ≠ t := by intro e; subst e; simp at hn
    simp only [ctrlGate, run, List.foldl_cons, List.foldl_nil, Option.all_none, Bool.true_and]
    exact sf_apply_cnot_of_ne x t h1 b
  | some c =>
    have h1 : c ≠ x := by intro e; subst e; simp at hn
    have h2 : c ≠ t := by intro e; subst e; simp at hn
    have h3 : x ≠ t := by intro e; subst e; simp at hn
    simp only [ctrlGate, run, List.foldl_cons, List.foldl_nil, Option.all_some]
    exact sf_apply_tof_of_ne c x t h1 h2 h3 b

theorem sf_ctrlGate_tof (ctrl : Option ℕ) (spare : List ℕ) (y z t : ℕ) (b : ModelBasis)
    (hn : (ctrl.toList ++ [y, z, t] ++ spare).Nodup) (hs : ctrl.isSome → 1 ≤ spare.length) :
    run (ctrlGate ctrl spare (QOp.tof y z t)) b =
      Function.update b t (xor (b t) (ctrl.all b && (b y && b z))) := by
  cases ctrl with
  | none =>
    have h1 : y ≠ z := by intro e; subst e; simp at hn
    have h2 : y ≠ t := by intro e; subst e; simp at hn
    have h3 : z ≠ t := by intro e; subst e; simp at hn
    simp only [ctrlGate, run, List.foldl_cons, List.foldl_nil, Option.all_none, Bool.true_and]
    exact sf_apply_tof_of_ne y z t h1 h2 h3 b
  | some c =>
    have hs' := hs rfl
    have hn' : ([c, y, z] ++ t :: spare).Nodup := by
      simp only [Option.toList_some, List.cons_append, List.nil_append] at hn
      simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hn ⊢
      tauto
    have := mcxStmt [c, y, z] t spare b hn' (by simpa using hs')
    simp only [ctrlGate, Option.all_some]
    rw [this]
    simp

theorem sf_lift_append (t : ℕ) (ctrl : Option ℕ) (spare : List ℕ) (l1 l2 : List QOp) :
    sf_lift t ctrl spare (l1 ++ l2) = sf_lift t ctrl spare l1 ++ sf_lift t ctrl spare l2 := by
  simp [sf_lift, List.flatMap_append]

theorem sf_lift_of_no_target (t : ℕ) (ctrl : Option ℕ) (spare : List ℕ) (os : List QOp)
    (h : ∀ o ∈ os, sf_tgt o ≠ t) : sf_lift t ctrl spare os = os := by
  unfold sf_lift
  induction os with
  | nil => rfl
  | cons o os ih =>
    have ho : sf_onT t o = false := by simp [sf_onT, h o (List.mem_cons_self ..)]
    rw [List.flatMap_cons, ho, ih (fun o' h' => h o' (List.mem_cons_of_mem _ h'))]
    rfl

theorem sf_lift_single (t : ℕ) (ctrl : Option ℕ) (spare : List ℕ) (o : QOp) (h : sf_tgt o = t) :
    sf_lift t ctrl spare [o] = ctrlGate ctrl spare o := by
  simp [sf_lift, sf_onT, h]

/-- Unfolding `carry`, by `a.length` (lets of `carry` made explicit). Hint for the proofs: `simp only [carry, sf_lift, sf_onT, sf_kb, ...]` then `rfl`; the local `onT` is a different `match` than `sf_tgt`, so first prove `∀ o, (match o with | .x q => q == t | .cnot _ q => q == t | .tof _ _ q => q == t) = (sf_tgt o == t)` by `cases o <;> rfl` (or `funext o; cases o <;> rfl`). -/
theorem sf_carry_zero (a : List ℕ) (k t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (restore : Bool)
    (h : a.length = 0) : carry a k t dirty ctrl restore = [] := by
  simp [carry, h]

theorem sf_carry_one (a : List ℕ) (k t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (restore : Bool)
    (h : a.length = 1) :
    carry a k t dirty ctrl restore =
      sf_lift t ctrl (dirty.drop (a.length - 2))
        (if sf_kb k a.length 0 then [QOp.cnot (sf_at a 0) t] else []) := by
  have e : ∀ o : QOp, (match o with | .x q => q == t | .cnot _ q => q == t | .tof _ _ q => q == t) =
      sf_onT t o := by intro o; cases o <;> rfl
  have h1 : a.length ≠ 0 := by omega
  simp only [carry, h, ite_true, sf_lift, sf_kb]
  simp only [Nat.one_ne_zero, ite_false]
  congr 1
  funext o
  cases o <;> rfl

theorem sf_carry_two (a : List ℕ) (k t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (restore : Bool)
    (h : a.length = 2) :
    carry a k t dirty ctrl restore =
      sf_lift t ctrl (dirty.drop (a.length - 2))
        ((if sf_kb k a.length 1 then [QOp.cnot (sf_at a 1) t, QOp.x (sf_at a 1)] else []) ++
          (if sf_kb k a.length 0 then [QOp.tof (sf_at a 0) (sf_at a 1) t] else []) ++
          (if sf_kb k a.length 1 then [QOp.x (sf_at a 1)] else [])) := by
  have e : ∀ o : QOp, (match o with | .x q => q == t | .cnot _ q => q == t | .tof _ _ q => q == t) =
      sf_onT t o := by intro o; cases o <;> rfl
  have h1 : a.length ≠ 0 := by omega
  have h2 : a.length ≠ 1 := by omega
  simp only [carry, h, sf_lift, sf_kb, Nat.reduceEqDiff, OfNat.ofNat_ne_zero,
    ite_false, ite_true]
  congr 1
  funext o
  cases o <;> rfl

theorem sf_carry_ge3 (a : List ℕ) (k t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (restore : Bool)
    (h : 3 ≤ a.length) :
    carry a k t dirty ctrl restore =
      sf_lift t ctrl (dirty.drop (a.length - 2))
        ((if sf_kb k a.length (a.length - 1) then
            [QOp.cnot (sf_at a (a.length - 1)) t, QOp.x (sf_at a (a.length - 1))] else []) ++
          [QOp.tof (sf_at dirty (a.length - 2 - 1)) (sf_at a (a.length - 1)) t] ++
          carryChain a (sf_kb k a.length) (fun i => sf_at dirty (i - 1)) (a.length - 2) ++
          [QOp.tof (sf_at dirty (a.length - 2 - 1)) (sf_at a (a.length - 1)) t] ++
          (if sf_kb k a.length (a.length - 1) then [QOp.x (sf_at a (a.length - 1))] else [])) ++
      (if restore then
        carryChain a (sf_kb k a.length) (fun i => sf_at dirty (i - 1)) (a.length - 2) else []) := by
  have e : ∀ o : QOp, (match o with | .x q => q == t | .cnot _ q => q == t | .tof _ _ q => q == t) =
      sf_onT t o := by intro o; cases o <;> rfl
  have h1 : a.length ≠ 0 := by omega
  have h2 : a.length ≠ 1 := by omega
  have h3 : a.length ≠ 2 := by omega
  simp only [carry, h1, h2, h3, ite_false, sf_lift, sf_kb]
  congr 2
  funext o
  cases o <;> rfl

/-! ## N11 / N12: CarryStmt -/

theorem sf_C2a_cnot_nd (a : List ℕ) (t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ)
    (hn : (a ++ t :: dirty ++ ctrl.toList).Nodup) (i : ℕ) (hi : i < a.length) :
    (ctrl.toList ++ [sf_at a i, t]).Nodup := by
  obtain ⟨ha, hd, hta, htd, had, hc⟩ := sf_carry_nodup a t dirty ctrl hn
  have hy := sf_at_mem a i hi
  have hyt : sf_at a i ≠ t := fun e => hta (e ▸ hy)
  generalize sf_at a i = y at *
  cases ctrl with
  | none => simpa using hyt
  | some c =>
    obtain ⟨c1, c2, c3⟩ := hc c rfl
    have : c ≠ y := fun e => c1 (e ▸ hy)
    simp [this, c2, hyt]

theorem sf_C2a_tof_nd (a : List ℕ) (t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ)
    (hn : (a ++ t :: dirty ++ ctrl.toList).Nodup) (i j m : ℕ) (hi : i < a.length) (hj : j < a.length)
    (hij : i ≠ j) :
    (ctrl.toList ++ [sf_at a i, sf_at a j, t] ++ dirty.drop m).Nodup := by
  obtain ⟨ha, hd, hta, htd, had, hc⟩ := sf_carry_nodup a t dirty ctrl hn
  have hy := sf_at_mem a i hi
  have hz := sf_at_mem a j hj
  have hyt : sf_at a i ≠ t := fun e => hta (e ▸ hy)
  have hzt : sf_at a j ≠ t := fun e => hta (e ▸ hz)
  have hyz : sf_at a i ≠ sf_at a j := fun e => hij (sf_at_inj a ha i j hi hj e)
  have hsp : ∀ x ∈ dirty.drop m, x ∈ dirty := fun x hx => List.mem_of_mem_drop hx
  have hsn : (dirty.drop m).Nodup := hd.sublist (List.drop_sublist _ _)
  have hyd : sf_at a i ∉ dirty.drop m := fun e => had _ hy (hsp _ e)
  have hzd : sf_at a j ∉ dirty.drop m := fun e => had _ hz (hsp _ e)
  have htd' : t ∉ dirty.drop m := fun e => htd (hsp _ e)
  generalize sf_at a i = y at *
  generalize sf_at a j = z at *
  cases ctrl with
  | none => simp [hyt, hzt, hyz, hyd, hzd, htd', hsn]
  | some c =>
    obtain ⟨c1, c2, c3⟩ := hc c rfl
    have e1 : c ≠ y := fun e => c1 (e ▸ hy)
    have e2 : c ≠ z := fun e => c1 (e ▸ hz)
    have e3 : c ∉ dirty.drop m := fun e => c3 (hsp _ e)
    simp [hyt, hzt, hyz, hyd, hzd, htd', hsn, e1, e2, c2, e3]


theorem sf_C2a_all_update (ctrl : Option ℕ) (s : ModelBasis) (q : ℕ) (v : Bool)
    (h : ∀ c, ctrl = some c → c ≠ q) : ctrl.all (Function.update s q v) = ctrl.all s := by
  cases ctrl with
  | none => rfl
  | some c => simp [Function.update_of_ne (h c rfl)]

theorem sf_C2a_small2 (a : List ℕ) (k t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (b : ModelBasis)
    (hn : (a ++ t :: dirty ++ ctrl.toList).Nodup)
    (hl : a.length - 2 + (if ctrl.isSome then 1 else 0) ≤ dirty.length) (h : a.length = 2) :
    run (carry a k t dirty ctrl) b =
      Function.update b t (xor (b t) (ctrl.all b && decide (2 ^ a.length ≤ toNatList a b + k % 2 ^ a.length))) := by
  obtain ⟨ha, hd, hta, htd, had, hc⟩ := sf_carry_nodup a t dirty ctrl hn
  have i0 : 0 < a.length := by omega
  have i1 : 1 < a.length := by omega
  have hcn0 := sf_C2a_cnot_nd a t dirty ctrl hn 0 i0
  have hcn1 := sf_C2a_cnot_nd a t dirty ctrl hn 1 i1
  have htn := sf_C2a_tof_nd a t dirty ctrl hn 0 1 (a.length - 2) i0 i1 (by omega)
  have hsp : ctrl.isSome → 1 ≤ (dirty.drop (a.length - 2)).length := by
    intro hs
    rw [List.length_drop]
    have : (if ctrl.isSome then 1 else 0) = 1 := by simp [hs]
    omega
  have hp01 : sf_at a 0 ≠ sf_at a 1 := fun e => by
    have := sf_at_inj a ha 0 1 i0 i1 e; omega
  have hp0t : sf_at a 0 ≠ t := fun e => hta (e ▸ sf_at_mem a 0 i0)
  have hp1t : sf_at a 1 ≠ t := fun e => hta (e ▸ sf_at_mem a 1 i1)
  have hcp : ∀ c, ctrl = some c → c ≠ sf_at a 0 ∧ c ≠ sf_at a 1 ∧ c ≠ t := by
    intro c hc'
    obtain ⟨c1, c2, c3⟩ := hc c hc'
    exact ⟨fun e => c1 (e ▸ sf_at_mem a 0 i0), fun e => c1 (e ▸ sf_at_mem a 1 i1), c2⟩
  rw [sf_carry_two a k t dirty ctrl true h, ← sf_cr_arith]
  clear hn hl ha hd hta htd had hc
  have hdd : dirty.drop (a.length - 2) = dirty := by rw [h]; rfl
  rw [hdd] at hsp htn
  rw [hdd]
  simp only [sf_cr, sf_cy, h]
  generalize sf_at a 0 = p0 at *
  generalize sf_at a 1 = p1 at *
  generalize sf_kb k 2 1 = k1
  generalize sf_kb k 2 0 = k0
  have g0 : ∀ s, run (ctrlGate ctrl dirty (QOp.cnot p0 t)) s =
      Function.update s t (xor (s t) (ctrl.all s && s p0)) := fun s => sf_ctrlGate_cnot ctrl dirty p0 t s hcn0
  have g1 : ∀ s, run (ctrlGate ctrl dirty (QOp.cnot p1 t)) s =
      Function.update s t (xor (s t) (ctrl.all s && s p1)) := fun s => sf_ctrlGate_cnot ctrl dirty p1 t s hcn1
  have g2 : ∀ s, run (ctrlGate ctrl dirty (QOp.tof p0 p1 t)) s =
      Function.update s t (xor (s t) (ctrl.all s && (s p0 && s p1))) :=
    fun s => sf_ctrlGate_tof ctrl dirty p0 p1 t s htn hsp
  clear hcn0 hcn1 htn
  clear hdd
  cases ctrl with
  | none =>
    cases k1 <;> cases k0 <;>
      simp [sf_lift, sf_onT, sf_tgt, hp1t, sf_run_append, sf_run_cons, sf_apply_x, g1, g2]
    all_goals
      funext q
      simp only [sf_run_nil, Function.update_apply]
      split_ifs <;> simp_all [sf_maj]
      all_goals cases b p0 <;> cases b p1 <;> simp
  | some c =>
    obtain ⟨hc0, hc1, hct⟩ := hcp c rfl
    cases k1 <;> cases k0 <;>
      simp [sf_lift, sf_onT, sf_tgt, hp1t, sf_run_append, sf_run_cons, sf_apply_x, g1, g2]
    all_goals
      funext q
      simp only [sf_run_nil, Function.update_apply]
      split_ifs <;> simp_all [sf_maj]
      all_goals cases b p0 <;> cases b p1 <;> simp

theorem sf_C2a_small1 (a : List ℕ) (k t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (b : ModelBasis)
    (hn : (a ++ t :: dirty ++ ctrl.toList).Nodup)
    (_hl : a.length - 2 + (if ctrl.isSome then 1 else 0) ≤ dirty.length) (h : a.length = 1) :
    run (carry a k t dirty ctrl) b =
      Function.update b t (xor (b t) (ctrl.all b && decide (2 ^ a.length ≤ toNatList a b + k % 2 ^ a.length))) := by
  obtain ⟨ha, hd, hta, htd, had, hc⟩ := sf_carry_nodup a t dirty ctrl hn
  have i0 : 0 < a.length := by omega
  have hcn0 := sf_C2a_cnot_nd a t dirty ctrl hn 0 i0
  have hp0t : sf_at a 0 ≠ t := fun e => hta (e ▸ sf_at_mem a 0 i0)
  rw [sf_carry_one a k t dirty ctrl true h, ← sf_cr_arith]
  clear hn _hl ha hd hta htd had hc
  simp only [sf_cr, sf_cy, h]
  generalize sf_at a 0 = p0 at *
  generalize sf_kb k 1 0 = k0
  generalize dirty.drop (1 - 2) = spare
  have g0 : ∀ s, run (ctrlGate ctrl spare (QOp.cnot p0 t)) s =
      Function.update s t (xor (s t) (ctrl.all s && s p0)) := fun s => sf_ctrlGate_cnot ctrl spare p0 t s hcn0
  cases k0
  · simp [sf_lift, sf_maj, sf_run_nil]
  · simp [sf_lift, sf_onT, sf_tgt, g0, sf_maj]

theorem sf_C2a_small0 (a : List ℕ) (k t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (b : ModelBasis)
    (h : a.length = 0) :
    run (carry a k t dirty ctrl) b =
      Function.update b t (xor (b t) (ctrl.all b && decide (2 ^ a.length ≤ toNatList a b + k % 2 ^ a.length))) := by
  rw [sf_carry_zero a k t dirty ctrl true h, ← sf_cr_arith]
  simp [sf_cr, sf_cy, h, sf_run_nil]

theorem sf_carry_small (a : List ℕ) (k t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (b : ModelBasis)
    (hn : (a ++ t :: dirty ++ ctrl.toList).Nodup)
    (hl : a.length - 2 + (if ctrl.isSome then 1 else 0) ≤ dirty.length) (hk : a.length ≤ 2) :
    run (carry a k t dirty ctrl) b =
      Function.update b t (xor (b t) (ctrl.all b && decide (2 ^ a.length ≤ toNatList a b + k % 2 ^ a.length))) := by
  rcases (by omega : a.length = 0 ∨ a.length = 1 ∨ a.length = 2) with h | h | h
  · exact sf_C2a_small0 a k t dirty ctrl b h
  · exact sf_C2a_small1 a k t dirty ctrl b hn hl h
  · exact sf_C2a_small2 a k t dirty ctrl b hn hl h

theorem sf_C2b_ctrl_all (ctrl : Option ℕ) (s b : ModelBasis) (h : ∀ c, ctrl = some c → s c = b c) :
    ctrl.all s = ctrl.all b := by
  cases ctrl with
  | none => rfl
  | some c => simp [h c rfl]

theorem sf_C2b_cr_congr (a : List ℕ) (kb : ℕ → Bool) (s s' : ModelBasis) (m : ℕ)
    (h : ∀ j < m, s (sf_at a j) = s' (sf_at a j)) : sf_cr a kb s m = sf_cr a kb s' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih' := ih (fun j hj => h j (by omega))
    show sf_maj (s (sf_at a m)) (kb m) (sf_cr a kb s m) = sf_maj (s' (sf_at a m)) (kb m) (sf_cr a kb s' m)
    rw [ih', h m (by omega)]

theorem sf_C2b_chain_tgt (a : List ℕ) (kb : ℕ → Bool) (g : ℕ → ℕ) (i t : ℕ) (hi : 1 ≤ i)
    (hA : ∀ j, j ≤ i → sf_at a j ≠ t) (hG : ∀ j, 1 ≤ j → j ≤ i → g j ≠ t) :
    ∀ o ∈ carryChain a kb g i, sf_tgt o ≠ t := by
  intro o ho
  simp only [carryChain, List.mem_append, List.mem_flatMap, List.mem_range] at ho
  rcases ho with (⟨s, hs, ho⟩ | ho) | ⟨s, hs, ho⟩
  · rcases ho with ho | ho
    · split_ifs at ho
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact hG (i - s) (by omega) (by omega)
        · exact hA (i - s) (by omega)
      · simp at ho
    · simp only [List.mem_singleton] at ho
      subst ho
      exact hG (i - s) (by omega) (by omega)
  · rcases ho with ho | ho
    · rcases ho with ho | ho
      · split_ifs at ho
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl
          · exact hG 1 (le_refl _) (by omega)
          · exact hA 1 (by omega)
        · simp at ho
      · split_ifs at ho
        · simp only [List.mem_singleton] at ho
          subst ho
          exact hG 1 (le_refl _) (by omega)
        · simp at ho
    · split_ifs at ho
      · simp only [List.mem_singleton] at ho
        subst ho
        exact hA 1 (by omega)
      · simp at ho
  · simp only [List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact hG (s + 2) (by omega) (by omega)
    · split_ifs at ho
      · simp only [List.mem_singleton] at ho
        subst ho
        exact hA (s + 2) (by omega)
      · simp at ho

theorem sf_C2b_pre (kbt : Bool) (t x : ℕ) (ctrl : Option ℕ) (spare : List ℕ) (b : ModelBasis)
    (hxt : x ≠ t) (hn : (ctrl.toList ++ [x, t]).Nodup) :
    run (sf_lift t ctrl spare (if kbt then [QOp.cnot x t, QOp.x x] else [])) b =
      Function.update (Function.update b t (xor (b t) (ctrl.all b && (kbt && b x)))) x
        (xor (b x) kbt) := by
  cases kbt
  · simp [sf_lift, sf_run_nil]
  · have e : [QOp.cnot x t, QOp.x x] = [QOp.cnot x t] ++ [QOp.x x] := rfl
    simp only [ite_true]
    rw [e, sf_lift_append, sf_lift_single t ctrl spare _ rfl,
      sf_lift_of_no_target t ctrl spare [QOp.x x] (by simp [sf_tgt, hxt]), sf_run_append,
      sf_ctrlGate_cnot ctrl spare x t b hn]
    simp [sf_run_cons, sf_run_nil, sf_apply_x, Function.update_of_ne hxt]

theorem sf_C2b_post (kbt : Bool) (t x : ℕ) (ctrl : Option ℕ) (spare : List ℕ) (s : ModelBasis)
    (hxt : x ≠ t) :
    run (sf_lift t ctrl spare (if kbt then [QOp.x x] else [])) s =
      Function.update s x (xor (s x) kbt) := by
  cases kbt
  · simp [sf_lift, sf_run_nil]
  · simp only [ite_true]
    rw [sf_lift_of_no_target t ctrl spare [QOp.x x] (by simp [sf_tgt, hxt])]
    simp [sf_run_cons, sf_run_nil, sf_apply_x]

theorem sf_C2b_nodup (ctrl : Option ℕ) (y z t : ℕ) (spare : List ℕ)
    (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t) (hsn : spare.Nodup)
    (hy : y ∉ spare) (hz : z ∉ spare) (ht : t ∉ spare)
    (hc : ∀ c, ctrl = some c → c ≠ y ∧ c ≠ z ∧ c ≠ t ∧ c ∉ spare) :
    (ctrl.toList ++ [y, z, t] ++ spare).Nodup := by
  cases ctrl with
  | none => simp [hyz, hyt, hzt, hsn, hy, hz, ht]
  | some c =>
    obtain ⟨h1, h2, h3, h4⟩ := hc c rfl
    simp [hyz, hyt, hzt, hsn, hy, hz, ht, h1, h2, h3, h4]

theorem sf_C2b_xor_cancel (x y : Bool) : xor (xor x y) y = x := by cases x <;> cases y <;> rfl

theorem sf_C2b_core (a : List ℕ) (kb : ℕ → Bool) (g : ℕ → ℕ) (n t : ℕ) (ctrl : Option ℕ)
    (spare : List ℕ) (b : ModelBasis) (hn3 : 3 ≤ n) (hnl : a.length = n)
    (hAn : a.Nodup) (htA : t ∉ a)
    (hgt : ∀ j, 1 ≤ j → j ≤ n - 2 → g j ≠ t)
    (hgA : ∀ j, j < n → ∀ j', 1 ≤ j' → j' ≤ n - 2 → sf_at a j ≠ g j')
    (hgi : ∀ j, 1 ≤ j → j ≤ n - 2 → ∀ j', 1 ≤ j' → j' ≤ n - 2 → g j = g j' → j = j')
    (hc : ∀ c, ctrl = some c → c ∉ a ∧ c ≠ t ∧ (∀ j, 1 ≤ j → j ≤ n - 2 → c ≠ g j) ∧ c ∉ spare)
    (hgs : ∀ j, 1 ≤ j → j ≤ n - 2 → g j ∉ spare)
    (hsn : spare.Nodup) (hts : t ∉ spare) (has : ∀ x ∈ a, x ∉ spare)
    (hsp : ctrl.isSome → 1 ≤ spare.length) :
    run (sf_lift t ctrl spare
        ((if kb (n - 1) then [QOp.cnot (sf_at a (n - 1)) t, QOp.x (sf_at a (n - 1))] else []) ++
          [QOp.tof (g (n - 2)) (sf_at a (n - 1)) t] ++ carryChain a kb g (n - 2) ++
          [QOp.tof (g (n - 2)) (sf_at a (n - 1)) t] ++
          (if kb (n - 1) then [QOp.x (sf_at a (n - 1))] else [])) ++
      carryChain a kb g (n - 2)) b =
    Function.update b t (xor (b t) (ctrl.all b && sf_cr a kb b n)) := by
  have hAm : ∀ j, j < n → sf_at a j ∈ a := fun j hj => sf_at_mem a j (by omega)
  have hAi : ∀ j j', j < n → j' < n → sf_at a j = sf_at a j' → j = j' :=
    fun j j' hj hj' h => sf_at_inj a hAn j j' (by omega) (by omega) h
  have hAt : ∀ j, j < n → sf_at a j ≠ t := fun j hj h => htA (h ▸ hAm j hj)
  have hcA : ∀ c, ctrl = some c → ∀ j, j < n → c ≠ sf_at a j :=
    fun c hcc j hj h => (hc c hcc).1 (h ▸ hAm j hj)
  have hAtt : sf_at a (n - 1) ≠ t := hAt _ (by omega)
  have hg0t : g (n - 2) ≠ t := hgt _ (by omega) le_rfl
  have hg0A : g (n - 2) ≠ sf_at a (n - 1) :=
    fun h => hgA (n - 1) (by omega) (n - 2) (by omega) le_rfl h.symm
  have hAs : sf_at a (n - 1) ∉ spare := has _ (hAm _ (by omega))
  -- the chain hypotheses
  have hchA : ∀ j ≤ n - 2, ∀ j' ≤ n - 2, sf_at a j = sf_at a j' → j = j' :=
    fun j hj j' hj' h => hAi j j' (by omega) (by omega) h
  have hchG : ∀ j, 1 ≤ j → j ≤ n - 2 → ∀ j', 1 ≤ j' → j' ≤ n - 2 → g j = g j' → j = j' :=
    hgi
  have hchAG : ∀ j ≤ n - 2, ∀ j', 1 ≤ j' → j' ≤ n - 2 → sf_at a j ≠ g j' :=
    fun j hj j' h1 h2 => hgA j (by omega) j' h1 h2
  have hCtgt : ∀ o ∈ carryChain a kb g (n - 2), sf_tgt o ≠ t :=
    sf_C2b_chain_tgt a kb g (n - 2) t (by omega) (fun j hj => hAt j (by omega)) hgt
  have hnd1 : (ctrl.toList ++ [sf_at a (n - 1), t]).Nodup := by
    cases ctrl with
    | none => simpa using hAtt
    | some c =>
      obtain ⟨h1, h2, h3, h4⟩ := hc c rfl
      have := hcA c rfl (n - 1) (by omega)
      simp only [Option.toList_some, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨this, h2⟩, hAtt⟩
  have hnd2 : (ctrl.toList ++ [g (n - 2), sf_at a (n - 1), t] ++ spare).Nodup :=
    sf_C2b_nodup ctrl _ _ _ spare hg0A hg0t hAtt hsn (hgs _ (by omega) le_rfl) hAs hts
      (fun c hcc => ⟨(hc c hcc).2.2.1 _ (by omega) le_rfl, hcA c hcc (n - 1) (by omega),
        (hc c hcc).2.1, (hc c hcc).2.2.2⟩)
  have hctrl_all : ∀ s : ModelBasis, (∀ c, ctrl = some c → s c = b c) → ctrl.all s = ctrl.all b :=
    fun s h => sf_C2b_ctrl_all ctrl s b h
  have hcrn : sf_cr a kb b n = sf_maj (b (sf_at a (n - 1))) (kb (n - 1)) (sf_cr a kb b (n - 1)) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this]
    rfl
  simp only [sf_lift_append]
  simp only [sf_run_append]
  rw [sf_lift_single t ctrl spare _ rfl,
    sf_lift_of_no_target t ctrl spare _ hCtgt]
  -- segment 1
  obtain ⟨S1, hS1⟩ : ∃ S1 : ModelBasis, S1 =
      Function.update (Function.update b t (xor (b t) (ctrl.all b && (kb (n - 1) && b (sf_at a (n - 1))))))
        (sf_at a (n - 1)) (xor (b (sf_at a (n - 1))) (kb (n - 1))) := ⟨_, rfl⟩
  rw [sf_C2b_pre (kb (n - 1)) t _ ctrl spare b hAtt hnd1, ← hS1]
  have hS1t : S1 t = xor (b t) (ctrl.all b && (kb (n - 1) && b (sf_at a (n - 1)))) := by
    rw [hS1, Function.update_of_ne (Ne.symm hAtt), Function.update_self]
  have hS1A : S1 (sf_at a (n - 1)) = xor (b (sf_at a (n - 1))) (kb (n - 1)) := by
    rw [hS1, Function.update_self]
  have hS1o : ∀ q, q ≠ t → q ≠ sf_at a (n - 1) → S1 q = b q := by
    intro q h1 h2; rw [hS1, Function.update_of_ne h2, Function.update_of_ne h1]
  have hS1c : ∀ c, ctrl = some c → S1 c = b c := fun c hcc =>
    hS1o c (hc c hcc).2.1 (hcA c hcc (n - 1) (by omega))
  have hS1call : ctrl.all S1 = ctrl.all b := hctrl_all S1 hS1c
  -- segment 2
  rw [sf_ctrlGate_tof ctrl spare _ _ _ S1 hnd2 hsp]
  obtain ⟨S2, hS2⟩ : ∃ S2 : ModelBasis, S2 = Function.update S1 t
      (xor (S1 t) (ctrl.all S1 && (S1 (g (n - 2)) && S1 (sf_at a (n - 1))))) := ⟨_, rfl⟩
  rw [← hS2]
  have hS2t : S2 t = xor (xor (b t) (ctrl.all b && (kb (n - 1) && b (sf_at a (n - 1)))))
      (ctrl.all b && (b (g (n - 2)) && xor (b (sf_at a (n - 1))) (kb (n - 1)))) := by
    rw [hS2]; simp only [Function.update_self]
    rw [hS1t, hS1call, hS1o _ hg0t hg0A, hS1A]
  have hS2o : ∀ q, q ≠ t → S2 q = S1 q := by
    intro q h; rw [hS2, Function.update_of_ne h]
  -- segment 3
  have hAchain := fun j (hj : j ≤ n - 2) => hAt j (by omega)
  have eff1 := sf_carryChain_effect a kb g (n - 2) (by omega) hchA hchG hchAG S2
  obtain ⟨S3, hS3⟩ : ∃ S3 : ModelBasis, S3 = run (carryChain a kb g (n - 2)) S2 := ⟨_, rfl⟩
  rw [← hS3] at eff1 ⊢
  obtain ⟨eff1a, eff1b⟩ := eff1
  have hGq : ∀ j, 1 ≤ j → j ≤ n - 2 → g j ≠ sf_at a (n - 1) :=
    fun j h1 h2 h => hgA (n - 1) (by omega) j h1 h2 h.symm
  have hS3t : S3 t = S2 t := eff1b t (fun j h1 h2 h => hgt j h1 h2 h.symm)
  have hS3A : S3 (sf_at a (n - 1)) = xor (b (sf_at a (n - 1))) (kb (n - 1)) := by
    rw [eff1b _ (fun j h1 h2 h => hGq j h1 h2 h.symm), hS2o _ hAtt.symm.symm, hS1A]
  have hS2g : ∀ q, q ≠ t → q ≠ sf_at a (n - 1) → S2 q = b q :=
    fun q h1 h2 => by rw [hS2o q h1, hS1o q h1 h2]
  have hS3gen : ∀ q, q ≠ t → q ≠ sf_at a (n - 1) → (∀ j, 1 ≤ j → j ≤ n - 2 → q ≠ g j) → S3 q = b q :=
    fun q h1 h2 h3 => by rw [eff1b q h3, hS2g q h1 h2]
  have hS2Ab : ∀ j ≤ n - 2, S2 (sf_at a j) = b (sf_at a j) := fun j hj =>
    hS2g _ (hAt j (by omega)) (fun h => by have := hAi _ _ (by omega) (by omega) h; omega)
  have hS3c : ∀ c, ctrl = some c → S3 c = b c := fun c hcc =>
    hS3gen c (hc c hcc).2.1 (hcA c hcc (n - 1) (by omega)) (hc c hcc).2.2.1
  have hS3call : ctrl.all S3 = ctrl.all b := hctrl_all S3 hS3c
  have hS3G : ∀ j, 1 ≤ j → j ≤ n - 2 → S3 (g j) = xor (b (g j)) (sf_cr a kb b (j + 1)) := by
    intro j h1 h2
    rw [eff1a j h1 h2, hS2g _ (hgt j h1 h2) (hGq j h1 h2)]
    congr 1
    exact sf_C2b_cr_congr a kb S2 b (j + 1) (fun j' hj' => hS2Ab j' (by omega))
  have hS3g : S3 (g (n - 2)) = xor (b (g (n - 2))) (sf_cr a kb b (n - 1)) := by
    have := hS3G (n - 2) (by omega) le_rfl
    rwa [show n - 2 + 1 = n - 1 by omega] at this
  -- segment 4
  rw [sf_ctrlGate_tof ctrl spare _ _ _ S3 hnd2 hsp]
  obtain ⟨S4, hS4⟩ : ∃ S4 : ModelBasis, S4 = Function.update S3 t
      (xor (S3 t) (ctrl.all S3 && (S3 (g (n - 2)) && S3 (sf_at a (n - 1))))) := ⟨_, rfl⟩
  rw [← hS4]
  have hS4t : S4 t = xor (S3 t) (ctrl.all S3 && (S3 (g (n - 2)) && S3 (sf_at a (n - 1)))) := by
    rw [hS4, Function.update_self]
  have hS4o : ∀ q, q ≠ t → S4 q = S3 q := fun q h => by rw [hS4, Function.update_of_ne h]
  -- segment 5
  rw [sf_C2b_post (kb (n - 1)) t _ ctrl spare S4 hAtt]
  obtain ⟨S5, hS5⟩ : ∃ S5 : ModelBasis, S5 = Function.update S4 (sf_at a (n - 1))
      (xor (S4 (sf_at a (n - 1))) (kb (n - 1))) := ⟨_, rfl⟩
  rw [← hS5]
  have hS5A : S5 (sf_at a (n - 1)) = b (sf_at a (n - 1)) := by
    rw [hS5, Function.update_self, hS4o _ hAtt, hS3A, sf_C2b_xor_cancel]
  have hS5o : ∀ q, q ≠ sf_at a (n - 1) → S5 q = S4 q := fun q h => by
    rw [hS5, Function.update_of_ne h]
  have hS5Ab : ∀ j ≤ n - 2, S5 (sf_at a j) = b (sf_at a j) := by
    intro j hj
    have hne : sf_at a j ≠ sf_at a (n - 1) := fun h => by
      have := hAi _ _ (by omega) (by omega) h; omega
    rw [hS5o _ hne, hS4o _ (hAt j (by omega)), hS3gen _ (hAt j (by omega)) hne
      (fun j' h1 h2 h => hchAG j hj j' h1 h2 h)]
  have eff2 := sf_carryChain_effect a kb g (n - 2) (by omega) hchA hchG hchAG S5
  obtain ⟨eff2a, eff2b⟩ := eff2
  funext q
  by_cases hqt : q = t
  · subst hqt
    rw [eff2b q (fun j h1 h2 h => hgt j h1 h2 h.symm), hS5o q (Ne.symm hAtt), hS4t,
      Function.update_self, hS3t, hS2t, hS3call, hS3g, hS3A, hcrn]
    generalize b q = x1
    generalize ctrl.all b = x2
    generalize kb (n - 1) = x3
    generalize b (sf_at a (n - 1)) = x4
    generalize b (g (n - 2)) = x5
    generalize sf_cr a kb b (n - 1) = x6
    revert x1 x2 x3 x4 x5 x6
    decide
  · rw [Function.update_of_ne hqt]
    by_cases hq : ∃ j, 1 ≤ j ∧ j ≤ n - 2 ∧ q = g j
    · obtain ⟨j, h1, h2, rfl⟩ := hq
      rw [eff2a j h1 h2, hS5o _ (hGq j h1 h2), hS4o _ hqt, hS3G j h1 h2,
        sf_C2b_cr_congr a kb S5 b (j + 1) (fun j' hj' => hS5Ab j' (by omega)),
        sf_C2b_xor_cancel]
    · push Not at hq
      rw [eff2b q (fun j h1 h2 => hq j h1 h2)]
      by_cases hqA : q = sf_at a (n - 1)
      · subst hqA; exact hS5A
      · rw [hS5o q hqA, hS4o q hqt, hS3gen q hqt hqA (fun j h1 h2 => hq j h1 h2)]

theorem sf_carry_big (a : List ℕ) (k t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (b : ModelBasis)
    (hn : (a ++ t :: dirty ++ ctrl.toList).Nodup)
    (hl : a.length - 2 + (if ctrl.isSome then 1 else 0) ≤ dirty.length) (hk : 3 ≤ a.length) :
    run (carry a k t dirty ctrl) b =
      Function.update b t (xor (b t) (ctrl.all b && decide (2 ^ a.length ≤ toNatList a b + k % 2 ^ a.length))) := by
  obtain ⟨hAn, hDn, htA, htD, hAD, hC⟩ := sf_carry_nodup a t dirty ctrl hn
  have hdl : a.length - 2 ≤ dirty.length := by
    have : (if ctrl.isSome then 1 else 0) ≥ 0 := Nat.zero_le _
    omega
  have hgm : ∀ j, 1 ≤ j → j ≤ a.length - 2 → sf_at dirty (j - 1) ∈ dirty :=
    fun j h1 h2 => sf_at_mem dirty _ (by omega)
  have hgsp : ∀ j, 1 ≤ j → j ≤ a.length - 2 → sf_at dirty (j - 1) ∉ dirty.drop (a.length - 2) := by
    intro j h1 h2 hmem
    have hd := hDn
    rw [← List.take_append_drop (a.length - 2) dirty, List.nodup_append] at hd
    have hlt : j - 1 < (dirty.take (a.length - 2)).length := by simp; omega
    have hin : sf_at dirty (j - 1) ∈ dirty.take (a.length - 2) := by
      have h3 := List.getElem_mem hlt
      rw [List.getElem_take] at h3
      rw [sf_at_getElem dirty _ (by omega)]
      exact h3
    exact hd.2.2 _ hin _ hmem rfl
  have hcore := sf_C2b_core a (sf_kb k a.length) (fun i => sf_at dirty (i - 1)) a.length t ctrl
    (dirty.drop (a.length - 2)) b hk rfl hAn htA
    (fun j h1 h2 h => htD (h ▸ hgm j h1 h2))
    (fun j hj j' h1 h2 h => hAD _ (sf_at_mem a j hj) (h ▸ hgm j' h1 h2))
    (fun j h1 h2 j' h1' h2' h => by
      have := sf_at_inj dirty hDn (j - 1) (j' - 1) (by omega) (by omega) h
      omega)
    (fun c hcc => by
      obtain ⟨h1, h2, h3⟩ := hC c hcc
      exact ⟨h1, h2, fun j hj1 hj2 h => h3 (h ▸ hgm j hj1 hj2), fun h => h3 (List.mem_of_mem_drop h)⟩)
    hgsp
    (hDn.sublist (List.drop_sublist _ _))
    (fun h => htD (List.mem_of_mem_drop h))
    (fun x hx h => hAD x hx (List.mem_of_mem_drop h))
    (by
      intro hs
      simp only [List.length_drop]
      have : (if ctrl.isSome then 1 else 0) = 1 := by simp [hs]
      omega)
  rw [sf_carry_ge3 a k t dirty ctrl true hk]
  simp only [ite_true]
  rw [hcore, sf_cr_arith]


theorem carryStmt : CarryStmt := by
  intro a k t dirty ctrl b hn hl
  by_cases hk : a.length ≤ 2
  · exact sf_carry_small a k t dirty ctrl b hn hl hk
  · exact sf_carry_big a k t dirty ctrl b hn hl (by omega)

/-! ## N13: GeConstStmt (from `carryStmt`) -/

theorem geConstStmt : GeConstStmt := by
  intro x C t dirty ctrl b hn hl
  obtain ⟨hx, hd, htx, htd, hxd, hc⟩ := sf_carry_nodup x t dirty ctrl hn
  by_cases hC : C = 0
  · subst hC
    cases ctrl with
    | none =>
      simp only [geConst, ite_true, ctrlGate, run, List.foldl_cons, List.foldl_nil, Option.all_none,
        Bool.true_and, Nat.zero_le, decide_true, QOp.apply]
      funext q
      by_cases hq : q = t
      · subst hq; simp
      · simp [Function.update_of_ne hq]
    | some c =>
      obtain ⟨c1, c2, c3⟩ := hc c rfl
      simp only [geConst, ite_true, ctrlGate, run, List.foldl_cons, List.foldl_nil, Option.all_some,
        Nat.zero_le, decide_true, QOp.apply, ite_eq_right c2]
      simp
  · by_cases hC2 : 2 ^ x.length ≤ C
    · have hlt : toNatList x b < 2 ^ x.length := by
        rw [sf_toNatList_val]; exact sf_val_lt _ _
      have hdc : decide (C ≤ toNatList x b) = false := by
        simp only [decide_eq_false_iff_not, not_le]; omega
      simp only [geConst, ite_eq_right hC, ite_eq_left hC2, hdc, Bool.and_false, Bool.xor_false, run,
        List.foldl_nil]
      funext q
      by_cases hq : q = t
      · subst hq; simp
      · simp [Function.update_of_ne hq]
    · have hpos : 0 < C := Nat.pos_of_ne_zero hC
      have hmod : (2 ^ x.length - C) % 2 ^ x.length = 2 ^ x.length - C :=
        Nat.mod_eq_of_lt (by omega)
      simp only [geConst, ite_eq_right hC, ite_eq_right hC2]
      rw [carryStmt x (2 ^ x.length - C) t dirty ctrl b hn hl, hmod]
      have : decide (2 ^ x.length ≤ toNatList x b + (2 ^ x.length - C)) = decide (C ≤ toNatList x b) := by
        simp only [decide_eq_decide]; omega
      rw [this]

/-! ## N14: Takahashi, `n ≤ 1` -/

theorem sf_K_run_one (o : QOp) (t : ModelBasis) : run [o] t = o.apply t := rfl


theorem sf_takahashi_small (a bw : List ℕ) (b : ModelBasis) (hn : (a ++ bw).Nodup)
    (hl : a.length = bw.length) (h1 : a.length ≤ 1) :
    run (takahashiAdd a bw) b = writeList bw ((toNatList a b + toNatList bw b) % 2 ^ bw.length) b := by
  have hlen : a.length = 0 ∨ a.length = 1 := by omega
  rcases hlen with h0 | h0
  · have ha : a = [] := List.length_eq_zero_iff.mp h0
    have hb : bw = [] := List.length_eq_zero_iff.mp (by omega)
    subst ha; subst hb
    rfl
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h0
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (show bw.length = 1 by omega)
    have hxy : x ≠ y := by
      intro e; subst e; simp at hn
    have e1 : takahashiAdd [x] [y] = [QOp.cnot x y] := by
      simp [takahashiAdd]
      exact ⟨rfl, rfl⟩
    rw [e1, sf_K_run_one, sf_apply_cnot_of_ne x y hxy]
    funext q
    by_cases hq : q = y
    · subst hq
      cases hx : b x <;> cases hy : b q <;> simp [writeList, toNatList, Nat.bit, hx, hy]
    · rw [Function.update_of_ne hq]
      simp [writeList, hq]

/-! ## N15: Takahashi phases (`n ≥ 2`) -/

/-- The six blocks of `takahashiAdd`, `A = at! a`, `B = at! bw`. -/
def sf_P1 (A B : ℕ → ℕ) (n : ℕ) : List QOp :=
  (List.range (n - 1)).map fun s => QOp.cnot (A (s + 1)) (B (s + 1))
def sf_P2 (A : ℕ → ℕ) (n : ℕ) : List QOp :=
  (List.range (n - 2)).map fun s => let i := n - 2 - s; QOp.cnot (A i) (A (i + 1))
def sf_P3 (A B : ℕ → ℕ) (n : ℕ) : List QOp :=
  (List.range (n - 1)).map fun i => QOp.tof (A i) (B i) (A (i + 1))
def sf_P4 (A B : ℕ → ℕ) (n : ℕ) : List QOp :=
  (List.range (n - 1)).flatMap fun s =>
    let i := n - 1 - s; [QOp.cnot (A i) (B i), QOp.tof (A (i - 1)) (B (i - 1)) (A i)]
def sf_P5 (A : ℕ → ℕ) (n : ℕ) : List QOp :=
  (List.range (n - 2)).map fun s => let i := s + 1; QOp.cnot (A i) (A (i + 1))
def sf_P6 (A B : ℕ → ℕ) (n : ℕ) : List QOp :=
  (List.range n).map fun i => QOp.cnot (A i) (B i)

theorem sf_takahashi_eq (a bw : List ℕ) (h : 2 ≤ a.length) :
    takahashiAdd a bw =
      sf_P1 (sf_at a) (sf_at bw) a.length ++ sf_P2 (sf_at a) a.length ++
      sf_P3 (sf_at a) (sf_at bw) a.length ++ sf_P4 (sf_at a) (sf_at bw) a.length ++
      sf_P5 (sf_at a) a.length ++ sf_P6 (sf_at a) (sf_at bw) a.length := by
  have : ¬ a.length ≤ 1 := by omega
  simp only [takahashiAdd, this, ite_false]
  rfl

/-- Distinctness of the wires `A i`, `B i` for `i < n`. -/
def sf_Dist (A B : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ i < n, ∀ j < n, A i = A j → i = j) ∧ (∀ i < n, ∀ j < n, B i = B j → i = j) ∧
  (∀ i < n, ∀ j < n, A i ≠ B j)

theorem sf_Dist_of_nodup (a bw : List ℕ) (hn : (a ++ bw).Nodup) (hl : a.length = bw.length) :
    sf_Dist (sf_at a) (sf_at bw) a.length := by
  have h := List.nodup_append.1 hn
  refine ⟨fun i hi j hj e => sf_at_inj a h.1 i j hi hj e,
    fun i hi j hj e => sf_at_inj bw h.2.1 i j (hl ▸ hi) (hl ▸ hj) e,
    fun i hi j hj e => sf_at_ne_of_append a bw hn i j hi (hl ▸ hj) e⟩

/-- State predicate: `s` has `fa i` on `A i`, `fb i` on `B i` (`i < n`), and agrees with `b` elsewhere. -/
def sf_Inv (A B : ℕ → ℕ) (n : ℕ) (b : ModelBasis) (fa fb : ℕ → Bool) (s : ModelBasis) : Prop :=
  (∀ i < n, s (A i) = fa i ∧ s (B i) = fb i) ∧ ∀ q, (∀ i < n, q ≠ A i ∧ q ≠ B i) → s q = b q

/-- `α i = b (A i)`, `β i = b (B i)`. -/
def sf_wire (A : ℕ → ℕ) (b : ModelBasis) (i : ℕ) : Bool := b (A i)

/-- State functions `S0..S6` (`α β` the initial bits). -/
def sf_fb1 (α β : ℕ → Bool) (i : ℕ) : Bool := xor (β i) (if 1 ≤ i then α i else false)
def sf_fa2 (α : ℕ → Bool) (i : ℕ) : Bool := xor (α i) (if 2 ≤ i then α (i - 1) else false)
def sf_fa3 (α β : ℕ → Bool) (i : ℕ) : Bool := xor (α i) (sf_cy α β i)
def sf_fb4 (α β : ℕ → Bool) (i : ℕ) : Bool := xor (β i) (sf_cy α β i)
def sf_fb6 (α β : ℕ → Bool) (i : ℕ) : Bool := sf_sbit α β i

theorem sf_inv_init (A B : ℕ → ℕ) (n : ℕ) (b : ModelBasis) :
    sf_Inv A B n b (sf_wire A b) (sf_wire B b) b :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩

theorem sf_K_congr (A B : ℕ → ℕ) (n : ℕ) (b : ModelBasis) (fa fa' fb fb' : ℕ → Bool)
    (s : ModelBasis) (h : sf_Inv A B n b fa fb s) (ha : ∀ i < n, fa i = fa' i)
    (hb : ∀ i < n, fb i = fb' i) : sf_Inv A B n b fa' fb' s := by
  refine ⟨fun i hi => ?_, h.2⟩
  rw [← ha i hi, ← hb i hi]; exact h.1 i hi

theorem sf_K_updA (A B : ℕ → ℕ) (n : ℕ) (hd : sf_Dist A B n) (b : ModelBasis) (fa fb : ℕ → Bool)
    (s : ModelBasis) (h : sf_Inv A B n b fa fb s) (k : ℕ) (hk : k < n) (v : Bool) :
    sf_Inv A B n b (Function.update fa k v) fb (Function.update s (A k) v) := by
  obtain ⟨hA, hB, hAB⟩ := hd
  refine ⟨fun i hi => ⟨?_, ?_⟩, fun q hq => ?_⟩
  · by_cases hik : i = k
    · subst hik; simp
    · have : A i ≠ A k := fun e => hik (hA i hi k hk e)
      rw [Function.update_of_ne this, Function.update_of_ne hik]; exact (h.1 i hi).1
  · have : B i ≠ A k := fun e => hAB k hk i hi e.symm
    rw [Function.update_of_ne this]; exact (h.1 i hi).2
  · have := (hq k hk).1
    rw [Function.update_of_ne this]; exact h.2 q hq

theorem sf_K_updB (A B : ℕ → ℕ) (n : ℕ) (hd : sf_Dist A B n) (b : ModelBasis) (fa fb : ℕ → Bool)
    (s : ModelBasis) (h : sf_Inv A B n b fa fb s) (k : ℕ) (hk : k < n) (v : Bool) :
    sf_Inv A B n b fa (Function.update fb k v) (Function.update s (B k) v) := by
  obtain ⟨hA, hB, hAB⟩ := hd
  refine ⟨fun i hi => ⟨?_, ?_⟩, fun q hq => ?_⟩
  · have : A i ≠ B k := hAB i hi k hk
    rw [Function.update_of_ne this]; exact (h.1 i hi).1
  · by_cases hik : i = k
    · subst hik; simp
    · have : B i ≠ B k := fun e => hik (hB i hi k hk e)
      rw [Function.update_of_ne this, Function.update_of_ne hik]; exact (h.1 i hi).2
  · have := (hq k hk).2
    rw [Function.update_of_ne this]; exact h.2 q hq

theorem sf_K_cnotAB (A B : ℕ → ℕ) (n : ℕ) (hd : sf_Dist A B n) (b : ModelBasis) (fa fb : ℕ → Bool)
    (s : ModelBasis) (h : sf_Inv A B n b fa fb s) (i j : ℕ) (hi : i < n) (hj : j < n) :
    sf_Inv A B n b fa (Function.update fb j (xor (fb j) (fa i))) ((QOp.cnot (A i) (B j)).apply s) := by
  have hne : A i ≠ B j := hd.2.2 i hi j hj
  have e : (QOp.cnot (A i) (B j)).apply s = Function.update s (B j) (xor (s (B j)) (s (A i))) := by
    simp [QOp.apply, hne]
  rw [e, (h.1 j hj).2, (h.1 i hi).1]
  exact sf_K_updB A B n hd b fa fb s h j hj _

theorem sf_K_cnotAA (A B : ℕ → ℕ) (n : ℕ) (hd : sf_Dist A B n) (b : ModelBasis) (fa fb : ℕ → Bool)
    (s : ModelBasis) (h : sf_Inv A B n b fa fb s) (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    sf_Inv A B n b (Function.update fa j (xor (fa j) (fa i))) fb ((QOp.cnot (A i) (A j)).apply s) := by
  have hne : A i ≠ A j := fun e => hij (hd.1 i hi j hj e)
  have e : (QOp.cnot (A i) (A j)).apply s = Function.update s (A j) (xor (s (A j)) (s (A i))) := by
    simp [QOp.apply, hne]
  rw [e, (h.1 j hj).1, (h.1 i hi).1]
  exact sf_K_updA A B n hd b fa fb s h j hj _

theorem sf_K_tofA (A B : ℕ → ℕ) (n : ℕ) (hd : sf_Dist A B n) (b : ModelBasis) (fa fb : ℕ → Bool)
    (s : ModelBasis) (h : sf_Inv A B n b fa fb s) (i i' j : ℕ) (hi : i < n) (hi' : i' < n)
    (hj : j < n) (hij : i ≠ j) :
    sf_Inv A B n b (Function.update fa j (xor (fa j) (fa i && fb i'))) fb
      ((QOp.tof (A i) (B i') (A j)).apply s) := by
  have h1 : A i ≠ B i' := hd.2.2 i hi i' hi'
  have h2 : A i ≠ A j := fun e => hij (hd.1 i hi j hj e)
  have h3 : B i' ≠ A j := fun e => hd.2.2 j hj i' hi' e.symm
  have e : (QOp.tof (A i) (B i') (A j)).apply s =
      Function.update s (A j) (xor (s (A j)) (s (A i) && s (B i'))) := by
    simp [QOp.apply, h1, h2, h3]
  rw [e, (h.1 j hj).1, (h.1 i hi).1, (h.1 i' hi').2]
  exact sf_K_updA A B n hd b fa fb s h j hj _

/-- P1: `B i ^= A i` for `1 ≤ i < n`. -/
theorem sf_phase1 (A B : ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n) (hd : sf_Dist A B n) (b s : ModelBasis)
    (hs : sf_Inv A B n b (sf_wire A b) (sf_wire B b) s) :
    sf_Inv A B n b (sf_wire A b) (sf_fb1 (sf_wire A b) (sf_wire B b)) (run (sf_P1 A B n) s) := by
  have key : ∀ r, r ≤ n - 1 → sf_Inv A B n b (sf_wire A b)
      (fun i => if 1 ≤ i ∧ i ≤ r then xor (sf_wire B b i) (sf_wire A b i) else sf_wire B b i)
      (run ((List.range r).map fun s => QOp.cnot (A (s + 1)) (B (s + 1))) s) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine sf_K_congr A B n b _ _ _ _ s hs (fun _ _ => rfl) (fun i _ => ?_)
      rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.map_append, sf_run_append, List.map_singleton, sf_K_run_one]
      have h := sf_K_cnotAB A B n hd b _ _ _ (ih (by omega)) (r + 1) (r + 1) (by omega) (by omega)
      refine sf_K_congr A B n b _ _ _ _ _ h (fun _ _ => rfl) (fun i hi => ?_)
      by_cases hi1 : i = r + 1
      · subst hi1; simp [sf_wire]
      · rw [Function.update_of_ne hi1]
        have : (1 ≤ i ∧ i ≤ r + 1) ↔ (1 ≤ i ∧ i ≤ r) := by omega
        simp only [this]
  have := key (n - 1) le_rfl
  refine sf_K_congr A B n b _ _ _ _ _ this (fun _ _ => rfl) (fun i hi => ?_)
  by_cases h1 : 1 ≤ i
  · have : 1 ≤ i ∧ i ≤ n - 1 := by omega
    simp [sf_fb1, this, sf_wire]
  · have : ¬ (1 ≤ i ∧ i ≤ n - 1) := by omega
    simp [sf_fb1, h1]

/-- P2 (descending): `A i ^= A (i-1)` for `2 ≤ i < n`. -/
theorem sf_phase2 (A B : ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n) (hd : sf_Dist A B n) (b s : ModelBasis)
    (hs : sf_Inv A B n b (sf_wire A b) (sf_fb1 (sf_wire A b) (sf_wire B b)) s) :
    sf_Inv A B n b (sf_fa2 (sf_wire A b)) (sf_fb1 (sf_wire A b) (sf_wire B b)) (run (sf_P2 A n) s) := by
  have key : ∀ r, r ≤ n - 2 → sf_Inv A B n b
      (fun j => if n - r ≤ j ∧ j < n then xor (sf_wire A b j) (sf_wire A b (j - 1)) else sf_wire A b j)
      (sf_fb1 (sf_wire A b) (sf_wire B b))
      (run ((List.range r).map fun s => let i := n - 2 - s; QOp.cnot (A i) (A (i + 1))) s) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine sf_K_congr A B n b _ _ _ _ s hs (fun i hi => ?_) (fun _ _ => rfl)
      have : ¬ (n - 0 ≤ i ∧ i < n) := by omega
      simp
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.map_append, sf_run_append, List.map_singleton, sf_K_run_one]
      have h := sf_K_cnotAA A B n hd b _ _ _ (ih (by omega)) (n - 2 - r) (n - 2 - r + 1)
        (by omega) (by omega) (by omega)
      refine sf_K_congr A B n b _ _ _ _ _ h (fun i hi => ?_) (fun _ _ => rfl)
      by_cases hij : i = n - 2 - r + 1
      · subst hij
        have h1 : ¬ (n - r ≤ n - 2 - r + 1 ∧ n - 2 - r + 1 < n) := by omega
        have h2 : ¬ (n - r ≤ n - 2 - r ∧ n - 2 - r < n) := by omega
        have h3 : n - (r + 1) ≤ n - 2 - r + 1 ∧ n - 2 - r + 1 < n := by omega
        rw [Function.update_self, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        simp
      · rw [Function.update_of_ne hij]
        have : (n - (r + 1) ≤ i ∧ i < n) ↔ (n - r ≤ i ∧ i < n) := by omega
        simp only [this]
  have := key (n - 2) le_rfl
  refine sf_K_congr A B n b _ _ _ _ _ this (fun i hi => ?_) (fun _ _ => rfl)
  have : (n - (n - 2) ≤ i ∧ i < n) ↔ 2 ≤ i := by omega
  simp only [sf_fa2, this]
  by_cases h2 : 2 ≤ i <;> simp [h2]

theorem sf_K_step3 (α β : ℕ → Bool) (r : ℕ) :
    xor (sf_fa2 α (r + 1)) (sf_fa3 α β r && sf_fb1 α β r) = sf_fa3 α β (r + 1) := by
  have hc : sf_cy α β (r + 1) = sf_maj (α r) (β r) (sf_cy α β r) := rfl
  by_cases h0 : r = 0
  · subst h0
    have hc0 : sf_cy α β 0 = false := rfl
    simp only [sf_fa2, sf_fa3, sf_fb1, hc, hc0]
    cases α 0 <;> cases β 0 <;> cases α 1 <;> simp [sf_maj]
  · have h1 : 1 ≤ r := by omega
    have h2 : 2 ≤ r + 1 := by omega
    simp only [sf_fa2, sf_fa3, sf_fb1, hc, h1, h2, ite_true, Nat.add_sub_cancel]
    generalize sf_cy α β r = c
    cases α r <;> cases β r <;> cases α (r + 1) <;> cases c <;> simp [sf_maj]

/-- P3 (ascending Toffolis): `A (i+1) ^= A i * B i`. -/
theorem sf_phase3 (A B : ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n) (hd : sf_Dist A B n) (b s : ModelBasis)
    (hs : sf_Inv A B n b (sf_fa2 (sf_wire A b)) (sf_fb1 (sf_wire A b) (sf_wire B b)) s) :
    sf_Inv A B n b (sf_fa3 (sf_wire A b) (sf_wire B b)) (sf_fb1 (sf_wire A b) (sf_wire B b))
      (run (sf_P3 A B n) s) := by
  have key : ∀ r, r ≤ n - 1 → sf_Inv A B n b
      (fun j => if j ≤ r then sf_fa3 (sf_wire A b) (sf_wire B b) j else sf_fa2 (sf_wire A b) j)
      (sf_fb1 (sf_wire A b) (sf_wire B b))
      (run ((List.range r).map fun i => QOp.tof (A i) (B i) (A (i + 1))) s) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine sf_K_congr A B n b _ _ _ _ s hs (fun i hi => ?_) (fun _ _ => rfl)
      by_cases h0 : i = 0
      · subst h0; simp [sf_fa3, sf_fa2, sf_cy]
      · have : ¬ (i ≤ 0) := by omega
        simp [this]
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.map_append, sf_run_append, List.map_singleton, sf_K_run_one]
      have h := sf_K_tofA A B n hd b _ _ _ (ih (by omega)) r r (r + 1) (by omega) (by omega)
        (by omega) (by omega)
      refine sf_K_congr A B n b _ _ _ _ _ h (fun i hi => ?_) (fun _ _ => rfl)
      by_cases hij : i = r + 1
      · subst hij
        have h1 : ¬ (r + 1 ≤ r) := by omega
        rw [Function.update_self, ite_eq_right h1, ite_eq_left (le_refl r), ite_eq_left (le_refl (r + 1))]
        exact sf_K_step3 _ _ r
      · rw [Function.update_of_ne hij]
        have : (i ≤ r + 1) ↔ (i ≤ r) := by omega
        simp only [this]
  have := key (n - 1) le_rfl
  refine sf_K_congr A B n b _ _ _ _ _ this (fun i hi => ?_) (fun _ _ => rfl)
  rw [ite_eq_left (by omega)]

theorem sf_K_step4a (α β : ℕ → Bool) (h : ℕ) :
    xor (sf_fa3 α β (h + 1)) (sf_fa3 α β h && sf_fb1 α β h) = sf_fa2 α (h + 1) := by
  have hc : sf_cy α β (h + 1) = sf_maj (α h) (β h) (sf_cy α β h) := rfl
  by_cases h0 : h = 0
  · subst h0
    have hc0 : sf_cy α β 0 = false := rfl
    simp only [sf_fa2, sf_fa3, sf_fb1, hc, hc0]
    cases α 0 <;> cases β 0 <;> cases α 1 <;> simp [sf_maj]
  · have h1 : 1 ≤ h := by omega
    have h2 : 2 ≤ h + 1 := by omega
    simp only [sf_fa2, sf_fa3, sf_fb1, hc, h1, h2, ite_true, Nat.add_sub_cancel]
    generalize sf_cy α β h = c
    cases α h <;> cases β h <;> cases α (h + 1) <;> cases c <;> simp [sf_maj]

theorem sf_K_step4b (α β : ℕ → Bool) (h : ℕ) :
    xor (sf_fb1 α β (h + 1)) (sf_fa3 α β (h + 1)) = sf_fb4 α β (h + 1) := by
  simp only [sf_fb1, sf_fa3, sf_fb4, Nat.le_add_left, ite_true]
  cases α (h + 1) <;> cases β (h + 1) <;> cases sf_cy α β (h + 1) <;> simp

theorem sf_K_run_two (o1 o2 : QOp) (t : ModelBasis) : run [o1, o2] t = o2.apply (o1.apply t) := rfl

theorem sf_K_step4 (A B : ℕ → ℕ) (n : ℕ) (hd : sf_Dist A B n) (b : ModelBasis) (fa fb : ℕ → Bool)
    (s : ModelBasis) (h : sf_Inv A B n b fa fb s) (m : ℕ) (hm : m + 1 < n) :
    sf_Inv A B n b (Function.update fa (m + 1) (xor (fa (m + 1)) (fa m && fb m)))
      (Function.update fb (m + 1) (xor (fb (m + 1)) (fa (m + 1))))
      (run [QOp.cnot (A (m + 1)) (B (m + 1)), QOp.tof (A m) (B m) (A (m + 1))] s) := by
  rw [sf_K_run_two]
  have h1 := sf_K_cnotAB A B n hd b fa fb s h (m + 1) (m + 1) hm hm
  have h2 := sf_K_tofA A B n hd b _ _ _ h1 m m (m + 1) (by omega) (by omega) hm (by omega)
  rw [Function.update_of_ne (show m ≠ m + 1 by omega)] at h2
  exact h2

/-- P4 (descending `[cnot, tof]` pairs). -/
theorem sf_phase4 (A B : ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n) (hd : sf_Dist A B n) (b s : ModelBasis)
    (hs : sf_Inv A B n b (sf_fa3 (sf_wire A b) (sf_wire B b)) (sf_fb1 (sf_wire A b) (sf_wire B b)) s) :
    sf_Inv A B n b (sf_fa2 (sf_wire A b)) (sf_fb4 (sf_wire A b) (sf_wire B b)) (run (sf_P4 A B n) s) := by
  have key : ∀ r, r ≤ n - 1 → sf_Inv A B n b
      (fun j => if n - r ≤ j then sf_fa2 (sf_wire A b) j else sf_fa3 (sf_wire A b) (sf_wire B b) j)
      (fun j => if n - r ≤ j then sf_fb4 (sf_wire A b) (sf_wire B b) j
        else sf_fb1 (sf_wire A b) (sf_wire B b) j)
      (run ((List.range r).flatMap fun s =>
        let i := n - 1 - s; [QOp.cnot (A i) (B i), QOp.tof (A (i - 1)) (B (i - 1)) (A i)]) s) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine sf_K_congr A B n b _ _ _ _ s hs (fun i hi => ?_) (fun i hi => ?_)
      · rw [ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro hr
      obtain ⟨h, hh⟩ : ∃ h, n - 1 - r = h + 1 := ⟨n - 2 - r, by omega⟩
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hh, Nat.add_sub_cancel, sf_run_append]
      have hs4 := sf_K_step4 A B n hd b _ _ _ (ih (by omega)) h (by omega)
      refine sf_K_congr A B n b _ _ _ _ _ hs4 (fun i hi => ?_) (fun i hi => ?_)
      · by_cases hij : i = h + 1
        · subst hij
          rw [Function.update_self, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
          exact sf_K_step4a _ _ h
        · rw [Function.update_of_ne hij]
          have : (n - (r + 1) ≤ i) ↔ (n - r ≤ i) := by omega
          simp only [this]
      · by_cases hij : i = h + 1
        · subst hij
          rw [Function.update_self, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          exact sf_K_step4b _ _ h
        · rw [Function.update_of_ne hij]
          have : (n - (r + 1) ≤ i) ↔ (n - r ≤ i) := by omega
          simp only [this]
  have := key (n - 1) le_rfl
  refine sf_K_congr A B n b _ _ _ _ _ this (fun i hi => ?_) (fun i hi => ?_)
  · by_cases h1 : 1 ≤ i
    · rw [ite_eq_left (by omega)]
    · have : i = 0 := by omega
      subst this
      rw [ite_eq_right (by omega)]
      simp [sf_fa3, sf_fa2, sf_cy]
  · by_cases h1 : 1 ≤ i
    · rw [ite_eq_left (by omega)]
    · have : i = 0 := by omega
      subst this
      rw [ite_eq_right (by omega)]
      simp [sf_fb1, sf_fb4, sf_cy]

/-- P5 (ascending): `A (i+1) ^= A i` for `1 ≤ i ≤ n-2`. -/
theorem sf_phase5 (A B : ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n) (hd : sf_Dist A B n) (b s : ModelBasis)
    (hs : sf_Inv A B n b (sf_fa2 (sf_wire A b)) (sf_fb4 (sf_wire A b) (sf_wire B b)) s) :
    sf_Inv A B n b (sf_wire A b) (sf_fb4 (sf_wire A b) (sf_wire B b)) (run (sf_P5 A n) s) := by
  have key : ∀ r, r ≤ n - 2 → sf_Inv A B n b
      (fun j => if j ≤ r + 1 then sf_wire A b j else sf_fa2 (sf_wire A b) j)
      (sf_fb4 (sf_wire A b) (sf_wire B b))
      (run ((List.range r).map fun s => let i := s + 1; QOp.cnot (A i) (A (i + 1))) s) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine sf_K_congr A B n b _ _ _ _ s hs (fun i hi => ?_) (fun _ _ => rfl)
      by_cases h1 : i ≤ 1
      · rw [ite_eq_left (by omega)]
        by_cases h2 : 2 ≤ i
        · omega
        · simp [sf_fa2, h2]
      · rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.map_append, sf_run_append, List.map_singleton, sf_K_run_one]
      have h := sf_K_cnotAA A B n hd b _ _ _ (ih (by omega)) (r + 1) (r + 1 + 1)
        (by omega) (by omega) (by omega)
      refine sf_K_congr A B n b _ _ _ _ _ h (fun i hi => ?_) (fun _ _ => rfl)
      by_cases hij : i = r + 1 + 1
      · subst hij
        rw [Function.update_self, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        have : 2 ≤ r + 1 + 1 := by omega
        simp [sf_fa2, this]
      · rw [Function.update_of_ne hij]
        have : (i ≤ r + 1 + 1) ↔ (i ≤ r + 1) := by omega
        simp only [this]
  have := key (n - 2) le_rfl
  refine sf_K_congr A B n b _ _ _ _ _ this (fun i hi => ?_) (fun _ _ => rfl)
  rw [ite_eq_left (by omega)]

/-- P6: `B i ^= A i` for `i < n`. -/
theorem sf_phase6 (A B : ℕ → ℕ) (n : ℕ) (_hn : 2 ≤ n) (hd : sf_Dist A B n) (b s : ModelBasis)
    (hs : sf_Inv A B n b (sf_wire A b) (sf_fb4 (sf_wire A b) (sf_wire B b)) s) :
    sf_Inv A B n b (sf_wire A b) (sf_fb6 (sf_wire A b) (sf_wire B b)) (run (sf_P6 A B n) s) := by
  have key : ∀ r, r ≤ n → sf_Inv A B n b (sf_wire A b)
      (fun j => if j < r then sf_fb6 (sf_wire A b) (sf_wire B b) j
        else sf_fb4 (sf_wire A b) (sf_wire B b) j)
      (run ((List.range r).map fun i => QOp.cnot (A i) (B i)) s) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine sf_K_congr A B n b _ _ _ _ s hs (fun _ _ => rfl) (fun i hi => ?_)
      rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.map_append, sf_run_append, List.map_singleton, sf_K_run_one]
      have h := sf_K_cnotAB A B n hd b _ _ _ (ih (by omega)) r r (by omega) (by omega)
      refine sf_K_congr A B n b _ _ _ _ _ h (fun _ _ => rfl) (fun i hi => ?_)
      by_cases hij : i = r
      · subst hij
        rw [Function.update_self, ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [sf_fb4, sf_fb6, sf_sbit]
        cases sf_wire A b i <;> cases sf_wire B b i <;> cases sf_cy (sf_wire A b) (sf_wire B b) i <;> simp
      · rw [Function.update_of_ne hij]
        have : (i < r + 1) ↔ (i < r) := by omega
        simp only [this]
  have := key n le_rfl
  refine sf_K_congr A B n b _ _ _ _ _ this (fun _ _ => rfl) (fun i hi => ?_)
  rw [ite_eq_left hi]

/-! ## N16: TakahashiStmt -/

theorem sf_K_val_congr (α α' : ℕ → Bool) (n : ℕ) (h : ∀ i < n, α i = α' i) :
    sf_val α n = sf_val α' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sf_val]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sf_takahashi_big (a bw : List ℕ) (b : ModelBasis) (hn : (a ++ bw).Nodup)
    (hl : a.length = bw.length) (h2 : 2 ≤ a.length) :
    run (takahashiAdd a bw) b = writeList bw ((toNatList a b + toNatList bw b) % 2 ^ bw.length) b := by
  have hd := sf_Dist_of_nodup a bw hn hl
  have hbn : bw.Nodup := (List.nodup_append.1 hn).2.1
  set n := a.length with hnn
  have hs0 := sf_inv_init (sf_at a) (sf_at bw) n b
  have s1 := sf_phase1 (sf_at a) (sf_at bw) n h2 hd b b hs0
  have s2 := sf_phase2 (sf_at a) (sf_at bw) n h2 hd b _ s1
  have s3 := sf_phase3 (sf_at a) (sf_at bw) n h2 hd b _ s2
  have s4 := sf_phase4 (sf_at a) (sf_at bw) n h2 hd b _ s3
  have s5 := sf_phase5 (sf_at a) (sf_at bw) n h2 hd b _ s4
  have s6 := sf_phase6 (sf_at a) (sf_at bw) n h2 hd b _ s5
  rw [sf_takahashi_eq a bw h2]
  simp only [sf_run_append]
  generalize run (sf_P6 (sf_at a) (sf_at bw) n) _ = s' at s6 ⊢
  have hX : toNatList a b = sf_val (sf_wire (sf_at a) b) n := sf_toNatList_val a b
  have hY : toNatList bw b = sf_val (sf_wire (sf_at bw) b) n := by
    rw [sf_toNatList_val bw b, ← hl]; rfl
  refine sf_writeList_unique bw hbn _ b s' (fun q hq => ?_) ?_
  · by_cases hqa : ∃ i < n, q = sf_at a i
    · obtain ⟨i, hi, rfl⟩ := hqa
      rw [(s6.1 i hi).1]; rfl
    · apply s6.2 q
      intro i hi
      refine ⟨fun e => hqa ⟨i, hi, e⟩, fun e => hq ?_⟩
      rw [e]; exact sf_at_mem bw i (by omega)
  · rw [sf_toNatList_val bw s', ← hl, hX, hY, Nat.mod_mod, sf_sum_mod]
    refine sf_K_val_congr _ _ n (fun i hi => ?_)
    rw [(s6.1 i hi).2]; rfl

theorem takahashiStmt : TakahashiStmt := by
  intro a bw b hn hl
  by_cases h : a.length ≤ 1
  · exact sf_takahashi_small a bw b hn hl h
  · exact sf_takahashi_big a bw b hn hl (by omega)

/-! ## N17: subtraction -/

theorem sf_E_mod1 (N G X : ℕ) (hG : G < N) (hX : X < N) :
    (G + (X + (N - G)) % N) % N = X := by
  rw [Nat.add_mod_mod]
  have : G + (X + (N - G)) = X + N := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hX]

theorem sf_sub (g x : List ℕ) (s : ModelBasis) (hn : (g ++ x).Nodup) (hl : g.length = x.length) :
    run (inv (takahashiAdd g x)) s =
      writeList x ((toNatList x s + (2 ^ x.length - toNatList g s)) % 2 ^ x.length) s := by
  have hgx := (List.nodup_append.mp hn)
  have hgd : g.Nodup := hgx.1
  have hxd : x.Nodup := hgx.2.1
  have hdis : ∀ q ∈ g, q ∉ x := fun q hq hqx => hgx.2.2 q hq q hqx rfl
  set N := 2 ^ x.length with hN
  set G := toNatList g s with hG
  set X := toNatList x s with hX
  have hGl : G < N := by rw [hN, ← hl]; exact toNatList_lt g s
  have hXl : X < N := toNatList_lt x s
  set v := (X + (N - G)) % N with hv
  have hvl : v < N := Nat.mod_lt _ (by positivity)
  set s0 := writeList x v s with hs0
  have h1 : toNatList g s0 = G :=
    (sf_toNatList_writeList_of_disjoint x g (fun q hq => hdis q hq) v s)
  have h2 : toNatList x s0 = v := by
    rw [hs0, sf_toNatList_writeList x hxd]; exact Nat.mod_eq_of_lt hvl
  have hT := takahashiStmt g x s0 hn hl
  rw [h1, h2, ← hN, sf_E_mod1 N G X hGl hXl, hs0, sf_writeList_writeList,
    sf_writeList_toNatList x hxd] at hT
  have := sf_run_inv_run (takahashiAdd g x) s0
  rw [hT] at this
  exact this

theorem sf_E_mod2 (N G X : ℕ) (hG : G < N) :
    (((X + (N - G)) % N % N + (N - (N - 1 - G))) % N) = (X + 1) % N := by
  rw [Nat.mod_mod]
  have e1 : N - (N - 1 - G) = G + 1 := by omega
  rw [e1, Nat.mod_add_mod]
  have : X + (N - G) + (G + 1) = (X + 1) + N := by omega
  rw [this, Nat.add_mod_right]

/-! ## N18: IncrementStmt -/

theorem sf_increment_small (x dirty : List ℕ) (b : ModelBasis) (hn : (x ++ dirty).Nodup)
    (hl : x.length ≤ dirty.length) (h : x.length ≤ 1) :
    run (increment x dirty) b = writeList x ((toNatList x b + 1) % 2 ^ x.length) b := by
  simp only [increment, ite_eq_left h]
  match x, h with
  | [], _ => rfl
  | [q], _ =>
    funext r
    simp only [run, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, QOp.apply,
      writeList, toNatList_cons, toNatList_nil, List.length_cons, List.length_nil]
    by_cases hr : r = q
    · subst hr
      by_cases hb : b r = true <;> simp [Nat.bit, hb]
    · simp [Function.update_of_ne hr]
  | _ :: _ :: _, h => simp at h

theorem sf_increment_big (x dirty : List ℕ) (b : ModelBasis) (hn : (x ++ dirty).Nodup)
    (hl : x.length ≤ dirty.length) (h : 2 ≤ x.length) :
    run (increment x dirty) b = writeList x ((toNatList x b + 1) % 2 ^ x.length) b := by
  have hne : ¬ x.length ≤ 1 := by omega
  simp only [increment, ite_eq_right hne]
  have hxd' := List.nodup_append.mp hn
  have hxd : x.Nodup := hxd'.1
  have hdd : dirty.Nodup := hxd'.2.1
  set n := x.length with hnn
  set g := dirty.take n with hgdef
  have hgl : g.length = n := by simp [hgdef]; omega
  have hgd : g.Nodup := hdd.sublist (List.take_sublist _ _)
  have hdis : ∀ q ∈ g, q ∉ x := fun q hq hqx =>
    hxd'.2.2 q hqx q (List.mem_of_mem_take hq) rfl
  have hdis' : ∀ q ∈ x, q ∉ g := fun q hq hqg => hdis q hqg hq
  have hgx : (g ++ x).Nodup :=
    List.nodup_append.mpr ⟨hgd, hxd, fun q hq q' hq' e => hdis q hq (e ▸ hq')⟩
  set N := 2 ^ n with hN
  set G := toNatList g b with hG
  set X := toNatList x b with hX
  have hGl : G < N := by rw [hN, ← hgl]; exact toNatList_lt g b
  have hXl : X < N := toNatList_lt x b
  simp only [sf_run_append]
  set sub := inv (takahashiAdd g x) with hsub
  have hs1 := sf_sub g x b hgx hgl
  rw [← hsub] at hs1
  have hmx : run (g.map QOp.x) = sf_cpl g := funext (sf_run_map_x g hgd)
  rw [hmx, hs1]
  set v1 := (X + (N - G)) % N with hv1
  set s1 := writeList x v1 b with hs1d
  have hG1 : toNatList g s1 = G :=
    sf_toNatList_writeList_of_disjoint x g (fun q hq => hdis q hq) v1 b
  have hX1 : toNatList x s1 = v1 % N := sf_toNatList_writeList x hxd v1 b
  have hG2 : toNatList g (sf_cpl g s1) = N - 1 - G := by
    rw [sf_toNatList_cpl g hgd, hG1, hgl]
  have hX2 : toNatList x (sf_cpl g s1) = v1 % N := by
    rw [← hX1]
    apply toNatList_congr
    intro q hq
    simp [sf_cpl, hdis' q hq]
  have hs3 := sf_sub g x (sf_cpl g s1) hgx hgl
  rw [← hsub, hG2, hX2] at hs3
  rw [hs3]
  set v3 := (v1 % N + (N - (N - 1 - G))) % N with hv3
  set s3 := writeList x v3 (sf_cpl g s1) with hs3d
  refine sf_writeList_unique x hxd ((X + 1) % N) b _ ?_ ?_
  · intro q hq
    have e3 : s3 q = sf_cpl g s1 q := sf_writeList_of_not_mem x v3 _ q hq
    have e1 : s1 q = b q := sf_writeList_of_not_mem x v1 b q hq
    by_cases hqg : q ∈ g
    · simp [sf_cpl, hqg, e3, e1]
    · simp [sf_cpl, hqg, e3, e1]
  · have : toNatList x (sf_cpl g s3) = toNatList x s3 := by
      apply toNatList_congr
      intro q hq
      simp [sf_cpl, hdis' q hq]
    rw [this, hs3d, sf_toNatList_writeList x hxd, hv3, sf_E_mod2 N G X hGl]

theorem incrementStmt : IncrementStmt := by
  intro x dirty b hn hl
  by_cases h : x.length ≤ 1
  · exact sf_increment_small x dirty b hn hl h
  · exact sf_increment_big x dirty b hn hl (by omega)

/-! ## N19: non-vacuity -/

theorem nonvacuity_mcx_carry :
    (([0, 1, 2, 3] ++ 4 :: [5, 6]).Nodup ∧ [0, 1, 2, 3].length - 2 ≤ [5, 6].length) ∧
    (([0, 1, 2, 3, 4] ++ 5 :: [6, 7, 8, 10] ++ (some 9).toList).Nodup ∧
      [0, 1, 2, 3, 4].length - 2 + 1 ≤ [6, 7, 8, 10].length) := by decide

end Shor.AF.Quotient.PQ1a

namespace Shor.AF.Quotient

/-- `thm:low` (P-Q1a). -/
theorem lowStmt : LowStmt := PQ1a.lowStmt
/-- `thm:mcx` (P-Q1a). -/
theorem mcxStmt : McxStmt := PQ1a.mcxStmt
/-- `thm:carry` (P-Q1a). -/
theorem carryStmt : CarryStmt := PQ1a.carryStmt
/-- `thm:ge` (P-Q1a). -/
theorem geConstStmt : GeConstStmt := PQ1a.geConstStmt
/-- `thm:tak` (P-Q1a). -/
theorem takahashiStmt : TakahashiStmt := PQ1a.takahashiStmt
/-- `thm:inc` (P-Q1a). -/
theorem incrementStmt : IncrementStmt := PQ1a.incrementStmt
/-- `lem:nv` (P-Q1a). -/
theorem pQ1a_nonvacuous :
    (([0, 1, 2, 3] ++ 4 :: [5, 6]).Nodup ∧ [0, 1, 2, 3].length - 2 ≤ [5, 6].length) ∧
    (([0, 1, 2, 3, 4] ++ 5 :: [6, 7, 8, 10] ++ (some 9).toList).Nodup ∧
      [0, 1, 2, 3, 4].length - 2 + 1 ≤ [6, 7, 8, 10].length) := PQ1a.nonvacuity_mcx_carry

end Shor.AF.Quotient
