import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.Offset

/-!
# P-Q2: W1's Steps 3 and 4 against ForShor's maps (lane Q; promoted from `sf_runs/P-Q2-dl14/run1`, on wb-frozen-DL14)

The run proved `step3Stmt_of` and `step4Stmt_of` (the seven primitive Props imply `Step3Stmt` / `Step4Stmt`), the Step 4
layout's non-vacuity, and the quotient identity in its intended form (`sf_quotientIdentity_corrected`). Its declarations are
here verbatim, in namespace `Shor.AF.Quotient.PQ2`; sf-judge and both refjudges rated them faithful ($7.45).

**`QuotientIdentityStmt` was false as written** (`↔` binds weaker than `→`: it read `(0 < N → w < 2 ^ m → A) ↔ B`, false
at `N = D = w = m = 0`). `Quotient/Statement.lean` now parenthesises the iff, and `quotientIdentityStmt` below proves the
fixed statement from the run's corrected lemma.

**The chain is closed**: P-Q1a (`Proofs/Arith.lean`) and P-Q1b (`Proofs/Offset.lean`) discharge the hypotheses, so
`step3Stmt : Step3Stmt` and `step4Stmt : Step4Stmt` are unconditional.
-/

namespace Shor.AF.Quotient.PQ2
open Model

/-! Skeleton for Step3Stmt / Step4Stmt from the seven primitive Stmts.  Node names N1..N21 refer to sketch/SKETCH.md.
`at!` is private in Ops.lean, so `l.getD i 0` is written instead (definitionally the same). -/

/-! ## N1, N2: foundations (proved) -/

theorem run_nil (b : ModelBasis) : run [] b = b := rfl

theorem run_cons (o : QOp) (L : List QOp) (b : ModelBasis) : run (o :: L) b = run L (o.apply b) := rfl

theorem run_append (L M : List QOp) (b : ModelBasis) : run (L ++ M) b = run M (run L b) := by
  simp [run, List.foldl_append]

theorem QOp.apply_apply (o : QOp) (b : ModelBasis) : o.apply (o.apply b) = b := by
  cases o with
  | x q => funext r; by_cases h : r = q <;> simp [QOp.apply, Function.update, h]
  | cnot c t =>
    by_cases h : c = t
    · simp [QOp.apply, h]
    · funext r; by_cases hr : r = t <;> simp [QOp.apply, h, Function.update, hr]
  | tof a c t =>
    by_cases h : a = c ∨ a = t ∨ c = t
    · simp [QOp.apply, h]
    · funext r; by_cases hr : r = t
      · subst hr; simp_all [QOp.apply, Function.update]
      · simp [QOp.apply, h, Function.update, hr]

theorem run_inv_run (L : List QOp) (b : ModelBasis) : run (inv L) (run L b) = b := by
  induction L generalizing b with
  | nil => rfl
  | cons o L ih =>
    have h1 : run (o :: L) b = run L (o.apply b) := rfl
    rw [h1]; simp only [inv, List.reverse_cons, run_append] at ih ⊢
    rw [ih]; exact QOp.apply_apply o b

theorem inv_inv (L : List QOp) : inv (inv L) = L := by simp [inv]

theorem run_run_inv (L : List QOp) (b : ModelBasis) : run L (run (inv L) b) = b := by
  have := run_inv_run (inv L) b
  rwa [inv_inv] at this

theorem inv_append (L M : List QOp) : inv (L ++ M) = inv M ++ inv L := by simp [inv]

theorem inv_flatten (Ls : List (List QOp)) :
    inv Ls.flatten = (Ls.reverse.map inv).flatten := by
  have : (fun L : List QOp => inv L) = List.reverse := rfl
  simp only [inv, List.reverse_flatten, List.map_reverse]
  rfl

/-! ## N3: frame closure -/

/-- `L` never reads or writes `f`. -/
def Fr (L : List QOp) (f : ℕ) : Prop :=
  (∀ b, run L b f = b f) ∧ ∀ b v, run L (Function.update b f v) = Function.update (run L b) f v

theorem Fr_nil (f : ℕ) : Fr [] f := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Fr_append {L M : List QOp} {f : ℕ} (hL : Fr L f) (hM : Fr M f) : Fr (L ++ M) f := by
  refine ⟨fun b => ?_, fun b v => ?_⟩
  · rw [run_append, hM.1, hL.1]
  · rw [run_append, run_append, hL.2, hM.2]

theorem Fr_inv {L : List QOp} {f : ℕ} (h : Fr L f) : Fr (inv L) f := by
  refine ⟨fun b => ?_, fun b v => ?_⟩
  · have := h.1 (run (inv L) b)
    rw [run_run_inv] at this
    exact this.symm
  · have h1 : b = run L (run (inv L) b) := (run_run_inv L b).symm
    have h2 : Function.update b f v = run L (Function.update (run (inv L) b) f v) := by
      rw [h.2, ← h1]
    rw [h2, run_inv_run]

/-- syntactic criterion (covers single gates `x q`, `cnot c t`, `tof a b t`, degenerate branches included) -/
theorem Fr_of_wires {L : List QOp} {f : ℕ} (h : ∀ o ∈ L, f ∉ o.wires) : Fr L f := by
  induction L with
  | nil => exact Fr_nil f
  | cons o L ih =>
    have ho : Fr [o] f := by
      have := h o (List.mem_cons_self ..)
      cases o with
      | x q =>
        have hq : f ≠ q := by simpa [QOp.wires] using this
        refine ⟨fun b => ?_, fun b v => ?_⟩
        · simp [run, QOp.apply, Function.update, hq]
        · funext r
          by_cases hr : r = f
          · subst hr; simp [run, QOp.apply, Function.update, hq]
          · by_cases hrq : r = q <;> simp [run, QOp.apply, Function.update, hr, hrq, hq.symm]
      | cnot c t =>
        simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
        refine ⟨fun b => ?_, fun b v => ?_⟩
        · by_cases hct : c = t <;> simp [run, QOp.apply, Function.update, hct, this.2]
        · funext r
          by_cases hct : c = t
          · simp [run, QOp.apply, hct]
          · by_cases hr : r = f
            · subst hr; simp [run, QOp.apply, Function.update, hct, this.2]
            · by_cases hrt : r = t <;> simp [run, QOp.apply, Function.update, hct, hr, hrt, Ne.symm this.1, Ne.symm this.2]
      | tof a c t =>
        simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
        obtain ⟨h1, h2, h3⟩ := this
        refine ⟨fun b => ?_, fun b v => ?_⟩
        · by_cases hct : a = c ∨ a = t ∨ c = t <;> simp [run, QOp.apply, Function.update, hct, h3]
        · funext r
          by_cases hct : a = c ∨ a = t ∨ c = t
          · simp [run, QOp.apply, hct]
          · by_cases hr : r = f
            · subst hr; simp [run, QOp.apply, Function.update, hct, h3]
            · by_cases hrt : r = t <;> simp [run, QOp.apply, Function.update, hct, hr, hrt, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    exact Fr_append ho (ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))

/-! ## N4: `writeList` / `toNatList` -/

theorem sf_W1 {l : List ℕ} {q : ℕ} {v : ℕ} {b : ModelBasis} (h : q ∉ l) : writeList l v b q = b q := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    simp [writeList, Function.update, h.1, ih h.2]

theorem sf_W2 {l : List ℕ} {v : ℕ} {b : ModelBasis} (hl : l.Nodup) (i : ℕ) (hi : i < l.length) :
    writeList l v b (l[i]'hi) = v.testBit i := by
  induction l generalizing v i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    cases i with
    | zero => simp [writeList, Nat.testBit_zero]
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      have hne : l[i] ≠ a := fun h => hl.1 (h ▸ List.getElem_mem hi')
      simp only [List.getElem_cons_succ, writeList]
      rw [Function.update_of_ne hne, ih hl.2 i hi', Nat.testBit_succ]

theorem sf_W3 {l : List ℕ} {v : ℕ} {b : ModelBasis} (hl : l.Nodup) :
    toNatList l (writeList l v b) = v % 2 ^ l.length := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < l.length
  · rw [testBit_toNatList l _ i hi, sf_W2 hl i hi]; simp [hi]
  · have h1 : toNatList l (writeList l v b) < 2 ^ i :=
      lt_of_lt_of_le (toNatList_lt _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_eq_false_of_lt h1]; simp [hi]

theorem sf_W4 {l l' : List ℕ} {v : ℕ} {b : ModelBasis} (h : ∀ q ∈ l', q ∉ l) :
    toNatList l' (writeList l v b) = toNatList l' b :=
  toNatList_congr fun q hq => sf_W1 (h q hq)

theorem sf_W5 {l : List ℕ} {q : ℕ} {v : Bool} {b : ModelBasis} (h : q ∉ l) :
    toNatList l (Function.update b q v) = toNatList l b :=
  toNatList_congr fun r hr => Function.update_of_ne (fun e => h (by rw [← e]; exact hr)) _ _

theorem sf_W6 {l : List ℕ} {f : ℕ} {v : ℕ} {x : Bool} {b : ModelBasis} (h : f ∉ l) :
    writeList l v (Function.update b f x) = Function.update (writeList l v b) f x := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [writeList]
    rw [ih h.2, Function.update_comm (Ne.symm h.1)]

theorem sf_W7 {l : List ℕ} {b : ModelBasis} (hl : l.Nodup) : writeList l (toNatList l b) b = b := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have h1 : toNatList (a :: l) b / 2 = toNatList l b := by
      cases hb : b a <;> simp [toNatList, hb, Nat.bit]; omega
    have h2 : (toNatList (a :: l) b % 2 = 1) = (b a = true) := by
      cases hb : b a <;> simp [toNatList, hb, Nat.bit]
    simp only [writeList]
    rw [h1, ih hl.2]
    funext r
    by_cases hr : r = a
    · subst hr; simp [Function.update]
    · simp [Function.update, hr]

theorem sf_W8 {l : List ℕ} {b : ModelBasis} (h : ∀ q ∈ l, b q = false) : toNatList l b = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [toNatList, h a (List.mem_cons_self ..), ih fun q hq => h q (List.mem_cons_of_mem _ hq), Nat.bit]

theorem sf_W9 {l : List ℕ} {v : ℕ} {b : ModelBasis} :
    writeList l (v % 2 ^ l.length) b = writeList l v b := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    have h1 : v % 2 ^ (l.length + 1) / 2 = v / 2 % 2 ^ l.length := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have h2 : v % 2 ^ (l.length + 1) % 2 = v % 2 :=
      Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
    simp only [writeList, List.length_cons]
    simp only [h1, h2, ih]

theorem sf_toNatList_snoc (hi : List ℕ) (q : ℕ) (b : ModelBasis) :
    toNatList (hi ++ [q]) b = toNatList hi b + 2 ^ hi.length * (b q).toNat := by
  rw [toNatList_append]
  cases hb : b q <;> simp [toNatList, hb, Nat.bit]

/-! ## N5: frames of the primitives, from the black-box statements -/

theorem sf_all_update (ctrls : List ℕ) (f : ℕ) (v : Bool) (b : ModelBasis) (hf : f ∉ ctrls) :
    ctrls.all (Function.update b f v) = ctrls.all b := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  constructor <;> intro h q hq
  · have := h q hq
    rwa [Function.update_of_ne (fun e => hf (by rw [← e]; exact hq))] at this
  · rw [Function.update_of_ne (fun e => hf (by rw [← e]; exact hq))]; exact h q hq

theorem sf_optall_update (ctrl : Option ℕ) (f : ℕ) (v : Bool) (b : ModelBasis) (hf : ctrl ≠ some f) :
    ctrl.all (Function.update b f v) = ctrl.all b := by
  cases ctrl with
  | none => rfl
  | some c =>
    have : c ≠ f := fun e => hf (by rw [e])
    simp [Function.update_of_ne this]

theorem sf_Fr_mcx (hMcx : McxStmt) (ctrls : List ℕ) (t : ℕ) (dirty : List ℕ) (f : ℕ)
    (hnd : (ctrls ++ t :: dirty).Nodup) (hlen : ctrls.length - 2 ≤ dirty.length)
    (hft : f ≠ t) (hfc : f ∉ ctrls) : Fr (mcx ctrls t dirty) f := by
  refine ⟨fun b => ?_, fun b v => ?_⟩
  · rw [hMcx _ _ _ _ hnd hlen, Function.update_of_ne hft]
  · rw [hMcx _ _ _ _ hnd hlen, hMcx _ _ _ _ hnd hlen, sf_all_update _ _ _ _ hfc,
      Function.update_of_ne hft.symm, Function.update_comm hft.symm]

theorem sf_Fr_geConst (hGe : GeConstStmt) (x : List ℕ) (C t : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (f : ℕ)
    (hnd : (x ++ t :: dirty ++ ctrl.toList).Nodup)
    (hlen : x.length - 2 + (if ctrl.isSome then 1 else 0) ≤ dirty.length)
    (hfx : f ∉ x) (hft : f ≠ t) (hfc : ctrl ≠ some f) : Fr (geConst x C t dirty ctrl) f := by
  refine ⟨fun b => ?_, fun b v => ?_⟩
  · rw [hGe _ _ _ _ _ _ hnd hlen, Function.update_of_ne hft]
  · rw [hGe _ _ _ _ _ _ hnd hlen, hGe _ _ _ _ _ _ hnd hlen, sf_optall_update _ _ _ _ hfc, sf_W5 hfx,
      Function.update_of_ne hft.symm, Function.update_comm hft.symm]

theorem sf_Fr_offset (hOff : OffsetStmt) (x : List ℕ) (c g : ℕ) (dirty : List ℕ) (ctrl : Option ℕ) (f : ℕ)
    (hnd : (x ++ g :: dirty ++ ctrl.toList).Nodup) (hlen : 1 ≤ dirty.length)
    (hfx : f ∉ x) (hfc : ctrl ≠ some f) : Fr (offset x c g dirty ctrl) f := by
  refine ⟨fun b => ?_, fun b v => ?_⟩
  · rw [hOff _ _ _ _ _ _ hnd hlen, sf_W1 hfx]
  · rw [hOff _ _ _ _ _ _ hnd hlen, hOff _ _ _ _ _ _ hnd hlen, sf_optall_update _ _ _ _ hfc, sf_W5 hfx,
      sf_W6 hfx]

/-! ## N6: `allX` semantics -/

theorem sf_xs_run (qs : List ℕ) (hnd : qs.Nodup) (b : ModelBasis) :
    run (qs.map QOp.x) b = fun r => if r ∈ qs then !b r else b r := by
  induction qs generalizing b with
  | nil => funext r; simp [run]
  | cons q qs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, run_cons, ih hnd.2]
    funext r
    by_cases hr : r = q
    · subst hr; simp [hnd.1, QOp.apply]
    · by_cases hm : r ∈ qs <;> simp [hr, hm, QOp.apply, Function.update]

theorem sf_allX_sem (hMcx : McxStmt) (pattern : List (ℕ × Bool)) (t : ℕ) (dirty : List ℕ) (b : ModelBasis)
    (hnd : (pattern.map Prod.fst ++ t :: dirty).Nodup)
    (hlen : (pattern.map Prod.fst).length - 2 ≤ dirty.length) :
    run (allX pattern t dirty) b =
      Function.update b t (xor (b t) (pattern.all fun p => b p.1 == p.2)) := by
  have hnd' := hnd
  rw [List.nodup_append] at hnd'
  obtain ⟨hP, -, hdisj⟩ := hnd'
  have ht : t ∉ pattern.map Prod.fst := fun h => hdisj _ h t (List.mem_cons_self ..) rfl
  set fs : List ℕ := (pattern.filter fun p => !p.2).map Prod.fst with hfs
  have hfsub : fs.Sublist (pattern.map Prod.fst) := by
    rw [hfs]
    exact List.Sublist.map _ (List.filter_sublist)
  have hfsnd : fs.Nodup := hfsub.nodup hP
  have htfs : t ∉ fs := fun h => ht (hfsub.subset h)
  have hflips : (pattern.filter fun p => !p.2).map (fun p => QOp.x p.1) = fs.map QOp.x := by
    rw [hfs, List.map_map]; rfl
  have hmem : ∀ p ∈ pattern, (p.1 ∈ fs ↔ p.2 = false) := by
    intro p hp
    simp only [hfs, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, ha2⟩, ha1⟩
      have : a = p := List.inj_on_of_nodup_map hP ha hp ha1
      subst this; simpa using ha2
    · intro h; exact ⟨p, ⟨hp, by simp [h]⟩, rfl⟩
  have hb1 := sf_xs_run fs hfsnd b
  have hall : (pattern.map Prod.fst).all (fun r => if r ∈ fs then !b r else b r) =
      pattern.all fun p => b p.1 == p.2 := by
    rw [List.all_map, Bool.eq_iff_iff]
    simp only [List.all_eq_true, Function.comp]
    have key : ∀ p ∈ pattern, ((if p.1 ∈ fs then !b p.1 else b p.1) = true ↔ (b p.1 == p.2) = true) := by
      intro p hp
      by_cases h2 : p.2 = true
      · have : p.1 ∉ fs := by rw [hmem p hp]; simp [h2]
        simp [this, h2]
      · have h2' : p.2 = false := by simpa using h2
        have : p.1 ∈ fs := by rw [hmem p hp]; exact h2'
        simp [this, h2']
    exact ⟨fun h p hp => (key p hp).1 (h p hp), fun h p hp => (key p hp).2 (h p hp)⟩
  unfold allX
  rw [hflips, run_append, run_append, hb1, hMcx _ _ _ _ hnd hlen, sf_xs_run fs hfsnd]
  simp only [hb1] at *
  funext r
  by_cases hr : r = t
  · subst hr; simp [htfs, hall]
  · by_cases hm : r ∈ fs <;> simp [hr, hm, Function.update]


theorem sf_Fr_allX (hMcx : McxStmt) (pattern : List (ℕ × Bool)) (t : ℕ) (dirty : List ℕ) (f : ℕ)
    (hnd : (pattern.map Prod.fst ++ t :: dirty).Nodup)
    (hlen : (pattern.map Prod.fst).length - 2 ≤ dirty.length)
    (hft : f ≠ t) (hfp : f ∉ pattern.map Prod.fst) : Fr (allX pattern t dirty) f := by
  have hnd' := hnd
  rw [List.nodup_append] at hnd'
  have hfl : Fr ((pattern.filter fun p => !p.2).map fun p => QOp.x p.1) f := by
    apply Fr_of_wires
    intro o ho hf
    simp only [List.mem_map, List.mem_filter] at ho
    obtain ⟨p, ⟨hp, -⟩, rfl⟩ := ho
    simp only [QOp.wires, List.mem_singleton] at hf
    exact hfp (List.mem_map.2 ⟨p, hp, hf.symm⟩)
  unfold allX
  exact Fr_append (Fr_append hfl (sf_Fr_mcx hMcx _ _ _ _ hnd hlen hft hfp)) hfl

/-! ## N7: `lowBit` -/

theorem sf_lowBit_spec (code : ℕ) (h : 0 < code) :
    code.testBit (lowBit code) = true ∧ lowBit code ≤ Nat.log2 code := by
  have hs : ((List.range (Nat.log2 code + 1)).find? (fun j => code.testBit j)).isSome := by
    rw [List.find?_isSome]
    exact ⟨Nat.log2 code, List.mem_range.2 (Nat.lt_succ_self _), by simpa using Nat.testBit_log2 (by omega)⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hs
  have h1 := List.find?_some hj
  have h2 := List.mem_range.1 (List.mem_of_find?_eq_some hj)
  unfold lowBit
  rw [hj]
  exact ⟨by simpa using h1, by simpa [Nat.lt_succ_iff] using h2⟩

theorem sf_lowBit_lt (code n : ℕ) (h0 : 0 < code) (h : code < 2 ^ n) : lowBit code < n := by
  have := (sf_lowBit_spec code h0).2
  have h2 : Nat.log2 code < n := (Nat.log2_lt (by omega)).2 h
  omega

theorem sf_getD_eq (idx : List ℕ) (i : ℕ) (hi : i < idx.length) : idx.getD i 0 = idx[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem sf_zipIdx_filter_sublist (idx : List ℕ) (P : ℕ → Bool) :
    ((idx.zipIdx.filter fun p => P p.2).map Prod.fst).Sublist idx := by
  have := (List.filter_sublist (p := fun p : ℕ × ℕ => P p.2) (l := idx.zipIdx)).map Prod.fst
  rwa [List.zipIdx_map_fst] at this

theorem sf_zipIdx_filter_mem (idx : List ℕ) (_hnd : idx.Nodup) (P : ℕ → Bool) (r : ℕ) :
    r ∈ (idx.zipIdx.filter fun p => P p.2).map Prod.fst ↔
      ∃ i, ∃ h : i < idx.length, idx[i] = r ∧ P i = true := by
  simp only [List.mem_map, List.mem_filter, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨a, i, ⟨h1, h2⟩, rfl⟩
    obtain ⟨hi, h3⟩ := List.getElem?_eq_some_iff.1 h1
    exact ⟨i, hi, h3, h2⟩
  · rintro ⟨i, hi, h3, h2⟩
    exact ⟨r, i, ⟨by simp [hi, h3], h2⟩, rfl⟩

theorem sf_zipIdx_filter_ne (idx : List ℕ) (hnd : idx.Nodup) (pivot : ℕ) (hp : pivot < idx.length) :
    idx[pivot] ∉ (idx.zipIdx.filter fun p => p.2 ≠ pivot).map Prod.fst ∧
    ((idx.zipIdx.filter fun p => p.2 ≠ pivot).map Prod.fst).length = idx.length - 1 := by
  have hmem := sf_zipIdx_filter_mem idx hnd (fun i => decide (i ≠ pivot))
  have hW : ((idx.zipIdx.filter fun p => p.2 ≠ pivot).map Prod.fst).Nodup :=
    (sf_zipIdx_filter_sublist idx (fun i => decide (i ≠ pivot))).nodup hnd
  refine ⟨?_, ?_⟩
  · rw [hmem]
    rintro ⟨i, hi, h1, h2⟩
    have := (hnd.getElem_inj_iff).1 h1
    simp at h2; exact h2 this
  · have hperm : ((idx.zipIdx.filter fun p => p.2 ≠ pivot).map Prod.fst).Perm (idx.erase idx[pivot]) := by
      rw [List.perm_ext_iff_of_nodup hW (hnd.erase _)]
      intro r
      rw [hmem, List.Nodup.mem_erase_iff hnd]
      constructor
      · rintro ⟨i, hi, h1, h2⟩
        refine ⟨?_, h1 ▸ List.getElem_mem hi⟩
        rintro rfl
        have := (hnd.getElem_inj_iff).1 h1
        simp at h2; exact h2 this
      · rintro ⟨h1, h2⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h2
        refine ⟨i, hi, rfl, ?_⟩
        simp; rintro rfl; exact h1 rfl
    rw [hperm.length_eq, List.length_erase_of_mem (List.getElem_mem hp)]

/-- the `turn` block of `firstDiff` (a sub-term there; `sf_firstDiff_unfold` ties it to the real constant) -/
def sf_turn (idx : List ℕ) (code : ℕ) : List QOp :=
  (idx.zipIdx.filter fun p => p.2 ≠ lowBit code && code.testBit p.2).map fun p => QOp.cnot (idx.getD (lowBit code) 0) p.1

theorem sf_cnots_run (c : ℕ) (W : List ℕ) (hnd : W.Nodup) (hc : c ∉ W) (b : ModelBasis) :
    run (W.map (QOp.cnot c)) b = fun r => if r ∈ W then xor (b r) (b c) else b r := by
  induction W generalizing b with
  | nil => simp [run_nil]
  | cons t W ih =>
    rw [List.nodup_cons] at hnd
    rw [List.mem_cons, not_or] at hc
    have hct : c ≠ t := hc.1
    simp only [List.map_cons, run_cons]
    rw [ih hnd.2 hc.2]
    funext r
    simp only [QOp.apply, hct, ite_false, List.mem_cons]
    by_cases hr : r = t
    · subst hr; simp [hnd.1, Function.update]
    · simp [Function.update, hr, hct]

open Classical in
theorem sf_turn_sem (idx : List ℕ) (code : ℕ) (hnd : idx.Nodup) (hp : lowBit code < idx.length) (b : ModelBasis)
    (r : ℕ) :
    run (sf_turn idx code) b r =
      if (∃ i, ∃ h : i < idx.length, idx[i] = r ∧ i ≠ lowBit code ∧ code.testBit i = true)
      then xor (b r) (b (idx[lowBit code])) else b r := by
  classical
  have hP := sf_zipIdx_filter_mem idx hnd (fun i => decide (i ≠ lowBit code) && code.testBit i) r
  have hW := (sf_zipIdx_filter_sublist idx (fun i => decide (i ≠ lowBit code) && code.testBit i)).nodup hnd
  have hc : idx[lowBit code] ∉ (idx.zipIdx.filter fun p => p.2 ≠ lowBit code && code.testBit p.2).map Prod.fst := by
    rw [sf_zipIdx_filter_mem idx hnd (fun i => decide (i ≠ lowBit code) && code.testBit i)]
    rintro ⟨i, hi, h1, h2⟩
    have := (hnd.getElem_inj_iff).1 h1
    simp at h2; exact h2.1 this
  have : sf_turn idx code = ((idx.zipIdx.filter fun p => p.2 ≠ lowBit code && code.testBit p.2).map Prod.fst).map
      (QOp.cnot (idx[lowBit code])) := by
    have hg := sf_getD_eq idx _ hp
    simp only [sf_turn, hg, List.map_map]
    rfl
  rw [this, sf_cnots_run _ _ hW hc]
  dsimp only
  have hiff : (r ∈ (idx.zipIdx.filter fun p => p.2 ≠ lowBit code && code.testBit p.2).map Prod.fst) ↔
      (∃ i, ∃ h : i < idx.length, idx[i] = r ∧ i ≠ lowBit code ∧ code.testBit i = true) := by
    rw [hP]; simp
  by_cases h : ∃ i, ∃ h : i < idx.length, idx[i] = r ∧ i ≠ lowBit code ∧ code.testBit i = true
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]

theorem sf_turn_at (idx : List ℕ) (code : ℕ) (hnd : idx.Nodup) (hp : lowBit code < idx.length) (b : ModelBasis)
    (i : ℕ) (hi : i < idx.length) :
    run (sf_turn idx code) b idx[i] =
      if i ≠ lowBit code ∧ code.testBit i = true then xor (b idx[i]) (b (idx[lowBit code])) else b idx[i] := by
  classical
  rw [sf_turn_sem idx code hnd hp]
  have : (∃ j, ∃ h : j < idx.length, idx[j] = idx[i] ∧ j ≠ lowBit code ∧ code.testBit j = true) ↔
      (i ≠ lowBit code ∧ code.testBit i = true) := by
    constructor
    · rintro ⟨j, hj, h1, h2⟩
      have := (hnd.getElem_inj_iff).1 h1
      subst this; exact h2
    · intro h; exact ⟨i, hi, rfl, h⟩
  simp only [this]

theorem sf_turn_out (idx : List ℕ) (code : ℕ) (hnd : idx.Nodup) (hp : lowBit code < idx.length) (b : ModelBasis)
    (r : ℕ) (hr : r ∉ idx) : run (sf_turn idx code) b r = b r := by
  classical
  rw [sf_turn_sem idx code hnd hp, ite_eq_right]
  rintro ⟨i, hi, h1, -⟩
  exact hr (h1 ▸ List.getElem_mem hi)

theorem sf_turn_invol (idx : List ℕ) (code : ℕ) (hnd : idx.Nodup) (hp : lowBit code < idx.length)
    (b : ModelBasis) : run (sf_turn idx code) (run (sf_turn idx code) b) = b := by
  funext r
  by_cases hr : r ∈ idx
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hc : run (sf_turn idx code) b (idx[lowBit code]) = b (idx[lowBit code]) := by
      rw [sf_turn_at idx code hnd hp b _ hp]; simp
    rw [sf_turn_at idx code hnd hp _ i hi, hc, sf_turn_at idx code hnd hp b i hi]
    by_cases h : i ≠ lowBit code ∧ code.testBit i = true
    · simp [h]
    · simp [h]
  · rw [sf_turn_out idx code hnd hp _ r hr, sf_turn_out idx code hnd hp _ r hr]

def sf_install (idx : List ℕ) (wbit code : ℕ) (pool : List ℕ) : List QOp :=
  allX ((wbit, true) :: (idx.zipIdx.filter fun p => p.2 ≠ lowBit code).map fun p => (p.1, false))
    (idx.getD (lowBit code) 0) pool

def sf_mark (idx : List ℕ) (greater wbit code : ℕ) (pool : List ℕ) : List QOp :=
  allX ((wbit, true) :: idx.zipIdx.map fun p => (p.1, code.testBit p.2)) greater pool

structure sf_FDHyp (idx : List ℕ) (greater wbit q code : ℕ) (pool : List ℕ) : Prop where
  idxNodup : idx.Nodup
  wbit_nin : wbit ∉ idx
  q_nin : q ∉ idx
  g_nin : greater ∉ idx
  wq : wbit ≠ q
  wg : wbit ≠ greater
  qg : q ≠ greater
  poolNodup : pool.Nodup
  wbit_pool : wbit ∉ pool
  q_pool : q ∉ pool
  g_pool : greater ∉ pool
  idx_pool : ∀ r ∈ idx, r ∉ pool
  code_pos : 0 < code
  code_lt : code < 2 ^ idx.length
  len_le : idx.length ≤ pool.length + 1

theorem sf_eq_of_bits (l : List ℕ) (b : ModelBasis) (v : ℕ) (hv : v < 2 ^ l.length)
    (h : ∀ i (hi : i < l.length), b l[i] = v.testBit i) : toNatList l b = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < l.length
  · rw [testBit_toNatList l b i hi, h i hi]
  · have h2 : 2 ^ l.length ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (toNatList_lt l b) h2),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hv h2)]

theorem sf_install_wires {idx : List ℕ} {greater wbit q code : ℕ} {pool : List ℕ}
    (_H : sf_FDHyp idx greater wbit q code pool) :
    (((wbit, true) :: (idx.zipIdx.filter fun p => p.2 ≠ lowBit code).map fun p => (p.1, false)).map Prod.fst)
      = wbit :: (idx.zipIdx.filter fun p => p.2 ≠ lowBit code).map Prod.fst := by
  simp [List.map_map, Function.comp_def]

theorem sf_install_hnd {idx : List ℕ} {greater wbit q code : ℕ} {pool : List ℕ}
    (H : sf_FDHyp idx greater wbit q code pool) (hp : lowBit code < idx.length) :
    ((((wbit, true) :: (idx.zipIdx.filter fun p => p.2 ≠ lowBit code).map fun p => (p.1, false)).map Prod.fst)
      ++ idx[lowBit code] :: pool).Nodup ∧
    ((((wbit, true) :: (idx.zipIdx.filter fun p => p.2 ≠ lowBit code).map fun p => (p.1, false)).map Prod.fst).length
      - 2 ≤ pool.length) := by
  obtain ⟨hn1, hn2⟩ := sf_zipIdx_filter_ne idx H.idxNodup (lowBit code) hp
  have hsub := sf_zipIdx_filter_sublist idx (fun i => decide (i ≠ lowBit code))
  have hW := hsub.nodup H.idxNodup
  have hWi : ∀ r ∈ (idx.zipIdx.filter fun p => p.2 ≠ lowBit code).map Prod.fst, r ∈ idx := fun r hr => hsub.subset hr
  have hcI : idx[lowBit code] ∈ idx := List.getElem_mem hp
  rw [sf_install_wires H]
  refine ⟨?_, ?_⟩
  · simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, not_or]
    refine ⟨⟨fun h => H.wbit_nin (hWi _ h), ?_, H.wbit_pool⟩, hW, ⟨H.idx_pool _ hcI, H.poolNodup⟩, ?_⟩
    · exact fun h => H.wbit_nin (h ▸ hcI)
    · rintro a ha c (rfl | hc)
      · exact fun h => hn1 (h ▸ ha)
      · exact fun h => H.idx_pool a (hWi a ha) (h ▸ hc)
  · simp only [List.length_cons, hn2]
    have := H.len_le
    omega

open Classical in
theorem sf_install_sem (hMcx : McxStmt) {idx : List ℕ} {greater wbit q code : ℕ} {pool : List ℕ}
    (H : sf_FDHyp idx greater wbit q code pool) (b : ModelBasis) :
    run (sf_install idx wbit code pool) b =
      Function.update b (idx[lowBit code]'(sf_lowBit_lt code _ H.code_pos H.code_lt))
        (xor (b (idx[lowBit code]'(sf_lowBit_lt code _ H.code_pos H.code_lt)))
          (b wbit && decide (∀ i, ∀ h : i < idx.length, i ≠ lowBit code → b idx[i] = false))) := by
  classical
  have hp := sf_lowBit_lt code _ H.code_pos H.code_lt
  have hmem := sf_zipIdx_filter_mem idx H.idxNodup (fun i => decide (i ≠ lowBit code))
  have hg := sf_getD_eq idx _ hp
  obtain ⟨hnd, hlen⟩ := sf_install_hnd H hp
  unfold sf_install
  rw [sf_allX_sem hMcx _ _ _ b (by rw [hg]; exact hnd) hlen, hg]
  congr 2
  rw [Bool.eq_iff_iff]
  simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_map,
    List.all_eq_true, Function.comp_apply]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h i hi hne
    exact h ⟨idx[i], i⟩ (List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 (by simp [hi]), by simpa using hne⟩)
  · rintro h ⟨a, i⟩ hx
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
    obtain ⟨hi, h3⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 h1)
    have := h i hi (by simpa using h2)
    simpa [h3] using this

theorem sf_mark_wires (wbit code : ℕ) (idx : List ℕ) :
    (((wbit, true) :: idx.zipIdx.map fun p => (p.1, code.testBit p.2)).map Prod.fst) = wbit :: idx := by
  simp [List.map_map, Function.comp_def, List.zipIdx_map_fst]

theorem sf_mark_hnd {idx : List ℕ} {greater wbit q code : ℕ} {pool : List ℕ}
    (H : sf_FDHyp idx greater wbit q code pool) :
    (wbit :: idx ++ greater :: pool).Nodup ∧ (wbit :: idx).length - 2 ≤ pool.length := by
  refine ⟨?_, ?_⟩
  · simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, not_or]
    refine ⟨⟨H.wbit_nin, H.wg, H.wbit_pool⟩, H.idxNodup, ⟨H.g_pool, H.poolNodup⟩, ?_⟩
    rintro a ha c (rfl | hc)
    · exact fun h => H.g_nin (h ▸ ha)
    · exact fun h => H.idx_pool a ha (h ▸ hc)
  · have := H.len_le
    simp only [List.length_cons]
    omega

theorem sf_mark_sem (hMcx : McxStmt) {idx : List ℕ} {greater wbit q code : ℕ} {pool : List ℕ}
    (H : sf_FDHyp idx greater wbit q code pool) (b : ModelBasis) :
    run (sf_mark idx greater wbit code pool) b =
      Function.update b greater (xor (b greater) (b wbit && decide (toNatList idx b = code))) := by
  classical
  obtain ⟨hn, hl⟩ := sf_mark_hnd H
  unfold sf_mark
  rw [sf_allX_sem hMcx _ _ _ b (by rw [sf_mark_wires]; exact hn) (by rw [sf_mark_wires]; exact hl)]
  congr 2
  rw [Bool.eq_iff_iff]
  simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_map,
    List.all_eq_true, Function.comp_apply]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h
    refine sf_eq_of_bits idx b code H.code_lt fun i hi => ?_
    exact (by simpa using h ⟨idx[i], i⟩ (List.mem_zipIdx_iff_getElem?.2 (by simp [hi])))
  · rintro h ⟨a, i⟩ hx
    obtain ⟨hi, h3⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hx)
    simp only at h3 ⊢
    rw [← h3, ← testBit_toNatList idx b i hi, h]

/-- the `install` condition on the state `s` just after the first `mismatch` -/
def sf_inst (idx : List ℕ) (wbit code : ℕ) (hp : lowBit code < idx.length) (s : ModelBasis) : Prop :=
  s wbit = true ∧ ∀ i, ∀ h : i < idx.length, i ≠ lowBit code → s idx[i] = (s idx[lowBit code] && code.testBit i)

open Classical in
theorem sf_core_bits (hMcx : McxStmt) {idx : List ℕ} {greater wbit q code : ℕ} {pool : List ℕ}
    (H : sf_FDHyp idx greater wbit q code pool) (hp : lowBit code < idx.length) (s : ModelBasis) :
    (∀ i, ∀ hi : i < idx.length,
      run (sf_turn idx code) (run (sf_install idx wbit code pool) (run (sf_turn idx code) s)) idx[i] =
        xor (s idx[i]) (decide (sf_inst idx wbit code hp s) && code.testBit i)) ∧
    (∀ r, r ∉ idx →
      run (sf_turn idx code) (run (sf_install idx wbit code pool) (run (sf_turn idx code) s)) r = s r) := by
  classical
  have hnd := H.idxNodup
  have hcp := (sf_lowBit_spec code H.code_pos).1
  have hpI : idx[lowBit code] ∈ idx := List.getElem_mem hp
  -- state after the first turn
  have h2at := fun i hi => sf_turn_at idx code hnd hp s i hi
  have h2wb : run (sf_turn idx code) s wbit = s wbit := sf_turn_out idx code hnd hp s wbit H.wbit_nin
  have h2p : run (sf_turn idx code) s idx[lowBit code] = s idx[lowBit code] := by rw [h2at (lowBit code) hp]; simp
  rw [sf_install_sem hMcx H]
  -- the condition
  have hcond : (decide (∀ i, ∀ h : i < idx.length, i ≠ lowBit code → run (sf_turn idx code) s idx[i] = false)) =
      decide (∀ i, ∀ h : i < idx.length, i ≠ lowBit code → s idx[i] = (s idx[lowBit code] && code.testBit i)) := by
    apply decide_eq_decide.2
    refine forall_congr' fun i => forall_congr' fun hi => imp_congr_right fun hne => ?_
    rw [h2at i hi]
    cases hx : s idx[i] <;> cases hy : s idx[lowBit code] <;> cases hc : code.testBit i <;> simp [hne]
  have hinst : (run (sf_turn idx code) s wbit && decide (∀ i, ∀ h : i < idx.length, i ≠ lowBit code →
        run (sf_turn idx code) s idx[i] = false)) = decide (sf_inst idx wbit code hp s) := by
    rw [h2wb, hcond]
    simp only [sf_inst]
    by_cases h1 : s wbit = true <;> simp [h1]
  rw [hinst, h2p]
  set I := decide (sf_inst idx wbit code hp s)
  refine ⟨fun i hi => ?_, fun r hr => ?_⟩
  · rw [sf_turn_at idx code hnd hp _ i hi]
    by_cases hip : i = lowBit code
    · subst hip
      simp [hcp]
    · have hne : idx[i] ≠ idx[lowBit code] := fun h => hip ((hnd.getElem_inj_iff).1 h)
      simp only [Function.update_self, Function.update_of_ne hne, h2at i hi, hip, ne_eq, not_false_eq_true, true_and]
      cases hx : s idx[i] <;> cases hy : s idx[lowBit code] <;> cases hc : code.testBit i <;> cases hI : I <;> simp
  · rw [sf_turn_out idx code hnd hp _ r hr, Function.update_of_ne (fun h => hr (by rw [h]; exact hpI)),
      sf_turn_out idx code hnd hp _ r hr]

theorem sf_inst_iff {idx : List ℕ} {code : ℕ} (hcode : code < 2 ^ idx.length) (hcp : code.testBit (lowBit code) = true)
    (hp : lowBit code < idx.length) (s b : ModelBasis) (hs : ∀ i, ∀ hi : i < idx.length, s idx[i] = b idx[i]) :
    (∀ i, ∀ h : i < idx.length, i ≠ lowBit code → s idx[i] = (s idx[lowBit code] && code.testBit i)) ↔
      (toNatList idx b = 0 ∨ toNatList idx b = code) := by
  have hb : ∀ i, ∀ hi : i < idx.length, b idx[i] = (toNatList idx b).testBit i :=
    fun i hi => (testBit_toNatList idx b i hi).symm
  constructor
  · intro h
    cases hy : b idx[lowBit code] with
    | false =>
      left
      refine sf_eq_of_bits idx b 0 (by positivity) fun i hi => ?_
      by_cases hip : i = lowBit code
      · subst hip; simpa using hy
      · have := h i hi hip
        rw [hs i hi, hs _ hp, hy] at this
        simpa using this
    | true =>
      right
      refine sf_eq_of_bits idx b code hcode fun i hi => ?_
      by_cases hip : i = lowBit code
      · subst hip; rw [hy, hcp]
      · have := h i hi hip
        rw [hs i hi, hs _ hp, hy] at this
        simpa using this
  · rintro (h | h) i hi hip
    · have h1 : b idx[i] = false := by rw [hb i hi, h]; simp
      have h2 : b idx[lowBit code] = false := by rw [hb _ hp, h]; simp
      rw [hs i hi, hs _ hp, h1, h2]; simp
    · have h1 : b idx[i] = code.testBit i := by rw [hb i hi, h]
      have h2 : b idx[lowBit code] = true := by rw [hb _ hp, h, hcp]
      rw [hs i hi, hs _ hp, h1, h2]; simp

theorem sf_core_value {idx : List ℕ} {code : ℕ} (hcode : code < 2 ^ idx.length) (I : Bool) (b b4 : ModelBasis)
    (h4 : ∀ i, ∀ hi : i < idx.length, b4 idx[i] = xor (b idx[i]) (I && code.testBit i)) :
    toNatList idx b4 = if I then toNatList idx b ^^^ code else toNatList idx b := by
  have hlt := toNatList_lt idx b
  cases I
  · simp only [Bool.false_and, Bool.xor_false] at h4
    simp only [Bool.false_eq_true, ite_false]
    exact toNatList_congr fun r hr => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      exact h4 i hi
  · refine sf_eq_of_bits idx b4 _ (by simpa using Nat.xor_lt_two_pow hlt hcode) fun i hi => ?_
    simp [h4 i hi, testBit_toNatList idx b i hi]

theorem sf_firstDiff_unfold (idx : List ℕ) (greater wbit q code : ℕ) (pool : List ℕ) :
    firstDiff idx greater wbit q code pool =
      [QOp.cnot q wbit] ++ sf_turn idx code ++ sf_install idx wbit code pool ++ sf_turn idx code ++
        [QOp.cnot q wbit] ++ sf_mark idx greater wbit code pool := rfl

/-- main semantics of one first-difference block -/
theorem sf_firstDiff_sem (hMcx : McxStmt) {idx : List ℕ} {greater wbit q code : ℕ} {pool : List ℕ}
    (H : sf_FDHyp idx greater wbit q code pool) (b b' : ModelBasis)
    (hb' : b' = run (firstDiff idx greater wbit q code pool) b) :
    (∀ r, r ∉ idx → r ≠ greater → b' r = b r) ∧
    toNatList idx b' =
      (if (b wbit != b q) = true then
        (if toNatList idx b = 0 then code else if toNatList idx b = code then 0 else toNatList idx b)
       else toNatList idx b) ∧
    b' greater = xor (b greater) (b wbit && decide (toNatList idx b' = code)) ∧
    ∀ f, f ∉ idx → f ≠ greater → f ≠ wbit → f ≠ q → Fr (firstDiff idx greater wbit q code pool) f := by
  classical
  have hp := sf_lowBit_lt code _ H.code_pos H.code_lt
  have hcp := (sf_lowBit_spec code H.code_pos).1
  have hnd := H.idxNodup
  have hwi : ∀ r ∈ idx, r ≠ wbit := fun r hr h => H.wbit_nin (h ▸ hr)
  have hgi : ∀ r ∈ idx, r ≠ greater := fun r hr h => H.g_nin (h ▸ hr)
  have hqi : ∀ r ∈ idx, r ≠ q := fun r hr h => H.q_nin (h ▸ hr)
  have hfd := hb'
  rw [sf_firstDiff_unfold] at hfd
  simp only [run_append] at hfd
  have hcn : ∀ (x : ModelBasis), run [QOp.cnot q wbit] x = Function.update x wbit (xor (x wbit) (x q)) := by
    intro x; have : q ≠ wbit := H.wq.symm; simp [run, QOp.apply, this]
  rw [hcn] at hfd
  set s := Function.update b wbit (xor (b wbit) (b q)) with hs
  have hsi : ∀ i, ∀ hi : i < idx.length, s idx[i] = b idx[i] := fun i hi =>
    Function.update_of_ne (hwi _ (List.getElem_mem hi)) _ _
  have hsr : ∀ r, r ≠ wbit → s r = b r := fun r hr => Function.update_of_ne hr _ _
  have hsw : s wbit = xor (b wbit) (b q) := by simp [hs]
  have hsq : s q = b q := hsr q H.wq.symm
  obtain ⟨hA, hB⟩ := sf_core_bits hMcx H hp s
  set b4 := run (sf_turn idx code) (run (sf_install idx wbit code pool) (run (sf_turn idx code) s)) with hb4
  rw [hcn] at hfd
  have h4w : b4 wbit = s wbit := hB wbit H.wbit_nin
  have h4q : b4 q = b q := by rw [hB q H.q_nin, hsq]
  set b5 := Function.update b4 wbit (xor (b4 wbit) (b4 q)) with hb5
  have hb5w : b5 wbit = b wbit := by
    simp only [hb5, Function.update_self, h4w, h4q, hsw]
    cases b wbit <;> cases b q <;> rfl
  have hb5r : ∀ r, r ≠ wbit → b5 r = b4 r := fun r hr => Function.update_of_ne hr _ _
  rw [sf_mark_sem hMcx H b5] at hfd
  have hI := sf_inst_iff H.code_lt hcp hp s b hsi
  have hIeq : decide (sf_inst idx wbit code hp s) =
      decide ((b wbit != b q) = true ∧ (toNatList idx b = 0 ∨ toNatList idx b = code)) := by
    apply decide_eq_decide.2
    simp only [sf_inst, hsw, hI, Bool.bne_eq_xor]
  have h4 : ∀ i, ∀ hi : i < idx.length, b4 idx[i] = xor (b idx[i]) (decide (sf_inst idx wbit code hp s) && code.testBit i) := by
    intro i hi; rw [hA i hi, hsi i hi]
  have hc4 := sf_core_value H.code_lt _ b b4 h4
  have hc' : toNatList idx b' = toNatList idx b4 := by
    rw [hfd, sf_W5 H.g_nin]
    exact toNatList_congr fun r hr => hb5r r (hwi r hr)
  have hb5g : b5 greater = b greater := by
    rw [hb5r _ H.wg.symm, hB _ H.g_nin, hsr _ H.wg.symm]
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · -- frame
    intro f hf hfg hfw hfq
    rw [sf_firstDiff_unfold]
    have hmm : Fr [QOp.cnot q wbit] f := Fr_of_wires (by
      intro o ho; rw [List.mem_singleton] at ho; subst ho
      simp [QOp.wires, hfq, hfw])
    have hT : Fr (sf_turn idx code) f := Fr_of_wires (by
      intro o ho
      obtain ⟨⟨a, i⟩, hx, rfl⟩ := List.mem_map.1 ho
      have ha : a ∈ idx := (sf_zipIdx_filter_sublist idx (fun i => decide (i ≠ lowBit code) && code.testBit i)).subset (List.mem_map.2 ⟨(a, i), hx, rfl⟩)
      have hg : idx.getD (lowBit code) 0 ∈ idx := by rw [sf_getD_eq idx _ hp]; exact List.getElem_mem hp
      simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hf (h ▸ hg), fun h => hf (h ▸ ha)⟩)
    have hg := sf_getD_eq idx _ hp
    obtain ⟨hn, hl⟩ := sf_install_hnd H hp
    have hI : Fr (sf_install idx wbit code pool) f := by
      unfold sf_install
      refine sf_Fr_allX hMcx _ _ _ f (by rw [hg]; exact hn) hl ?_ ?_
      · rw [hg]; exact fun h => hf (h ▸ List.getElem_mem hp)
      · rw [sf_install_wires H]
        simp only [List.mem_cons, not_or]
        exact ⟨hfw, fun h => hf ((sf_zipIdx_filter_sublist idx (fun i => decide (i ≠ lowBit code))).subset h)⟩
    have hM : Fr (sf_mark idx greater wbit code pool) f := by
      unfold sf_mark
      obtain ⟨hn', hl'⟩ := sf_mark_hnd H
      refine sf_Fr_allX hMcx _ _ _ f (by rw [sf_mark_wires]; exact hn') (by rw [sf_mark_wires]; exact hl') hfg ?_
      rw [sf_mark_wires]
      simp only [List.mem_cons, not_or]
      exact ⟨hfw, hf⟩
    exact Fr_append (Fr_append (Fr_append (Fr_append (Fr_append hmm hT) hI) hT) hmm) hM
  · intro r hr hrg
    rw [hfd, Function.update_of_ne hrg]
    by_cases hrw : r = wbit
    · subst hrw; exact hb5w
    · rw [hb5r r hrw, hB r hr, hsr r hrw]
  · have hc0 : code ≠ 0 := H.code_pos.ne'
    rw [hc', hc4, hIeq]
    by_cases hm : (b wbit != b q) = true
    · by_cases h0 : toNatList idx b = 0
      · simp [hm, h0]
      · by_cases hc : toNatList idx b = code
        · simp [hm, hc, hc0]
        · simp [hm, h0, hc]
    · simp [hm]
  · have h5 : toNatList idx b5 = toNatList idx b' := by
      rw [hc']; exact toNatList_congr fun r hr => hb5r r (hwi r hr)
    have hg' : b' greater = xor (b5 greater) (b5 wbit && decide (toNatList idx b5 = code)) := by
      rw [hfd]; simp
    rw [hg', hb5g, hb5w, h5]

/-! ## N11: rotation -/

/-- right rotation by `j` -/
def sf_R (data : List ℕ) (j : ℕ) : List ℕ := data.rotate ((data.length - j % data.length) % data.length)

theorem sf_rotated_eq (data : List ℕ) (j : ℕ) (hd : 0 < data.length) :
    rotated data j = data.rotate (data.length - (j + 1) % data.length) := by
  unfold rotated
  simp only
  have h1 : (j + 1) % data.length < data.length := Nat.mod_lt _ hd
  split_ifs with h
  · rw [h, Nat.sub_zero, List.rotate_length]
  · rw [List.rotate_eq_drop_append_take (by omega)]

theorem sf_rotated_eq_R (data : List ℕ) (j : ℕ) (hd : 0 < data.length) : rotated data j = sf_R data (j + 1) := by
  rw [sf_rotated_eq data j hd, sf_R, List.rotate_mod]

theorem sf_R_zero (data : List ℕ) : sf_R data 0 = data := by
  simp [sf_R]

theorem sf_R_perm (data : List ℕ) (j : ℕ) : (sf_R data j).Perm data := List.rotate_perm _ _

theorem sf_rotated_perm (data : List ℕ) (j : ℕ) (hd : 0 < data.length) : (rotated data j).Perm data := by
  rw [sf_rotated_eq_R data j hd]; exact sf_R_perm _ _

theorem sf_rotated_snoc (data : List ℕ) (j : ℕ) (hd : 0 < data.length) :
    (rotated data j).drop 1 ++ [(rotated data j).getD 0 0] = sf_R data j := by
  have hne : rotated data j ≠ [] := by
    intro h
    have := (sf_rotated_perm data j hd).length_eq
    rw [h] at this; simp at this; omega
  have key : ∀ r : List ℕ, r ≠ [] → r.drop 1 ++ [r.getD 0 0] = r.rotate 1 := by
    intro r hr
    cases r with
    | nil => exact absurd rfl hr
    | cons a l => simp [List.rotate_cons_succ]
  rw [key _ hne, sf_rotated_eq_R data j hd, sf_R, sf_R, List.rotate_rotate]
  rw [← List.rotate_mod data (_ + 1), ← List.rotate_mod data (_ % _)]
  congr 1
  generalize data.length = d at *
  have h1 : (j + 1) % d = (j % d + 1) % d := (Nat.mod_add_mod j d 1).symm
  have h2 : j % d < d := Nat.mod_lt _ hd
  rw [h1]
  generalize j % d = s at *
  rw [Nat.mod_mod]
  rcases Nat.lt_or_ge (s + 1) d with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show d - (s+1) < d by omega)]
    congr 1; omega
  · have hs : s + 1 = d := by omega
    have : d - s = 1 := by omega
    rw [hs, Nat.mod_self, this]
    simp

/-! ## N12: visit arithmetic -/

def sf_wbit (work : List ℕ) (j : ℕ) : ℕ := work.getD (work.length - 1 - j) 0
def sf_q (data : List ℕ) (j : ℕ) : ℕ := (rotated data j).getD 0 0
def sf_pool (work : List ℕ) (j : ℕ) : List ℕ := work.filter (· ≠ sf_wbit work j)

/-- the `geConst` block of `visit` -/
def sf_vGe (N : ℕ) (data work : List ℕ) (j : ℕ) : List QOp :=
  geConst ((rotated data j).drop 1) ((N + 1) / 2) (sf_q data j) (sf_pool work j) none

/-- the `offset` block of `visit` -/
def sf_vOff (N : ℕ) (data work : List ℕ) (j : ℕ) : List QOp :=
  let hi := (rotated data j).drop 1
  let half := (N + 1) / 2
  offset hi ((2 ^ hi.length - half % 2 ^ hi.length) % 2 ^ hi.length) ((sf_pool work j).getD 0 0)
    ((sf_pool work j).drop 1) (some (sf_q data j))

theorem sf_visit_unfold (N : ℕ) (data work idx : List ℕ) (greater j : ℕ) :
    visit N data work idx greater j =
      sf_vGe N data work j ++ sf_vOff N data work j ++
        firstDiff idx greater (sf_wbit work j) (sf_q data j) (j + 1) (sf_pool work j) := rfl

/-! ## N16: call-site hypotheses from `Step4Layout` -/

theorem sf_layout_regs {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx) :
    data.Nodup ∧ work.Nodup ∧ idx.Nodup ∧ (∀ q ∈ data, q ∉ work) ∧ (∀ q ∈ data, q ∉ idx) ∧
    (∀ q ∈ work, q ∉ idx) ∧
    (flag ∉ data ∧ flag ∉ work ∧ flag ∉ idx) ∧ (valid ∉ data ∧ valid ∉ work ∧ valid ∉ idx) ∧
    (greater ∉ data ∧ greater ∉ work ∧ greater ∉ idx) ∧
    flag ≠ valid ∧ flag ≠ greater ∧ valid ≠ greater := by
  have h := hL.nodup
  simp only [List.nodup_append, List.nodup_cons, List.nodup_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, ne_eq] at h
  obtain ⟨⟨⟨hd, hw, hdw⟩, ⟨hfv, hvg, _, _⟩, hreg⟩, hi, hidx⟩ := h
  refine ⟨hd, hw, hi, fun q hq hq' => hdw q hq q hq' rfl,
    fun q hq hq' => hidx q (Or.inl (Or.inl hq)) q hq' rfl,
    fun q hq hq' => hidx q (Or.inl (Or.inr hq)) q hq' rfl,
    ⟨fun hm => hreg _ (Or.inl hm) _ (Or.inl rfl) rfl, fun hm => hreg _ (Or.inr hm) _ (Or.inl rfl) rfl,
      fun hm => hidx _ (Or.inr (Or.inl rfl)) _ hm rfl⟩,
    ⟨fun hm => hreg _ (Or.inl hm) _ (Or.inr (Or.inl rfl)) rfl, fun hm => hreg _ (Or.inr hm) _ (Or.inr (Or.inl rfl)) rfl,
      fun hm => hidx _ (Or.inr (Or.inr (Or.inl rfl))) _ hm rfl⟩,
    ⟨fun hm => hreg _ (Or.inl hm) _ (Or.inr (Or.inr (Or.inl rfl))) rfl,
      fun hm => hreg _ (Or.inr hm) _ (Or.inr (Or.inr (Or.inl rfl))) rfl,
      fun hm => hidx _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _ hm rfl⟩,
    fun h => hfv (Or.inl h), fun h => hfv (Or.inr (Or.inl h)), fun h => hvg (Or.inl h)⟩

theorem sf_layout_idx_len {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx) :
    idx.length ≤ work.length ∧ ∀ j, j < work.length → j + 1 < 2 ^ idx.length := by
  have hm := hL.workWide
  have hw := hL.idxWidth
  have h1 : Nat.log2 work.length < work.length :=
    (Nat.log2_lt (by omega)).2 Nat.lt_two_pow_self
  rw [hw, indexWidth]
  refine ⟨by omega, fun j hj => ?_⟩
  have := @Nat.lt_log2_self work.length
  omega

theorem p3_wbit_mem (work : List ℕ) (j : ℕ) (hj : j < work.length) : sf_wbit work j ∈ work := by
  have : work.getD (work.length - 1 - j) 0 = work[work.length - 1 - j]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show work.length - 1 - j < work.length by omega]
  unfold sf_wbit
  rw [this]; exact List.getElem_mem _

theorem p3_pool_eq (work : List ℕ) (hw : work.Nodup) (a : ℕ) :
    work.filter (· ≠ a) = work.erase a := by
  rw [hw.erase_eq_filter]
  apply List.filter_congr
  intro x _
  by_cases h : x = a <;> simp [h]

theorem sf_pool_facts {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx) {j : ℕ} (hj : j < work.length) :
    (sf_pool work j).Nodup ∧ sf_wbit work j ∈ work ∧ sf_wbit work j ∉ sf_pool work j ∧
    (sf_pool work j).length = work.length - 1 ∧ (∀ r ∈ sf_pool work j, r ∈ work) := by
  obtain ⟨hd, hw, -⟩ := sf_layout_regs hL
  have hm := p3_wbit_mem work j hj
  have he := p3_pool_eq work hw (sf_wbit work j)
  refine ⟨hw.filter _, hm, ?_, ?_, fun r hr => (List.mem_filter.1 hr).1⟩
  · intro h
    have := (List.mem_filter.1 h).2
    simp at this
  · unfold sf_pool
    rw [he, List.length_erase_of_mem hm]

theorem p3_rot_struct {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx) (j : ℕ) :
    ∃ hi' : List ℕ, rotated data j = sf_q data j :: hi' ∧ (sf_q data j :: hi').Nodup ∧
      (∀ x, x ∈ sf_q data j :: hi' ↔ x ∈ data) ∧ hi' = (rotated data j).drop 1 := by
  have hd0 : 0 < data.length := by have := hL.dataWide; omega
  have hp := sf_rotated_perm data j hd0
  have hl := hp.length_eq
  obtain ⟨hd, -⟩ := sf_layout_regs hL
  have hne : ∃ q hi', rotated data j = q :: hi' := by
    cases h : rotated data j with
    | nil => rw [h] at hl; simp at hl; omega
    | cons a l => exact ⟨a, l, rfl⟩
  obtain ⟨q, hi', hq⟩ := hne
  have hsq : sf_q data j = q := by unfold sf_q; rw [hq]; rfl
  rw [hsq]
  refine ⟨hi', hq, ?_, ?_, ?_⟩
  · rw [← hq]; exact hp.nodup_iff.2 hd
  · intro x; rw [← hq]; exact hp.mem_iff
  · rw [hq]; rfl

theorem sf_vGe_hyps {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx) {j : ℕ} (hj : j < work.length) :
    (((rotated data j).drop 1 ++ sf_q data j :: sf_pool work j ++ (none : Option ℕ).toList).Nodup) ∧
    ((rotated data j).drop 1).length - 2 + (if (none : Option ℕ).isSome then 1 else 0) ≤ (sf_pool work j).length := by
  obtain ⟨hd, hw, hi, hdw, hdi, hwi, -⟩ := sf_layout_regs hL
  obtain ⟨hpn, hwm, hwp, hpl, hpw⟩ := sf_pool_facts hL hj
  obtain ⟨hi', hrc, hrn, hrm, hhi⟩ := p3_rot_struct hL j
  have hlen := (sf_rotated_perm data j (by have := hL.dataWide; omega)).length_eq
  have hpd := hL.pools
  rw [← hhi]
  constructor
  · simp only [Option.toList_none, List.append_nil]
    rw [List.nodup_cons] at hrn
    obtain ⟨hqn, hhn⟩ := hrn
    have hqd : sf_q data j ∈ data := (hrm _).1 (List.mem_cons_self)
    refine List.perm_middle.nodup_iff.2 (List.nodup_cons.2 ⟨?_, ?_⟩)
    · intro h
      rcases List.mem_append.1 h with h | h
      · exact hqn h
      · exact hdw _ hqd (hpw _ h)
    · refine List.nodup_append.2 ⟨hhn, hpn, fun a ha b hb hab => ?_⟩
      subst hab
      exact hdw _ ((hrm _).1 (List.mem_cons_of_mem _ ha)) (hpw _ hb)
  · rw [hrc] at hlen
    simp only [List.length_cons] at hlen
    simp
    omega

theorem p3_core {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx) {j : ℕ} (hj : j < work.length) :
    (sf_q data j :: ((rotated data j).drop 1 ++ sf_pool work j)).Nodup := by
  obtain ⟨hd, hw, hi, hdw, hdi, hwi, -⟩ := sf_layout_regs hL
  obtain ⟨hpn, hwm, hwp, hpl, hpw⟩ := sf_pool_facts hL hj
  obtain ⟨hi', hrc, hrn, hrm, hhi⟩ := p3_rot_struct hL j
  rw [← hhi]
  have hqd : sf_q data j ∈ data := (hrm _).1 (List.mem_cons_self)
  rw [List.nodup_cons] at hrn
  obtain ⟨hqn, hhn⟩ := hrn
  refine List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨hhn, hpn, fun a ha b hb hab => ?_⟩⟩
  · intro h
    rcases List.mem_append.1 h with h | h
    · exact hqn h
    · exact hdw _ hqd (hpw _ h)
  · subst hab
    exact hdw _ ((hrm _).1 (List.mem_cons_of_mem _ ha)) (hpw _ hb)

theorem sf_vOff_hyps {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx) {j : ℕ} (hj : j < work.length) :
    (((rotated data j).drop 1 ++ (sf_pool work j).getD 0 0 :: (sf_pool work j).drop 1 ++
        (some (sf_q data j)).toList).Nodup) ∧
    1 ≤ ((sf_pool work j).drop 1).length := by
  obtain ⟨hpn, hwm, hwp, hpl, hpw⟩ := sf_pool_facts hL hj
  have hm := hL.workWide
  have hcore := p3_core hL hj
  have hpc : ∃ p0 ps, sf_pool work j = p0 :: ps := by
    cases h : sf_pool work j with
    | nil => rw [h] at hpl; simp at hpl; omega
    | cons a l => exact ⟨a, l, rfl⟩
  obtain ⟨p0, ps, hp⟩ := hpc
  rw [hp] at hcore hpl
  simp only [List.length_cons] at hpl
  rw [hp]
  refine ⟨?_, by simp; omega⟩
  simp only [Option.toList_some, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
  refine (List.perm_append_singleton _ _).nodup_iff.2 ?_
  exact hcore

theorem sf_visit_FDHyp {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx) {j : ℕ} (hj : j < work.length) :
    sf_FDHyp idx greater (sf_wbit work j) (sf_q data j) (j + 1) (sf_pool work j) := by
  obtain ⟨hd, hw, hi, hdw, hdi, hwi, hfr, hvr, hgr, -⟩ := sf_layout_regs hL
  obtain ⟨hpn, hwm, hwp, hpl, hpw⟩ := sf_pool_facts hL hj
  obtain ⟨hlen, hlt⟩ := sf_layout_idx_len hL
  obtain ⟨hi', hrc, hrn, hrm, hhi⟩ := p3_rot_struct hL j
  have hqd : sf_q data j ∈ data := (hrm _).1 (List.mem_cons_self)
  have hqw : sf_q data j ≠ sf_wbit work j := fun h => hdw _ hqd (h ▸ hwm)
  have hqp : sf_q data j ∉ sf_pool work j := fun h => hdw _ hqd (hpw _ h)
  exact
  { idxNodup := hi
    wbit_nin := fun h => hwi _ hwm h
    q_nin := fun h => hdi _ hqd h
    g_nin := hgr.2.2
    wq := fun h => hqw h.symm
    wg := fun h => hgr.2.1 (h ▸ hwm)
    qg := fun h => hgr.1 (h ▸ hqd)
    poolNodup := hpn
    wbit_pool := hwp
    q_pool := hqp
    g_pool := fun h => hgr.2.1 (hpw _ h)
    idx_pool := fun r hr h => hwi _ (hpw _ h) hr
    code_pos := Nat.succ_pos j
    code_lt := hlt j hj
    len_le := by omega }

theorem sf_step4_vops_hyps {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx) :
    ((data ++ valid :: work ++ (none : Option ℕ).toList).Nodup) ∧
    data.length - 2 + (if (none : Option ℕ).isSome then 1 else 0) ≤ work.length := by
  obtain ⟨hd, hw, hi, hdw, hdi, hwi, hfr, hvr, hgr, -⟩ := sf_layout_regs hL
  have hp := hL.pools
  refine ⟨?_, by simp; omega⟩
  simp only [Option.toList_none, List.append_nil]
  refine List.nodup_append.2 ⟨hd, List.nodup_cons.2 ⟨hvr.2.1, hw⟩, fun a ha b hb hab => ?_⟩
  subst hab
  rcases List.mem_cons.1 hb with h | h
  · exact hvr.1 (h ▸ ha)
  · exact hdw _ ha h

theorem sf_step3_hyps (data work : List ℕ) (flag : ℕ) (hnd : (data ++ work ++ [flag]).Nodup)
    (hm : 2 ≤ work.length) (hd : data.length ≤ work.length + 2) :
    ((data ++ flag :: work ++ (none : Option ℕ).toList).Nodup) ∧
    data.length - 2 + (if (none : Option ℕ).isSome then 1 else 0) ≤ work.length ∧
    ((data ++ work.getD 0 0 :: work.drop 1 ++ (some flag).toList).Nodup) ∧
    1 ≤ (work.drop 1).length := by
  obtain ⟨w0, ws, hw⟩ : ∃ w0 ws, work = w0 :: ws := by
    cases h : work with
    | nil => rw [h] at hm; simp at hm
    | cons a l => exact ⟨a, l, rfl⟩
  subst hw
  simp only [List.length_cons] at hm hd
  refine ⟨?_, by simp; omega, ?_, by simp; omega⟩
  · simp only [Option.toList_none, List.append_nil]
    have h1 := hnd
    rw [List.append_assoc] at h1
    exact ((List.perm_append_singleton flag (w0 :: ws)).append_left data).nodup_iff.1 h1
  · simpa using hnd

theorem sf_rot_decomp (data : List ℕ) (j : ℕ) (hd : 0 < data.length) :
    rotated data j = sf_q data j :: (rotated data j).drop 1 ∧ (rotated data j).length = data.length := by
  have hp := sf_rotated_perm data j hd
  have hlen := hp.length_eq
  cases h : rotated data j with
  | nil => rw [h] at hlen; simp at hlen; omega
  | cons a t =>
    rw [h] at hlen
    have : sf_q data j = a := by simp only [sf_q, h]; rfl
    simp [this, hlen]

theorem sf_visit_arith (hGe : GeConstStmt) (hOff : OffsetStmt)
    {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx)
    {j : ℕ} (hj : j < work.length) (b ba : ModelBasis) (V : ℕ)
    (hV : toNatList (sf_R data j) b = V) (hVN : V < N)
    (hba : ba = run (sf_vGe N data work j ++ sf_vOff N data work j) b) :
    b (sf_q data j) = false ∧
    toNatList (sf_R data (j + 1)) ba = 2 * V % N ∧
    ba (sf_q data j) = decide ((N + 1) / 2 ≤ V) ∧
    ∀ r, r ∉ data → ba r = b r := by
  have hd : 0 < data.length := by have := hL.dataWide; omega
  obtain ⟨hrot, hrlen⟩ := sf_rot_decomp data j hd
  have hperm := sf_rotated_perm data j hd
  have hsn := sf_rotated_snoc data j hd
  have hRj1 := sf_rotated_eq_R data j hd
  set hi := (rotated data j).drop 1 with hhi
  set q := sf_q data j with hq
  have hlenhi : hi.length = data.length - 1 := by
    have : (rotated data j).length = hi.length + 1 := by
      conv_lhs => rw [hrot]
      simp
    omega
  have hqmem : q ∈ data := hperm.subset (by rw [hrot]; exact List.mem_cons_self ..)
  have himem : ∀ r ∈ hi, r ∈ data := fun r hr =>
    hperm.subset (by rw [hrot]; exact List.mem_cons_of_mem _ hr)
  obtain ⟨hnd, hlen1⟩ := sf_vGe_hyps hL hj
  obtain ⟨hnd2, hlen2⟩ := sf_vOff_hyps hL hj
  have hnd' : (hi ++ q :: (sf_pool work j)).Nodup := by simpa only [Option.toList_none, List.append_nil] using hnd
  have hhinodup : hi.Nodup := (List.nodup_append.mp hnd').1
  have hqhi : q ∉ hi := by
    intro h
    have := (List.nodup_append.mp hnd').2.2 q h q (List.mem_cons_self ..)
    exact this rfl
  -- V in terms of hi and q
  have hsn' : hi ++ [q] = sf_R data j := by
    exact hsn
  rw [← hsn', sf_toNatList_snoc] at hV
  have hlt := toNatList_lt hi b
  set L := hi.length with hL'
  have hLd : L = data.length - 1 := hlenhi
  have hNL : N < 2 ^ L := by rw [hLd]; exact hL.fits
  have hbq : b q = false := by
    cases h : b q
    · rfl
    · exfalso; rw [h] at hV; simp at hV; omega
  rw [hbq] at hV
  simp at hV
  -- Ge step
  have hge := hGe hi ((N + 1) / 2) q (sf_pool work j) none b hnd hlen1
  have hodd := hL.odd
  have hhalf : (N + 1) / 2 < 2 ^ L := by omega
  have hhalf0 : 0 < (N + 1) / 2 := by have := hL.gt1; omega
  set b1 := Function.update b q (xor (b q) (none.all b && decide ((N + 1) / 2 ≤ toNatList hi b))) with hb1
  have hb1q : b1 q = decide ((N + 1) / 2 ≤ V) := by
    simp [hb1, hbq, hV]
  have hoff := hOff hi ((2 ^ hi.length - (N + 1) / 2 % 2 ^ hi.length) % 2 ^ hi.length)
    ((sf_pool work j).getD 0 0) ((sf_pool work j).drop 1) (some q) b1 hnd2 hlen2
  have hrun : ba = run (sf_vOff N data work j) b1 := by
    rw [hba, run_append]
    show run (sf_vOff N data work j) (run (sf_vGe N data work j) b) = _
    rw [show run (sf_vGe N data work j) b = b1 from hge]
  have hoff' : ba = writeList hi ((toNatList hi b1 + (if (some q).all b1 = true then
      (2 ^ hi.length - (N + 1) / 2 % 2 ^ hi.length) % 2 ^ hi.length else 0)) % 2 ^ hi.length) b1 := by
    rw [hrun]; exact hoff
  have hT : toNatList hi b1 = V := by
    rw [hb1, sf_W5 hqhi]; exact hV
  have hbaq : ba q = decide ((N + 1) / 2 ≤ V) := by
    rw [hoff', sf_W1 hqhi]; exact hb1q
  refine ⟨hbq, ?_, hbaq, ?_⟩
  · rw [← hRj1, hrot, toNatList_cons, hbaq, hoff', sf_W3 hhinodup, hT]
    have hall : Option.all b1 (some q) = decide ((N + 1) / 2 ≤ V) := hb1q
    rw [hall, ← hL', Nat.mod_mod]
    generalize 2 ^ L = P at *
    by_cases hh : (N + 1) / 2 ≤ V
    · have e1 : (V + (P - (N + 1) / 2 % P) % P) = (V - (N + 1) / 2) + P := by
        rw [Nat.mod_eq_of_lt hhalf, Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hh, decide_true, ite_true, e1, Nat.add_mod_right]
      rw [Nat.mod_eq_of_lt (by omega)]
      simp only [Nat.bit, Bool.cond_true]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [hh, decide_false, Nat.bit, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · intro r hr
    rw [hoff', sf_W1 (fun h => hr (himem r h)), hb1, Function.update_of_ne]
    intro h; exact hr (h ▸ hqmem)

/-! ## N13: visit semantics -/

theorem sf_rot_mem (data : List ℕ) (j : ℕ) (hd : 0 < data.length) :
    sf_q data j ∈ data ∧ ∀ r ∈ (rotated data j).drop 1, r ∈ data := by
  obtain ⟨hrot, -⟩ := sf_rot_decomp data j hd
  have hperm := sf_rotated_perm data j hd
  refine ⟨hperm.subset (by rw [hrot]; exact List.mem_cons_self ..), fun r hr => ?_⟩
  exact hperm.subset (by rw [hrot]; exact List.mem_cons_of_mem _ hr)

theorem sf_visit_frame_aux (hGe : GeConstStmt) (hOff : OffsetStmt) (hMcx : McxStmt)
    {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx)
    {j : ℕ} (hj : j < work.length) (f : ℕ) (hfd : f ∉ data) (hfw : f ∉ work) (hfi : f ∉ idx)
    (hfg : f ≠ greater) : Fr (visit N data work idx greater j) f := by
  have hd : 0 < data.length := by have := hL.dataWide; omega
  obtain ⟨hqd, hhd⟩ := sf_rot_mem data j hd
  obtain ⟨hnd, hlen1⟩ := sf_vGe_hyps hL hj
  obtain ⟨hnd2, hlen2⟩ := sf_vOff_hyps hL hj
  obtain ⟨-, hwm, -, -, -⟩ := sf_pool_facts hL hj
  have H := sf_visit_FDHyp hL hj
  rw [sf_visit_unfold]
  refine Fr_append (Fr_append ?_ ?_) ?_
  · exact sf_Fr_geConst hGe _ _ _ _ _ f hnd hlen1 (fun h => hfd (hhd f h))
      (fun h => hfd (h ▸ hqd)) (by simp)
  · refine sf_Fr_offset hOff _ _ _ _ _ f hnd2 hlen2 (fun h => hfd (hhd f h)) ?_
    intro h; simp at h; exact hfd (h ▸ hqd)
  · exact (sf_firstDiff_sem hMcx H (fun _ => false) _ rfl).2.2.2 f hfi hfg
      (fun h => hfw (h ▸ hwm)) (fun h => hfd (h ▸ hqd))

/-- structural frame lemma: `visit` never reads or writes `flag` / `valid` (no semantic hypotheses) -/
theorem sf_visit_frame (hGe : GeConstStmt) (hOff : OffsetStmt) (hMcx : McxStmt)
    {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx)
    {j : ℕ} (hj : j < work.length) :
    Fr (visit N data work idx greater j) flag ∧ Fr (visit N data work idx greater j) valid := by
  obtain ⟨-, -, -, -, -, -, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, -, hfv, hfg, hvg⟩ := sf_layout_regs hL
  exact ⟨sf_visit_frame_aux hGe hOff hMcx hL hj flag h1 h2 h3 hfg,
    sf_visit_frame_aux hGe hOff hMcx hL hj valid h4 h5 h6 hvg⟩

theorem sf_visit_sem (hGe : GeConstStmt) (hOff : OffsetStmt) (hMcx : McxStmt)
    {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx)
    {j : ℕ} (hj : j < work.length) (b b' : ModelBasis) (V : ℕ)
    (hV : toNatList (sf_R data j) b = V) (hVN : V < N) (hc : toNatList idx b ≤ j)
    (hb' : b' = run (visit N data work idx greater j) b) :
    toNatList (sf_R data (j + 1)) b' = 2 * V % N ∧
    (∀ r, r ∉ data ++ idx ++ [greater] → b' r = b r) ∧
    toNatList idx b' =
      (if (decide ((N + 1) / 2 ≤ V) != b (sf_wbit work j)) = true ∧ toNatList idx b = 0
       then j + 1 else toNatList idx b) ∧
    b' greater = xor (b greater) (b (sf_wbit work j) &&
      decide ((decide ((N + 1) / 2 ≤ V) != b (sf_wbit work j)) = true ∧ toNatList idx b = 0)) ∧
    Fr (visit N data work idx greater j) flag ∧ Fr (visit N data work idx greater j) valid := by
  obtain ⟨-, -, -, hdw, hdi, hwi, -, -, ⟨hgd, hgw, hgi⟩, -, -, -⟩ := sf_layout_regs hL
  obtain ⟨-, hwm, -, -, -⟩ := sf_pool_facts hL hj
  have H := sf_visit_FDHyp hL hj
  set ba := run (sf_vGe N data work j ++ sf_vOff N data work j) b with hba
  obtain ⟨hbq, hRa, hbaq, hbar⟩ := sf_visit_arith hGe hOff hL hj b ba V hV hVN hba
  have hb'' : b' = run (firstDiff idx greater (sf_wbit work j) (sf_q data j) (j + 1) (sf_pool work j)) ba := by
    rw [hb', sf_visit_unfold, run_append]
  obtain ⟨hfr, hfv, hfg, -⟩ := sf_firstDiff_sem hMcx H ba b' hb''
  have hwd : sf_wbit work j ∉ data := fun h => hdw _ h hwm
  have hbaw : ba (sf_wbit work j) = b (sf_wbit work j) := hbar _ hwd
  have hbag : ba greater = b greater := hbar _ hgd
  have hbai : toNatList idx ba = toNatList idx b :=
    toNatList_congr (fun q hq => hbar q (fun h => hdi q h hq))
  rw [hbaw, hbaq, hbai] at hfv
  rw [hbaw, hbag] at hfg
  have hfr' : ∀ r, r ∉ data ++ idx ++ [greater] → b' r = b r := by
    intro r hr
    simp only [List.mem_append, List.mem_singleton, not_or] at hr
    rw [hfr r hr.1.2 hr.2, hbar r hr.1.1]
  have hcode : toNatList idx b ≠ j + 1 := by omega
  have hcs : toNatList idx b' =
      (if (decide ((N + 1) / 2 ≤ V) != b (sf_wbit work j)) = true ∧ toNatList idx b = 0
       then j + 1 else toNatList idx b) := by
    rw [hfv]
    by_cases h1 : (decide ((N + 1) / 2 ≤ V) != b (sf_wbit work j)) = true
    · have h1' : (b (sf_wbit work j) != decide ((N + 1) / 2 ≤ V)) = true := by
        revert h1; cases b (sf_wbit work j) <;> cases decide ((N + 1) / 2 ≤ V) <;> simp
      by_cases h2 : toNatList idx b = 0
      · simp [h1, h1', h2]
      · simp [h1, h1', h2, hcode]
    · have h1' : ¬ (b (sf_wbit work j) != decide ((N + 1) / 2 ≤ V)) = true := by
        revert h1; cases b (sf_wbit work j) <;> cases decide ((N + 1) / 2 ≤ V) <;> simp
      simp [h1, h1']
  refine ⟨?_, hfr', hcs, ?_, sf_visit_frame hGe hOff hMcx hL hj⟩
  · rw [← hRa]
    refine toNatList_congr (fun r hr => ?_)
    have hrd : r ∈ data := (sf_R_perm data (j + 1)).subset hr
    rw [hfr r (fun h => hdi r hrd h) (fun h => hgd (h ▸ hrd))]
  · rw [hfg, hcs]
    by_cases h : (decide ((N + 1) / 2 ≤ V) != b (sf_wbit work j)) = true ∧ toNatList idx b = 0
    · simp [h]
    · simp [hcode]

/-! ## N14: numeric recurrences -/

theorem sf_Q_succ (N D j : ℕ) (hN : N % 2 = 1) :
    2 ^ (j + 1) * D / N = 2 * (2 ^ j * D / N) + (if (N + 1) / 2 ≤ 2 ^ j * D % N then 1 else 0) := by
  have hN0 : 0 < N := by omega
  have hx : 2 ^ (j + 1) * D = 2 * (2 ^ j * D) := by ring
  rw [hx]
  generalize 2 ^ j * D = x
  have h1 := Nat.div_add_mod x N
  have h2 := Nat.mod_lt x hN0
  generalize x / N = q at *
  generalize x % N = r at *
  subst h1
  have e : N * q + r = N * q + r := rfl
  obtain ⟨k, hk⟩ : ∃ k, N = 2 * k + 1 := ⟨N / 2, by omega⟩
  have e1 : (2 * q + 1) * N = 2 * (N * q) + N := by ring
  have e2 : (2 * q + 0) * N = 2 * (N * q) := by ring
  have e3 : (2 * q + 0 + 1) * N = 2 * (N * q) + N := by ring
  have e4 : (2 * q + 1 + 1) * N = 2 * (N * q) + 2 * N := by ring
  have e5 : (2 * q) * N = 2 * (N * q) := by ring
  split_ifs with h
  · apply Nat.div_eq_of_lt_le
    · rw [e1]; omega
    · rw [e4]; omega
  · apply Nat.div_eq_of_lt_le
    · rw [e2]; omega
    · rw [e3]; omega

theorem sf_V_succ (N D j : ℕ) : 2 ^ (j + 1) * D % N = 2 * (2 ^ j * D % N) % N := by
  rw [pow_succ, mul_comm (2^j) 2, mul_assoc, Nat.mul_mod]
  simp [Nat.mul_mod]

theorem sf_W_succ (w m j : ℕ) (hj : j < m) (_hw : w < 2 ^ m) :
    w / 2 ^ (m - (j + 1)) = 2 * (w / 2 ^ (m - j)) + (w.testBit (m - 1 - j)).toNat := by
  have h : m - j = (m - (j+1)) + 1 := by omega
  have h2 : m - 1 - j = m - (j+1) := by omega
  rw [h, h2, pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  generalize w / 2 ^ (m - (j+1)) = y
  rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h] <;> omega

theorem sf_W_zero (w m : ℕ) (_hw : w < 2 ^ m) : w / 2 ^ (m - 0) = w / 2 ^ m ∧ w / 2 ^ (m - m) = w := by
  simp

theorem sf_Q_zero (N D : ℕ) (_hN : 0 < N) (hD : D < N) : 2 ^ 0 * D / N = 0 := by
  simp [Nat.div_eq_of_lt hD]

theorem sf_Q_lt (N D j : ℕ) (hN : 0 < N) (hD : D < N) : 2 ^ j * D / N < 2 ^ j := by
  rw [Nat.div_lt_iff_lt_mul hN]
  exact Nat.mul_lt_mul_of_pos_left hD (by positivity)

theorem sf_W_lt (w m j : ℕ) (hj : j ≤ m) (hw : w < 2 ^ m) : w / 2 ^ (m - j) < 2 ^ j := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  rwa [Nat.add_sub_cancel' hj]

/-! ## N15: the invariant over the visits -/

def sf_F (N : ℕ) (data work idx : List ℕ) (greater : ℕ) (j : ℕ) : List QOp :=
  ((List.range j).map fun i => visit N data work idx greater i).flatten

theorem sf_F_succ (N : ℕ) (data work idx : List ℕ) (greater j : ℕ) :
    sf_F N data work idx greater (j + 1) = sf_F N data work idx greater j ++ visit N data work idx greater j := by
  simp [sf_F, List.range_succ]

/-- state `bj` after `j` visits from `b1`, with `D = toNatList data b1`, `w = toNatList work b1`, `m = work.length` -/
structure sf_Inv (N : ℕ) (data work idx : List ℕ) (greater : ℕ) (b1 : ModelBasis) (D w j : ℕ)
    (bj : ModelBasis) : Prop where
  val : toNatList (sf_R data j) bj = 2 ^ j * D % N
  frame : ∀ r, r ∉ data ++ idx ++ [greater] → bj r = b1 r
  eqCase : 2 ^ j * D / N = w / 2 ^ (work.length - j) → toNatList idx bj = 0 ∧ bj greater = false
  neCase : 2 ^ j * D / N ≠ w / 2 ^ (work.length - j) →
    0 < toNatList idx bj ∧ toNatList idx bj ≤ j ∧
      bj greater = decide (2 ^ j * D / N < w / 2 ^ (work.length - j))

theorem sf_inv_all (hGe : GeConstStmt) (hOff : OffsetStmt) (hMcx : McxStmt)
    {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx) (b1 : ModelBasis)
    (hD : toNatList data b1 < N) (hidx : ∀ q ∈ idx, b1 q = false) (hg : b1 greater = false) :
    ∀ j, j ≤ work.length →
      sf_Inv N data work idx greater b1 (toNatList data b1) (toNatList work b1) j
        (run (sf_F N data work idx greater j) b1) := by

  obtain ⟨hdn, hwn, hin, hdw, hdi, hwi, -, -, ⟨hgd, hgw, hgi⟩, -, -, -⟩ := sf_layout_regs hL
  have hN0 : 0 < N := by have := hL.gt1; omega
  have hw : toNatList work b1 < 2 ^ work.length := toNatList_lt _ _
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : sf_F N data work idx greater 0 = [] := by simp [sf_F]
    rw [h0, run_nil]
    refine ⟨?_, fun r _ => rfl, fun _ => ⟨sf_W8 hidx, hg⟩, fun hne => ?_⟩
    · rw [sf_R_zero]; simp [Nat.mod_eq_of_lt hD]
    · exfalso; apply hne
      rw [Nat.sub_zero, Nat.div_eq_of_lt hw, sf_Q_zero N _ hN0 hD]
  | succ j ih =>
    intro hj
    have hjm : j < work.length := hj
    have IH := ih (by omega)
    set bj := run (sf_F N data work idx greater j) b1 with hbj
    have hrun : run (sf_F N data work idx greater (j+1)) b1 = run (visit N data work idx greater j) bj := by
      rw [sf_F_succ, run_append]
    rw [hrun]
    have hc : toNatList idx bj ≤ j := by
      by_cases h : 2 ^ j * toNatList data b1 / N = toNatList work b1 / 2 ^ (work.length - j)
      · rw [(IH.eqCase h).1]; omega
      · exact (IH.neCase h).2.1
    obtain ⟨hA, hB, hC, hDg, -⟩ := sf_visit_sem hGe hOff hMcx hL hjm bj (run (visit N data work idx greater j) bj)
      (2 ^ j * toNatList data b1 % N) IH.val (Nat.mod_lt _ hN0) hc rfl
    obtain ⟨-, hwm, -, -, -⟩ := sf_pool_facts hL hjm
    have hwbj : bj (sf_wbit work j) = b1 (sf_wbit work j) := by
      apply IH.frame
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨⟨fun h => hdw _ h hwm, fun h => hwi _ hwm h⟩, fun h => hgw (h ▸ hwm)⟩
    have hwb : b1 (sf_wbit work j) = (toNatList work b1).testBit (work.length - 1 - j) := by
      rw [testBit_toNatList work b1 _ (by omega)]
      simp only [sf_wbit]
      rw [sf_getD_eq _ _ (by omega)]
    have hQ := sf_Q_succ N (toNatList data b1) j hL.odd
    have hW := sf_W_succ (toNatList work b1) work.length j hjm hw
    have hdn' : ∀ p : Prop, ∀ [Decidable p], (if p then 1 else 0 : ℕ) = (decide p).toNat := by
      intro p _; by_cases h : p <;> simp [h]
    rw [hdn'] at hQ
    rw [← hwb] at hW
    rw [hwbj] at hC hDg
    rw [← sf_V_succ] at hA
    refine ⟨hA, ?_, ?_, ?_⟩
    · intro r hr
      rw [hB r (by simpa using hr)]
      exact IH.frame r hr
    all_goals
      rw [hQ, hW, hC, hDg]
    all_goals
      have e1 := IH.eqCase
      have e2 := IH.neCase
      generalize decide ((N + 1) / 2 ≤ 2 ^ j * toNatList data b1 % N) = dig at *
      generalize b1 (sf_wbit work j) = wb at *
      generalize 2 ^ j * toNatList data b1 / N = Q at *
      generalize toNatList work b1 / 2 ^ (work.length - j) = W at *
      generalize toNatList idx bj = c at *
      generalize bj greater = g at *
    · intro h
      have hQW : Q = W := by
        cases dig <;> cases wb <;> simp at h <;> omega
      obtain ⟨hc0, hg0⟩ := e1 hQW
      subst hc0 hg0
      cases dig <;> cases wb <;> simp_all
    · intro h
      by_cases hQW : Q = W
      · obtain ⟨hc0, hg0⟩ := e1 hQW
        subst hc0 hg0
        have hdw : dig.toNat ≠ wb.toNat := by subst hQW; omega
        cases dig <;> cases wb <;> simp_all
      · obtain ⟨h1, h2, h3⟩ := e2 hQW
        have hc0 : c ≠ 0 := by omega
        simp only [hc0, and_false, ite_false]
        refine ⟨h1, by omega, ?_⟩
        simp only [decide_false, Bool.and_false, Bool.xor_false, h3]
        apply (decide_eq_decide.mpr)
        cases dig <;> cases wb <;> simp <;> omega

theorem sf_inv_final (hGe : GeConstStmt) (hOff : OffsetStmt) (hMcx : McxStmt)
    {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx) (b1 : ModelBasis)
    (hD : toNatList data b1 < N) (hidx : ∀ q ∈ idx, b1 q = false) (hg : b1 greater = false) :
    run (sf_F N data work idx greater work.length) b1 greater =
      decide (toNatList data b1 * 2 ^ work.length / N < toNatList work b1) := by

  have h := (sf_inv_all hGe hOff hMcx hL b1 hD hidx hg work.length le_rfl)
  have hw : toNatList work b1 < 2 ^ work.length := toNatList_lt _ _
  by_cases hq : 2 ^ work.length * toNatList data b1 / N = toNatList work b1 / 2 ^ (work.length - work.length)
  · rw [Nat.sub_self, pow_zero, Nat.div_one] at hq
    rw [(h.eqCase (by rw [Nat.sub_self, pow_zero, Nat.div_one]; exact hq)).2, mul_comm, hq]
    simp
  · rw [Nat.sub_self, pow_zero, Nat.div_one] at hq
    have := (h.neCase (by rw [Nat.sub_self, pow_zero, Nat.div_one]; exact hq)).2.2
    rw [Nat.sub_self, pow_zero, Nat.div_one] at this
    rw [this, mul_comm]

theorem sf_F_Fr (hGe : GeConstStmt) (hOff : OffsetStmt) (hMcx : McxStmt)
    {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx) :
    Fr (sf_F N data work idx greater work.length) flag ∧ Fr (sf_F N data work idx greater work.length) valid := by

  have key : ∀ j, j ≤ work.length →
      Fr (sf_F N data work idx greater j) flag ∧ Fr (sf_F N data work idx greater j) valid := by
    intro j
    induction j with
    | zero => intro _; exact ⟨Fr_nil _, Fr_nil _⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨g1, g2⟩ := sf_visit_frame hGe hOff hMcx hL (j := j) (by omega)
      rw [sf_F_succ]
      exact ⟨Fr_append h1 g1, Fr_append h2 g2⟩
  exact key _ le_rfl

/-! ## N17: the validity prefix -/

theorem sf_vops_run (hGe : GeConstStmt)
    {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx) (b0 : ModelBasis) (hv : b0 valid = false) :
    run (geConst data N valid work none ++ [QOp.x valid]) b0 =
      Function.update b0 valid (decide (toNatList data b0 < N)) := by

  obtain ⟨hnd, hlen⟩ := sf_step4_vops_hyps hL
  obtain ⟨-, -, -, -, -, -, -, ⟨hvd, hvw, -⟩, -, -, -, -⟩ := sf_layout_regs hL
  rw [run_append, hGe data N valid work none b0 hnd hlen]
  have h1 : run [QOp.x valid] (Function.update b0 valid (xor (b0 valid) ((none : Option ℕ).all b0 && decide (N ≤ toNatList data b0)))) =
      Function.update b0 valid (decide (toNatList data b0 < N)) := by
    simp [run, QOp.apply, hv]
    congr 1
    by_cases h : N ≤ toNatList data b0 <;> simp [h]; omega
  rw [h1]

theorem sf_vops_Fr (hGe : GeConstStmt)
    {N : ℕ} {data work : List ℕ} {flag valid greater : ℕ} {idx : List ℕ}
    (hL : Step4Layout N data work flag valid greater idx) :
    Fr (geConst data N valid work none ++ [QOp.x valid]) flag := by

  obtain ⟨hnd, hlen⟩ := sf_step4_vops_hyps hL
  obtain ⟨-, -, -, -, -, -, ⟨hfd, hfw, hfi⟩, -, -, hfv, -, -⟩ := sf_layout_regs hL
  refine Fr_append (sf_Fr_geConst hGe data N valid work none flag hnd hlen hfd hfv (by simp)) ?_
  apply Fr_of_wires
  intro o ho
  simp at ho
  subst ho
  simpa [QOp.wires] using hfv

/-- `step4` as `vops ++ F ++ [tof] ++ inv F ++ inv vops` -/
theorem sf_step4_unfold (N : ℕ) (data work : List ℕ) (flag valid greater : ℕ) (idx : List ℕ) :
    step4 N data work flag valid greater idx =
      (geConst data N valid work none ++ [QOp.x valid]) ++ sf_F N data work idx greater work.length ++
        [QOp.tof valid greater flag] ++ inv (sf_F N data work idx greater work.length) ++
        inv (geConst data N valid work none ++ [QOp.x valid]) := by

  simp only [step4, sf_F, inv_flatten, List.append_assoc]

/-! ## N19, N19' : claim 1 (false as stated) and its corrected form -/

theorem sf_quotientIdentity_corrected (N D w m : ℕ) (hN : 0 < N) (hw : w < 2 ^ m) :
    (D < N ∧ D * 2 ^ m / N < w) ↔ D * 2 ^ m < N * w := by
  rw [Nat.div_lt_iff_lt_mul hN]
  constructor
  · rintro ⟨_, h⟩
    rw [mul_comm w N] at h
    exact h
  · intro h
    refine ⟨?_, by rw [mul_comm w N]; exact h⟩
    by_contra hD
    push Not at hD
    have h1 : N * 2 ^ m ≤ D * 2 ^ m := Nat.mul_le_mul_right _ hD
    have h2 : N * w < N * 2 ^ m := Nat.mul_lt_mul_of_pos_left hw hN
    omega

/-! ## N21: non-vacuity -/

theorem step4Layout_nonvac : Step4Layout 5 (List.range 4) [4, 5, 6, 7] 8 9 10 [11, 12, 13] := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  decide +kernel

/-! ## N18, N20: the final targets -/

theorem step3Stmt_of (_hLow : LowStmt) (_hMcx : McxStmt) (_hCarry : CarryStmt) (hGe : GeConstStmt)
    (_hTak : TakahashiStmt) (_hInc : IncrementStmt) (hOff : OffsetStmt) : Step3Stmt := by
  intro N data work flag b hnd hm hd
  obtain ⟨h1, h2, h3, h4⟩ := sf_step3_hyps data work flag hnd hm hd
  have hdn : data.Nodup := by
    have := hnd
    rw [List.nodup_append] at this
    exact (List.nodup_append.1 this.1).1
  have hfd : flag ∉ data := by
    intro h
    have := hnd
    rw [List.nodup_append] at this
    exact this.2.2 flag (List.mem_append_left _ h) flag (by simp) rfl
  have e : step3 N data work flag = geConst data N flag work none ++
      offset data ((2 ^ data.length - N % 2 ^ data.length) % 2 ^ data.length) (work.getD 0 0) (work.drop 1)
        (some flag) := rfl
  rw [e, run_append, hGe data N flag work none b h1 h2]
  simp only [Option.all_none, Bool.true_and]
  set D := toNatList data b with hD
  set f := xor (b flag) (decide (N ≤ D)) with hf
  set b1 := Function.update b flag f with hb1
  have hD1 : toNatList data b1 = D := sf_W5 hfd
  rw [hOff _ _ _ _ _ b1 h3 h4]
  have hb1f : b1 flag = f := by simp [hb1]
  simp only [Option.all_some, hb1f, hD1]
  unfold step3Spec
  simp only []
  rw [← hf, ← hD, ← hb1]
  have hlt : D < 2 ^ data.length := toNatList_lt _ _
  cases hff : f
  · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Nat.mod_eq_of_lt hlt]
    rw [← hD1]
    exact sf_W7 hdn
  · simp only [ite_true]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem step4Stmt_of (_hLow : LowStmt) (hMcx : McxStmt) (_hCarry : CarryStmt) (hGe : GeConstStmt)
    (_hTak : TakahashiStmt) (_hInc : IncrementStmt) (hOff : OffsetStmt) : Step4Stmt := by

  intro N data work flag valid greater idx b hL hv hg hidx
  obtain ⟨-, -, -, hdw, hdi, hwi, ⟨hfd, hfw, hfi⟩, ⟨hvd, hvw, hvi⟩, ⟨hgd, hgw, hgi⟩, hfv, hfg, hvg⟩ :=
    sf_layout_regs hL
  have hN0 : 0 < N := by have := hL.gt1; omega
  rw [sf_step4_unfold]
  have hb1 := sf_vops_run hGe hL b hv
  have hFvr := sf_vops_Fr hGe hL
  obtain ⟨hFf, hFv⟩ := sf_F_Fr hGe hOff hMcx hL
  generalize hV : (geConst data N valid work none ++ [QOp.x valid]) = vops at *
  generalize hF : sf_F N data work idx greater work.length = F at *
  simp only [run_append]
  have hD1 : toNatList data (Function.update b valid (decide (toNatList data b < N))) = toNatList data b :=
    sf_W5 hvd
  have hw1 : toNatList work (Function.update b valid (decide (toNatList data b < N))) = toNatList work b :=
    sf_W5 hvw
  have htof : ∀ bF : ModelBasis, run [QOp.tof valid greater flag] bF =
      Function.update bF flag (xor (bF flag) (bF valid && bF greater)) := by
    intro bF
    have : ¬ (valid = greater ∨ valid = flag ∨ greater = flag) := by
      rintro (h | h | h)
      · exact hvg h
      · exact hfv h.symm
      · exact hfg h.symm
    simp [run, QOp.apply, this]
  rw [htof, (Fr_inv hFf).2, run_inv_run, (Fr_inv hFvr).2, run_inv_run]
  unfold step4Spec
  rw [hb1]
  congr 1
  rw [hFf.1, hFv.1]
  simp only [Function.update_self, Function.update_of_ne hfv]
  have hw : toNatList work b < 2 ^ work.length := toNatList_lt _ _
  have hiff := sf_quotientIdentity_corrected N (toNatList data b) (toNatList work b) work.length hN0 hw
  by_cases hDN : toNatList data b < N
  · have hfin := hF ▸ sf_inv_final hGe hOff hMcx hL
      (Function.update b valid (decide (toNatList data b < N))) (by rw [hD1]; exact hDN)
      (fun q hq => by rw [Function.update_of_ne (by rintro rfl; exact hvi hq)]; exact hidx q hq)
      (by rw [Function.update_of_ne hvg.symm]; exact hg)
    rw [hD1, hw1] at hfin
    rw [hfin]
    simp only [hDN, decide_true, Bool.true_and]
    congr 1
    exact decide_eq_decide.mpr (by simpa [hDN] using hiff)
  · have : ¬ (toNatList data b * 2 ^ work.length < N * toNatList work b) := fun h => hDN (hiff.mpr h).1
    simp [hDN, this]

end Shor.AF.Quotient.PQ2

namespace Shor.AF.Quotient

/-- `lem:qid` (P-Q2), the fixed statement. -/
theorem quotientIdentityStmt : QuotientIdentityStmt :=
  fun N D w m hN hw => PQ2.sf_quotientIdentity_corrected N D w m hN hw

/-- `thm:step3` (P-Q2), conditional form as the run proved it. -/
theorem step3Stmt_of : LowStmt → McxStmt → CarryStmt → GeConstStmt → TakahashiStmt → IncrementStmt → OffsetStmt →
    Step3Stmt := PQ2.step3Stmt_of

/-- `thm:step4` (P-Q2), conditional form as the run proved it. -/
theorem step4Stmt_of : LowStmt → McxStmt → CarryStmt → GeConstStmt → TakahashiStmt → IncrementStmt → OffsetStmt →
    Step4Stmt := PQ2.step4Stmt_of

/-- `thm:step3` (P-Q2), closed with P-Q1a and P-Q1b. -/
theorem step3Stmt : Step3Stmt :=
  PQ2.step3Stmt_of lowStmt mcxStmt carryStmt geConstStmt takahashiStmt incrementStmt offsetStmt

/-- `thm:step4` (P-Q2), closed with P-Q1a and P-Q1b. -/
theorem step4Stmt : Step4Stmt :=
  PQ2.step4Stmt_of lowStmt mcxStmt carryStmt geConstStmt takahashiStmt incrementStmt offsetStmt

/-- `lem:nv` (P-Q2). -/
theorem pQ2_nonvacuous : Step4Layout 5 (List.range 4) [4, 5, 6, 7] 8 9 10 [11, 12, 13] := PQ2.step4Layout_nonvac

end Shor.AF.Quotient
