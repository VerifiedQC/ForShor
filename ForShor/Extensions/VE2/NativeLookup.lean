import ForShor.Extensions.VE2.LoweredLookup
import ForShor.Extensions.VE2.Proofs.QROAM
import ForShor.Extensions.VE2.LoweredPure

set_option warningAsError true

/-!
# Native unary lookup, swap network and QROAM ket laws (VE-Q1a)

Adapted from `sf_runs/VE-Q1a/run1/lean/Final.lean`. The evolution relation tracks
coherent evaluation and the preconditions of AND adjoints.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

section Sk
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- Evolution relation on bases (N1). -/
def sf_Ev (p : NProg) (s s' : qs.Basis) : Prop :=
  LowerGateClass.evalL (NProg.coh p) (qs.ket s) = qs.ket s' ∧ AndOK p (qs.ket s)

/-- MSB-first value of a list of selection qubits (N4). -/
def sf_selVal : List ℕ → qs.Basis → ℕ
  | [], _ => 0
  | q :: l, b => (if RegEncoding.bit q b then 1 else 0) * 2 ^ l.length + sf_selVal l b

-- N1
theorem sf_AndOK_append (p q : NProg) (φ : qs.State) :
    AndOK (p ++ q) φ ↔ AndOK p φ ∧ AndOK q (LowerGateClass.evalL (NProg.coh p) φ) := by
  induction p generalizing φ with
  | nil => simp [AndOK, NProg.coh, LowerGateClass.evalL_id]
  | cons o p ih =>
    show (_ ∧ AndOK (p ++ q) _) ↔ (_ ∧ AndOK p _) ∧ AndOK q (LowerGateClass.evalL (o.coh ;; NProg.coh p) φ)
    rw [ih, LowerGateClass.evalL_seq]
    tauto

theorem sf_Ev_nil (s : qs.Basis) : sf_Ev [] s s :=
  ⟨by simp [NProg.coh, LowerGateClass.evalL_id], trivial⟩

theorem sf_Ev_append {p q : NProg} {s s' s'' : qs.Basis} :
    sf_Ev p s s' → sf_Ev q s' s'' → sf_Ev (p ++ q) s s'' := by
  have sf_coh_append (p q : NProg) (φ : qs.State) :
      LowerGateClass.evalL (NProg.coh (p ++ q)) φ =
        LowerGateClass.evalL (NProg.coh q) (LowerGateClass.evalL (NProg.coh p) φ) := by
    induction p generalizing φ with
    | nil => simp [NProg.coh, LowerGateClass.evalL_id]
    | cons o p ih =>
      show LowerGateClass.evalL (o.coh ;; NProg.coh (p ++ q)) φ = _
      rw [LowerGateClass.evalL_seq, ih]
      show _ = LowerGateClass.evalL (NProg.coh q) (LowerGateClass.evalL (o.coh ;; NProg.coh p) φ)
      rw [LowerGateClass.evalL_seq]
  rintro ⟨h1, a1⟩ ⟨h2, a2⟩
  refine ⟨?_, (sf_AndOK_append _ _ _).2 ⟨a1, ?_⟩⟩
  · rw [sf_coh_append, h1, h2]
  · rw [h1]; exact a2

theorem sf_Ev_x (q : ℕ) (s : qs.Basis) : sf_Ev [NOp.x q] s (flipB q s) := by
  refine ⟨?_, ?_⟩
  · show LowerGateClass.evalL (NOp.coh (NOp.x q) ;; LowGate.id) _ = _
    rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_id]
    exact evalL_X_flip q s
  · exact ⟨trivial, trivial⟩

theorem sf_Ev_cx (c t : ℕ) (_h : c ≠ t) (s : qs.Basis) : sf_Ev [NOp.cx c t] s (cnotBasis c t s) := by
  refine ⟨?_, ?_⟩
  · show LowerGateClass.evalL (NOp.coh (NOp.cx c t) ;; LowGate.id) _ = _
    rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_id]
    exact LowerGateClass.evalL_CNOT_ket c t s
  · exact ⟨trivial, trivial⟩

theorem sf_Ev_and (c₁ c₂ t : ℕ) (v₁ v₂ : Bool) (h12 : c₁ ≠ c₂) (h1 : c₁ ≠ t) (h2 : c₂ ≠ t) (s : qs.Basis) :
    sf_Ev [NOp.and c₁ c₂ t v₁ v₂] s (andB c₁ c₂ t v₁ v₂ s) := by
  refine ⟨?_, ?_⟩
  · show LowerGateClass.evalL (NOp.coh (NOp.and c₁ c₂ t v₁ v₂) ;; LowGate.id) _ = _
    rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_id]
    exact evalL_andL_ket h12 h1 h2 v₁ v₂ s
  · exact ⟨trivial, trivial⟩

theorem sf_Ev_andAdj (c₁ c₂ t : ℕ) (v₁ v₂ : Bool) (h12 : c₁ ≠ c₂) (h1 : c₁ ≠ t) (h2 : c₂ ≠ t) (s : qs.Basis)
    (hold : AndHolds (qs := qs) c₁ c₂ t v₁ v₂ s) :
    sf_Ev [NOp.andAdj c₁ c₂ t v₁ v₂] s (andB c₁ c₂ t v₁ v₂ s) := by
  refine ⟨?_, ?_⟩
  · show LowerGateClass.evalL (NOp.coh (NOp.andAdj c₁ c₂ t v₁ v₂) ;; LowGate.id) _ = _
    rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_id]
    exact evalL_andL_ket h12 h1 h2 v₁ v₂ s
  · exact ⟨⟨h12, h1, h2, CleanClosure.ket s hold⟩, trivial⟩

theorem sf_Ev_flatMap_foldl {ι : Type} (l : List ι) (P : ι → NProg) (φ : ι → qs.Basis → qs.Basis)
    (inv : qs.Basis → Prop) (s : qs.Basis)
    (h : ∀ x ∈ l, ∀ s, inv s → sf_Ev (P x) s (φ x s) ∧ inv (φ x s)) (hs : inv s) :
    sf_Ev (l.flatMap P) s (l.foldl (fun s x => φ x s) s) := by
  induction l generalizing s with
  | nil => exact sf_Ev_nil s
  | cons x l ih =>
    rw [List.flatMap_cons, List.foldl_cons]
    have hx := h x (by simp) s hs
    exact sf_Ev_append hx.1 (ih (φ x s) (fun y hy => h y (by simp [hy])) hx.2)

-- N2
theorem sf_bit_andB (c₁ c₂ t : ℕ) (v₁ v₂ : Bool) (p : ℕ) (s : qs.Basis) :
    RegEncoding.bit p (andB c₁ c₂ t v₁ v₂ s) =
      if p = t then xor (RegEncoding.bit t s)
        (decide (RegEncoding.bit c₁ s = v₁) && decide (RegEncoding.bit c₂ s = v₂))
      else RegEncoding.bit p s := by
  unfold andB
  by_cases hc : ((RegEncoding.bit c₁ s == v₁) && (RegEncoding.bit c₂ s == v₂)) = true
  · have hc' : (decide (RegEncoding.bit c₁ s = v₁) && decide (RegEncoding.bit c₂ s = v₂)) = true := by
      simpa using hc
    rw [ite_eq_left hc, hc', bit_flipB]
    by_cases hp : p = t <;> simp [hp]
  · have hc' : (decide (RegEncoding.bit c₁ s = v₁) && decide (RegEncoding.bit c₂ s = v₂)) = false := by
      simpa using hc
    rw [ite_eq_right hc, hc']
    by_cases hp : p = t <;> simp [hp]

omit [LowerGateClass qs] in
theorem sf_bit_cnotBasis' (c t : ℕ) (h : c ≠ t) (p : ℕ) (s : qs.Basis) :
    RegEncoding.bit p (cnotBasis c t s) =
      if p = t then xor (RegEncoding.bit t s) (RegEncoding.bit c s) else RegEncoding.bit p s := by
  exact Shor.VE2.QROAM.sf_bit_cnotBasis h p s

-- N3
theorem sf_fanout_ev (L : Reg) (T : ℕ → ℕ) (l ctl : ℕ) (s : qs.Basis)
    (hc : ctl ∉ L.qubits) (hT : T l < ASize L) :
    sf_Ev (fanout L T l ctl) s (if RegEncoding.bit ctl s then Lookup.xorWrite L (T l) s else s) := by
  have hev : ∀ (f : ℕ → ℕ) (ts : List ℕ), (∀ t ∈ ts, ctl ≠ f t) → ∀ s : qs.Basis,
      sf_Ev (ts.map fun t => NOp.cx ctl (f t)) s (ts.foldl (fun s t => cnotBasis ctl (f t) s) s) := by
    intro f ts
    induction ts with
    | nil => intro _ s; exact sf_Ev_nil s
    | cons t ts ih =>
      intro h s
      exact sf_Ev_append (sf_Ev_cx ctl (f t) (h t (by simp)) s) (ih (fun x hx => h x (by simp [hx])) _)
  have hbit : ∀ (f : ℕ → ℕ) (ts : List ℕ), (∀ t ∈ ts, ctl ≠ f t) → (ts.map f).Nodup → ∀ (s : qs.Basis) (p : ℕ),
      RegEncoding.bit p (ts.foldl (fun s t => cnotBasis ctl (f t) s) s) =
        if p ∈ ts.map f then xor (RegEncoding.bit p s) (RegEncoding.bit ctl s) else RegEncoding.bit p s := by
    intro f ts
    induction ts with
    | nil => intro _ _ s p; simp
    | cons t ts ih =>
      intro h hnd s p
      have hct := h t (by simp)
      rw [List.map_cons, List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      rw [ih (fun x hx => h x (by simp [hx])) hnd.2, sf_bit_cnotBasis' _ _ hct, sf_bit_cnotBasis' _ _ hct]
      by_cases hp : p = f t
      · subst hp
        simp [hnd.1]
      · simp [hp, hct]
  have hct : ∀ t ∈ (List.range L.width).filter (fun t => (T l).testBit t), ctl ≠ Lookup.qAt L t := by
    intro t ht h
    simp only [List.mem_filter, List.mem_range] at ht
    exact hc (h ▸ Lookup.qAt_mem L ht.1)
  have hnd : (((List.range L.width).filter (fun t => (T l).testBit t)).map (Lookup.qAt L)).Nodup :=
    Lookup.xorTargets_nodup L (T l)
  have key := hev (Lookup.qAt L) _ hct s
  have hb := hbit (Lookup.qAt L) _ hct hnd
  show sf_Ev _ s _
  by_cases hcs : RegEncoding.bit ctl s = true
  · rw [ite_eq_left hcs]
    refine Eq.mpr (congrArg (sf_Ev _ s) ?_) key
    apply RegEncoding.basis_ext
    intro p
    rw [hb]
    by_cases hpL : p ∈ L.qubits
    · obtain ⟨i, hi, rfl⟩ : ∃ i, i < L.width ∧ Lookup.qAt L i = p := by
        obtain ⟨i, hi, e⟩ := List.getElem_of_mem hpL
        exact ⟨i, hi, by simp [Lookup.qAt, List.getElem?_eq_getElem hi, e]⟩
      rw [Lookup.bit_xorWrite_in L hT s hi]
      have : Lookup.qAt L i ∈ ((List.range L.width).filter (fun t => (T l).testBit t)).map (Lookup.qAt L) ↔
          (T l).testBit i = true := by
        have := Lookup.mem_xorTargets L (T l) (p := Lookup.qAt L i)
        unfold Lookup.xorTargets at this
        rw [this]
        constructor
        · rintro ⟨j, hj, hb, e⟩
          rw [Lookup.qAt_inj L hi hj e.symm]; exact hb
        · intro h; exact ⟨i, hi, h, rfl⟩
      by_cases h : (T l).testBit i = true
      · simp [this.2 h, h, hcs]
      · simp at h; simp [h, this]
    · have : p ∉ ((List.range L.width).filter (fun t => (T l).testBit t)).map (Lookup.qAt L) := fun h =>
        hpL (Lookup.xorTargets_sub L (T l) h)
      rw [Lookup.bit_xorWrite_out L _ s hpL, ite_eq_right this]
  · rw [ite_eq_right hcs]
    refine Eq.mpr (congrArg (sf_Ev _ s) ?_) key
    apply RegEncoding.basis_ext
    intro p
    rw [hb]
    simp at hcs
    split_ifs <;> simp [hcs]

-- N4
section
omit [LowerGateClass qs]

theorem sf_selVal_lt (l : List ℕ) (b : qs.Basis) : sf_selVal l b < 2 ^ l.length := by
  induction l with
  | nil => simp [sf_selVal]
  | cons q l ih =>
    simp only [sf_selVal, List.length_cons, pow_succ]
    have := ih
    split_ifs <;> omega

theorem sf_selVal_testBit (l : List ℕ) (b : qs.Basis) (i : ℕ) (hi : i < l.length) :
    (sf_selVal l b).testBit i = RegEncoding.bit (l.reverse.getD i 0) b := by
  induction l generalizing i with
  | nil => simp at hi
  | cons q l ih =>
    simp only [sf_selVal, List.reverse_cons]
    have hlt := sf_selVal_lt l b
    rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlt]
    by_cases h : i < l.length
    · rw [ite_eq_left h, ih i h, List.getD_append _ _ _ _ (by simpa using h)]
    · have : i = l.length := by simp at hi; omega
      subst this
      rw [ite_eq_right (by omega), Nat.sub_self, List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_reverse, Nat.sub_self]
      cases hb : RegEncoding.bit q b <;> simp [hb]

theorem sf_selVal_reg (A : Reg) (b : qs.Basis) : sf_selVal A.qubits.reverse b = RegEncoding.toNat A b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < A.width
  · rw [sf_selVal_testBit _ _ _ (by simpa [Reg.width] using hi), List.reverse_reverse,
      ← W1.Lookup.bit_qAt A b hi]
    rfl
  · have l1 := sf_selVal_lt A.qubits.reverse b
    have l2 := RegEncoding.toNat_lt_ASize A b
    simp only [List.length_reverse] at l1
    have e1 : A.qubits.length = A.width := rfl
    have e2 : ASize A = 2 ^ A.width := rfl
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le l1 (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (e2 ▸ l2) (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem sf_selVal_congr (l : List ℕ) (s s' : qs.Basis) (h : ∀ q ∈ l, RegEncoding.bit q s' = RegEncoding.bit q s) :
    sf_selVal l s' = sf_selVal l s := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [sf_selVal]
    rw [h q (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem sf_bits_of_toNat_zero (anc : Reg) (b : qs.Basis) (h : RegEncoding.toNat anc b = 0) :
    ∀ q ∈ anc.qubits, RegEncoding.bit q b = false := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := W1.Lookup.mem_iff_qAt anc |>.1 hq
  rw [W1.Lookup.bit_qAt anc b hi, h]; simp

-- N5
theorem sf_xw_bit (L : Reg) {p : ℕ} (hp : p ∈ L.qubits) :
    ∃ i < L.width, p = Lookup.qAt L i ∧ ∀ m, m < ASize L → ∀ u : qs.Basis,
      RegEncoding.bit p (Lookup.xorWrite L m u) = xor (RegEncoding.bit p u) (m.testBit i) := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
  have hq : Lookup.qAt L i = p := by simp [Lookup.qAt, List.getElem?_eq_getElem hi, e]
  refine ⟨i, hi, hq.symm, fun m hm u => ?_⟩
  subst hq
  exact Lookup.bit_xorWrite_in L hm u hi

theorem sf_ite_xw_out (L : Reg) (m : ℕ) (c : Bool) (u : qs.Basis) {p : ℕ} (hp : p ∉ L.qubits) :
    RegEncoding.bit p (if c then Lookup.xorWrite L m u else u) = RegEncoding.bit p u := by
  cases c <;> simp [Lookup.bit_xorWrite_out L m u hp]

end

theorem sf_segtree_ev (L : Reg) (T : ℕ → ℕ) (sel anc : List ℕ) (ctl l : ℕ) (s : qs.Basis)
    (hlen : sel.length = anc.length) (hnd : (ctl :: sel ++ anc).Nodup)
    (hL : ∀ q ∈ ctl :: sel ++ anc, q ∉ L.qubits)
    (hT : ∀ x < 2 ^ sel.length, T (l + x) < ASize L)
    (hanc : ∀ q ∈ anc, RegEncoding.bit q s = false) :
    sf_Ev (segtree (fanout L T) ctl sel anc l) s
      (if RegEncoding.bit ctl s then Lookup.xorWrite L (T (l + sf_selVal sel s)) s else s) := by
  induction sel generalizing ctl anc l s with
  | nil =>
    have : anc = [] := List.length_eq_zero_iff.1 hlen.symm
    subst this
    simp only [segtree, sf_selVal, Nat.add_zero]
    exact sf_fanout_ev L T l ctl s (hL ctl (by simp)) (by simpa using hT 0 (by simp))
  | cons sq sel' ih =>
    cases anc with
    | nil => simp at hlen
    | cons a anc' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [segtree]
      have hnd' := hnd
      simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or,
        List.nodup_append] at hnd'
      obtain ⟨⟨hcsq, hcsel, hca, hcanc⟩, ⟨hsqsel, hsqa, hsqanc⟩, hseln, ⟨haanc, hancn⟩, hdisj⟩ := hnd'
      have hasel : a ∉ sel' := fun h => hdisj a h a (Or.inl rfl) rfl
      have hLc : ctl ∉ L.qubits := hL ctl (by simp)
      have hLsq : sq ∉ L.qubits := hL sq (by simp)
      have hLa : a ∉ L.qubits := hL a (by simp)
      have hLsel : ∀ q ∈ sel', q ∉ L.qubits := fun q hq => hL q (by simp [hq])
      have hLanc : ∀ q ∈ anc', q ∉ L.qubits := fun q hq => hL q (by simp [hq])
      have hnd1 : (a :: sel' ++ anc').Nodup := by
        simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or, List.nodup_append]
        refine ⟨⟨hasel, haanc⟩, hseln, hancn, ?_⟩
        intro x hx y hy hxy
        exact hdisj x hx y (Or.inr hy) hxy
      have hL1 : ∀ q ∈ a :: sel' ++ anc', q ∉ L.qubits := by
        intro q hq
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hq
        rcases hq with rfl | hq | hq
        · exact hLa
        · exact hLsel q hq
        · exact hLanc q hq
      have hTm : ∀ x < 2 ^ sel'.length, ∀ o, o = 0 ∨ o = 2 ^ sel'.length → T (l + o + x) < ASize L := by
        intro x hx o ho
        have h := hT (o + x) (by
          rw [List.length_cons, pow_succ]
          rcases ho with rfl | rfl <;> omega)
        rwa [← add_assoc] at h
      have hbita : RegEncoding.bit a s = false := hanc a (by simp)
      set S := RegEncoding.bit ctl s with hS
      set Q := RegEncoding.bit sq s with hQ
      -- step 1
      set s1 := andB ctl sq a true false s with hs1
      have hb1 : ∀ p, RegEncoding.bit p s1 =
          if p = a then xor (RegEncoding.bit a s) (decide (S = true) && decide (Q = false)) else RegEncoding.bit p s := by
        intro p; rw [hs1, sf_bit_andB]
      have hb1ne : ∀ p, p ≠ a → RegEncoding.bit p s1 = RegEncoding.bit p s := fun p hp => by rw [hb1, ite_eq_right hp]
      have hb1a : RegEncoding.bit a s1 = (decide (S = true) && decide (Q = false)) := by
        rw [hb1, ite_eq_left rfl, hbita]; simp
      have hEv1 : sf_Ev [NOp.and ctl sq a true false] s s1 :=
        sf_Ev_and ctl sq a true false hcsq hca hsqa s
      have hselv1 : sf_selVal sel' s1 = sf_selVal sel' s :=
        sf_selVal_congr _ _ _ (fun q hq => hb1ne q (fun h => hasel (h ▸ hq)))
      -- step 2
      have hanc1 : ∀ q ∈ anc', RegEncoding.bit q s1 = false := fun q hq => by
        rw [hb1ne q (fun h => haanc (h ▸ hq))]; exact hanc q (by simp [hq])
      have ih1 := ih anc' a l s1 hlen hnd1 hL1 (fun x hx => by simpa using hTm x hx 0 (Or.inl rfl)) hanc1
      rw [hselv1] at ih1
      set s2 := (if RegEncoding.bit a s1 then Lookup.xorWrite L (T (l + sf_selVal sel' s)) s1 else s1) with hs2
      have hb2 : ∀ p, p ∉ L.qubits → RegEncoding.bit p s2 = RegEncoding.bit p s1 := fun p hp =>
        sf_ite_xw_out L _ _ _ hp
      -- step 3
      set s3 := cnotBasis ctl a s2 with hs3
      have hEv3 : sf_Ev [NOp.cx ctl a] s2 s3 := sf_Ev_cx ctl a hca s2
      have hb3 : ∀ p, RegEncoding.bit p s3 =
          if p = a then xor (RegEncoding.bit a s2) (RegEncoding.bit ctl s2) else RegEncoding.bit p s2 := fun p =>
        sf_bit_cnotBasis' ctl a hca p s2
      have hb3ne : ∀ p, p ≠ a → RegEncoding.bit p s3 = RegEncoding.bit p s2 := fun p hp => by rw [hb3, ite_eq_right hp]
      have hselv3 : sf_selVal sel' s3 = sf_selVal sel' s :=
        sf_selVal_congr _ _ _ (fun q hq => by
          rw [hb3ne q (fun h => hasel (h ▸ hq)), hb2 q (hLsel q hq), hb1ne q (fun h => hasel (h ▸ hq))])
      have hanc3 : ∀ q ∈ anc', RegEncoding.bit q s3 = false := fun q hq => by
        rw [hb3ne q (fun h => haanc (h ▸ hq)), hb2 q (hLanc q hq)]; exact hanc1 q hq
      have ih2 := ih anc' a (l + 2 ^ sel'.length) s3 hlen hnd1 hL1
        (fun x hx => by simpa using hTm x hx (2 ^ sel'.length) (Or.inr rfl)) hanc3
      rw [hselv3] at ih2
      set s4 := (if RegEncoding.bit a s3 then Lookup.xorWrite L (T (l + 2 ^ sel'.length + sf_selVal sel' s)) s3 else s3) with hs4
      have hb4 : ∀ p, p ∉ L.qubits → RegEncoding.bit p s4 = RegEncoding.bit p s3 := fun p hp =>
        sf_ite_xw_out L _ _ _ hp
      have hbc2 : RegEncoding.bit ctl s2 = S := by rw [hb2 _ hLc, hb1ne _ hca]
      have hba3 : RegEncoding.bit a s3 = (decide (S = true) && decide (Q = true)) := by
        rw [hb3, ite_eq_left rfl, hb2 _ hLa, hb1a, hb2 _ hLc, hb1ne _ hca]
        cases hS' : S <;> cases Q <;> simp [← hS, hS']
      have hbc4 : RegEncoding.bit ctl s4 = S := by rw [hb4 _ hLc, hb3ne _ hca, hb2 _ hLc, hb1ne _ hca]
      have hbq4 : RegEncoding.bit sq s4 = Q := by
        rw [hb4 _ hLsq, hb3ne _ hsqa, hb2 _ hLsq, hb1ne _ hsqa]
      have hba4 : RegEncoding.bit a s4 = (decide (S = true) && decide (Q = true)) := by
        rw [hb4 _ hLa, hba3]
      have hEv5 : sf_Ev [NOp.andAdj ctl sq a true true] s4 (andB ctl sq a true true s4) :=
        sf_Ev_andAdj ctl sq a true true hcsq hca hsqa s4 (by
          unfold AndHolds
          simp [hba4, hbc4, hbq4])
      have hEv := sf_Ev_append (sf_Ev_append (sf_Ev_append (sf_Ev_append hEv1 ih1) hEv3) ih2) hEv5
      refine Eq.mpr (congrArg (sf_Ev _ s) ?_) hEv
      apply RegEncoding.basis_ext
      intro p
      have hsv : sf_selVal (sq :: sel') s = (if Q = true then 1 else 0) * 2 ^ sel'.length + sf_selVal sel' s := rfl
      have hm0 : T (l + sf_selVal sel' s) < ASize L := by
        simpa using hTm _ (sf_selVal_lt sel' s) 0 (Or.inl rfl)
      have hm1 : T (l + 2 ^ sel'.length + sf_selVal sel' s) < ASize L :=
        hTm _ (sf_selVal_lt sel' s) _ (Or.inr rfl)
      rw [sf_bit_andB, hbc4, hbq4]
      by_cases hpa : p = a
      · subst hpa
        rw [ite_eq_left rfl, hba4, sf_ite_xw_out L _ _ _ hLa]
        rw [hbita]
        cases S <;> cases Q <;> simp
      rw [ite_eq_right hpa]
      have e43 : RegEncoding.bit p s3 = RegEncoding.bit p s2 := hb3ne p hpa
      have e21 : ∀ _ : p ∉ L.qubits, RegEncoding.bit p s2 = RegEncoding.bit p s := fun hp => by
        rw [hb2 p hp, hb1ne p hpa]
      by_cases hpL : p ∈ L.qubits
      · obtain ⟨i, hi, hpq, hXW⟩ := sf_xw_bit (qs := qs) L hpL
        have e1 : RegEncoding.bit p s1 = RegEncoding.bit p s := hb1ne p hpa
        have e2 : RegEncoding.bit p s2 = if RegEncoding.bit a s1 = true then
            xor (RegEncoding.bit p s) ((T (l + sf_selVal sel' s)).testBit i) else RegEncoding.bit p s := by
          rw [hs2]
          by_cases h : RegEncoding.bit a s1 = true
          · rw [ite_eq_left h, ite_eq_left h, hXW _ hm0, e1]
          · rw [ite_eq_right h, ite_eq_right h, e1]
        have e4 : RegEncoding.bit p s4 = if RegEncoding.bit a s3 = true then
            xor (RegEncoding.bit p s3) ((T (l + 2 ^ sel'.length + sf_selVal sel' s)).testBit i) else RegEncoding.bit p s3 := by
          rw [hs4]
          by_cases h : RegEncoding.bit a s3 = true
          · rw [ite_eq_left h, ite_eq_left h, hXW _ hm1]
          · rw [ite_eq_right h, ite_eq_right h]
        rw [e4, e43, e2, hb1a, hba3]
        have hmT : T (l + sf_selVal (sq :: sel') s) < ASize L := by
          exact hT _ (sf_selVal_lt (sq :: sel') s)
        by_cases hSb : S = true
        · rw [ite_eq_left hSb, hXW _ hmT, hsv]
          cases Q <;> simp [hSb, Nat.add_assoc]
        · rw [ite_eq_right hSb]
          simp at hSb
          simp [hSb]
      · rw [hb4 p hpL, e43, e21 hpL, sf_ite_xw_out L _ _ _ hpL]

-- N6
omit [LowerGateClass qs] in
theorem sf_xw_congr (L : Reg) {m : ℕ} (hm : m < ASize L) (u u' : qs.Basis) (p : ℕ)
    (h : RegEncoding.bit p u = RegEncoding.bit p u') :
    RegEncoding.bit p (Lookup.xorWrite L m u) = RegEncoding.bit p (Lookup.xorWrite L m u') := by
  by_cases hp : p ∈ L.qubits
  · obtain ⟨i, hi, hpq, hXW⟩ := sf_xw_bit (qs := qs) L hp
    rw [hXW _ hm, hXW _ hm, h]
  · rw [Lookup.bit_xorWrite_out L _ _ hp, Lookup.bit_xorWrite_out L _ _ hp, h]

theorem sf_unaryIter_ev (L : Reg) (T : ℕ → ℕ) (s₀ : ℕ) (sel anc : List ℕ) (s : qs.Basis)
    (hlen : sel.length = anc.length) (hnd : (s₀ :: sel ++ anc).Nodup)
    (hL : ∀ q ∈ s₀ :: sel ++ anc, q ∉ L.qubits)
    (hT : ∀ x < 2 ^ (sel.length + 1), T x < ASize L)
    (hanc : ∀ q ∈ anc, RegEncoding.bit q s = false) :
    sf_Ev (unaryIter (fanout L T) (s₀ :: sel) anc) s
      (Lookup.xorWrite L (T (sf_selVal (s₀ :: sel) s)) s) := by
  simp only [unaryIter]
  have hnd' := hnd
  simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at hnd'
  obtain ⟨⟨hsel, hanc0⟩, -⟩ := hnd'
  have hL0 : s₀ ∉ L.qubits := hL s₀ (by simp)
  have hLsel : ∀ q ∈ sel, q ∉ L.qubits := fun q hq => hL q (by simp [hq])
  have hv : ∀ u : qs.Basis, (∀ q ∈ sel, RegEncoding.bit q u = RegEncoding.bit q s) →
      sf_selVal sel u = sf_selVal sel s := fun u h => sf_selVal_congr _ _ _ h
  have hm0 : ∀ x < 2 ^ sel.length, T (0 + x) < ASize L := fun x hx => by
    simpa using hT x (by rw [pow_succ]; omega)
  have hm1 : ∀ x < 2 ^ sel.length, T (2 ^ sel.length + x) < ASize L := fun x hx =>
    hT _ (by rw [pow_succ]; omega)
  have hsv := sf_selVal_lt sel s
  set B := RegEncoding.bit s₀ s with hBdef
  have hsv' : sf_selVal (s₀ :: sel) s = (if B = true then 1 else 0) * 2 ^ sel.length + sf_selVal sel s := rfl
  set s1 := flipB s₀ s with hs1
  have hb1 : ∀ p, p ≠ s₀ → RegEncoding.bit p s1 = RegEncoding.bit p s := fun p hp => bit_flipB_ne hp s
  have hb1s : RegEncoding.bit s₀ s1 = !B := bit_flipB_self s₀ s
  have hEv1 : sf_Ev [NOp.x s₀] s s1 := sf_Ev_x s₀ s
  have ih1 := sf_segtree_ev L T sel anc s₀ 0 s1 hlen hnd hL hm0
    (fun q hq => by rw [hb1 q (fun h => hanc0 (h ▸ hq))]; exact hanc q hq)
  rw [hv s1 (fun q hq => hb1 q (fun h => hsel (h ▸ hq)))] at ih1
  set u1 := (if RegEncoding.bit s₀ s1 then Lookup.xorWrite L (T (0 + sf_selVal sel s)) s1 else s1) with hu1
  have hbu1 : ∀ p, p ∉ L.qubits → RegEncoding.bit p u1 = RegEncoding.bit p s1 := fun p hp =>
    sf_ite_xw_out L _ _ _ hp
  set u2 := flipB s₀ u1 with hu2
  have hEv3 : sf_Ev [NOp.x s₀] u1 u2 := sf_Ev_x s₀ u1
  have hb2 : ∀ p, p ≠ s₀ → RegEncoding.bit p u2 = RegEncoding.bit p u1 := fun p hp => bit_flipB_ne hp u1
  have hb2s : RegEncoding.bit s₀ u2 = !(RegEncoding.bit s₀ s1) := by
    rw [hu2, bit_flipB_self, hbu1 _ hL0]
  have ih2 := sf_segtree_ev L T sel anc s₀ (2 ^ sel.length) u2 hlen hnd hL hm1
    (fun q hq => by
      rw [hb2 q (fun h => hanc0 (h ▸ hq)), hbu1 q (hL q (by simp [hq])), hb1 q (fun h => hanc0 (h ▸ hq))]
      exact hanc q hq)
  rw [hv u2 (fun q hq => by
    rw [hb2 q (fun h => hsel (h ▸ hq)), hbu1 q (hLsel q hq), hb1 q (fun h => hsel (h ▸ hq))])] at ih2
  have hEv := sf_Ev_append (sf_Ev_append (sf_Ev_append hEv1 ih1) hEv3) ih2
  refine Eq.mpr (congrArg (sf_Ev _ s) ?_) hEv
  have hmT : T (sf_selVal (s₀ :: sel) s) < ASize L := hT _ (by
    have := sf_selVal_lt (s₀ :: sel) s; simpa using this)
  have hm0' : T (0 + sf_selVal sel s) < ASize L := hm0 _ hsv
  have hm1' : T (2 ^ sel.length + sf_selVal sel s) < ASize L := hm1 _ hsv
  apply RegEncoding.basis_ext
  intro p
  by_cases hp0 : p = s₀
  · subst hp0
    rw [Lookup.bit_xorWrite_out L _ _ hL0, sf_ite_xw_out L _ _ _ hL0, hb2s, hb1s]
    simp
    exact hBdef.symm
  · by_cases hBt : B = true
    · have h1 : RegEncoding.bit s₀ s1 = false := by rw [hb1s, hBt]; rfl
      have hu1' : u1 = s1 := by rw [hu1, h1]; simp
      have h2 : RegEncoding.bit s₀ u2 = true := by rw [hb2s, h1]; rfl
      have e : RegEncoding.bit p s = RegEncoding.bit p u2 := by
        rw [hb2 p hp0, hu1', hb1 p hp0]
      rw [h2, ite_eq_left rfl, hsv']
      simp only [hBt, ite_true, one_mul]
      exact sf_xw_congr L hm1' _ _ p e
    · have hBf : B = false := by simpa using hBt
      have h1 : RegEncoding.bit s₀ s1 = true := by rw [hb1s, hBf]; rfl
      have h2 : RegEncoding.bit s₀ u2 = false := by rw [hb2s, h1]; rfl
      have e : RegEncoding.bit p s = RegEncoding.bit p s1 := (hb1 p hp0).symm
      rw [h2, ite_eq_right (by simp), hsv']
      simp only [hBf, Bool.false_eq_true, ite_false, zero_mul, zero_add]
      rw [hb2 p hp0, hu1, h1, ite_eq_left rfl]
      have := sf_xw_congr L hm0' _ _ p e
      simpa only [zero_add] using this

-- N8
theorem sf_cswapN_ev (c a b t : ℕ) (hca : c ≠ a) (hcb : c ≠ b) (hct : c ≠ t) (hab : a ≠ b) (hat : a ≠ t)
    (hbt : b ≠ t) (s : qs.Basis) (ht : RegEncoding.bit t s = false) :
    sf_Ev (cswapN c a b t) s (QROAM.sf_fredB c a b s) ∧
      RegEncoding.bit t (QROAM.sf_fredB c a b s) = false := by
  have hfb : ∀ p, RegEncoding.bit p (QROAM.sf_fredB c a b s) =
      if p = a then (if RegEncoding.bit c s then RegEncoding.bit b s else RegEncoding.bit a s)
      else if p = b then (if RegEncoding.bit c s then RegEncoding.bit a s else RegEncoding.bit b s)
      else RegEncoding.bit p s := QROAM.sf_bit_fredB hca hcb hab s
  have hta : t ≠ a := Ne.symm hat
  have htb : t ≠ b := Ne.symm hbt
  set s1 := cnotBasis a b s with hs1
  set s2 := andB c b t true true s1 with hs2
  set s3 := cnotBasis t a s2 with hs3
  have b1 : ∀ p, RegEncoding.bit p s1 = if p = b then xor (RegEncoding.bit b s) (RegEncoding.bit a s)
      else RegEncoding.bit p s := fun p => sf_bit_cnotBasis' a b hab p s
  have b2 : ∀ p, RegEncoding.bit p s2 = if p = t then xor (RegEncoding.bit t s1)
        (decide (RegEncoding.bit c s1 = true) && decide (RegEncoding.bit b s1 = true))
      else RegEncoding.bit p s1 := fun p => sf_bit_andB c b t true true p s1
  have b3 : ∀ p, RegEncoding.bit p s3 = if p = a then xor (RegEncoding.bit a s2) (RegEncoding.bit t s2)
      else RegEncoding.bit p s2 := fun p => sf_bit_cnotBasis' t a hta p s2
  have hold : AndHolds (qs := qs) c b t true true s3 := by
    unfold AndHolds
    rw [b3 t, b3 c, b3 b, ite_eq_right hta, ite_eq_right hca, ite_eq_right (Ne.symm hab), b2 t, b2 c, b2 b]
    simp [hct, hcb, hbt, htb, b1, ht]
  have e1 := sf_Ev_cx a b hab s
  have e2 := sf_Ev_and c b t true true hcb hct hbt s1
  have e3 := sf_Ev_cx t a hta s2
  have e4 := sf_Ev_andAdj c b t true true hcb hct hbt s3 hold
  have e5 := sf_Ev_cx a b hab (andB c b t true true s3)
  have e := sf_Ev_append (sf_Ev_append (sf_Ev_append (sf_Ev_append e1 e2) e3) e4) e5
  have heq : cnotBasis a b (andB c b t true true s3) = QROAM.sf_fredB c a b s := by
    apply RegEncoding.basis_ext
    intro p
    rw [sf_bit_cnotBasis' a b hab, sf_bit_andB, hfb]
    by_cases hpa : p = a
    · simp [sf_bit_andB, hpa, hab, b3, b2, b1, hat, hcb, ht, htb]
      cases RegEncoding.bit c s <;> cases RegEncoding.bit b s <;> cases RegEncoding.bit a s <;> simp
    by_cases hpb : p = b
    · simp [sf_bit_andB, hpb, hab, b3, b2, b1, hat, hcb, hbt, ht, htb, Ne.symm hab]
      cases RegEncoding.bit c s <;> cases RegEncoding.bit b s <;> cases RegEncoding.bit a s <;> simp
    by_cases hpt : p = t
    · simp [sf_bit_andB, hpt, b3, b2, b1, hca, hcb, hct, hbt, ht, hta, htb, Ne.symm hab]
    · simp [sf_bit_andB, hpa, hpb, hpt, b3, b2, b1]
  refine ⟨?_, ?_⟩
  · have : cswapN c a b t = [NOp.cx a b] ++ [NOp.and c b t true true] ++ [NOp.cx t a] ++ [NOp.andAdj c b t true true] ++ [NOp.cx a b] := rfl
    rw [this, ← heq]; exact e
  · rw [hfb]; simp [hta, htb, ht]

-- N9
omit [RegEncoding qs.Basis] [LowerGateClass qs] in
theorem sf_foldl_inv {ι : Type} (l : List ι) (φ : ι → qs.Basis → qs.Basis) (inv : qs.Basis → Prop)
    (h : ∀ x ∈ l, ∀ s, inv s → inv (φ x s)) : ∀ s, inv s → inv (l.foldl (fun s x => φ x s) s) := by
  induction l with
  | nil => intro s hs; exact hs
  | cons x l ih =>
    intro s hs
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _ (h x (List.mem_cons_self) s hs)

theorem sf_swapNetN_ev (Alo bank : Reg) (W t : ℕ) (hd : Alo.qubits.Disjoint bank.qubits)
    (hA : t ∉ Alo.qubits) (hB : t ∉ bank.qubits) (hbw : bank.width = 2 ^ Alo.width * W)
    (s : qs.Basis) (ht : RegEncoding.bit t s = false) :
    sf_Ev (swapNetN Alo bank W t) s (QROAM.sf_netB Alo bank W s) := by
  have hbk : ∀ {i j : ℕ}, i < Alo.width → j < 2 ^ i → j + 2 ^ i < 2 ^ Alo.width := by
    intro i j hi hj
    have : 2 ^ (i + 1) ≤ 2 ^ Alo.width := Nat.pow_le_pow_right (by norm_num) hi
    rw [Nat.pow_succ] at this; omega
  have hj1 : ∀ {i j : ℕ}, i < Alo.width → j < 2 ^ i → j < 2 ^ Alo.width := by
    intro i j hi hj
    have := hbk hi hj; omega
  unfold swapNetN QROAM.sf_netB
  refine sf_Ev_flatMap_foldl (inv := fun s => RegEncoding.bit t s = false) _ _
    (fun i s => QROAM.sf_levelB Alo bank W i s) s ?_ ht
  intro i hi s hs
  have hi' : i < Alo.width := by simpa using hi
  have hc : Lookup.qAt Alo i ∈ Alo.qubits := Lookup.qAt_mem Alo hi'
  have hcb : Lookup.qAt Alo i ∉ bank.qubits := fun h => hd hc h
  have hct : Lookup.qAt Alo i ≠ t := fun h => hA (h ▸ hc)
  -- word-level
  have hword : ∀ j, j < 2 ^ i → ∀ s : qs.Basis, RegEncoding.bit t s = false →
      sf_Ev (cswapRegN (Lookup.qAt Alo i) (QROAM.word bank W j) (QROAM.word bank W (j + 2 ^ i)) t) s
        (QROAM.sf_cswapB (Lookup.qAt Alo i) (QROAM.word bank W j) (QROAM.word bank W (j + 2 ^ i)) s) ∧
      RegEncoding.bit t (QROAM.sf_cswapB (Lookup.qAt Alo i) (QROAM.word bank W j)
        (QROAM.word bank W (j + 2 ^ i)) s) = false := by
    intro j hj s hs
    have hK1 := hj1 hi' hj
    have hK2 := hbk hi' hj
    have hdis := QROAM.sf_word_disjoint bank W _ hbw hK1 hK2 (by omega)
    have hw1 := QROAM.sf_word_width bank W _ hbw hK1
    have hw2 := QROAM.sf_word_width bank W _ hbw hK2
    have hstep : ∀ x ∈ List.range (QROAM.word bank W j).width, ∀ s : qs.Basis,
        RegEncoding.bit t s = false →
        sf_Ev (cswapN (Lookup.qAt Alo i) (Lookup.qAt (QROAM.word bank W j) x)
          (Lookup.qAt (QROAM.word bank W (j + 2 ^ i)) x) t) s
          (QROAM.sf_fredB (Lookup.qAt Alo i) (Lookup.qAt (QROAM.word bank W j) x)
            (Lookup.qAt (QROAM.word bank W (j + 2 ^ i)) x) s) ∧
        RegEncoding.bit t (QROAM.sf_fredB (Lookup.qAt Alo i) (Lookup.qAt (QROAM.word bank W j) x)
            (Lookup.qAt (QROAM.word bank W (j + 2 ^ i)) x) s) = false := by
      intro x hx s hs
      have hx' : x < (QROAM.word bank W j).width := by simpa using hx
      have m1 := Lookup.qAt_mem _ hx'
      have m2 := Lookup.qAt_mem (QROAM.word bank W (j + 2 ^ i)) (hw2 ▸ hw1 ▸ hx')
      exact sf_cswapN_ev _ _ _ _
        (fun h => hcb (by rw [h]; exact QROAM.sf_word_mem bank W j m1))
        (fun h => hcb (by rw [h]; exact QROAM.sf_word_mem bank W _ m2)) hct
        (fun h => hdis m1 (by rw [h]; exact m2))
        (fun h => hB (by rw [← h]; exact QROAM.sf_word_mem bank W j m1))
        (fun h => hB (by rw [← h]; exact QROAM.sf_word_mem bank W _ m2)) s hs
    refine ⟨?_, ?_⟩
    · unfold cswapRegN QROAM.sf_cswapB
      exact sf_Ev_flatMap_foldl (inv := fun s => RegEncoding.bit t s = false) _ _
        (fun x s => QROAM.sf_fredB (Lookup.qAt Alo i) (Lookup.qAt (QROAM.word bank W j) x)
          (Lookup.qAt (QROAM.word bank W (j + 2 ^ i)) x) s) s hstep hs
    · unfold QROAM.sf_cswapB
      exact sf_foldl_inv _ (fun x s => QROAM.sf_fredB (Lookup.qAt Alo i) (Lookup.qAt (QROAM.word bank W j) x)
          (Lookup.qAt (QROAM.word bank W (j + 2 ^ i)) x) s) (fun s => RegEncoding.bit t s = false)
        (fun x hx s hs => (hstep x hx s hs).2) s hs
  refine ⟨?_, ?_⟩
  · unfold swapLevelN QROAM.sf_levelB
    exact sf_Ev_flatMap_foldl (inv := fun s => RegEncoding.bit t s = false) _ _
      (fun j s => QROAM.sf_cswapB (Lookup.qAt Alo i) (QROAM.word bank W j)
        (QROAM.word bank W (j + 2 ^ i)) s) s
      (fun j hj s hs => hword j (by simpa using hj) s hs) hs
  · unfold QROAM.sf_levelB
    exact sf_foldl_inv _ (fun j s => QROAM.sf_cswapB (Lookup.qAt Alo i) (QROAM.word bank W j)
        (QROAM.word bank W (j + 2 ^ i)) s) (fun s => RegEncoding.bit t s = false)
      (fun j hj s hs => (hword j (by simpa using hj) s hs).2) s hs

end Sk

variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]

-- N7
theorem sf_C1 : UnaryLookupKet qs := by
  intro A L anc T hAL hAanc hLanc hw hT b hanc
  have hApos : 0 < A.qubits.reverse.length := by
    simp only [List.length_reverse]; have : A.width = A.qubits.length := rfl
    omega
  obtain ⟨s0, sel, hAeq⟩ : ∃ s0 sel, A.qubits.reverse = s0 :: sel := by
    cases h : A.qubits.reverse with
    | nil => rw [h] at hApos; simp at hApos
    | cons x y => exact ⟨x, y, rfl⟩
  have hlen : sel.length = anc.qubits.length := by
    have h1 := congrArg List.length hAeq
    simp only [List.length_reverse, List.length_cons] at h1
    have : A.width = A.qubits.length := rfl
    have : anc.width = anc.qubits.length := rfl
    omega
  have hnd : (s0 :: sel ++ anc.qubits).Nodup := by
    rw [← hAeq, List.nodup_append]
    refine ⟨by simpa using A.nodup, anc.nodup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    exact hAanc (List.mem_reverse.1 hx) hy
  have hL : ∀ q ∈ s0 :: sel ++ anc.qubits, q ∉ L.qubits := by
    intro q hq hqL
    rw [← hAeq] at hq
    rcases List.mem_append.1 hq with h | h
    · exact hAL (List.mem_reverse.1 h) hqL
    · exact hLanc hqL h
  have hT' : ∀ x < 2 ^ (sel.length + 1), T x < ASize L := by
    intro x hx
    apply hT
    have h1 := congrArg List.length hAeq
    simp only [List.length_reverse, List.length_cons] at h1
    have : A.width = A.qubits.length := rfl
    rw [this, h1]; exact hx
  have hanc' := sf_bits_of_toNat_zero anc b hanc
  have hev := sf_unaryIter_ev L T s0 sel anc.qubits b hlen hnd hL hT' hanc'
  rw [hAeq, ← sf_selVal_reg A b, hAeq]
  exact hev

-- N10
theorem sf_C2 [GateSemanticsFacts qs] : SwapNetKet qs := by
  intro Alo bank W t hd hA hB hbw b ht
  have := sf_swapNetN_ev Alo bank W t hd hA hB hbw b ht
  rw [QROAM.sf_eval_swapNet_ket]
  exact this

-- N11
theorem sf_C3 : NativeLookupKet qs := by
  intro Ahi Alo bank anc W T hAA hAB hAanc hAloB hAloanc hBanc hbw hw hanc1 hT b hbank hanc
  open QROAM in
  have hlt : ∀ a, bankTable (2 ^ Alo.width) W T a < ASize bank := by
    intro a
    have h := sf_digit_lt W (fun j => T (a * 2 ^ Alo.width + j)) (2 ^ Alo.width) (fun j _ => hT _)
    simp only [ASize, regSize, hbw]
    exact h
  set s1 : qs.Basis := Lookup.xorWrite bank (QROAM.bankTable (2 ^ Alo.width) W T (RegEncoding.toNat Ahi b)) b
    with hs1
  have hsel : sf_Ev (selectN Ahi bank anc (2 ^ Alo.width) W T) b s1 := by
    have := sf_C1 qs Ahi bank anc (QROAM.bankTable (2 ^ Alo.width) W T) hAB hAanc hBanc hw
      (fun a _ => hlt a) b hanc
    exact this
  have hF : QROAM.sf_Frame bank b s1 := fun p hp => Lookup.bit_xorWrite_out bank _ b hp
  have hI : QROAM.sf_BankInv bank W (2 ^ Alo.width)
      (fun x => T (RegEncoding.toNat Ahi b * 2 ^ Alo.width + x)) s1 id := by
    intro j hj t ht
    have hjt : j * W + t < bank.width := by
      rw [hbw]
      have : (j + 1) * W ≤ 2 ^ Alo.width * W := Nat.mul_le_mul_right _ hj
      nlinarith
    have hx : ∀ j < 2 ^ Alo.width,
        (fun j => T (RegEncoding.toNat Ahi b * 2 ^ Alo.width + j)) j < 2 ^ W := fun j _ => hT _
    rw [Lookup.bit_qAt bank _ hjt, Lookup.toNat_xorWrite_of_zero bank (hlt _) hbank]
    unfold QROAM.bankTable
    exact QROAM.sf_digit_testBit W (fun j => T (RegEncoding.toNat Ahi b * 2 ^ Alo.width + j))
      (2 ^ Alo.width) hx j hj t ht
  have hwanc : 0 < anc.width := hanc1
  have htanc : Lookup.qAt anc 0 ∈ anc.qubits := Lookup.qAt_mem anc hwanc
  have htB : Lookup.qAt anc 0 ∉ bank.qubits := fun h => hBanc h htanc
  have htA : Lookup.qAt anc 0 ∉ Alo.qubits := fun h => hAloanc h htanc
  have ht0 : RegEncoding.bit (Lookup.qAt anc 0) s1 = false := by
    rw [hF _ htB, Lookup.bit_qAt anc b hwanc, hanc]; simp
  have hnet := sf_swapNetN_ev Alo bank W (Lookup.qAt anc 0) hAloB htA htB hbw s1 ht0
  have hEv := sf_Ev_append hsel hnet
  have hn := QROAM.sf_net Alo bank W hbw hAloB
    (fun x => T (RegEncoding.toNat Ahi b * 2 ^ Alo.width + x)) b s1 id hF hI
  have key : QROAM.sf_netB Alo bank W s1 = RegEncoding.writeNat bank
      (QROAM.qroamJunk Alo.width W T (RegEncoding.toNat Ahi b) (RegEncoding.toNat Alo b)) b := by
    have hx : ∀ j < 2 ^ Alo.width,
        (fun j => T (RegEncoding.toNat Ahi b * 2 ^ Alo.width +
          QROAM.permOf Alo.width (RegEncoding.toNat Alo b) j)) j < 2 ^ W := fun j _ => hT _
    have hJ : QROAM.qroamJunk Alo.width W T (RegEncoding.toNat Ahi b) (RegEncoding.toNat Alo b)
        < ASize bank := by
      have h := QROAM.sf_digit_lt W (fun j => T (RegEncoding.toNat Ahi b * 2 ^ Alo.width +
          QROAM.permOf Alo.width (RegEncoding.toNat Alo b) j)) (2 ^ Alo.width) hx
      simp only [ASize, regSize, hbw]
      exact h
    apply RegEncoding.basis_ext
    intro p
    by_cases hp : p ∈ bank.qubits
    · obtain ⟨j, hj, t, ht, rfl⟩ := (QROAM.sf_bank_mem_iff bank W (2 ^ Alo.width) hbw _).1 hp
      have hjt : j * W + t < bank.width := by
        rw [hbw]
        have : (j + 1) * W ≤ 2 ^ Alo.width * W := Nat.mul_le_mul_right _ hj
        nlinarith
      rw [hn.1 j hj t ht, Lookup.bit_qAt bank _ hjt,
        RegEncoding.toNat_writeNat_of_lt _ _ _ hJ]
      unfold QROAM.qroamJunk
      rw [QROAM.sf_digit_testBit W _ (2 ^ Alo.width) hx j hj t ht]
      rfl
    · rw [hn.2 p hp, RegEncoding.bit_writeNat_out _ _ _ _ hp]
  rw [key] at hEv
  exact hEv

end Shor.VE2.Native

#print axioms Shor.VE2.Native.sf_C1
#print axioms Shor.VE2.Native.sf_C2
#print axioms Shor.VE2.Native.sf_C3
