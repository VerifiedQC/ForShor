import ForShor.Lowering.Tree.Connector.Statements

/-!
# Composite, substitution and lookup connector proofs

The `Par`, `TreeNode`, `WindowStep`, `Module` and `Overlay` connectors and
`subst_sound`, `iface_lookup` of `Connector/Statements.lean`, proved. The proofs
are the accepted AP-3b run02 proofs (strict sketch-first, hardened check PASS,
audit PASS, 14/14 faithful), moved here with the statements unchanged
(`runs/AP-3b/run02/lean/Final.lean`, against library `cc9bba1`). The `sf_*`
lemmas are the run's frame and fold lemmas, kept private to this file.
-/

namespace ForShor.Lowering.Tree

open Shor

/-! ### Live-set growth -/

private theorem sf_qc_after_sub (g : LowGate) (d : Bool) (L : Finset ℕ) :
    QubitCount.after g d L ⊆ L ∪ QubitCount.reach g :=
  (QubitCount.after_subset_and_peak_le g d L).1

private theorem sf_mlow_after_sub (g : MLowGate) (L : Finset ℕ) :
    MLowGate.after g L ⊆ L ∪ MLowGate.reach g := by
  induction g generalizing L with
  | unitary g => exact sf_qc_after_sub g true L
  | seq a b iha ihb =>
      intro x hx
      have h1 := ihb (MLowGate.after a L) hx
      simp only [MLowGate.reach, Finset.mem_union] at h1 ⊢
      rcases h1 with h1 | h1
      · have h2 := iha L h1
        simp only [Finset.mem_union] at h2
        tauto
      · tauto
  | measureReset q =>
      intro x hx
      simp only [MLowGate.after, MLowGate.reach, Finset.mem_insert] at hx
      simp only [MLowGate.reach, Finset.mem_union, Finset.mem_singleton]
      tauto
  | ffPhase q j =>
      intro x hx
      simp only [MLowGate.after, MLowGate.reach, Finset.mem_insert] at hx
      simp only [MLowGate.reach, Finset.mem_union, Finset.mem_singleton]
      tauto

/-! ### Frame lemmas: a live set the construction never touches only adds its size -/

private theorem sf_prim_frame (L F u : Finset ℕ) (h : Disjoint F (L ∪ u)) :
    L ∪ F ∪ u = L ∪ u ∪ F ∧ (L ∪ F ∪ u).card = (L ∪ u).card + F.card := by
  have e : L ∪ F ∪ u = L ∪ u ∪ F := Finset.union_right_comm _ _ _
  refine ⟨e, ?_⟩
  rw [e]
  exact Finset.card_union_of_disjoint h.symm

private theorem sf_ext_frame (e : Bool) (B L F : Finset ℕ) (h : Disjoint F (L ∪ B)) :
    QubitCount.move e B (L ∪ F) = QubitCount.move e B L ∪ F ∧
      max (L ∪ F).card (QubitCount.move e B (L ∪ F)).card
        = max L.card (QubitCount.move e B L).card + F.card := by
  have hFB : Disjoint F B := Finset.disjoint_of_subset_right Finset.subset_union_right h
  have hFL : Disjoint F L := Finset.disjoint_of_subset_right Finset.subset_union_left h
  have hE : QubitCount.move e B (L ∪ F) = QubitCount.move e B L ∪ F := by
    cases e
    · simp only [QubitCount.move_false]
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hFB]
    · simp only [QubitCount.move_true]
      exact Finset.union_right_comm _ _ _
  refine ⟨hE, ?_⟩
  rw [hE]
  have hd : Disjoint F (QubitCount.move e B L) :=
    Finset.disjoint_of_subset_right (QubitCount.move_subset e B L) h
  have c1 := Finset.card_union_of_disjoint hFL.symm
  have c2 := Finset.card_union_of_disjoint hd.symm
  omega

private theorem sf_qc_frame (anc : LowGate → ℕ) (g : LowGate) (d : Bool) (L F : Finset ℕ)
    (hF : Disjoint F (L ∪ QubitCount.reach g)) :
    QubitCount.after g d (L ∪ F) = QubitCount.after g d L ∪ F ∧
      QubitCount.peak anc g d (L ∪ F) = QubitCount.peak anc g d L + F.card := by
  induction g generalizing d L F with
  | id =>
    simp only [QubitCount.reach, Finset.union_empty] at hF
    simp only [QubitCount.after, QubitCount.peak]
    exact ⟨trivial, Finset.card_union_of_disjoint hF.symm⟩
  | seq U V ihU ihV =>
    cases d
    · have hA := sf_qc_after_sub V false L
      have hFV : Disjoint F (L ∪ QubitCount.reach V) :=
        Finset.disjoint_of_subset_right
          (Finset.union_subset_union (le_refl L) Finset.subset_union_right) hF
      obtain ⟨a1, a2⟩ := ihV false L F hFV
      have hFU : Disjoint F (QubitCount.after V false L ∪ QubitCount.reach U) := by
        refine Finset.disjoint_of_subset_right ?_ hF
        intro x hx
        simp only [QubitCount.reach, Finset.mem_union] at hx ⊢
        rcases hx with hx | hx
        · have := hA hx
          simp only [Finset.mem_union] at this
          tauto
        · tauto
      obtain ⟨b1, b2⟩ := ihU false _ F hFU
      simp only [QubitCount.after, QubitCount.peak]
      rw [a1, a2, b1, b2]
      exact ⟨rfl, by omega⟩
    · have hA := sf_qc_after_sub U true L
      have hFU : Disjoint F (L ∪ QubitCount.reach U) :=
        Finset.disjoint_of_subset_right
          (Finset.union_subset_union (le_refl L) Finset.subset_union_left) hF
      obtain ⟨a1, a2⟩ := ihU true L F hFU
      have hFV : Disjoint F (QubitCount.after U true L ∪ QubitCount.reach V) := by
        refine Finset.disjoint_of_subset_right ?_ hF
        intro x hx
        simp only [QubitCount.reach, Finset.mem_union] at hx ⊢
        rcases hx with hx | hx
        · have := hA hx
          simp only [Finset.mem_union] at this
          tauto
        · tauto
      obtain ⟨b1, b2⟩ := ihV true _ F hFV
      simp only [QubitCount.after, QubitCount.peak]
      rw [a1, a2, b1, b2]
      exact ⟨rfl, by omega⟩
  | adj U ih =>
    simp only [QubitCount.after, QubitCount.peak, QubitCount.reach] at hF ⊢
    exact ih (!d) L F hF
  | zeroExtend r n =>
    simp only [QubitCount.after, QubitCount.peak, QubitCount.reach] at hF ⊢
    exact sf_ext_frame _ _ L F hF
  | signExtend r n =>
    simp only [QubitCount.after, QubitCount.peak, QubitCount.reach] at hF ⊢
    exact sf_ext_frame _ _ L F hF
  | zeroDealloc r n =>
    simp only [QubitCount.after, QubitCount.peak, QubitCount.reach] at hF ⊢
    exact sf_ext_frame _ _ L F hF
  | signDealloc r n =>
    simp only [QubitCount.after, QubitCount.peak, QubitCount.reach] at hF ⊢
    exact sf_ext_frame _ _ L F hF
  | H _ | X _ | Phase _ _ | CNOT _ _ | Toffoli _ _ _ | ShiftL _ _ | ShiftR _ _ | Negate _
  | AddScaled _ _ _ _ | RadixReverse _ _ =>
    simp only [QubitCount.after, QubitCount.peak, QubitCount.reach] at hF ⊢
    obtain ⟨h1, h2⟩ := sf_prim_frame L F _ hF
    exact ⟨h1, by omega⟩

private theorem sf_mframe (anc : LowGate → ℕ) (g : MLowGate) (L F : Finset ℕ)
    (hF : Disjoint F (L ∪ MLowGate.reach g)) :
    MLowGate.after g (L ∪ F) = MLowGate.after g L ∪ F ∧
      MLowGate.peak anc g (L ∪ F) = MLowGate.peak anc g L + F.card := by
  induction g generalizing L F with
  | unitary g =>
    simp only [MLowGate.after, MLowGate.peak, MLowGate.reach] at hF ⊢
    exact sf_qc_frame anc g true L F hF
  | seq a b iha ihb =>
    have hA := sf_mlow_after_sub a L
    have hFU : Disjoint F (L ∪ MLowGate.reach a) :=
      Finset.disjoint_of_subset_right
        (Finset.union_subset_union (le_refl L) Finset.subset_union_left) hF
    obtain ⟨a1, a2⟩ := iha L F hFU
    have hFV : Disjoint F (MLowGate.after a L ∪ MLowGate.reach b) := by
      refine Finset.disjoint_of_subset_right ?_ hF
      intro x hx
      simp only [MLowGate.reach, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · have := hA hx
        simp only [Finset.mem_union, MLowGate.reach] at this
        tauto
      · tauto
    obtain ⟨b1, b2⟩ := ihb _ F hFV
    simp only [MLowGate.after, MLowGate.peak]
    rw [a1, a2, b1, b2]
    exact ⟨rfl, by omega⟩
  | measureReset q =>
    simp only [MLowGate.reach] at hF
    have hq : q ∉ F := by
      intro hq
      exact Finset.disjoint_left.mp hF hq (by simp)
    have hFL : Disjoint F (insert q L) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact hq hx
      · exact Finset.disjoint_left.mp hF hx (by simp [hx'])
    have e : insert q (L ∪ F) = insert q L ∪ F := by
      rw [Finset.insert_union]
    simp only [MLowGate.after, MLowGate.peak]
    rw [e]
    exact ⟨rfl, Finset.card_union_of_disjoint hFL.symm⟩
  | ffPhase q j =>
    simp only [MLowGate.reach] at hF
    have hq : q ∉ F := by
      intro hq
      exact Finset.disjoint_left.mp hF hq (by simp)
    have hF' : Disjoint F (L ∪ QubitCount.reach (LowGate.Phase q 0)) := by
      simpa [QubitCount.reach, LowGate.usedQubits] using hF
    have := (sf_qc_frame anc (LowGate.Phase q 0) true L F hF').2
    refine ⟨?_, ?_⟩
    · simp only [MLowGate.after]
      rw [Finset.insert_union]
    · simpa only [MLowGate.peak] using this

/-! ### Peak transport -/

private theorem sf_sat_peak_congr {E : CostEnv} {L : Finset ℕ} {c : Cost} {g : MLowGate} {p : ℕ}
    (h : Sat E L c g) (hp : p = MLowGate.peakQubitsFor E.negation g L) :
    Sat E L { c with peakQubits := p } g :=
  ⟨hp, h.toffoli_eq, h.texact_eq, h.err_sound⟩

/-! ### `conn_par` -/

theorem conn_par {E : CostEnv} {L₁ L₂ : Finset ℕ} {c₁ c₂ : Cost} {a b : MLowGate}
    (hdis : Disjoint (MLowGate.reach a ∪ L₁) (MLowGate.reach b ∪ L₂))
    (h₁ : Sat E L₁ c₁ a) (h₂ : Sat E L₂ c₂ b) :
    Sat E (L₁ ∪ L₂)
      { Cost.par c₁ c₂ with
        peakQubits := max (c₁.peakQubits + L₂.card)
          (c₂.peakQubits + (MLowGate.after a L₁).card) }
      (.seq a b) := by
  have F1 : Disjoint L₂ (MLowGate.reach a ∪ L₁) :=
    (Finset.disjoint_of_subset_right Finset.subset_union_right hdis).symm
  have F1' : Disjoint L₂ (L₁ ∪ MLowGate.reach a) := by
    rw [Finset.union_comm]; exact F1
  have F2 : MLowGate.after a L₁ ⊆ MLowGate.reach a ∪ L₁ := by
    rw [Finset.union_comm]; exact sf_mlow_after_sub a L₁
  have F3 : Disjoint (MLowGate.after a L₁) (L₂ ∪ MLowGate.reach b) := by
    rw [Finset.union_comm L₂]
    exact Finset.disjoint_of_subset_left F2 hdis
  obtain ⟨F4a, F4b⟩ := sf_mframe (QubitCount.scratchFor E.negation) a L₁ L₂ F1'
  have F5 := (sf_mframe (QubitCount.scratchFor E.negation) b L₂ (MLowGate.after a L₁)
    F3).2
  have h₁' : Sat E (L₁ ∪ L₂)
      { c₁ with peakQubits := MLowGate.peakQubitsFor E.negation a (L₁ ∪ L₂) } a :=
    ⟨rfl, h₁.toffoli_eq, h₁.texact_eq, h₁.err_sound⟩
  have h₂' : Sat E (MLowGate.after a (L₁ ∪ L₂))
      { c₂ with peakQubits := MLowGate.peakQubitsFor E.negation b (MLowGate.after a (L₁ ∪ L₂)) } b :=
    ⟨rfl, h₂.toffoli_eq, h₂.texact_eq, h₂.err_sound⟩
  have hN := conn_seq h₁' h₂'
  refine ⟨?_, hN.toffoli_eq, hN.texact_eq, hN.err_sound⟩
  show max (c₁.peakQubits + L₂.card) (c₂.peakQubits + (MLowGate.after a L₁).card)
    = max (MLowGate.peakQubitsFor E.negation a (L₁ ∪ L₂))
      (MLowGate.peakQubitsFor E.negation b (MLowGate.after a (L₁ ∪ L₂)))
  rw [F4a, h₁.peak_eq, h₂.peak_eq]
  have e5 : MLowGate.peakQubitsFor E.negation b (MLowGate.after a L₁ ∪ L₂)
      = MLowGate.peakQubitsFor E.negation b L₂ + (MLowGate.after a L₁).card := by
    rw [Finset.union_comm]; exact F5
  rw [e5]
  exact congrArg₂ max F4b.symm rfl |>.symm.symm

/-! ### `conn_par_sum` -/

theorem conn_par_sum {E : CostEnv} {L₁ L₂ : Finset ℕ} {c₁ c₂ : Cost} {a b : MLowGate}
    (hdis : Disjoint (MLowGate.reach a ∪ L₁) (MLowGate.reach b ∪ L₂))
    (h₁ : Sat E L₁ c₁ a) (h₂ : Sat E L₂ c₂ b)
    (hside : MLowGate.peakQubitsFor E.negation a L₁ = (MLowGate.after a L₁).card ∨
      MLowGate.peakQubitsFor E.negation b L₂ = L₂.card) :
    Sat E (L₁ ∪ L₂) (Cost.par c₁ c₂) (.seq a b) := by
  have hN := conn_par hdis h₁ h₂
  have k1 := peak_ge_card E.negation b L₂
  have k2 := (card_le_peak_pair E.negation a L₁).2
  have p1 := h₁.peak_eq
  have p2 := h₂.peak_eq
  refine ⟨?_, hN.toffoli_eq, hN.texact_eq, hN.err_sound⟩
  have := hN.peak_eq
  show c₁.peakQubits + c₂.peakQubits = _
  rw [← this]
  show _ = max (c₁.peakQubits + L₂.card) (c₂.peakQubits + (MLowGate.after a L₁).card)
  rcases hside with h | h <;> omega


/-! ### Fold helpers -/

private theorem sf_sub_foldr (Q : List (MLowGate × Finset ℕ)) {u : MLowGate × Finset ℕ} (hu : u ∈ Q) :
    u.2 ⊆ Q.foldr (fun u acc => u.2 ∪ acc) ∅ := by
  induction Q with
  | nil => simp at hu
  | cons v Q ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hu with rfl | h
      · exact Finset.subset_union_left
      · exact (ih h).trans Finset.subset_union_right

private theorem sf_foldr_max_start (c : ℕ) (l : List ℕ) : l.foldr max c = max c (l.foldr max 0) := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.foldr_cons, ih]; omega

private theorem sf_le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)

/-! ### The staged fold of parts -/

private theorem sf_par_fold (m : NegationMethod) (parts : List (MLowGate × Finset ℕ))
    (g : MLowGate) (L : Finset ℕ)
    (hg : g = parts.foldr (fun u acc => MLowGate.seq u.1 acc) (.unitary .id))
    (hL : L = parts.foldr (fun u acc => u.2 ∪ acc) ∅)
    (hclean : ∀ u ∈ parts, MLowGate.after u.1 u.2 = u.2)
    (hframe : ∀ u ∈ parts, Disjoint (L \ u.2) (MLowGate.reach u.1)) :
    (∀ u ∈ parts, MLowGate.after u.1 L = L) ∧
    (∀ u ∈ parts, MLowGate.peakQubitsFor m u.1 L
        = MLowGate.peakQubitsFor m u.1 u.2 + (L \ u.2).card) ∧
    MLowGate.peakQubitsFor m g L
      = max L.card
          ((parts.map fun u => MLowGate.peakQubitsFor m u.1 u.2 + (L \ u.2).card).foldr max 0) := by
  have hsub : ∀ u ∈ parts, u.2 ⊆ L := by
    intro u hu; rw [hL]; exact sf_sub_foldr parts hu
  have key : ∀ u ∈ parts, MLowGate.after u.1 L = L ∧
      MLowGate.peakQubitsFor m u.1 L = MLowGate.peakQubitsFor m u.1 u.2 + (L \ u.2).card := by
    intro u hu
    have hF : Disjoint (L \ u.2) (u.2 ∪ MLowGate.reach u.1) :=
      Finset.disjoint_union_right.mpr ⟨Finset.sdiff_disjoint, hframe u hu⟩
    have hLe : L = u.2 ∪ (L \ u.2) := (Finset.union_sdiff_of_subset (hsub u hu)).symm
    have h := sf_mframe (QubitCount.scratchFor m) u.1 u.2 (L \ u.2) hF
    rw [← hLe] at h
    exact ⟨by rw [h.1, hclean u hu]; exact hLe.symm, h.2⟩
  refine ⟨fun u hu => (key u hu).1, fun u hu => (key u hu).2, ?_⟩
  have hc : ∀ Q : List (MLowGate × Finset ℕ), (∀ u ∈ Q, u ∈ parts) →
      MLowGate.peakQubitsFor m (Q.foldr (fun u acc => MLowGate.seq u.1 acc) (.unitary .id)) L
        = (Q.map fun u => MLowGate.peakQubitsFor m u.1 u.2 + (L \ u.2).card).foldr max L.card := by
    intro Q
    induction Q with
    | nil =>
        intro _
        simp [MLowGate.peakQubitsFor, MLowGate.peak, QubitCount.peak]
    | cons u Q ih =>
        intro hQ
        rw [List.foldr_cons, peak_seq, (key u (hQ u (List.mem_cons_self))).1,
          (key u (hQ u (List.mem_cons_self))).2,
          ih (fun v hv => hQ v (List.mem_cons_of_mem _ hv)), List.map_cons, List.foldr_cons]
  rw [hg, hc parts (fun u hu => hu), sf_foldr_max_start]
  

/-! ### `conn_par_windows` -/

theorem conn_par_windows (m : NegationMethod) (parts : List (MLowGate × Finset ℕ))
    (g : MLowGate) (L : Finset ℕ)
    (hg : g = parts.foldr (fun u acc => MLowGate.seq u.1 acc) (.unitary .id))
    (hL : L = parts.foldr (fun u acc => u.2 ∪ acc) ∅)
    (hne : parts ≠ [])
    (hclean : ∀ u ∈ parts, MLowGate.after u.1 u.2 = u.2)
    (hframe : ∀ u ∈ parts, Disjoint (L \ u.2) (MLowGate.reach u.1)) :
    MLowGate.peakQubitsFor m g L
      = (parts.map fun u => MLowGate.peakQubitsFor m u.1 u.2 + (L \ u.2).card).foldr max 0 := by
  rw [(sf_par_fold m parts g L hg hL hclean hframe).2.2, sf_foldr_max_start]
  obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil parts hne
  have hsub : u0.2 ⊆ L := by rw [hL]; exact sf_sub_foldr parts hu0
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  have h2 := peak_ge_card m u0.1 u0.2
  have h3 := sf_le_foldr_max (l := parts.map fun u => MLowGate.peakQubitsFor m u.1 u.2 + (L \ u.2).card)
    (List.mem_map_of_mem (f := fun u => MLowGate.peakQubitsFor m u.1 u.2 + (L \ u.2).card) hu0)
  apply max_eq_right
  omega

/-! ### Window helpers -/

private theorem sf_uni_append (Q₁ Q₂ : List (MLowGate × Finset ℕ)) :
    (Q₁ ++ Q₂).foldr (fun u acc => u.2 ∪ acc) ∅
      = Q₁.foldr (fun u acc => u.2 ∪ acc) ∅ ∪ Q₂.foldr (fun u acc => u.2 ∪ acc) ∅ := by
  induction Q₁ with
  | nil => simp
  | cons u Q ih => simp only [List.cons_append, List.foldr_cons, ih, Finset.union_assoc]

private theorem sf_uni_serial (S : Finset ℕ) (Q : List (MLowGate × Finset ℕ)) (hne : Q ≠ [])
    (h : ∀ u ∈ Q, u.2 = S) : Q.foldr (fun u acc => u.2 ∪ acc) ∅ = S := by
  induction Q with
  | nil => exact absurd rfl hne
  | cons u t ih =>
      rw [List.foldr_cons, h u List.mem_cons_self]
      by_cases ht : t = []
      · subst ht; simp
      · rw [ih ht (fun v hv => h v (List.mem_cons_of_mem _ hv))]; simp

private theorem sf_disj_uni (a : Finset ℕ) (Q : List (MLowGate × Finset ℕ))
    (h : ∀ u ∈ Q, Disjoint a u.2) : Disjoint a (Q.foldr (fun u acc => u.2 ∪ acc) ∅) := by
  induction Q with
  | nil => simp
  | cons u t ih =>
      rw [List.foldr_cons]
      exact Finset.disjoint_union_right.mpr
        ⟨h u List.mem_cons_self, ih (fun v hv => h v (List.mem_cons_of_mem _ hv))⟩

private theorem sf_card_uni (Q : List (MLowGate × Finset ℕ))
    (h : Q.Pairwise fun u v => _root_.Disjoint u.2 v.2) :
    (Q.foldr (fun (u : MLowGate × Finset ℕ) acc => u.2 ∪ acc) ∅).card = (Q.map fun u : MLowGate × Finset ℕ => u.2.card).sum := by
  induction Q with
  | nil => simp
  | cons u t ih =>
      rw [List.pairwise_cons] at h
      rw [List.foldr_cons, List.map_cons, List.sum_cons,
        Finset.card_union_of_disjoint (sf_disj_uni u.2 t h.1), ih h.2]

private theorem sf_foldr_max_append (l₁ l₂ : List ℕ) :
    (l₁ ++ l₂).foldr max 0 = max (l₁.foldr max 0) (l₂.foldr max 0) := by
  rw [List.foldr_append, sf_foldr_max_start, max_comm]

private theorem sf_foldr_max_const (c : ℕ) (l : List ℕ) (hne : l ≠ []) (h : ∀ x ∈ l, x = c) :
    l.foldr max 0 = c := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x t ih =>
      rw [List.foldr_cons, h x List.mem_cons_self]
      by_cases ht : t = []
      · subst ht; simp
      · rw [ih ht (fun v hv => h v (List.mem_cons_of_mem _ hv))]; simp

private theorem sf_foldr_max_add (c : ℕ) (l : List ℕ) (hne : l ≠ []) :
    (l.map (· + c)).foldr max 0 = l.foldr max 0 + c := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x t ih =>
      by_cases ht : t = []
      · subst ht; simp
      · simp only [List.map_cons, List.foldr_cons]
        rw [ih ht]; omega

/-! ### `conn_par_windows_sum` -/

theorem conn_par_windows_sum (m : NegationMethod) (windows serial : List (MLowGate × Finset ℕ))
    (S : Finset ℕ) (g : MLowGate) (L : Finset ℕ)
    (hg : g = (windows ++ serial).foldr (fun u acc => MLowGate.seq u.1 acc) (.unitary .id))
    (hL : L = (windows ++ serial).foldr (fun u acc => u.2 ∪ acc) ∅)
    (hclean : ∀ u ∈ windows ++ serial, MLowGate.after u.1 u.2 = u.2)
    (hframe : ∀ u ∈ windows ++ serial, Disjoint (L \ u.2) (MLowGate.reach u.1))
    (hwin : windows.Pairwise fun u v => _root_.Disjoint u.2 v.2)
    (hS : ∀ u ∈ serial, u.2 = S)
    (hWS : ∀ u ∈ windows, Disjoint u.2 S)
    (htight : ∀ u ∈ windows, MLowGate.peakQubitsFor m u.1 u.2 = u.2.card) :
    MLowGate.peakQubitsFor m g L
      = (windows.map fun u => MLowGate.peakQubitsFor m u.1 u.2).sum
        + (serial.map fun u => MLowGate.peakQubitsFor m u.1 u.2).foldr max 0 := by
  set P := fun u : MLowGate × Finset ℕ => MLowGate.peakQubitsFor m u.1 u.2 with hP
  have hLu : L = windows.foldr (fun u acc => u.2 ∪ acc) ∅ ∪ serial.foldr (fun u acc => u.2 ∪ acc) ∅ := by
    rw [hL, sf_uni_append]
  set Uw := windows.foldr (fun u acc => u.2 ∪ acc) ∅ with hUw
  have hW : Uw.card = (windows.map fun u => u.2.card).sum := sf_card_uni windows hwin
  have hwsum : (windows.map P).sum = (windows.map fun u => u.2.card).sum := by
    congr 1; exact List.map_congr_left htight
  have hUwS : Disjoint Uw S := by
    apply Disjoint.symm
    exact sf_disj_uni S windows (fun u hu => (hWS u hu).symm)
  by_cases hall : windows ++ serial = []
  · obtain ⟨hw, hs⟩ := List.append_eq_nil_iff.mp hall
    subst hw; subst hs
    subst hg
    have : L = ∅ := by rw [hL]; rfl
    subst this
    simp [MLowGate.peakQubitsFor, MLowGate.peak, QubitCount.peak]
  have hne' := hall
  have key := conn_par_windows m (windows ++ serial) g L hg hL hne' hclean hframe
  rw [key, List.map_append, sf_foldr_max_append]
  -- window terms
  have hwterm : ∀ w ∈ windows, P w + (L \ w.2).card = L.card := by
    intro w hw
    have hsub : w.2 ⊆ L := by
      rw [hL]; exact sf_sub_foldr _ (List.mem_append_left _ hw)
    have := Finset.card_sdiff_add_card_eq_card hsub
    have := htight w hw
    simp only [hP]; omega
  have hWpart : windows ≠ [] →
      (windows.map fun u => P u + (L \ u.2).card).foldr max 0 = L.card := by
    intro hw
    apply sf_foldr_max_const _ _ (by simpa using hw)
    intro x hx
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hx
    exact hwterm w hw'
  by_cases hs : serial = []
  · subst hs
    have hLc : L = Uw := by rw [hLu]; simp
    by_cases hw : windows = []
    · subst hw; simp at hall
    · rw [hWpart hw]
      simp only [List.map_nil, List.foldr_nil, max_zero, add_zero]
      rw [hLc, hW, hwsum]
  · have hSU : serial.foldr (fun u acc => u.2 ∪ acc) ∅ = S := sf_uni_serial S serial hs hS
    rw [hSU] at hLu
    have hLS : L \ S = Uw := by rw [hLu]; exact Finset.union_sdiff_cancel_right hUwS
    have hLc : L.card = Uw.card + S.card := by
      rw [hLu]; exact Finset.card_union_of_disjoint hUwS
    have hSpart : (serial.map fun u => P u + (L \ u.2).card).foldr max 0
        = (serial.map P).foldr max 0 + Uw.card := by
      rw [← sf_foldr_max_add Uw.card (serial.map P) (by simpa using hs), List.map_map]
      congr 1
      apply List.map_congr_left
      intro s hs'
      simp only [Function.comp, hS s hs', hLS]
    obtain ⟨s0, hs0⟩ := List.exists_mem_of_ne_nil serial hs
    have hMge : S.card ≤ (serial.map P).foldr max 0 := by
      have h1 : s0.2.card ≤ P s0 := peak_ge_card m s0.1 s0.2
      have h2 : P s0 ≤ (serial.map P).foldr max 0 := sf_le_foldr_max (List.mem_map_of_mem (f := P) hs0)
      have h3 : s0.2.card = S.card := by rw [hS s0 hs0]
      omega
    rw [hSpart, hwsum, ← hW]
    by_cases hw : windows = []
    · subst hw
      have : Uw = ∅ := rfl
      rw [this]
      simp only [List.map_nil, List.foldr_nil, Finset.card_empty]
      omega
    · rw [hWpart hw, hLc]; omega

/-! ### Tree-node helpers -/

private def sf_childCost (own : CoreContract) : List CoreContract → Cost
  | [] => { peakQubits := own.inLive.card }
  | c :: cs => Cost.seq c.cost (sf_childCost own cs)

private theorem sf_chain_head {c : CoreContract} {cs' : List CoreContract} {own : CoreContract}
    (h : List.IsChain (fun c d : CoreContract => c.outLive = d.inLive) (c :: (cs' ++ [own]))) :
    c.outLive = nodeEntry cs' own ∧
      List.IsChain (fun c d : CoreContract => c.outLive = d.inLive) (cs' ++ [own]) := by
  cases cs' with
  | nil =>
      simp only [List.nil_append] at h
      exact ⟨(List.isChain_cons_cons.mp h).1, List.isChain_singleton _⟩
  | cons c' cs'' =>
      simp only [List.cons_append] at h ⊢
      exact ⟨(List.isChain_cons_cons.mp h).1, h.tail⟩

private theorem sf_after_children {E : CostEnv} (own : CoreContract) (cs : List CoreContract)
    (hchain : List.IsChain (fun c d : CoreContract => c.outLive = d.inLive) (cs ++ [own]))
    (hcs : ∀ c ∈ cs, Honours E c) :
    MLowGate.after (denOfChildren cs) (nodeEntry cs own) = own.inLive := by
  induction cs with
  | nil => simp [denOfChildren, nodeEntry, MLowGate.after, QubitCount.after]
  | cons c cs' ih =>
      have hh := sf_chain_head (List.cons_append .. ▸ hchain)
      have h1 : MLowGate.after (denOfChildren (c :: cs')) (nodeEntry (c :: cs') own)
          = MLowGate.after (denOfChildren cs') (MLowGate.after c.den c.inLive) := rfl
      rw [h1, (hcs c List.mem_cons_self).live_out, hh.1]
      exact ih hh.2 (fun d hd => hcs d (List.mem_cons_of_mem _ hd))

private theorem sf_sat_children {E : CostEnv} (own : CoreContract) (cs : List CoreContract)
    (hchain : List.IsChain (fun c d : CoreContract => c.outLive = d.inLive) (cs ++ [own]))
    (hcs : ∀ c ∈ cs, Honours E c) :
    Sat E (nodeEntry cs own) (sf_childCost own cs) (denOfChildren cs) := by
  induction cs with
  | nil => exact sat_id E own.inLive
  | cons c cs' ih =>
      have hh := sf_chain_head (List.cons_append .. ▸ hchain)
      have h2 := ih hh.2 (fun d hd => hcs d (List.mem_cons_of_mem _ hd))
      have hc := (hcs c List.mem_cons_self)
      refine conn_seq (L := nodeEntry (c :: cs') own) hc.cost_exact ?_
      show Sat E (MLowGate.after c.den c.inLive) _ _
      rw [hc.live_out, hh.1]
      exact h2

private theorem sf_childCost_fields (own : CoreContract) (cs : List CoreContract) :
    (sf_childCost own cs).toffoli = (cs.map (·.toffoli)).sum ∧
    (sf_childCost own cs).tExact = (cs.map (·.tExact)).sum ∧
    (sf_childCost own cs).errorItems = (cs.map (·.err)).flatten := by
  induction cs with
  | nil => simp [sf_childCost]
  | cons c cs ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      simp [sf_childCost, Cost.seq, CoreContract.cost, h1, h2, h3]

private theorem sf_peak_children {E : CostEnv} (own : CoreContract) (cs : List CoreContract)
    (hchain : List.IsChain (fun c d : CoreContract => c.outLive = d.inLive) (cs ++ [own]))
    (hcs : ∀ c ∈ cs, Honours E c) :
    MLowGate.peakQubitsFor E.negation (denOfChildren cs) (nodeEntry cs own)
      = max (nodeEntry cs own).card ((cs.map fun c => c.peak c.inLive).foldr max 0) := by
  induction cs with
  | nil => simp [denOfChildren, nodeEntry, MLowGate.peakQubitsFor, MLowGate.peak, QubitCount.peak]
  | cons c cs' ih =>
      have hh := sf_chain_head (List.cons_append .. ▸ hchain)
      have ih' := ih hh.2 (fun d hd => hcs d (List.mem_cons_of_mem _ hd))
      have hc := (hcs c List.mem_cons_self)
      have h1 : MLowGate.peakQubitsFor E.negation (denOfChildren (c :: cs')) (nodeEntry (c :: cs') own)
          = max (MLowGate.peakQubitsFor E.negation c.den c.inLive)
            (MLowGate.peakQubitsFor E.negation (denOfChildren cs') (MLowGate.after c.den c.inLive)) := rfl
      rw [h1, hc.live_out, hh.1, ih', ← hc.peak_def c.inLive]
      have h2 := peak_ge_card E.negation c.den c.inLive
      rw [← hc.peak_def c.inLive] at h2
      have h3 := (card_le_peak_pair E.negation c.den c.inLive).2
      rw [hc.live_out, hh.1, ← hc.peak_def c.inLive] at h3
      show _ = max (nodeEntry (c :: cs') own).card _
      simp only [nodeEntry, List.map_cons, List.foldr_cons] at *
      omega

private theorem sf_peak_seq_node {E : CostEnv} (own : CoreContract) (cs : List CoreContract)
    (hchain : List.IsChain (fun c d : CoreContract => c.outLive = d.inLive) (cs ++ [own]))
    (hown : Honours E own) (hcs : ∀ c ∈ cs, Honours E c) :
    MLowGate.peakQubitsFor E.negation (.seq (denOfChildren cs) own.den) (nodeEntry cs own)
      = max ((cs.map fun c => c.peak c.inLive).foldr max 0) (own.peak own.inLive) := by
  rw [peak_seq, sf_after_children own cs hchain hcs, sf_peak_children own cs hchain hcs,
    ← hown.peak_def own.inLive]
  have habs : (nodeEntry cs own).card ≤
      max ((cs.map fun c => c.peak c.inLive).foldr max 0) (own.peak own.inLive) := by
    cases cs with
    | nil =>
        have := peak_ge_card E.negation own.den own.inLive
        rw [← hown.peak_def own.inLive] at this
        exact le_trans this (le_max_right _ _)
    | cons c cs' =>
        have hc := (hcs c List.mem_cons_self)
        have h2 := peak_ge_card E.negation c.den c.inLive
        rw [← hc.peak_def c.inLive] at h2
        simp only [nodeEntry, List.map_cons, List.foldr_cons]
        exact le_trans h2 (le_trans (le_max_left _ _) (le_max_left _ _))
  omega

private theorem sf_children_sat {E : CostEnv} (own : CoreContract) (cs : List CoreContract)
    (hchain : List.IsChain (fun c d : CoreContract => c.outLive = d.inLive) (cs ++ [own]))
    (hown : Honours E own) (hcs : ∀ c ∈ cs, Honours E c) :
    MLowGate.after (denOfChildren cs) (nodeEntry cs own) = own.inLive ∧
    MLowGate.peakQubitsFor E.negation (.seq (denOfChildren cs) own.den) (nodeEntry cs own)
      = max ((cs.map fun c => c.peak c.inLive).foldr max 0) (own.peak own.inLive) ∧
    Sat E (nodeEntry cs own)
      { tExact := (cs.map (·.tExact)).sum
        toffoli := (cs.map (·.toffoli)).sum
        peakQubits := MLowGate.peakQubitsFor E.negation (denOfChildren cs) (nodeEntry cs own)
        errorItems := (cs.map (·.err)).flatten }
      (denOfChildren cs) := by
  refine ⟨sf_after_children own cs hchain hcs, sf_peak_seq_node own cs hchain hown hcs, ?_⟩
  have hs := sf_sat_children own cs hchain hcs
  obtain ⟨h1, h2, h3⟩ := sf_childCost_fields own cs
  exact ⟨rfl, by rw [← h1]; exact hs.toffoli_eq, by rw [← h1, ← h2]; exact hs.texact_eq,
    by rw [← h3]; exact hs.err_sound⟩

/-! ### `conn_tree_node` -/

theorem conn_tree_node {E : CostEnv} (own : CoreContract) (cs : List CoreContract)
    (B : Finset ℕ) (dx dz : ℕ) (hB : B.card = dx + dz) (L : Finset ℕ)
    (hL : L = nodeEntry cs own ∪ B)
    (hchain : List.IsChain (fun c d : CoreContract => c.outLive = d.inLive) (cs ++ [own]))
    (hdis : Disjoint B (nodeEntry cs own ∪ MLowGate.reach (.seq (denOfChildren cs) own.den)))
    (hown : Honours E own) (hcs : ∀ c ∈ cs, Honours E c) :
    Sat E L
      { tExact := own.tExact + (cs.map (·.tExact)).sum
        toffoli := own.toffoli + (cs.map (·.toffoli)).sum
        peakQubits :=
          max ((cs.map fun c => c.peak c.inLive).foldr max 0) (own.peak own.inLive) + (dx + dz)
        errorItems := (cs.map (·.err)).flatten ++ own.err }
      (.seq (denOfChildren cs) own.den) := by
  subst hL
  obtain ⟨hafter, hpeak, hsat⟩ := sf_children_sat own cs hchain hown hcs
  have hown' : Sat E (MLowGate.after (denOfChildren cs) (nodeEntry cs own)) own.cost own.den := by
    rw [hafter]; exact hown.cost_exact
  have hS := conn_seq (L := nodeEntry cs own) hsat hown'
  have hm := sf_mframe (QubitCount.scratchFor E.negation) (.seq (denOfChildren cs) own.den)
    (nodeEntry cs own) B hdis
  refine ⟨?_, ?_, ?_, ?_⟩
  · show _ = MLowGate.peak (QubitCount.scratchFor E.negation) _ _
    rw [hm.2, ← hB]
    show _ = MLowGate.peakQubitsFor E.negation _ _ + _
    rw [hpeak]
  · have := hS.toffoli_eq
    simp only [Cost.seq, CoreContract.cost] at this ⊢
    rw [Nat.add_comm]; exact this
  · have := hS.texact_eq
    simp only [Cost.seq, CoreContract.cost] at this ⊢
    push_cast at this ⊢
    linarith
  · exact hS.err_sound

/-! ### `conn_tree_node_wf` -/

private theorem sf_wf_children {E : CostEnv} (own : CoreContract) (cs : List CoreContract)
    (hchain : List.IsChain (fun c d : CoreContract => c.outLive = d.inLive) (cs ++ [own]))
    (hcs : ∀ c ∈ cs, Honours E c) :
    wfM (denOfChildren cs) (nodeEntry cs own) := by
  induction cs with
  | nil => simp [denOfChildren, nodeEntry, wfM, QubitCount.WellFormed]
  | cons c cs' ih =>
      have hh := sf_chain_head (List.cons_append .. ▸ hchain)
      have hc := (hcs c List.mem_cons_self)
      refine (wfM_seq _ _ _).2 ⟨hc.wf_den, ?_⟩
      show wfM _ (MLowGate.after c.den c.inLive)
      rw [hc.live_out, hh.1]
      exact ih hh.2 (fun d hd => hcs d (List.mem_cons_of_mem _ hd))

theorem conn_tree_node_wf {E : CostEnv} (own : CoreContract) (cs : List CoreContract)
    (hchain : List.IsChain (fun c d : CoreContract => c.outLive = d.inLive) (cs ++ [own]))
    (hown : Honours E own) (hcs : ∀ c ∈ cs, Honours E c) :
    wfM (.seq (denOfChildren cs) own.den) (nodeEntry cs own) := by
  refine (wfM_seq _ _ _).2 ⟨sf_wf_children own cs hchain hcs, ?_⟩
  rw [sf_after_children own cs hchain hcs]
  exact hown.wf_den



/-! ### `conn_window_step_peak`, `conn_window_step_after` -/

private theorem sf_after_from (W : WindowedLowerer)
    (hclean : ∀ i, MLowGate.after (W.step i) (W.live i) = W.live (i + 1)) :
    ∀ k i, MLowGate.after (W.scheduleFrom i k) (W.live i) = W.live (i + k) := by
  intro k
  induction k with
  | zero => intro i; simp [WindowedLowerer.scheduleFrom, MLowGate.after, QubitCount.after]
  | succ k ih =>
    intro i
    have h : MLowGate.after (W.scheduleFrom i (k+1)) (W.live i)
        = MLowGate.after (W.scheduleFrom (i+1) k) (MLowGate.after (W.step i) (W.live i)) := rfl
    rw [h, hclean i, ih (i+1)]
    congr 1; omega

private theorem sf_sup_range_succ (Q : ℕ → ℕ) (i k : ℕ) :
    (Finset.range (k+1)).sup (fun j => Q (i+j))
      = max (Q i) ((Finset.range k).sup fun j => Q (i+1+j)) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    cases j with
    | zero => exact le_max_left _ _
    | succ j' =>
      have hj' : j' ∈ Finset.range k := by
        simp only [Finset.mem_range] at hj ⊢; omega
      have := Finset.le_sup (f := fun j => Q (i+1+j)) hj'
      have e : i + (j'+1) = i + 1 + j' := by omega
      rw [e]
      exact le_trans this (le_max_right _ _)
  · apply max_le
    · exact Finset.le_sup (f := fun j => Q (i+j)) (Finset.mem_range.2 (Nat.succ_pos k)) |>.trans' (by simp)
    · apply Finset.sup_le
      intro j hj
      have hj' : j+1 ∈ Finset.range (k+1) := by
        simp only [Finset.mem_range] at hj ⊢; omega
      have := Finset.le_sup (f := fun j => Q (i+j)) hj'
      have e : i + (j+1) = i + 1 + j := by omega
      rw [e] at this
      exact this

private theorem sf_peak_from (m : NegationMethod) (W : WindowedLowerer)
    (hclean : ∀ i, MLowGate.after (W.step i) (W.live i) = W.live (i + 1)) :
    ∀ k i, MLowGate.peakQubitsFor m (W.scheduleFrom i k) (W.live i)
      = max (W.live i).card
          ((Finset.range k).sup fun j => MLowGate.peakQubitsFor m (W.step (i+j)) (W.live (i+j))) := by
  intro k
  induction k with
  | zero => intro i; simp [WindowedLowerer.scheduleFrom, MLowGate.peakQubitsFor, MLowGate.peak, QubitCount.peak]
  | succ k ih =>
    intro i
    rw [sf_sup_range_succ (fun j => MLowGate.peakQubitsFor m (W.step j) (W.live j)) i k]
    have h : MLowGate.peakQubitsFor m (W.scheduleFrom i (k+1)) (W.live i)
        = max (MLowGate.peakQubitsFor m (W.step i) (W.live i))
            (MLowGate.peakQubitsFor m (W.scheduleFrom (i+1) k) (MLowGate.after (W.step i) (W.live i))) := rfl
    rw [h, hclean i, ih (i+1)]
    have h1 := peak_ge_card m (W.step i) (W.live i)
    have h2 := (card_le_peak_pair m (W.step i) (W.live i)).2
    rw [hclean i] at h2
    omega

theorem conn_window_step_peak (m : NegationMethod) (W : WindowedLowerer) (k : ℕ)
    (hclean : ∀ i, MLowGate.after (W.step i) (W.live i) = W.live (i + 1))
    (hlive : ∀ i, W.live i = W.live 0) :
    MLowGate.peakQubitsFor m (W.schedule k) (W.live 0)
      = max (W.live 0).card
          ((Finset.range k).sup fun i => MLowGate.peakQubitsFor m (W.step i) (W.live i)) := by
  have := sf_peak_from m W hclean k 0
  have e : W.schedule k = W.scheduleFrom 0 k := rfl
  rw [e]
  simpa only [Nat.zero_add] using this

theorem conn_window_step_after (W : WindowedLowerer) (k : ℕ)
    (hclean : ∀ i, MLowGate.after (W.step i) (W.live i) = W.live (i + 1))
    (hlive : ∀ i, W.live i = W.live 0) :
    MLowGate.after (W.schedule k) (W.live 0) = W.live 0 := by
  have := sf_after_from W hclean k 0
  have e : W.schedule k = W.scheduleFrom 0 k := rfl
  rw [e, this]; exact hlive _

/-! ### `conn_window_step` -/

private def sf_c (W : WindowedLowerer) (E : CostEnv) (i : ℕ) : Cost :=
  { tExact := W.windowT i, toffoli := W.windowToffoli i
    peakQubits := MLowGate.peakQubitsFor E.negation (W.step i) (W.live i)
    errorItems := W.windowErr i }

private def sf_R (W : WindowedLowerer) (E : CostEnv) (i k : ℕ) : Cost :=
  { tExact := ((List.range k).map fun j => W.windowT (i+j)).sum
    toffoli := ((List.range k).map fun j => W.windowToffoli (i+j)).sum
    peakQubits := MLowGate.peakQubitsFor E.negation (W.scheduleFrom i k) (W.live i)
    errorItems := ((List.range k).map fun j => W.windowErr (i+j)).flatten }

private theorem sf_R_succ (W : WindowedLowerer) (E : CostEnv)
    (hclean : ∀ i, MLowGate.after (W.step i) (W.live i) = W.live (i + 1)) (i k : ℕ) :
    sf_R W E i (k+1) = Cost.seq (sf_c W E i) (sf_R W E (i+1) k) := by
  have hp : MLowGate.peakQubitsFor E.negation (W.scheduleFrom i (k+1)) (W.live i)
        = max (MLowGate.peakQubitsFor E.negation (W.step i) (W.live i))
            (MLowGate.peakQubitsFor E.negation (W.scheduleFrom (i+1) k) (MLowGate.after (W.step i) (W.live i))) := rfl
  rw [hclean i] at hp
  unfold sf_R sf_c Cost.seq
  have e : ∀ j : ℕ, i + j.succ = i + 1 + j := fun j => by omega
  rw [hp]
  simp only [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.flatten_cons, List.map_map,
    Function.comp_def, Nat.add_zero]
  have f1 : (fun x : ℕ => W.windowT (i + x.succ)) = fun j => W.windowT (i + 1 + j) :=
    funext fun j => by rw [e j]
  have f2 : (fun x : ℕ => W.windowToffoli (i + x.succ)) = fun j => W.windowToffoli (i + 1 + j) :=
    funext fun j => by rw [e j]
  have f3 : (fun x : ℕ => W.windowErr (i + x.succ)) = fun j => W.windowErr (i + 1 + j) :=
    funext fun j => by rw [e j]
  rw [f1, f2, f3]

theorem conn_window_step {E : CostEnv} (W : WindowedLowerer) (k : ℕ)
    (hstep : ∀ i < k,
      Sat E (W.live i)
        { tExact := W.windowT i, toffoli := W.windowToffoli i
          peakQubits := MLowGate.peakQubitsFor E.negation (W.step i) (W.live i)
          errorItems := W.windowErr i } (W.step i))
    (hclean : ∀ i, MLowGate.after (W.step i) (W.live i) = W.live (i + 1))
    (hlive : ∀ i, W.live i = W.live 0) :
    Sat E (W.live 0)
      { tExact := ((List.range k).map fun i => W.windowT i).sum
        toffoli := ((List.range k).map fun i => W.windowToffoli i).sum
        peakQubits := max (W.live 0).card
          ((Finset.range k).sup fun i =>
            MLowGate.peakQubitsFor E.negation (W.step i) (W.live i))
        errorItems := ((List.range k).map fun i => W.windowErr i).flatten }
      (W.schedule k) := by
  have key : ∀ k' i, i + k' ≤ k → Sat E (W.live i) (sf_R W E i k') (W.scheduleFrom i k') := by
    intro k'
    induction k' with
    | zero =>
      intro i _
      have e : sf_R W E i 0 = { peakQubits := (W.live i).card } := by
        have hp : MLowGate.peakQubitsFor E.negation (W.scheduleFrom i 0) (W.live i) = (W.live i).card := by
          simp [WindowedLowerer.scheduleFrom, MLowGate.peakQubitsFor, MLowGate.peak, QubitCount.peak]
        unfold sf_R
        simp only [List.range_zero, List.map_nil, List.sum_nil, List.flatten_nil, hp]
      rw [e]
      exact sat_id E (W.live i)
    | succ k ih =>
      intro i hi
      have h1 : Sat E (W.live i) (sf_c W E i) (W.step i) := hstep i (by omega)
      have h2 : Sat E (MLowGate.after (W.step i) (W.live i)) (sf_R W E (i+1) k)
          (W.scheduleFrom (i+1) k) := by
        rw [hclean i]; exact ih (i+1) (by omega)
      rw [sf_R_succ W E hclean i k]
      exact conn_seq h1 h2
  have hpk := conn_window_step_peak E.negation W k hclean hlive
  have e : sf_R W E 0 k =
      { tExact := ((List.range k).map fun i => W.windowT i).sum
        toffoli := ((List.range k).map fun i => W.windowToffoli i).sum
        peakQubits := max (W.live 0).card
          ((Finset.range k).sup fun i =>
            MLowGate.peakQubitsFor E.negation (W.step i) (W.live i))
        errorItems := ((List.range k).map fun i => W.windowErr i).flatten } := by
    unfold sf_R
    simp only [Nat.zero_add]
    rw [← hpk]; rfl
  rw [← e]
  exact key k 0 (by omega)

/-! ### `conn_module` -/

theorem conn_module {E : CostEnv} (M : ModuleProvider E) (ctx : Ctx)
    (hfits : M.fits ctx) (hnode : Honours E M.contract)
    (hlive : M.contract.inLive = ctx.live) :
    Sat E ctx.live M.contract.cost M.contract.den ∧
      M.contract.cost.peakQubits ≤ ctx.capacity M.slot := by
  refine ⟨?_, ?_⟩
  · rw [← hlive]; exact hnode.cost_exact
  · show M.contract.peak M.contract.inLive ≤ ctx.capacity M.slot
    rw [hlive]; exact M.fits_spec ctx hfits

/-! ### `module_compat` -/

theorem module_compat {E : CostEnv} (M : ModuleProvider E)
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (hP : M.lowerer.policy.Admissible) (ψ : qs.State)
    (hws : WorkspaceOKOf M.lowerer.need M.x M.z)
    (hclean : RecursiveWorkspaceCleanState qs M.x M.z ψ) :
    PhaseLoweringOffersReady qs (M.lowerer.plan M.phi M.x M.z) ψ ∧
      unitaryOf M.contract.den = some (M.lowerer.lowerSignedPhaseProd M.phi M.x M.z) ∧
      LowerGateClass.evalL (qs := qs) (M.lowerer.lowerSignedPhaseProd M.phi M.x M.z) ψ
        = qs.eval (Gate.SignedPhaseProd M.phi M.x M.z) ψ := by
  refine ⟨?_, ?_, ?_⟩
  · exact M.lowerer.ready qs hP M.phi M.x M.z ψ hws hclean
  · rw [M.den_eq]; rfl
  · exact PhaseProductLowerer.lowerSignedPhaseProd_correct qs M.lowerer hP M.phi M.x M.z ψ hws hclean

/-! ### `conn_overlay` -/

theorem conn_overlay {E : CostEnv} (σ : KScope) (f : Form) (c c' : CoreContract)
    (hform : OverlaySpec E σ f c c') (hc : Honours E c) :
    Honours E c' ∧ c'.inLive = c.inLive ∧ c'.outLive = c.outLive ∧
      ∃ item : ErrorItem, c'.err = c.err ++ [item] :=
  ⟨hform.honours, hform.in_live, hform.out_live, hform.one_item⟩

/-! ### `subst_sound` -/

private theorem sf_after_fill (K : CCtx) (L : Finset ℕ) {g g' : MLowGate}
    (hiface : MLowGate.after g (K.holeLive L) = MLowGate.after g' (K.holeLive L)) :
    MLowGate.after (K.fill g) L = MLowGate.after (K.fill g') L := by
  induction K generalizing L with
  | hole => exact hiface
  | seqL k b cb ih => exact congrArg (MLowGate.after b) (ih L hiface)
  | seqR a ca k ih => exact ih (MLowGate.after a L) hiface

theorem subst_sound {E : CostEnv} (K : CCtx) (L : Finset ℕ) {c' : Cost} {g g' : MLowGate}
    (hsides : K.SidesSat E L g)
    (hnew : Sat E (K.holeLive L) c' g')
    (hiface : MLowGate.after g (K.holeLive L) = MLowGate.after g' (K.holeLive L)) :
    Sat E L (K.cost c') (K.fill g') := by
  induction K generalizing L with
  | hole => exact hnew
  | seqL k b cb ih =>
    obtain ⟨hs1, hs2⟩ := hsides
    have ih' := ih L hs1 hnew hiface
    have e := sf_after_fill k L hiface
    exact conn_seq ih' (e ▸ hs2)
  | seqR a ca k ih =>
    obtain ⟨hs1, hs2⟩ := hsides
    exact conn_seq hs1 (ih (MLowGate.after a L) hs2 hnew hiface)

/-! ### `iface_lookup` -/

theorem iface_lookup {E : CostEnv} (Lk : LookupLowerer) (site : MLowGate)
    {cl cs cu : Cost}
    (hload : Sat E Lk.live cl Lk.load)
    (hsite : Sat E (MLowGate.after Lk.load Lk.live) cs site)
    (hunload : Sat E (MLowGate.after site (MLowGate.after Lk.load Lk.live)) cu Lk.unload)
    (hbill : cl.toffoli + cu.toffoli = Lk.toffoli ∧ cl.tExact + cu.tExact = Lk.tExact ∧
      cl.errorItems ++ cu.errorItems = Lk.err)
    (hcancel : MLowGate.after (.seq Lk.load (.seq site Lk.unload)) Lk.live = Lk.live) :
    Sat E Lk.live (Cost.seq cl (Cost.seq cs cu)) (.seq Lk.load (.seq site Lk.unload)) ∧
      (Cost.seq cl (Cost.seq cs cu)).toffoli = Lk.toffoli + cs.toffoli ∧
      (Cost.seq cl (Cost.seq cs cu)).tExact = Lk.tExact + cs.tExact ∧
      MLowGate.after (.seq Lk.load (.seq site Lk.unload)) Lk.live = Lk.live := by
  have h1 := conn_seq hsite hunload
  have h2 := conn_seq hload h1
  refine ⟨h2, ?_, ?_, hcancel⟩
  · simp only [Cost.seq_toffoli]
    have := hbill.1; omega
  · simp only [Cost.seq_tExact]
    have := hbill.2.1; linarith

end ForShor.Lowering.Tree
