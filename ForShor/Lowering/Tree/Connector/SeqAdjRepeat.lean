import ForShor.Lowering.Tree.Registry

/-!
# `Seq`, `Adj`, `Repeat`: the proved connectors

Everything here is proved (no `sorry`). The peak and live-set laws of `Adj` and
the `Seq` fold over a list come from the AP-1 sketch-first run
(`campaigns/2026-12_nextweek-lean/runs/AP-1/run01`, hardened check and audit
passed); the statements it refuted as first stated are kept, with their
kernel-checked negations, in `Connector/Refuted.lean`.

* `Seq`: `conn_seq` (two parts) and `conn_seq_list` / `conn_seq_list_nonempty`
  (a chain). The empty chain is the identity on `L`, whose exact peak is
  `L.card`, not `0`: the fold's base cost carries that peak.
* `Adj`: `conn_adj` (counts and price) and `conn_adj_full` (the whole `Sat`),
  with the reverse-walk laws `peak_adj`, `after_adj`, `wfM_adj`. They need the
  part's walk to be well formed (`wfM`, a field of `Honours`).
* `Repeat`: `conn_repeat`, `peak_repeat_clean`, `wfM_repM`; no `wfM` needed.
* `peak_ge_card`: a walk's peak is at least its entry live width.

None of these weakens a cost: every conclusion is `Sat` (exact peak, exact
Toffoli count, exact rational `tExact`, sound ledger) or an equation.
-/

namespace ForShor.Lowering.Tree

open Shor

/-! ## Structural walks -/

@[simp] theorem peak_seq (m : NegationMethod) (a b : MLowGate) (L : Finset ℕ) :
    MLowGate.peakQubitsFor m (.seq a b) L
      = max (MLowGate.peakQubitsFor m a L)
            (MLowGate.peakQubitsFor m b (MLowGate.after a L)) := rfl

@[simp] theorem toffoliCount_seq (m : NegationMethod) (a b : MLowGate) :
    toffoliCount m (.seq a b) = toffoliCount m a + toffoliCount m b := rfl

@[simp] theorem rotationAnglesM_seq (a b : MLowGate) :
    rotationAnglesM (.seq a b) = rotationAnglesM a + rotationAnglesM b := rfl

@[simp] theorem coherentM_seq (a b : MLowGate) :
    coherentM (.seq a b) = (coherentM a && coherentM b) := rfl

/-! ## `Seq` -/

/-- Expected T adds along `Seq`, as an exact rational: it is **not** rounded
here, only once at the root. -/
theorem conn_seq_texact_add (c₁ c₂ : Cost) :
    (Cost.seq c₁ c₂).tExact = c₁.tExact + c₂.tExact := rfl

/-- Toffolis add along `Seq`. -/
theorem conn_seq_toffoli_add (c₁ c₂ : Cost) :
    (Cost.seq c₁ c₂).toffoli = c₁.toffoli + c₂.toffoli := rfl

/-- **`conn_seq`**: staging preserves exact costing. The peak is the max of the
two walks, with the second started from the live set the first leaves. -/
theorem conn_seq {E : CostEnv} {L : Finset ℕ} {c₁ c₂ : Cost} {a b : MLowGate}
    (h₁ : Sat E L c₁ a) (h₂ : Sat E (MLowGate.after a L) c₂ b) :
    Sat E L (Cost.seq c₁ c₂) (.seq a b) where
  peak_eq := by rw [Cost.seq_peak, h₁.peak_eq, h₂.peak_eq, peak_seq]
  toffoli_eq := by rw [Cost.seq_toffoli, h₁.toffoli_eq, h₂.toffoli_eq, toffoliCount_seq]
  texact_eq := by
    rw [Cost.seq_tExact, h₁.texact_eq, h₂.texact_eq, Cost.seq_toffoli,
      rotationAnglesM_seq, Multiset.map_add, Multiset.sum_add]
    push_cast
    ring
  err_sound := E.errSound_seq h₁.err_sound h₂.err_sound

/-! ## `Adj`: counts and price -/

/-- A measured part has no adjoint: the `E:adjoint-of-measurement` refusal. -/
theorem adjM_eq_none_of_not_coherent : ∀ g : MLowGate, coherentM g = false → adjM g = none := by
  intro g
  induction g with
  | unitary g => intro h; exact absurd h (by simp [coherentM])
  | seq a b iha ihb =>
      intro h
      simp only [coherentM, Bool.and_eq_false_iff] at h
      rcases h with h | h
      · simp [adjM, iha h]
      · cases ha : adjM a with
        | none => simp [adjM, ha]
        | some a' => simp [adjM, ha, ihb h]
  | measureReset q => intro _; rfl
  | ffPhase q j => intro _; rfl

/-- The adjoint of a construction has the same Toffoli count. -/
theorem toffoliCount_adj (m : NegationMethod) (g : MLowGate) :
    ∀ h, adjM g = some h → toffoliCount m h = toffoliCount m g := by
  induction g with
  | unitary g =>
      intro h hh
      simp only [adjM, Option.some.injEq] at hh
      subst hh
      rfl
  | seq a b iha ihb =>
      intro h hh
      cases ha : adjM a with
      | none => simp [adjM, ha] at hh
      | some a' =>
        cases hb : adjM b with
        | none => simp [adjM, ha, hb] at hh
        | some b' =>
          simp only [adjM, ha, hb, Option.some.injEq] at hh
          subst hh
          rw [toffoliCount_seq, toffoliCount_seq, iha a' ha, ihb b' hb, Nat.add_comm]
  | measureReset q => intro h hh; simp [adjM] at hh
  | ffPhase q j => intro h hh; simp [adjM] at hh

/-- The adjoint's rotation angles are the body's, negated. -/
theorem rotationAnglesM_adj (g : MLowGate) :
    ∀ h, adjM g = some h → rotationAnglesM h = (rotationAnglesM g).map (fun a => -a) := by
  induction g with
  | unitary g =>
      intro h hh
      simp only [adjM, Option.some.injEq] at hh
      subst hh
      rfl
  | seq a b iha ihb =>
      intro h hh
      cases ha : adjM a with
      | none => simp [adjM, ha] at hh
      | some a' =>
        cases hb : adjM b with
        | none => simp [adjM, ha, hb] at hh
        | some b' =>
          simp only [adjM, ha, hb, Option.some.injEq] at hh
          subst hh
          rw [rotationAnglesM_seq, rotationAnglesM_seq, iha a' ha, ihb b' hb,
            Multiset.map_add, add_comm]
  | measureReset q => intro h hh; simp [adjM] at hh
  | ffPhase q j => intro h hh; simp [adjM] at hh

/-- An adjoint is priced exactly as its body: a rotation and its inverse cost
the same (`CostEnv.tOfAngle_neg`). -/
theorem rotationPrice_adj (E : CostEnv) (g h : MLowGate) (hh : adjM g = some h) :
    ((rotationAnglesM h).map E.tOfAngle).sum
      = ((rotationAnglesM g).map E.tOfAngle).sum := by
  rw [rotationAnglesM_adj g h hh, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro a _
  simpa using E.tOfAngle_neg a

/-- **`conn_adj`, cost half (proved).** The adjoint of a coherent, adjointable
part charges exactly what the part charges. The qubit half is `peak_adj` and
the whole `Sat` is `conn_adj_full`, below. -/
theorem conn_adj {E : CostEnv} {L : Finset ℕ} {c : Cost} {a h : MLowGate}
    (hsat : Sat E L c a) (hadj : adjM a = some h) :
    c.toffoli = toffoliCount E.negation h ∧
      c.tExact = E.tOfToffoli * (c.toffoli : ℚ) + ((rotationAnglesM h).map E.tOfAngle).sum ∧
      E.errSound c.errorItems h := by
  refine ⟨?_, ?_, E.errSound_adj hsat.err_sound hadj⟩
  · rw [hsat.toffoli_eq, toffoliCount_adj E.negation a h hadj]
  · rw [hsat.texact_eq, rotationPrice_adj E a h hadj]

/-! ## Peak lower bound -/

/-- On the library's walk, the peak is at least the entry and the exit widths. -/
theorem qc_card_le_peak (anc : LowGate → ℕ) :
    ∀ (g : LowGate) (d : Bool) (L : Finset ℕ),
      L.card ≤ QubitCount.peak anc g d L ∧
        (QubitCount.after g d L).card ≤ QubitCount.peak anc g d L := by
  intro g
  induction g
  case id => intro d L; simp [QubitCount.after, QubitCount.peak]
  case seq U V ihU ihV =>
      intro d L
      cases d
      · simp only [QubitCount.after, QubitCount.peak]
        refine ⟨?_, ?_⟩
        · exact (ihV false L).1.trans (le_max_left _ _)
        · exact (ihU false _).2.trans (le_max_right _ _)
      · simp only [QubitCount.after, QubitCount.peak]
        refine ⟨?_, ?_⟩
        · exact (ihU true L).1.trans (le_max_left _ _)
        · exact (ihV true _).2.trans (le_max_right _ _)
  case adj U ih => intro d L; exact ih (!d) L
  case zeroExtend r n =>
      intro d L; simp only [QubitCount.after, QubitCount.peak]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
  case signExtend r n =>
      intro d L; simp only [QubitCount.after, QubitCount.peak]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
  case zeroDealloc r n =>
      intro d L; simp only [QubitCount.after, QubitCount.peak]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
  case signDealloc r n =>
      intro d L; simp only [QubitCount.after, QubitCount.peak]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
  all_goals
    intro d L
    simp only [QubitCount.after, QubitCount.peak]
    exact ⟨(Finset.card_le_card Finset.subset_union_left).trans (Nat.le_add_right _ _),
      Nat.le_add_right _ _⟩

/-- The same for a measured construction. -/
theorem card_le_peak_pair (m : NegationMethod) (g : MLowGate) (L : Finset ℕ) :
    L.card ≤ MLowGate.peakQubitsFor m g L ∧
      (MLowGate.after g L).card ≤ MLowGate.peakQubitsFor m g L := by
  induction g generalizing L with
  | unitary g => exact qc_card_le_peak _ g true L
  | seq a b iha ihb =>
      simp only [MLowGate.peakQubitsFor, MLowGate.peak, MLowGate.after] at *
      exact ⟨(iha L).1.trans (le_max_left _ _), (ihb _).2.trans (le_max_right _ _)⟩
  | measureReset q =>
      simp only [MLowGate.peakQubitsFor, MLowGate.peak, MLowGate.after]
      exact ⟨Finset.card_le_card (Finset.subset_insert _ _), le_rfl⟩
  | ffPhase q j =>
      simp only [MLowGate.peakQubitsFor, MLowGate.peak, MLowGate.after]
      have := qc_card_le_peak (QubitCount.scratchFor m) (.Phase q 0) true L
      simp only [QubitCount.after, QubitCount.peak, LowGate.usedQubits] at this
      refine ⟨this.1, ?_⟩
      refine le_trans (Finset.card_le_card ?_) this.2
      intro x hx
      simp at hx ⊢
      tauto

/-- **`peak_ge_card` (AP-1 C4).** A walk's peak is at least its entry live width. -/
theorem peak_ge_card (m : NegationMethod) (g : MLowGate) (L : Finset ℕ) :
    L.card ≤ MLowGate.peakQubitsFor m g L := (card_le_peak_pair m g L).1

/-! ## The reverse walk of an adjoint (needs `wfM`) -/

/-- `wfM` along `Seq` is the two parts' `wfM`, the second from the first's exit. -/
theorem wfM_seq (a b : MLowGate) (L : Finset ℕ) :
    wfM (.seq a b) L ↔ wfM a L ∧ wfM b (MLowGate.after a L) := Iff.rfl

/-- **The reverse walk.** Run from where a well-formed part ended, its adjoint is
well formed, returns to where the part started, and reaches the same peak. The
`MLowGate` lift of `QubitCount.reverse`. -/
theorem wfM_reverse (m : NegationMethod) (a h : MLowGate) (L : Finset ℕ)
    (hwf : wfM a L) (hadj : adjM a = some h) :
    wfM h (MLowGate.after a L) ∧
      MLowGate.after h (MLowGate.after a L) = L ∧
      MLowGate.peakQubitsFor m h (MLowGate.after a L) = MLowGate.peakQubitsFor m a L := by
  induction a generalizing h L with
  | unitary g =>
      simp only [adjM, Option.some.injEq] at hadj
      subst hadj
      obtain ⟨h1, h2, h3⟩ := QubitCount.reverse (QubitCount.scratchFor m) g true L hwf
      simp only [Bool.not_true] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
  | seq a b iha ihb =>
      obtain ⟨hwa, hwb⟩ := hwf
      cases ha : adjM a with
      | none => simp [adjM, ha] at hadj
      | some a' =>
        cases hb : adjM b with
        | none => simp [adjM, ha, hb] at hadj
        | some b' =>
          simp only [adjM, ha, hb, Option.some.injEq] at hadj
          subst hadj
          obtain ⟨a1, a2, a3⟩ := iha a' L hwa ha
          obtain ⟨b1, b2, b3⟩ := ihb b' (MLowGate.after a L) hwb hb
          refine ⟨⟨b1, ?_⟩, ?_, ?_⟩
          · show wfM a' (MLowGate.after b' (MLowGate.after b (MLowGate.after a L)))
            rw [b2]; exact a1
          · show MLowGate.after a' (MLowGate.after b' (MLowGate.after b (MLowGate.after a L))) = L
            rw [b2]; exact a2
          · simp only [MLowGate.peakQubitsFor, MLowGate.peak, MLowGate.after] at *
            rw [b2, a3, b3, max_comm]
  | measureReset q => simp [adjM] at hadj
  | ffPhase q j => simp [adjM] at hadj

/-- **`peak_adj` (AP-1 C1, corrected).** For a well-formed part that returns its
live set, the adjoint's peak is the part's peak. The unconditional form is false
(`Refuted.peak_adj_unconditional`). -/
theorem peak_adj (m : NegationMethod) (a h : MLowGate) (L : Finset ℕ)
    (hwf : wfM a L) (hadj : adjM a = some h) (hclean : MLowGate.after a L = L) :
    MLowGate.peakQubitsFor m h L = MLowGate.peakQubitsFor m a L := by
  have := (wfM_reverse m a h L hwf hadj).2.2
  rwa [hclean] at this

/-- **`after_adj` (AP-1 C2, corrected).** The adjoint of a well-formed clean part
is clean. The unconditional form is false (`Refuted.after_adj_unconditional`). -/
theorem after_adj (a h : MLowGate) (L : Finset ℕ)
    (hwf : wfM a L) (hadj : adjM a = some h) (hclean : MLowGate.after a L = L) :
    MLowGate.after h L = L := by
  have := (wfM_reverse .oneQubit a h L hwf hadj).2.1
  rwa [hclean] at this

/-- `Adj` preserves `wfM`: the adjoint of a well-formed clean part is well formed
from the same live set. -/
theorem wfM_adj (a h : MLowGate) (L : Finset ℕ)
    (hwf : wfM a L) (hadj : adjM a = some h) (hclean : MLowGate.after a L = L) :
    wfM h L := by
  have := (wfM_reverse .oneQubit a h L hwf hadj).1
  rwa [hclean] at this

/-- **`conn_adj_full` (AP-1 C6, corrected).** The adjoint of a well-formed clean
part is exactly costed by the part's own cost: same peak, same Toffolis, same
`tExact`, same ledger. The form without `wfM` is false
(`Refuted.conn_adj_full_unconditional`). -/
theorem conn_adj_full {E : CostEnv} {L : Finset ℕ} {c : Cost} {a h : MLowGate}
    (hwf : wfM a L) (hsat : Sat E L c a) (hadj : adjM a = some h)
    (hclean : MLowGate.after a L = L) : Sat E L c h := by
  obtain ⟨h1, h2, h3⟩ := conn_adj hsat hadj
  refine ⟨?_, h1, h2, h3⟩
  rw [peak_adj E.negation a h L hwf hadj hclean]; exact hsat.peak_eq


/-! ## `Repeat` -/

@[simp] theorem repM_zero (g : MLowGate) : repM 0 g = .unitary .id := rfl
@[simp] theorem repM_succ (k : ℕ) (g : MLowGate) : repM (k + 1) g = .seq g (repM k g) := rfl

/-- Toffolis scale with the repetition count. -/
theorem toffoliCount_rep (m : NegationMethod) (k : ℕ) (g : MLowGate) :
    toffoliCount m (repM k g) = k * toffoliCount m g := by
  induction k with
  | zero =>
      have h0 : toffoliCount m (repM 0 g) = 0 := rfl
      rw [h0, Nat.zero_mul]
  | succ k ih => rw [repM_succ, toffoliCount_seq, ih, Nat.succ_mul, Nat.add_comm]

/-- Rotation angles scale with the repetition count. -/
theorem rotationAnglesM_rep (k : ℕ) (g : MLowGate) :
    rotationAnglesM (repM k g) = k • rotationAnglesM g := by
  induction k with
  | zero =>
      have h0 : rotationAnglesM (repM 0 g) = 0 := rfl
      rw [h0, zero_nsmul]
  | succ k ih => rw [repM_succ, rotationAnglesM_seq, ih, succ_nsmul, add_comm]

/-- `k ≥ 1` clean repetitions peak where one copy peaks. -/
theorem peak_repM (m : NegationMethod) (g : MLowGate) (L : Finset ℕ)
    (hclean : MLowGate.after g L = L) :
    ∀ j, MLowGate.peakQubitsFor m (repM (j + 1) g) L = MLowGate.peakQubitsFor m g L := by
  intro j
  induction j with
  | zero =>
      rw [repM_succ, peak_seq, hclean]
      have : MLowGate.peakQubitsFor m (repM 0 g) L = L.card := by
        simp [MLowGate.peakQubitsFor, MLowGate.peak, QubitCount.peak]
      rw [this]
      exact max_eq_left (peak_ge_card m g L)
  | succ j ih =>
      rw [repM_succ, peak_seq, hclean, ih, max_self]

/-- **`peak_repeat_clean`.** A clean part repeated `k ≥ 1` times peaks exactly
where one copy peaks. (`k = 0` is the identity, whose peak is `L.card`.) -/
theorem peak_repeat_clean (m : NegationMethod) (g : MLowGate) (L : Finset ℕ) (k : ℕ)
    (hclean : MLowGate.after g L = L) (hk : 1 ≤ k) :
    MLowGate.peakQubitsFor m (repM k g) L = MLowGate.peakQubitsFor m g L := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact peak_repM m g L hclean j

/-- **`conn_repeat` (AP-1 C3).** `k ≥ 1` clean repetitions cost `k` times the
counts, peak unchanged, and carry `k` copies of each error item. The ledger
comes from `CostEnv.errSound_seq` and `errSound_id` alone. -/
theorem conn_repeat {E : CostEnv} {L : Finset ℕ} {c : Cost} {g : MLowGate} (k : ℕ)
    (hsat : Sat E L c g) (hclean : MLowGate.after g L = L) (hk : 1 ≤ k) :
    Sat E L (Cost.rep k c) (repM k g) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have herr : ∀ i, E.errSound ((List.replicate (i + 1) c.errorItems).flatten)
      (repM (i + 1) g) := by
    intro i
    induction i with
    | zero =>
        have := E.errSound_seq hsat.err_sound E.errSound_id
        simpa [repM] using this
    | succ i ih =>
        rw [List.replicate_succ, List.flatten_cons]
        exact E.errSound_seq hsat.err_sound ih
  refine ⟨?_, ?_, ?_, herr j⟩
  · rw [peak_repM E.negation g L hclean j]; exact hsat.peak_eq
  · simp only [Cost.rep]
    rw [toffoliCount_rep, hsat.toffoli_eq]
  · simp only [Cost.rep]
    rw [rotationAnglesM_rep, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]
    have := hsat.texact_eq
    push_cast
    rw [this]; ring

/-- `Repeat` preserves `wfM` for a clean part. -/
theorem wfM_repM (g : MLowGate) (L : Finset ℕ) (hwf : wfM g L)
    (hclean : MLowGate.after g L = L) : ∀ k, wfM (repM k g) L := by
  intro k
  induction k with
  | zero => simp [repM, wfM, QubitCount.WellFormed]
  | succ k ih =>
      rw [repM_succ, wfM_seq, hclean]
      exact ⟨hwf, ih⟩

/-! ## `Seq` over a chain (AP-1 C5, corrected) -/

/-- A chain of exactly costed parts: part `i` is costed from the live set the
parts before it leave. -/
def SatChain (E : CostEnv) : Finset ℕ → List MLowGate → List Cost → Prop
  | _, [], [] => True
  | L, g :: gs, c :: cs => Sat E L c g ∧ SatChain E (MLowGate.after g L) gs cs
  | _, _, _ => False

/-- The live set after walking a chain. -/
def chainAfter (L : Finset ℕ) (gs : List MLowGate) : Finset ℕ :=
  gs.foldl (fun L g => MLowGate.after g L) L

/-- The identity on `L` is exactly costed by zero counts and peak `L.card`. -/
theorem sat_id (E : CostEnv) (L : Finset ℕ) :
    Sat E L { peakQubits := L.card } (.unitary .id) where
  peak_eq := by simp [MLowGate.peakQubitsFor, MLowGate.peak, QubitCount.peak]
  toffoli_eq := rfl
  texact_eq := by
    show (0:ℚ) = E.tOfToffoli * ((0:ℕ):ℚ) + ((rotationAngles .id).map E.tOfAngle).sum
    simp [rotationAngles]
  err_sound := E.errSound_id

/-- **`conn_seq_list`.** A chain is exactly costed by the `Cost.seq` fold whose
base is the identity's exact cost at the chain's exit (peak `(chainAfter L gs).card`).
With the base `{}` the statement is false for the empty chain
(`Refuted.conn_seq_list_empty_base`). -/
theorem conn_seq_list (E : CostEnv) (L : Finset ℕ) (gs : List MLowGate)
    (cs : List Cost) (hlen : gs.length = cs.length) (hch : SatChain E L gs cs) :
    Sat E L (cs.foldr Cost.seq { peakQubits := (chainAfter L gs).card })
      (gs.foldr MLowGate.seq (.unitary .id)) := by
  induction gs generalizing L cs with
  | nil =>
      cases cs with
      | nil => exact sat_id E L
      | cons c cs => simp at hlen
  | cons g gs ih =>
      cases cs with
      | nil => simp at hlen
      | cons c cs =>
          obtain ⟨hs, hch'⟩ := hch
          have hlen' : gs.length = cs.length := by simpa using hlen
          exact conn_seq hs (ih _ _ hlen' hch')

/-- **`conn_seq_list_nonempty`.** For a non-empty chain the base `{}` is exact:
the exit width never exceeds the last part's peak. -/
theorem conn_seq_list_nonempty (E : CostEnv) (L : Finset ℕ) (gs : List MLowGate)
    (cs : List Cost) (hne : gs ≠ []) (hlen : gs.length = cs.length)
    (hch : SatChain E L gs cs) :
    Sat E L (cs.foldr Cost.seq {}) (gs.foldr MLowGate.seq (.unitary .id)) := by
  induction gs generalizing L cs with
  | nil => exact absurd rfl hne
  | cons g gs ih =>
      cases cs with
      | nil => simp at hlen
      | cons c cs =>
          obtain ⟨hs, hch'⟩ := hch
          by_cases hgs : gs = []
          · subst hgs
            have hcs : cs = [] := by simpa using hlen.symm
            subst hcs
            have h2 := conn_seq hs (sat_id E (MLowGate.after g L))
            have hpk := card_le_peak_pair E.negation g L
            have heq : Cost.seq c { peakQubits := (MLowGate.after g L).card } = Cost.seq c {} := by
              have : max c.peakQubits (MLowGate.after g L).card = c.peakQubits := by
                rw [hs.peak_eq]; exact max_eq_left hpk.2
              simp [Cost.seq, this]
            rw [heq] at h2
            simpa using h2
          · have hlen' : gs.length = cs.length := by simpa using hlen
            exact conn_seq hs (ih _ _ hgs hlen' hch')

end ForShor.Lowering.Tree
