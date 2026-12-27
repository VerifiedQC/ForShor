import ForShor.Lowering.Tree.Registry

/-!
# Connector statements

The nine connectors of Shared Interfaces v2, as statements over `Sat` and
`Honours`. Each one says: given that the parts' costs are exactly the costs of
the parts' constructions, the composed cost is exactly the cost of the composed
construction.

**What is proved here, by hand:** the structural walks (`peak_seq`,
`toffoliCount_seq`, `rotationAnglesM_seq`), cost additivity of `Seq`
(`conn_seq_texact_add`, `conn_seq`), the count laws of `Repeat`, the
count-and-price laws of `Adj` (`toffoliCount_adj`, `rotationPrice_adj`) and the
two refusals that fall out of the grammar (`adjM_eq_none_of_not_coherent`,
`coherentM_seq`).

**What is left as a `sorry`, and for which paid run:** the statements marked
`adjoint` (`conn_adj`, `conn_repeat` peak), `control` (`conn_ctrl`), `composite`
(`conn_tree_node`, `conn_module`, `conn_overlay`, `conn_par`,
`conn_window_step`). The channel layer that instantiates `CostEnv.errSound`
for measured and sampled parts is a separate, later step, and is NOT stated here.

Every `sorry` below is a statement only: none of them is used to prove anything
else in this namespace.
-/

namespace ForShor.Lowering.Tree

open Shor

/-! ## Structural walks (proved) -/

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

/-! ## `Seq` (proved) -/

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

/-! ## `Adj` (counts and price proved; the peak walk is open) -/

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
part charges exactly what the part charges. The qubit half is the reverse-walk
statement `peak_adj` below (open). -/
theorem conn_adj {E : CostEnv} {L : Finset ℕ} {c : Cost} {a h : MLowGate}
    (hsat : Sat E L c a) (hadj : adjM a = some h) :
    c.toffoli = toffoliCount E.negation h ∧
      c.tExact = E.tOfToffoli * (c.toffoli : ℚ) + ((rotationAnglesM h).map E.tOfAngle).sum ∧
      E.errSound c.errorItems h := by
  refine ⟨?_, ?_, E.errSound_adj hsat.err_sound hadj⟩
  · rw [hsat.toffoli_eq, toffoliCount_adj E.negation a h hadj]
  · rw [hsat.texact_eq, rotationPrice_adj E a h hadj]

/-- **`peak_adj` (open).** The reverse walk: for a part that returns its live
set (`clean`), the adjoint's peak is the part's peak. Anchor:
`QubitCount.peak` walks `adj` backwards by construction
(`Implementation/QubitCount/Statement.lean`, the `.adj U, d, L` case). -/
theorem peak_adj (m : NegationMethod) (a h : MLowGate) (L : Finset ℕ)
    (hadj : adjM a = some h) (hclean : MLowGate.after a L = L) :
    MLowGate.peakQubitsFor m h L = MLowGate.peakQubitsFor m a L := by
  sorry

/-! ## `Repeat` (counts proved; the peak law is open) -/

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

/-- **`conn_repeat` (open).** `k` clean repetitions cost `k` times the counts,
peak unchanged, and carry `k` copies of each error item. The peak half needs
`L.card ≤ peak g L` from the library's walk. -/
theorem conn_repeat {E : CostEnv} {L : Finset ℕ} {c : Cost} {g : MLowGate} (k : ℕ)
    (hsat : Sat E L c g) (hclean : MLowGate.after g L = L) (hk : 1 ≤ k) :
    Sat E L (Cost.rep k c) (repM k g) := by
  sorry

/-! ## `Ctrl` (open) -/

/-- **`conn_ctrl` (open).** A node that is coherent and applies an exact phase
offers a controlled form, and the tree charges exactly that form's contract.
Anchors: `Policy.cSignedPlan` readiness through
`Shor.PhaseProductLowerer.cready` (`Implementation/Lowerer/Statement.lean:71`). -/
theorem conn_ctrl {E : CostEnv} (c : NodeContract) (cc : CoreContract)
    (hctrl : c.ctrl? = some cc)
    (hc : Honours E c.toCoreContract)
    (hcoh : c.coherent = true) (hphase : c.phaseExact = true) :
    Honours E cc ∧ cc.controlled = true ∧ cc.inLive ⊆ c.inLive ∪ cc.inLive := by
  sorry

/-- **`conn_ctrl` refusal (open).** A measured body has no controlled form:
`E:measure-under-control`. -/
theorem conn_ctrl_refuses_measured {E : CostEnv} (c : NodeContract)
    (hc : Honours E c.toCoreContract) (hm : coherentM c.den = false) :
    c.ctrl? = none := by
  sorry

/-! ## `Par` (open) -/

/-- **`conn_par` (open).** For parts on disjoint qubits, run as one block, the
disjoint qubit count is the SUM of the parallel windows' peaks, while counts
add; with a serial remainder the law is
`Q = Σ over the parallel windows + max over the serial parts`
(`conn_par_windows`). -/
theorem conn_par {E : CostEnv} {L₁ L₂ : Finset ℕ} {c₁ c₂ : Cost} {a b : MLowGate}
    (hdis : Disjoint (MLowGate.reach a ∪ L₁) (MLowGate.reach b ∪ L₂))
    (h₁ : Sat E L₁ c₁ a) (h₂ : Sat E L₂ c₂ b) :
    Sat E (L₁ ∪ L₂) (Cost.par c₁ c₂) (.seq a b) := by
  sorry

/-- **`conn_par_windows` (open).** The general form: `windows` run on pairwise
disjoint qubit sets and `serial` run one after another on shared qubits, so the
peak is the sum over the windows plus the max over the serial parts. -/
theorem conn_par_windows (m : NegationMethod)
    (windows serial : List (MLowGate × Finset ℕ))
    (hdis : windows.Pairwise fun u v => Disjoint (MLowGate.reach u.1 ∪ u.2)
      (MLowGate.reach v.1 ∪ v.2))
    (g : MLowGate) (L : Finset ℕ)
    (hg : g = (windows ++ serial).foldr (fun u acc => MLowGate.seq u.1 acc) (.unitary .id))
    (hL : L = (windows ++ serial).foldr (fun u acc => u.2 ∪ acc) ∅) :
    MLowGate.peakQubitsFor m g L
      = (windows.map fun u => MLowGate.peakQubitsFor m u.1 u.2).sum
        + (serial.map fun u => MLowGate.peakQubitsFor m u.1 u.2).foldr max 0 := by
  sorry

/-! ## `TreeNode` (open) -/

/-- The construction of a tree node: the children, then the node's own block. -/
def denOfChildren : List CoreContract → MLowGate
  | [] => .unitary .id
  | c :: cs => .seq c.den (denOfChildren cs)

/-- **`conn_tree_node` (open).** Peak = max over the children + the node's own
block + the borrowed widths `dx + dz`; counts = the children's counts + the
node's own. This is the statement the Rust `Summary::include` must equal.
Anchors: `peakNeed` (`QubitCount/Proofs/TreePeak.lean:382`) and
`signedPlanOf_ready` (`PhaseProduct/Tree.lean:1166`). -/
theorem conn_tree_node {E : CostEnv} (own : CoreContract) (cs : List CoreContract)
    (dx dz : ℕ) (L : Finset ℕ)
    (hown : Honours E own) (hcs : ∀ c ∈ cs, Honours E c) :
    Sat E L
      { tExact := own.tExact + (cs.map (fun c => c.tExact)).sum
        toffoli := own.toffoli + (cs.map (fun c => c.toffoli)).sum
        peakQubits :=
          (cs.map (fun c => c.peak c.inLive)).foldr max 0 + own.peak own.inLive + (dx + dz)
        errorItems := own.err ++ (cs.map (fun c => c.err)).flatten }
      (.seq (denOfChildren cs) own.den) := by
  sorry

/-! ## `WindowStep` (open; the windowed catalog depends on the peak/lifetime law) -/

/-- A windowed lowerer: the circuit, entry live set, and billed cost of each
window of a schedule. -/
structure WindowedLowerer where
  spec : WindowSpec
  step : ℕ → MLowGate
  live : ℕ → Finset ℕ
  windowT : ℕ → ℚ
  windowToffoli : ℕ → ℕ
  windowErr : ℕ → List ErrorItem

namespace WindowedLowerer

/-- `k` windows from index `i`. -/
def scheduleFrom (W : WindowedLowerer) : ℕ → ℕ → MLowGate
  | _, 0 => .unitary .id
  | i, k + 1 => .seq (W.step i) (scheduleFrom W (i + 1) k)

/-- The whole schedule. -/
def schedule (W : WindowedLowerer) (k : ℕ) : MLowGate := W.scheduleFrom 0 k

end WindowedLowerer

/-- **`conn_window_step`, peak and lifetime law (open).** Each window returns
the qubits it borrowed before the next one starts (`hclean`), so the peaks do
NOT accumulate: the schedule's peak is the largest single window's peak (and at
least the entry live width). This is the law the windowed catalog sites need.
Anchor: `query_correct` (`Extensions/VE2/Windowed/ChunkResult.lean:9`). -/
theorem conn_window_step_peak (m : NegationMethod) (W : WindowedLowerer) (k : ℕ)
    (hclean : ∀ i, MLowGate.after (W.step i) (W.live i) = W.live (i + 1))
    (hlive : ∀ i, W.live i = W.live 0) :
    MLowGate.peakQubitsFor m (W.schedule k) (W.live 0)
      = max (W.live 0).card
          ((Finset.range k).sup fun i => MLowGate.peakQubitsFor m (W.step i) (W.live i)) := by
  sorry

/-- **`conn_window_step` (open).** The schedule is billed per window, with the
deterministic per-schedule total `Σ_w windowT w` — exact rationals, summed, and
rounded only at the root. -/
theorem conn_window_step {E : CostEnv} (W : WindowedLowerer) (k : ℕ)
    (hstep : ∀ i < k,
      Sat E (W.live i)
        { tExact := W.windowT i, toffoli := W.windowToffoli i
          peakQubits := MLowGate.peakQubitsFor E.negation (W.step i) (W.live i)
          errorItems := W.windowErr i } (W.step i))
    (hclean : ∀ i, MLowGate.after (W.step i) (W.live i) = W.live (i + 1)) :
    Sat E (W.live 0)
      { tExact := ((List.range k).map fun i => W.windowT i).sum
        toffoli := ((List.range k).map fun i => W.windowToffoli i).sum
        peakQubits := MLowGate.peakQubitsFor E.negation (W.schedule k) (W.live 0)
        errorItems := ((List.range k).map fun i => W.windowErr i).flatten }
      (W.schedule k) := by
  sorry

/-! ## `Module` (open) -/

/-- A provider plugged into a slot: the library lowerer it is, the contract it
claims, and when it fits the slot. -/
structure ModuleProvider (E : CostEnv) where
  slot : SlotId
  lowerer : Shor.PhaseProductLowerer
  contract : CoreContract
  fits : Ctx → Prop

/-- **`conn_module` (open).** A `Module` boundary is cost-transparent: the slot
contributes exactly the provider's contract, and the provider's peak fits the
slot's capacity. Compatibility is the library's readiness obligation, to be
discharged through `PhaseProductLowerer.ready` / `.cready`
(`Implementation/Lowerer/Statement.lean:71`) and `lowerGate_correctness`
(`Implementation/Lowerer/Compiler.lean:101`). -/
theorem conn_module {E : CostEnv} (M : ModuleProvider E) (ctx : Ctx)
    (hfits : M.fits ctx) (hnode : Honours E M.contract)
    (hlive : M.contract.inLive = ctx.live) :
    Sat E ctx.live M.contract.cost M.contract.den ∧
      M.contract.cost.peakQubits ≤ ctx.capacity M.slot := by
  sorry

/-! ## `Overlay` (open) -/

/-- **`conn_overlay` (open).** An overlay `{scope, form}` lowers inside its own
ledger item: it keeps the interface of the node it overlays and adds exactly one
error item. The per-form fact `FormSound σ f c c'` is a hypothesis, discharged
per form by the `node_sound_overlay_*` lemmas. -/
theorem conn_overlay {E : CostEnv} (σ : KScope) (f : Form) (c c' : CoreContract)
    (FormSound : KScope → Form → CoreContract → CoreContract → Prop)
    (hform : FormSound σ f c c')
    (hiface : c'.inLive = c.inLive ∧ c'.outLive = c.outLive)
    (hc : Honours E c) :
    Honours E c' ∧ ∃ item : ErrorItem, c'.err = c.err ++ [item] := by
  sorry


/-! ## Named statements the plan's interface list requires -/

/-- **`approx_seq` (proved).** Operator-norm errors add along a stage: replacing
each factor by an approximation costs at most the sum of the two errors, when
the factors are contractions (as unitaries are). -/
theorem approx_seq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U₁ U₂ V₁ V₂ : H →L[ℂ] H) (hU : ‖U₂‖ ≤ 1) (hV : ‖V₁‖ ≤ 1) :
    ‖U₂.comp U₁ - V₂.comp V₁‖ ≤ ‖U₁ - V₁‖ + ‖U₂ - V₂‖ := by
  have hsplit : U₂.comp U₁ - V₂.comp V₁ = U₂.comp (U₁ - V₁) + (U₂ - V₂).comp V₁ := by
    ext x
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, map_sub]
  rw [hsplit]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
    exact mul_le_of_le_one_left (norm_nonneg _) hU
  · refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
    exact mul_le_of_le_one_right (norm_nonneg _) hV

/-- **`peak_repeat_clean` (open).** A clean part repeated `k ≥ 1` times peaks
exactly where one copy peaks. -/
theorem peak_repeat_clean (m : NegationMethod) (g : MLowGate) (L : Finset ℕ) (k : ℕ)
    (hclean : MLowGate.after g L = L) (hk : 1 ≤ k) :
    MLowGate.peakQubitsFor m (repM k g) L = MLowGate.peakQubitsFor m g L := by
  sorry

/-- **`subst_sound` (open).** Tree substitution: replacing a part by a part with
a compatible contract and an exactly costed construction leaves the whole exactly
costed. Used by the compose/substitute decoders; v2 has no `Substitute`
connector, so this is a lemma, not a connector. -/
theorem subst_sound {E : CostEnv} {L : Finset ℕ} {c c' : Cost} {g g' : MLowGate}
    (hold : Sat E L c g) (hnew : Sat E L c' g')
    (hiface : MLowGate.after g L = MLowGate.after g' L) :
    ∀ (ctx : MLowGate → MLowGate),
      (∀ u v, MLowGate.after u L = MLowGate.after v L →
        MLowGate.after (ctx u) L = MLowGate.after (ctx v) L) →
      ∃ d : Cost, Sat E L d (ctx g') := by
  sorry

/-- A lookup provider's interface: the table circuit, its uncomputation, and the
cost it bills. -/
structure LookupLowerer where
  load : MLowGate
  unload : MLowGate
  live : Finset ℕ
  tExact : ℚ
  toffoli : ℕ
  err : List ErrorItem

/-- **`iface_lookup` (open).** A lookup lowers to load-site-unload with the
table's own ancillas returned, so the site sees the live set it entered with,
and the pair is billed once. Anchor: `eval_lookup_three_cancel_ket`
(`Extensions/W1/Lookup.lean:776`). It is instantiated per lookup provider. -/
theorem iface_lookup {E : CostEnv} (Lk : LookupLowerer) (site : MLowGate)
    (hload : MLowGate.after Lk.load Lk.live = MLowGate.after Lk.load Lk.live)
    (hcancel : MLowGate.after (.seq Lk.load (.seq site Lk.unload)) Lk.live = Lk.live) :
    Sat E Lk.live
      { tExact := Lk.tExact, toffoli := Lk.toffoli
        peakQubits :=
          MLowGate.peakQubitsFor E.negation (.seq Lk.load (.seq site Lk.unload)) Lk.live
        errorItems := Lk.err }
      (.seq Lk.load (.seq site Lk.unload)) := by
  sorry

end ForShor.Lowering.Tree
