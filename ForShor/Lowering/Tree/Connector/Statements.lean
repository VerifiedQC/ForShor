import ForShor.Lowering.Tree.Connector.SeqAdjRepeat
import ForShor.Lowering.Tree.Connector.Refuted

/-!
# Connector statements

The nine connectors of Shared Interfaces v2, as statements over `Sat` and
`Honours`. Each one says: given that the parts' costs are exactly the costs of
the parts' constructions, the composed cost is exactly the cost of the composed
construction.

**Proved, in `Connector/SeqAdjRepeat.lean`:** the structural walks, `Seq`
(`conn_seq`, `conn_seq_list`, `conn_seq_list_nonempty`), `Adj` (`conn_adj`,
`conn_adj_full`, `peak_adj`, `after_adj`, `wfM_adj`), `Repeat` (`conn_repeat`,
`peak_repeat_clean`, `wfM_repM`) and `peak_ge_card`. The forms AP-1 refuted are
in `Connector/Refuted.lean`.

**Left as a `sorry`, and for which paid run:** `control` (`conn_ctrl`,
`conn_ctrl_refuses_measured`, `conn_ctrl_seq`, `conn_ctrl_lib`, `ctrlSem_id`;
re-run AP-2b against the corrected statements below), `composite`
(`conn_tree_node`, `conn_module`, `conn_overlay`, `conn_par`,
`conn_par_windows`, `conn_window_step_peak`, `conn_window_step`; AP-3), and
`subst_sound`, `iface_lookup`. The channel layer that instantiates
`CostEnv.errSound` for measured and sampled parts is a separate step (AP-4) and
is NOT stated here.

Every `sorry` below is a statement only: none of them is used to prove anything
else in this namespace.
-/

namespace ForShor.Lowering.Tree

open Shor

/-! ## `Ctrl` (open; corrected 2026-12-27 after AP-2, whose proofs are NOT imported)

AP-2 (audit failed, so evidence only) showed the first statements false:

* **C1** `conn_ctrl` derived `Honours E cc` from the body's `Honours`. False:
  `ctrl?` is free data, so nothing links `cc` to the body. A contract error, not a
  degenerate object: the controlled form's exact cost is NOT a function of the
  body's, so it must be the provider's own obligation. It is now `CtrlSpec`, which
  carries `Honours E cc` and the EXACT CONSTRUCTION `CtrlSem q c.den cc.den`.
* **C2** `conn_ctrl_refuses_measured` from `Honours` alone. False for the same
  reason; it now follows from `CtrlSpec` (a controlled form has a unitary body).
* **C3** control is cost-monotone. False, and NOT restored: a non-minimal body
  (e.g. `Toffoli ;; Toffoli`) has a cheaper exact controlled form. Each form is
  priced by its own exact contract, so no monotonicity law is needed.

AP-2's repair (`CtrlForm`/`CtrlLaws`) was rejected here: its laws were cost
inequalities only, so it did not pin the controlled CONSTRUCTION, and its extra
`CostEnv` law (a body's ledger is sound for its controlled form) is false for a
sampled-synthesis environment, where the controlled form has other rotations. -/

/-- The single `LowGate` of a measurement-free construction. -/
def unitaryOf : MLowGate → Option LowGate
  | .unitary g => some g
  | .seq a b =>
      match unitaryOf a, unitaryOf b with
      | some u, some v => some (.seq u v)
      | _, _ => none
  | .measureReset _ => none
  | .ffPhase _ _ => none

/-- **Exact construction of a controlled form.** `g'` is `g` controlled on qubit
`q`, in every low-gate semantics: on the control-`0` subspace `g'` is the
identity; on the control-`1` subspace it acts as `g`, and `g` keeps that
subspace. This is the library's `Readout.ControlledOn`
(`Implementation/Readout/Proofs/Deferred.lean:170`) for the pair `(g, g')`,
stated through `LowerGateClass.evalL`. -/
def CtrlSem (q : ℕ) (g g' : MLowGate) : Prop :=
  ∃ u u' : LowGate, unitaryOf g = some u ∧ unitaryOf g' = some u' ∧
    ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
      (ψ : qs.State),
      LowerGateClass.evalL u' (MeasureClass.measProj (qubitReg q) 0 ψ)
          = MeasureClass.measProj (qubitReg q) 0 ψ ∧
      LowerGateClass.evalL u' (MeasureClass.measProj (qubitReg q) 1 ψ)
          = LowerGateClass.evalL u (MeasureClass.measProj (qubitReg q) 1 ψ) ∧
      MeasureClass.measProj (qubitReg q) 1
          (LowerGateClass.evalL u (MeasureClass.measProj (qubitReg q) 1 ψ))
        = LowerGateClass.evalL u (MeasureClass.measProj (qubitReg q) 1 ψ)

/-- **The validator obligation of a controlled form.** `cc` is the `q`-controlled
form of the node `c`: its own exact cost of its own exact construction
(`Honours E cc`), flagged controlled, entered and left with the control qubit
added to the body's live sets, the control fresh for the body, and its
construction semantically the controlled body (`CtrlSem`). -/
structure CtrlSpec (E : CostEnv) (q : ℕ) (c cc : CoreContract) : Prop where
  honours : Honours E cc
  controlled : cc.controlled = true
  fresh : q ∉ MLowGate.reach c.den ∧ q ∉ c.inLive
  in_live : cc.inLive = insert q c.inLive
  out_live : cc.outLive = insert q c.outLive
  sem : CtrlSem q c.den cc.den

/-- **The compatibility half every provider proves** (the corrected
`NodeCtrlSoundStatement`): every controlled form it offers meets `CtrlSpec` at
some control qubit. `design_sound` takes this in place of `csound`. -/
def NodeCtrlSpecStatement (E : CostEnv) (wf : Params → Ctx → Prop)
    (lower : Params → Ctx → NodeContract) : Prop :=
  ∀ (p : Params) (ctx : Ctx), wf p ctx →
    ∀ cc ∈ (lower p ctx).ctrl?, ∃ q, CtrlSpec E q (lower p ctx).toCoreContract cc

/-- **`ctrlSem_id` (open).** The identity's controlled form is the identity
(non-vacuity of `CtrlSem`). -/
theorem ctrlSem_id (q : ℕ) : CtrlSem q (.unitary .id) (.unitary .id) := by
  sorry

/-- **`conn_ctrl` (open, corrected).** Under `Ctrl`, the tree charges exactly the
controlled form's contract: `cc` is exactly costed on its own construction,
entered with the control added, and the body is measurement-free. -/
theorem conn_ctrl {E : CostEnv} (q : ℕ) (c : NodeContract) (cc : CoreContract)
    (hctrl : c.ctrl? = some cc)
    (hc : Honours E c.toCoreContract)
    (hspec : CtrlSpec E q c.toCoreContract cc) :
    Honours E cc ∧ cc.controlled = true ∧ cc.inLive = insert q c.inLive ∧
      coherentM c.den = true ∧ coherentM cc.den = true ∧
      Sat E cc.inLive cc.cost cc.den := by
  sorry

/-- **`conn_ctrl_refuses_measured` (open, corrected).** A measured body has no
controlled form: `E:measure-under-control`. -/
theorem conn_ctrl_refuses_measured {E : CostEnv} (c : NodeContract)
    (hspec : ∀ cc ∈ c.ctrl?, ∃ q, CtrlSpec E q c.toCoreContract cc)
    (hm : coherentM c.den = false) :
    c.ctrl? = none := by
  sorry

/-- **`conn_ctrl_seq` (open).** Control composes with `Seq`: the controlled forms
of the parts, staged, are the controlled form of the stage, exactly costed by
`Cost.seq`. -/
theorem conn_ctrl_seq {E : CostEnv} {q : ℕ} {L : Finset ℕ} {a b a' b' : MLowGate}
    {ca cb : Cost}
    (ha : CtrlSem q a a') (hb : CtrlSem q b b')
    (hsa : Sat E (insert q L) ca a')
    (hsb : Sat E (MLowGate.after a' (insert q L)) cb b') :
    CtrlSem q (.seq a b) (.seq a' b') ∧
      Sat E (insert q L) (Cost.seq ca cb) (.seq a' b') := by
  sorry

/-- **`conn_ctrl_lib` (open).** Compatibility with the library lowerer: a
`PhaseProductLowerer`'s controlled plan is ready and lowers to the controlled
gate, so a controlled phase-product contract is the library's construction. -/
theorem conn_ctrl_lib (P : PhaseProductLowerer) (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] [LowerGateClass qs] (hP : P.policy.Admissible)
    (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State)
    (hws : CWorkspaceOKOf P.need ctrl x z) (hclean : RecursiveWorkspaceCleanState qs x z ψ) :
    PhaseLoweringOffersReady qs (P.cplan ctrl phi x z) ψ ∧
    LowerGateClass.evalL (qs := qs) (P.lowerCSignedPhaseProd ctrl phi x z) ψ
      = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ := by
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
