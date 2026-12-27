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
(`conn_par`, `conn_par_sum`, `conn_par_windows`, `conn_par_windows_sum`,
`conn_tree_node`, `conn_tree_node_wf`, `conn_window_step_peak`,
`conn_window_step_after`, `conn_window_step`, `conn_module`, `module_compat`,
`conn_overlay`) and `subst_sound`, `iface_lookup` (re-run AP-3b; corrected after
AP-3, whose proofs are not imported). The channel layer that instantiates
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

/-! ## Composite connectors (open; corrected 2026-12-27 after AP-3, whose proofs are NOT imported)

AP-3 (audit failed: one `/tmp` check and sorry-free checks before S1 ended, so
evidence only) kernel-checked restated forms. The review against the AP-1 `wfM`
finding: none of these laws walks an adjoint, so none needs `wfM`. They need
frame conditions instead (a live set the part never touches only adds its size).
The corrections:

* `conn_par`: **false as stated, a real contract error.** `.seq a b` runs `a` and
  then `b`, so on disjoint qubits the exact peak is
  `max (peak a + |L₂|) (peak b + |after a L₁|)`, not the sum. Two disjoint
  2-bit `Negate` blocks (each peak 3: two bits plus one scratch qubit) peak at 5,
  not 6. The sum holds only when one side has no scratch above its boundary
  (`conn_par_sum`). The exact form is the contract; the sum would over-count.
* `conn_par_windows`: **false as stated** (with no clean or frame condition). The
  exact law is the max over parts of `peak u + |L \ u.live|`
  (`conn_par_windows`). The "sum over windows + max over serial parts" form is
  exact only for scratch-free windows around a common serial live set
  (`conn_par_windows_sum`). Windows with scratch must be ranked by the max law.
* `conn_tree_node`: **false as stated.** It had an arbitrary `L` with no link to the
  children's live sets, the peak *added* the node's own block to the children's
  max, and the ledger listed the node's items before the children's (the
  construction runs the children first). Exact form: the children and the node
  chain live sets, and the borrowed widths are a frame `B` (`B.card = dx + dz`)
  the node never touches. Then
  `peak = max (max over children) (own) + (dx + dz)`, and the ledger is the children's
  items, then the node's. **The Rust `Summary::include` must equal this form.**
* `conn_window_step`: true as first stated. It is restated with the closed-form peak
  (needs `hlive`), which is the law the windowed catalog ranks against.
* `conn_module`: **false as stated.** `fits` was a free `Prop`, and nothing tied
  the contract to the provider's lowerer. `ModuleProvider` now carries
  `fits_spec` (fitting means the contract's peak is within the slot's capacity)
  and `den_eq` (the contract's construction is the library lowerer's own
  `lowerSignedPhaseProd`): the EXACT CONSTRUCTION and COMPATIBILITY obligations.
* `module_compat` (AP-3 C7): restated so it speaks about the contract's `den`,
  not only the lowerer's plan.
* `conn_overlay`: **false as stated** (`FormSound` was a free predicate). AP-3's
  repair assumed the conclusion. It is now `OverlaySpec`, the per-form
  obligation `node_sound_overlay_*` must prove. **Open gap:** the overlay's exact
  construction (`Form` realisation over `c.den`) is not yet a Lean definition.
  `OverlaySpec` pins the cost and the interface, not the circuit.
-/

/-! ### `Par` -/

/-- **`conn_par` (open, corrected).** Two parts on disjoint qubits, staged: the
counts add, and the exact peak is the larger of the two moments. -/
theorem conn_par {E : CostEnv} {L₁ L₂ : Finset ℕ} {c₁ c₂ : Cost} {a b : MLowGate}
    (hdis : Disjoint (MLowGate.reach a ∪ L₁) (MLowGate.reach b ∪ L₂))
    (h₁ : Sat E L₁ c₁ a) (h₂ : Sat E L₂ c₂ b) :
    Sat E (L₁ ∪ L₂)
      { Cost.par c₁ c₂ with
        peakQubits := max (c₁.peakQubits + L₂.card)
          (c₂.peakQubits + (MLowGate.after a L₁).card) }
      (.seq a b) := by
  sorry

/-- **`conn_par_sum` (open).** The additive `Cost.par` peak is exact when one side
peaks at its boundary (no scratch above the live set it leaves / enters with). -/
theorem conn_par_sum {E : CostEnv} {L₁ L₂ : Finset ℕ} {c₁ c₂ : Cost} {a b : MLowGate}
    (hdis : Disjoint (MLowGate.reach a ∪ L₁) (MLowGate.reach b ∪ L₂))
    (h₁ : Sat E L₁ c₁ a) (h₂ : Sat E L₂ c₂ b)
    (hside : MLowGate.peakQubitsFor E.negation a L₁ = (MLowGate.after a L₁).card ∨
      MLowGate.peakQubitsFor E.negation b L₂ = L₂.card) :
    Sat E (L₁ ∪ L₂) (Cost.par c₁ c₂) (.seq a b) := by
  sorry

/-- **`conn_par_windows` (open, corrected): the exact law.** Clean parts staged on
the union of their live sets, each never touching the others' live qubits: the
peak is the max over parts of the part's peak plus the live qubits it does not
own. -/
theorem conn_par_windows (m : NegationMethod) (parts : List (MLowGate × Finset ℕ))
    (g : MLowGate) (L : Finset ℕ)
    (hg : g = parts.foldr (fun u acc => MLowGate.seq u.1 acc) (.unitary .id))
    (hL : L = parts.foldr (fun u acc => u.2 ∪ acc) ∅)
    (hne : parts ≠ [])
    (hclean : ∀ u ∈ parts, MLowGate.after u.1 u.2 = u.2)
    (hframe : ∀ u ∈ parts, Disjoint (L \ u.2) (MLowGate.reach u.1)) :
    MLowGate.peakQubitsFor m g L
      = (parts.map fun u => MLowGate.peakQubitsFor m u.1 u.2 + (L \ u.2).card).foldr max 0 := by
  sorry

/-- **`conn_par_windows_sum` (open).** `Q = Σ windows + max serial` is exact when
the windows are pairwise disjoint, scratch-free (`htight`) and disjoint from the
serial parts' common live set `S`. -/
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
  sorry

/-! ### `TreeNode` -/

/-- The construction of a tree node: the children, then the node's own block. -/
def denOfChildren : List CoreContract → MLowGate
  | [] => .unitary .id
  | c :: cs => .seq c.den (denOfChildren cs)

/-- The live set a tree node is entered with: its first child's, or its own. -/
def nodeEntry (cs : List CoreContract) (own : CoreContract) : Finset ℕ :=
  match cs with
  | [] => own.inLive
  | c :: _ => c.inLive

/-- **`conn_tree_node` (open, corrected).** Children then the node's block, chained
on live sets, with a frame `B` of `dx + dz` borrowed qubits they never touch:
exact peak `max (children's max) (own) + (dx + dz)`; counts add; the ledger is
the children's items then the node's. This is the statement the Rust
`Summary::include` must equal. -/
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
  sorry

/-- **`conn_tree_node_wf` (open).** The node's construction is well formed from
its entry live set (so `Honours` is closed under `TreeNode`). -/
theorem conn_tree_node_wf {E : CostEnv} (own : CoreContract) (cs : List CoreContract)
    (hchain : List.IsChain (fun c d : CoreContract => c.outLive = d.inLive) (cs ++ [own]))
    (hown : Honours E own) (hcs : ∀ c ∈ cs, Honours E c) :
    wfM (.seq (denOfChildren cs) own.den) (nodeEntry cs own) := by
  sorry

/-! ### `WindowStep` -/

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

/-- **`conn_window_step_peak` (open).** Each window returns the qubits it
borrowed before the next one starts (`hclean`) and the entry live set is
restored (`hlive`), so the peaks do NOT accumulate: the schedule's peak is the
largest single window's peak (and at least the entry live width). This is the
law the windowed catalog sites need. Anchor: `query_correct`
(`Extensions/VE2/Windowed/ChunkResult.lean:9`). -/
theorem conn_window_step_peak (m : NegationMethod) (W : WindowedLowerer) (k : ℕ)
    (hclean : ∀ i, MLowGate.after (W.step i) (W.live i) = W.live (i + 1))
    (hlive : ∀ i, W.live i = W.live 0) :
    MLowGate.peakQubitsFor m (W.schedule k) (W.live 0)
      = max (W.live 0).card
          ((Finset.range k).sup fun i => MLowGate.peakQubitsFor m (W.step i) (W.live i)) := by
  sorry

/-- **`conn_window_step_after` (open).** The schedule's lifetime law: it leaves
the entry live set. -/
theorem conn_window_step_after (W : WindowedLowerer) (k : ℕ)
    (hclean : ∀ i, MLowGate.after (W.step i) (W.live i) = W.live (i + 1))
    (hlive : ∀ i, W.live i = W.live 0) :
    MLowGate.after (W.schedule k) (W.live 0) = W.live 0 := by
  sorry

/-- **`conn_window_step` (open).** The schedule is billed per window, with the
deterministic per-schedule total `Σ_w windowT w`: exact rationals, summed, and
rounded only at the root. The peak is the closed form of `conn_window_step_peak`. -/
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
  sorry

/-! ### `Module` -/

/-- A provider plugged into a slot: the library lowerer it is, the contract it
claims, when it fits the slot, and the two obligations that make the boundary
honest: fitting bounds the contract's peak by the slot's capacity
(`fits_spec`), and the contract's construction IS the lowerer's own circuit
(`den_eq`). -/
structure ModuleProvider (E : CostEnv) where
  slot : SlotId
  lowerer : Shor.PhaseProductLowerer
  phi : Angle
  x : ExtReg
  z : ExtReg
  contract : CoreContract
  fits : Ctx → Prop
  fits_spec : ∀ ctx, fits ctx → contract.peak ctx.live ≤ ctx.capacity slot
  den_eq : contract.den = .unitary (lowerer.lowerSignedPhaseProd phi x z)

/-- **`conn_module` (open, corrected).** A `Module` boundary is cost-transparent:
the slot contributes exactly the provider's contract, and the provider's peak
fits the slot's capacity. -/
theorem conn_module {E : CostEnv} (M : ModuleProvider E) (ctx : Ctx)
    (hfits : M.fits ctx) (hnode : Honours E M.contract)
    (hlive : M.contract.inLive = ctx.live) :
    Sat E ctx.live M.contract.cost M.contract.den ∧
      M.contract.cost.peakQubits ≤ ctx.capacity M.slot := by
  sorry

/-- **`module_compat` (open, corrected; AP-3 C7).** The module's contract is the
library's construction: its plan is ready, and its circuit acts as the signed
phase product, on every state whose reserves are large enough and clean
(`PhaseProductLowerer.ready`, `lowerSignedPhaseProd_correct`). -/
theorem module_compat {E : CostEnv} (M : ModuleProvider E)
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (hP : M.lowerer.policy.Admissible) (ψ : qs.State)
    (hws : WorkspaceOKOf M.lowerer.need M.x M.z)
    (hclean : RecursiveWorkspaceCleanState qs M.x M.z ψ) :
    PhaseLoweringOffersReady qs (M.lowerer.plan M.phi M.x M.z) ψ ∧
      unitaryOf M.contract.den = some (M.lowerer.lowerSignedPhaseProd M.phi M.x M.z) ∧
      LowerGateClass.evalL (qs := qs) (M.lowerer.lowerSignedPhaseProd M.phi M.x M.z) ψ
        = qs.eval (Gate.SignedPhaseProd M.phi M.x M.z) ψ := by
  sorry

/-! ### `Overlay` -/

/-- **The per-form obligation of an overlay** `{scope σ, form f}` turning the
contract `c` into `c'`: `c'` honours its own construction, keeps `c`'s
interface, and adds exactly one ledger item. `node_sound_overlay_<form>`
(WS8 Task 17) proves it per form. -/
structure OverlaySpec (E : CostEnv) (σ : KScope) (f : Form) (c c' : CoreContract) : Prop where
  honours : Honours E c'
  in_live : c'.inLive = c.inLive
  out_live : c'.outLive = c.outLive
  one_item : ∃ item : ErrorItem, c'.err = c.err ++ [item]

/-- **`conn_overlay` (open, corrected).** An overlay lowers inside its own ledger
item: given the per-form obligation and the base node's `Honours`, the overlaid
node honours its construction, keeps the interface, and carries the base ledger
plus one item. -/
theorem conn_overlay {E : CostEnv} (σ : KScope) (f : Form) (c c' : CoreContract)
    (hform : OverlaySpec E σ f c c') (hc : Honours E c) :
    Honours E c' ∧ c'.inLive = c.inLive ∧ c'.outLive = c.outLive ∧
      ∃ item : ErrorItem, c'.err = c.err ++ [item] := by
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


/-! ## Substitution and lookup (open; corrected 2026-12-27)

The first statements were too weak or false: `subst_sound` concluded only
`∃ d, Sat E L d (ctx g')`, losing the exact cost, over an arbitrary function
`ctx`; `iface_lookup` billed `Lk.tExact`/`Lk.toffoli` with nothing tying them to
`load`/`unload`, and assumed the vacuous `hload : x = x`. -/

/-- A costed one-hole `Seq` context: the parts around the hole, with their costs. -/
inductive CCtx
  | hole
  | seqL (k : CCtx) (b : MLowGate) (cb : Cost)
  | seqR (a : MLowGate) (ca : Cost) (k : CCtx)

namespace CCtx

/-- Fill the hole. -/
def fill : CCtx → MLowGate → MLowGate
  | hole, g => g
  | seqL k b _, g => .seq (k.fill g) b
  | seqR a _ k, g => .seq a (k.fill g)

/-- The cost of the filled context, given the hole's cost. -/
def cost : CCtx → Cost → Cost
  | hole, c => c
  | seqL k _ cb, c => Cost.seq (k.cost c) cb
  | seqR _ ca k, c => Cost.seq ca (k.cost c)

/-- The live set at the hole, when the context is entered with `L`. -/
def holeLive : CCtx → Finset ℕ → Finset ℕ
  | hole, L => L
  | seqL k _ _, L => k.holeLive L
  | seqR a _ k, L => k.holeLive (MLowGate.after a L)

/-- The parts around the hole are exactly costed where they run, with `g` in it. -/
def SidesSat (E : CostEnv) : CCtx → Finset ℕ → MLowGate → Prop
  | hole, _, _ => True
  | seqL k b cb, L, g => k.SidesSat E L g ∧ Sat E (MLowGate.after (k.fill g) L) cb b
  | seqR a ca k, L, g => Sat E L ca a ∧ k.SidesSat E (MLowGate.after a L) g

end CCtx

/-- **`subst_sound` (open, corrected).** Replacing the part `g` in a context by an
exactly costed `g'` that leaves the same live set leaves the whole exactly
costed, at the context's cost with `c'` in the hole. -/
theorem subst_sound {E : CostEnv} (K : CCtx) (L : Finset ℕ) {c' : Cost} {g g' : MLowGate}
    (hsides : K.SidesSat E L g)
    (hnew : Sat E (K.holeLive L) c' g')
    (hiface : MLowGate.after g (K.holeLive L) = MLowGate.after g' (K.holeLive L)) :
    Sat E L (K.cost c') (K.fill g') := by
  sorry

/-- A lookup provider's interface: the table circuit, its uncomputation, and the
cost it bills for the pair. -/
structure LookupLowerer where
  load : MLowGate
  unload : MLowGate
  live : Finset ℕ
  tExact : ℚ
  toffoli : ℕ
  err : List ErrorItem

/-- **`iface_lookup` (open, corrected).** A lookup lowers to load-site-unload. The
pair is billed once: its billed counts are the load's plus the unload's, and the
table's ancillas are returned, so the site's caller sees the live set it
entered with. The whole is exactly costed by staging the three parts. The
semantic cancellation (`eval_lookup_three_cancel_ket`,
`Extensions/W1/Lookup.lean:776`) is per lookup provider. -/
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
  sorry

end ForShor.Lowering.Tree
