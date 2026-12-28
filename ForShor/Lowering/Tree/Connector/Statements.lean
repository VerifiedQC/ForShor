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

**Proved, in `Connector/Ctrl.lean`** (accepted AP-2b run03): `ctrlSem_id`,
`conn_ctrl`, `conn_ctrl_refuses_measured`, `conn_ctrl_seq`, `conn_ctrl_lib`, and
`ctrlSem_X_CNOT`. **Proved, in `Connector/Structural.lean`** (accepted AP-3b
run02): `conn_par`, `conn_par_sum`, `conn_par_windows`, `conn_par_windows_sum`,
`conn_tree_node`, `conn_tree_node_wf`, `conn_window_step_peak`,
`conn_window_step_after`, `conn_window_step`, `conn_module`, `module_compat`,
`conn_overlay`, `subst_sound`, `iface_lookup`. Each statement there is the
statement that stood here as a `sorry`, character for character; this file holds
the definitions they are stated over. Concrete non-vacuity instances are in
`ForShor/Lowering/Tree/NonVacuity.lean`, which imports the standard model and so
is a separate root of `LoweringTree`, outside the `ForShor.Lowering.Tree` closure.

The channel layer that instantiates `CostEnv.errSound` for measured and sampled
parts is a separate step (AP-4) and is NOT stated here.
-/

namespace ForShor.Lowering.Tree

open Shor

/-! ## `Ctrl` (corrected 2026-12-27 after AP-2; proved by AP-2b run03)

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

/-! `ctrlSem_id`: proved in `Connector/Ctrl.lean` (statement unchanged). -/

/-! `conn_ctrl`: proved in `Connector/Ctrl.lean` (statement unchanged). -/

/-! `conn_ctrl_refuses_measured`: proved in `Connector/Ctrl.lean` (statement unchanged). -/

/-! `conn_ctrl_seq`: proved in `Connector/Ctrl.lean` (statement unchanged). -/

/-! `conn_ctrl_lib`: proved in `Connector/Ctrl.lean` (statement unchanged). -/

/-! ## Composite connectors (corrected 2026-12-27 after AP-3; proved by AP-3b run02)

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

/-! `conn_par`: proved in `Connector/Structural.lean` (statement unchanged). -/

/-! `conn_par_sum`: proved in `Connector/Structural.lean` (statement unchanged). -/

/-! `conn_par_windows`: proved in `Connector/Structural.lean` (statement unchanged). -/

/-! `conn_par_windows_sum`: proved in `Connector/Structural.lean` (statement unchanged). -/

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

/-! `conn_tree_node`: proved in `Connector/Structural.lean` (statement unchanged). -/

/-! `conn_tree_node_wf`: proved in `Connector/Structural.lean` (statement unchanged). -/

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

/-! `conn_window_step_peak`: proved in `Connector/Structural.lean` (statement unchanged). -/

/-! `conn_window_step_after`: proved in `Connector/Structural.lean` (statement unchanged). -/

/-! `conn_window_step`: proved in `Connector/Structural.lean` (statement unchanged). -/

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

/-! `conn_module`: proved in `Connector/Structural.lean` (statement unchanged). -/

/-! `module_compat`: proved in `Connector/Structural.lean` (statement unchanged). -/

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

/-! `conn_overlay`: proved in `Connector/Structural.lean` (statement unchanged). -/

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


/-! ## Substitution and lookup (corrected 2026-12-27; proved by AP-3b run02)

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

/-! `subst_sound`: proved in `Connector/Structural.lean` (statement unchanged). -/

/-- A lookup provider's interface: the table circuit, its uncomputation, and the
cost it bills for the pair. -/
structure LookupLowerer where
  load : MLowGate
  unload : MLowGate
  live : Finset ℕ
  tExact : ℚ
  toffoli : ℕ
  err : List ErrorItem

/-! `iface_lookup`: proved in `Connector/Structural.lean` (statement unchanged). -/

end ForShor.Lowering.Tree
