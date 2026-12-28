import ForShor.Lowering.Tree
import ForShor.ShorVerification.Model.Standard.LowGates
import ForShor.Lowering.Tree.TransferSharp

/-!
# Concrete non-vacuity witnesses for the tree connectors

Rule 6 of the proof lane: every connector whose hypotheses quantify over a
semantics, or over an abstract `CostEnv`, is shown to have jointly satisfiable
hypotheses at a GROUND instance. Nothing here leaves `QSemantics`,
`LowerGateClass`, `MeasureClass` or `GateSemanticsFacts` free:

* the semantics is the library's standard model `Shor.Model.qs`
  (`ShorVerification/Model/Standard/`: basis `ℕ → Bool`, finitely supported
  complex states, every class instantiated there);
* the cost environment is `NV.E0` (negation `oneQubit`, free rotations, a
  Toffoli charged 4 T, every ledger sound) or `Refuted.trivEnv`.

This module imports the standard model, so it is NOT in the closure of
`ForShor.Lowering.Tree` (whose theorems stay model-independent). It is a second
root of the `LoweringTree` library, so `lake build LoweringTree` checks it.
None of these witnesses is a main theorem; nothing outside this file uses them.

Status: `ctrlSem_X_CNOT` and `module_compat` are witnessed at `Shor.Model.qs`
(`nv_ctrlSem_X_CNOT_model`, `nv_module_compat`); `conn_ctrl` at the identity
node (`idNode_conn`); `conn_par`, `conn_par_sum`, `subst_sound`, `iface_lookup`,
`conn_overlay`, `conn_window_step*` at `NV.E0`.
`conn_tree_node` has its hypotheses and its conclusion checked on one instance
separately (`nv_tree_hyps`, `nv_tree_concl`). Not witnessed: `conn_module` (needs
`Honours` of a lowered phase product), `conn_par_windows(_sum)`,
`conn_ctrl_seq`, `conn_ctrl_lib`.

The factor-one transfer (`Transfer.lean`) is witnessed at `Shor.Model.qs`:
`probMeas_weighted_dist_one` on the one-qubit pair `|0⟩`, `|1⟩`
(`nv_probMeas_weighted_dist_one`), and `probability_of_success_eval_dist_one`
and `probability_of_success_pool_delta` with `Gapprox = id`, `Gideal = X 0` on
`|0⟩` (`nv_eval_dist_one_pool_delta`). Not witnessed:
`Shor_correct_approx_uniform_of_modExp_bound_one` (its hypotheses are those of
the library headline `Shor_correct_approx_uniform_of_modExp_bound`).

The dispatch layer (`Dispatch.lean`) is witnessed in `DispatchNV`: C1
`policy_and_tree_to_lowerer` on a one-band standard policy and a one-node tree
(`nv_C1`); C2 `coherent_has_unitary`, `coherent_iff_unitaryOf`, `unitaryOf_norm` on
`H 0 ; X 0` at `Shor.Model.qs` (`nv_C2_has_unitary`, `nv_C2_iff`, `nv_C2_model`);
C3 `ordered_two_ctrl_ket`, `ordered_two_ctrl_swap` at `Shor.Model.qs` on qubits
`0, 1, 2` (`nv_C3_differ`, `nv_C3_swap`); C4 `delta_budget_sound_one` at
`Shor.Model.qs` with `m = 1` (`nv_C4_model`). `delta_budget_overdraw` is itself an
existence statement with explicit values.

The channel layer (`Channel.lean`) is witnessed in
`ForShor.Lowering.Tree.NonVacuityChannel` at the end of this file: `LowUnitary Shor.Model.qs`
(`nv_lowUnitary`); the TV-additivity constant attained on a measure/flip gadget
(`nv_kappa_attained`); sampled synthesis with two sites (`nv_weights`, `nv_c7_differs`,
`nv_mixClose`, `nv_D_indep`, `nv_shared_not_indep`, and their conjunction
`ForShor.Lowering.Tree.nv_mixed_fallback_two_sites`); the
expected-T review case (`nv_review_case`); and `channelCostEnv` at `Shor.Model.qs` as `EC`
through `conn_seq`, `conn_ctrl`, `conn_tree_node`, `conn_window_step` (`nv_EC_*`).
-/

namespace ForShor.Lowering.Tree.NonVacuity

open Shor ForShor.Lowering.Tree

/-! ## `Ctrl`: the identity node and its controlled form -/

def idC (L : Finset ℕ) : CoreContract :=
  { den := .unitary .id, inLive := L, outLive := L, peak := fun L => L.card }

def idCC (q : ℕ) (L : Finset ℕ) : CoreContract :=
  { den := .unitary .id, inLive := insert q L, outLive := insert q L, controlled := true,
    peak := fun L => L.card }

theorem honours_idC (E : CostEnv) (L : Finset ℕ) : Honours E (idC L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sat_id E L
  · intro L'; simp [idC, MLowGate.peakQubitsFor, MLowGate.peak, QubitCount.peak]
  · simp [idC, MLowGate.after, QubitCount.after]
  · intro _; rfl
  · intro _; exact ⟨rfl, by simp [idC, adjM]⟩
  · intro _; rfl
  · simp [idC, wfM, QubitCount.WellFormed]

theorem honours_idCC (E : CostEnv) (q : ℕ) (L : Finset ℕ) : Honours E (idCC q L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sat_id E (insert q L)
  · intro L'; simp [idCC, MLowGate.peakQubitsFor, MLowGate.peak, QubitCount.peak]
  · simp [idCC, MLowGate.after, QubitCount.after]
  · intro _; rfl
  · intro _; exact ⟨rfl, by simp [idCC, adjM]⟩
  · intro _; rfl
  · simp [idCC, wfM, QubitCount.WellFormed]

theorem ctrlSpec_id (E : CostEnv) (q : ℕ) (L : Finset ℕ) (hq : q ∉ L) :
    CtrlSpec E q (idC L) (idCC q L) :=
  { honours := honours_idCC E q L
    controlled := rfl
    fresh := ⟨by simp [idC, MLowGate.reach, QubitCount.reach], hq⟩
    in_live := rfl
    out_live := rfl
    sem := ctrlSem_id q }

def idNode (q : ℕ) (L : Finset ℕ) : NodeContract :=
  { toCoreContract := idC L, ctrl? := some (idCC q L) }

theorem idNode_conn (q : ℕ) (L : Finset ℕ) (hq : q ∉ L) :
    Honours Refuted.trivEnv (idCC q L) ∧ (idCC q L).controlled = true ∧
      (idCC q L).inLive = insert q (idNode q L).inLive ∧
      coherentM (idNode q L).den = true ∧ coherentM (idCC q L).den = true ∧
      Sat Refuted.trivEnv (idCC q L).inLive (idCC q L).cost (idCC q L).den :=
  conn_ctrl q (idNode q L) (idCC q L) rfl (honours_idC _ L) (ctrlSpec_id _ q L hq)

theorem idNode_ctrlSpec_stmt (q : ℕ) (L : Finset ℕ) (hq : q ∉ L) :
    ∀ cc ∈ (idNode q L).ctrl?, ∃ q', CtrlSpec Refuted.trivEnv q' (idNode q L).toCoreContract cc := by
  intro cc hcc
  have : cc = idCC q L := by simpa [idNode] using hcc.symm
  subst this
  exact ⟨q, ctrlSpec_id _ q L hq⟩


/-! ## `ctrlSem_X_CNOT` at the standard model

`CtrlSem` quantifies over every semantics; this instantiates it at
`Shor.Model.qs`: on the all-ones basis ket (control `0` set) the controlled form
`CNOT 0 1` acts exactly as the body `X 1`, and that action is not the identity
(it clears qubit `1`). -/

/-- The all-ones basis state of the standard model. -/
def ones : Shor.Model.ModelBasis := fun _ => true

/-- `ctrlSem_X_CNOT` read on a basis ket whose control bit is set, in any
semantics. -/
theorem ctrlSem_X_CNOT_ket (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] (x : qs.Basis) (hx : RegEncoding.bit 0 x = true) :
    LowerGateClass.evalL (qs := qs) (.CNOT 0 1) (qs.ket x)
      = LowerGateClass.evalL (qs := qs) (.X 1) (qs.ket x) := by
  obtain ⟨u, u', hu, hu', h⟩ := ctrlSem_X_CNOT 0 1 (by decide)
  simp only [unitaryOf, Option.some.injEq] at hu hu'
  subst hu; subst hu'
  obtain ⟨-, h2, -⟩ := h qs (qs.ket x)
  simpa [Shor.Readout.measProj_qubitReg_ket, hx] using h2

/-- At the standard model, on the all-ones ket. -/
theorem nv_ctrlSem_X_CNOT_model :
    LowerGateClass.evalL (qs := Shor.Model.qs) (.CNOT 0 1) (Shor.Model.qs.ket ones)
      = LowerGateClass.evalL (qs := Shor.Model.qs) (.X 1) (Shor.Model.qs.ket ones) :=
  ctrlSem_X_CNOT_ket Shor.Model.qs ones rfl

/-! ## `NV.E0` witnesses (at the library theorems) -/
namespace NV


def E0 : CostEnv where
  negation := .oneQubit
  tOfAngle := fun _ => 0
  tOfToffoli := 4
  tOfAngle_neg := fun _ => rfl
  errSound := fun _ _ => True
  errSound_id := trivial
  errSound_seq := fun _ _ => trivial
  errSound_adj := fun _ _ => trivial

/-- The exact cost of `g` from `L` under `E0`. -/
def costOf (L : Finset ℕ) (g : MLowGate) : Cost where
  tExact := E0.tOfToffoli * (toffoliCount E0.negation g : ℚ)
    + ((rotationAnglesM g).map E0.tOfAngle).sum
  toffoli := toffoliCount E0.negation g
  peakQubits := MLowGate.peakQubitsFor E0.negation g L
  errorItems := []

theorem sat_costOf (L : Finset ℕ) (g : MLowGate) : Sat E0 L (costOf L g) g :=
  ⟨rfl, rfl, rfl, trivial⟩

/-! ### Two disjoint 2-bit `Negate` blocks: `conn_par` gives 5, `Cost.par` would give 6 -/

def r1 : ExtReg := ExtReg.ofReg ⟨[0, 1], by decide⟩
def r2 : ExtReg := ExtReg.ofReg ⟨[2, 3], by decide⟩
def g1 : MLowGate := .unitary (.Negate r1)
def g2 : MLowGate := .unitary (.Negate r2)

theorem nv_par_hdis : Disjoint (MLowGate.reach g1 ∪ {0, 1}) (MLowGate.reach g2 ∪ {2, 3}) := by
  decide

theorem nv_par_peaks :
    MLowGate.peakQubitsFor E0.negation g1 {0, 1} = 3 ∧
    MLowGate.peakQubitsFor E0.negation g2 {2, 3} = 3 ∧
    MLowGate.after g1 {0, 1} = {0, 1} ∧
    MLowGate.peakQubitsFor E0.negation (.seq g1 g2) ({0, 1} ∪ {2, 3}) = 5 := by
  decide

/-- `conn_par` applied: hypotheses hold, conclusion holds with peak `5`. -/
theorem nv_conn_par :
    Sat E0 ({0, 1} ∪ {2, 3})
      { Cost.par (costOf {0, 1} g1) (costOf {2, 3} g2) with
        peakQubits := max ((costOf {0, 1} g1).peakQubits + ({2, 3} : Finset ℕ).card)
          ((costOf {2, 3} g2).peakQubits + (MLowGate.after g1 {0, 1}).card) }
      (.seq g1 g2) ∧
    max ((costOf {0, 1} g1).peakQubits + ({2, 3} : Finset ℕ).card)
          ((costOf {2, 3} g2).peakQubits + (MLowGate.after g1 {0, 1}).card) = 5 :=
  ⟨conn_par nv_par_hdis (sat_costOf _ _) (sat_costOf _ _), by decide⟩

/-- The negative: the additive `Cost.par` (peak `3 + 3 = 6`) is NOT `Sat` for the
same two blocks, so the `max`-frame law of `conn_par` is the correct one. -/
theorem nv_not_sat_par :
    ¬ Sat E0 ({0, 1} ∪ {2, 3}) (Cost.par (costOf {0, 1} g1) (costOf {2, 3} g2)) (.seq g1 g2) ∧
    (Cost.par (costOf {0, 1} g1) (costOf {2, 3} g2)).peakQubits = 6 := by
  refine ⟨fun h => ?_, by decide⟩
  have := h.peak_eq
  revert this
  decide

/-! ### `conn_par_sum` with a scratch-free side -/

def gX : MLowGate := .unitary (.X 2)

theorem nv_par_sum_hside :
    MLowGate.peakQubitsFor E0.negation gX {2} = ({2} : Finset ℕ).card := by decide

theorem nv_par_sum_hdis : Disjoint (MLowGate.reach g1 ∪ {0, 1}) (MLowGate.reach gX ∪ {2}) := by
  decide

theorem nv_conn_par_sum :
    Sat E0 ({0, 1} ∪ {2}) (Cost.par (costOf {0, 1} g1) (costOf {2} gX)) (.seq g1 gX) ∧
    (Cost.par (costOf {0, 1} g1) (costOf {2} gX)).peakQubits = 4 :=
  ⟨conn_par_sum nv_par_sum_hdis (sat_costOf _ _) (sat_costOf _ _) (Or.inr nv_par_sum_hside),
    by decide⟩

/-! ### Substitution: `X 0` replaced by `H 0 ;; H 0 ;; X 0` in a `seqR (seqL hole ..)` context -/

def x0 : MLowGate := .unitary (.X 0)
def h0 : MLowGate := .unitary (.H 0)
def gSub : MLowGate := .seq h0 (.seq h0 x0)
def L0 : Finset ℕ := {0}

/-- Context `a ;; (hole ;; b)`, with `a = H 0`, `b = X 0`. -/
def Ksub : CCtx := .seqR h0 (costOf L0 h0) (.seqL .hole x0 (costOf L0 x0))

theorem nv_subst_iface : MLowGate.after x0 (Ksub.holeLive L0) = MLowGate.after gSub (Ksub.holeLive L0) := by
  decide

theorem nv_subst_ne : x0 ≠ gSub := by intro h; cases h

theorem nv_subst_sides : Ksub.SidesSat E0 L0 x0 :=
  ⟨sat_costOf _ _, trivial, sat_costOf _ _⟩

theorem nv_subst :
    Sat E0 L0 (Ksub.cost (costOf (Ksub.holeLive L0) gSub)) (Ksub.fill gSub) ∧
    Ksub.fill gSub = .seq h0 (.seq gSub x0) ∧ Ksub.fill x0 = .seq h0 (.seq x0 x0) :=
  ⟨subst_sound Ksub L0 nv_subst_sides (sat_costOf _ _) nv_subst_iface, rfl, rfl⟩

/-! ### Lookup with a one-Toffoli load, an `X` site and the matching unload -/

def ldg : MLowGate := .unitary (.Toffoli 0 1 2)
def ulg : MLowGate := .unitary (.adj (.Toffoli 0 1 2))
def siteX : MLowGate := .unitary (.X 0)
def Llk : Finset ℕ := {0, 1, 2}

def Lk : LookupLowerer where
  load := ldg
  unload := ulg
  live := Llk
  tExact := (costOf Llk ldg).tExact + (costOf (MLowGate.after siteX (MLowGate.after ldg Llk)) ulg).tExact
  toffoli := (costOf Llk ldg).toffoli + (costOf (MLowGate.after siteX (MLowGate.after ldg Llk)) ulg).toffoli
  err := []

theorem nv_lookup_load_one : toffoliCount E0.negation ldg = 1 := by decide

theorem nv_lookup_cancel :
    MLowGate.after (.seq Lk.load (.seq siteX Lk.unload)) Lk.live = Lk.live := by decide

theorem nv_lookup :
    Sat E0 Lk.live
      (Cost.seq (costOf Lk.live ldg)
        (Cost.seq (costOf (MLowGate.after ldg Lk.live) siteX)
          (costOf (MLowGate.after siteX (MLowGate.after ldg Lk.live)) ulg)))
      (.seq Lk.load (.seq siteX Lk.unload)) :=
  (iface_lookup (E := E0) Lk siteX (sat_costOf _ _) (sat_costOf _ _) (sat_costOf _ _)
    ⟨rfl, rfl, rfl⟩ nv_lookup_cancel).1

/-! ### Overlay: `OverlaySpec` adding one `HalfDiamond` item -/

def item : ErrorItem := ⟨"kick", .HalfDiamond, 1 / 100⟩

def cBase : CoreContract where
  den := x0
  inLive := L0
  outLive := L0
  peak := fun L => MLowGate.peakQubitsFor E0.negation x0 L
  toffoli := toffoliCount E0.negation x0
  tExact := (costOf L0 x0).tExact
  err := []

def cOver : CoreContract := { cBase with err := cBase.err ++ [item] }

theorem nv_honours_base : Honours E0 cBase where
  cost_exact := sat_costOf _ _
  peak_def := fun _ => rfl
  live_out := by decide
  coherent_spec := fun _ => by decide
  adjointable_spec := fun _ => ⟨rfl, by decide⟩
  clean_spec := fun _ => rfl
  wf_den := by show LowGate.usedQubits (.X 0) ⊆ ({0} : Finset ℕ); decide

theorem nv_honours_over : Honours E0 cOver where
  cost_exact := ⟨rfl, rfl, rfl, trivial⟩
  peak_def := fun _ => rfl
  live_out := by decide
  coherent_spec := fun _ => by decide
  adjointable_spec := fun _ => ⟨rfl, by decide⟩
  clean_spec := fun _ => rfl
  wf_den := by show LowGate.usedQubits (.X 0) ⊆ ({0} : Finset ℕ); decide

theorem nv_overlay_spec : OverlaySpec E0 .product .b2u cBase cOver :=
  ⟨nv_honours_over, rfl, rfl, ⟨item, rfl⟩⟩

theorem nv_overlay :
    Honours E0 cOver ∧ cOver.inLive = cBase.inLive ∧ cOver.outLive = cBase.outLive ∧
      ∃ i : ErrorItem, cOver.err = cBase.err ++ [i] ∧ i.unit = .HalfDiamond :=
  let h := conn_overlay .product .b2u cBase cOver nv_overlay_spec nv_honours_base
  ⟨h.1, h.2.1, h.2.2.1, item, rfl, rfl⟩


/-! ### Two-child tree node with `dx = dz = 1` -/

def csT : List CoreContract := [cBase, cBase]
def Bt : Finset ℕ := {1, 2}

theorem nv_tree_hyps :
    Bt.card = 1 + 1 ∧
    List.IsChain (fun c d : CoreContract => c.outLive = d.inLive) (csT ++ [cBase]) ∧
    Disjoint Bt (nodeEntry csT cBase ∪ MLowGate.reach (.seq (denOfChildren csT) cBase.den)) ∧
    Honours E0 cBase ∧ (∀ c ∈ csT, Honours E0 c) := by
  refine ⟨by decide, ?_, by decide, nv_honours_base, ?_⟩
  · exact List.IsChain.cons_cons rfl (List.IsChain.cons_cons rfl (List.IsChain.singleton _))
  · intro c hc
    simp only [csT, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact nv_honours_base

/-- The conclusion of `conn_tree_node` holds on this instance (checked directly
against the real walks), with peak `max 1 1 + (1 + 1) = 3`. -/
theorem nv_tree_concl :
    Sat E0 (nodeEntry csT cBase ∪ Bt)
      { tExact := cBase.tExact + (csT.map (·.tExact)).sum
        toffoli := cBase.toffoli + (csT.map (·.toffoli)).sum
        peakQubits :=
          max ((csT.map fun c => c.peak c.inLive).foldr max 0) (cBase.peak cBase.inLive) + (1 + 1)
        errorItems := (csT.map (·.err)).flatten ++ cBase.err }
      (.seq (denOfChildren csT) cBase.den) :=
  ⟨by decide, by decide,
    by
      have h0 : rotationAnglesM ((denOfChildren csT).seq cBase.den) = 0 := rfl
      rw [h0]
      have h1 : toffoliCount E0.negation ((denOfChildren csT).seq cBase.den) = 0 := by decide
      show cBase.tExact + (csT.map (·.tExact)).sum
        = E0.tOfToffoli * ((cBase.toffoli + (csT.map (·.toffoli)).sum : ℕ) : ℚ) + 0
      simp [csT, cBase, costOf, E0, x0, toffoliCount, resourcesM, rotationAnglesM, rotationAngles]
      ring,
    trivial⟩

/-! ### Four-window schedule whose peak is the largest window, not the sum -/

def rW : ExtReg := r1
def stepW (i : ℕ) : MLowGate := if i = 2 then g1 else .unitary (.X 0)
def LW : Finset ℕ := {0, 1}

def Wsch : WindowedLowerer where
  spec := ⟨4, 1, 4⟩
  step := stepW
  live := fun _ => LW
  windowT := fun i => (costOf LW (stepW i)).tExact
  windowToffoli := fun i => (costOf LW (stepW i)).toffoli
  windowErr := fun _ => []

theorem nv_win_hclean : ∀ i, MLowGate.after (Wsch.step i) (Wsch.live i) = Wsch.live (i + 1) := by
  intro i
  show MLowGate.after (stepW i) LW = LW
  unfold stepW
  split_ifs
  · decide
  · decide

theorem nv_win_hlive : ∀ i, Wsch.live i = Wsch.live 0 := fun _ => rfl

theorem nv_win_peaks :
    (List.range 4).map (fun i => MLowGate.peakQubitsFor E0.negation (stepW i) LW) = [2, 2, 3, 2] ∧
    MLowGate.peakQubitsFor E0.negation (Wsch.schedule 4) (Wsch.live 0) = 3 := by
  decide

/-- `conn_window_step_peak` applied: the peak is the largest window (3), not the sum (9). -/
theorem nv_window_peak :
    MLowGate.peakQubitsFor E0.negation (Wsch.schedule 4) (Wsch.live 0)
      = max (Wsch.live 0).card
          ((Finset.range 4).sup fun i =>
            MLowGate.peakQubitsFor E0.negation (Wsch.step i) (Wsch.live i)) :=
  conn_window_step_peak E0.negation Wsch 4 nv_win_hclean nv_win_hlive

/-- `conn_window_step` applied (per-window billing, closed-form peak). -/
theorem nv_window_step :
    Sat E0 (Wsch.live 0)
      { tExact := ((List.range 4).map fun i => Wsch.windowT i).sum
        toffoli := ((List.range 4).map fun i => Wsch.windowToffoli i).sum
        peakQubits := max (Wsch.live 0).card
          ((Finset.range 4).sup fun i =>
            MLowGate.peakQubitsFor E0.negation (Wsch.step i) (Wsch.live i))
        errorItems := ((List.range 4).map fun i => Wsch.windowErr i).flatten }
      (Wsch.schedule 4) :=
  conn_window_step Wsch 4 (fun _ _ => sat_costOf _ _) nv_win_hclean nv_win_hlive

theorem nv_window_after :
    MLowGate.after (Wsch.schedule 4) (Wsch.live 0) = Wsch.live 0 :=
  conn_window_step_after Wsch 4 nv_win_hclean nv_win_hlive

end NV

/-! ## `module_compat` at the standard model

A `ModuleProvider` whose lowerer is the library's own `ofPolicy` lowerer for
the band-free policy (every phase product lowered by the leaf construction),
on two disjoint 2-qubit operands, run on the all-zeros ket of `Shor.Model.qs`.
Every hypothesis of `module_compat` holds here, so its conclusion (the plan is
ready, the contract's construction is the lowerer's circuit, and that circuit
acts as the signed phase product) is a fact about a real model. -/

namespace ModuleNV

open NV

/-- The policy with no bands: every width is lowered by the leaf. -/
def P0 : ShorLoweringPolicy where
  bands := []
  sorted := List.IsChain.nil

theorem P0_admissible : P0.Admissible := by
  intro b hb
  simp [P0] at hb

/-- The library's width-keyed lowerer for `P0`. -/
def PL0 : PhaseProductLowerer := PhaseProductLowerer.ofPolicy P0

def xR : ExtReg := ExtReg.ofReg ⟨[0, 1], by decide⟩
def zR : ExtReg := ExtReg.ofReg ⟨[2, 3], by decide⟩
def phi0 : Angle := 1 / 4

/-- The lowered circuit. -/
def lowered : LowGate := PL0.lowerSignedPhaseProd phi0 xR zR

/-- The provider's contract: the lowered circuit, entered on the operands. -/
def c0 : CoreContract where
  den := .unitary lowered
  inLive := {0, 1, 2, 3}
  outLive := {0, 1, 2, 3}
  peak := fun L => MLowGate.peakQubitsFor E0.negation (.unitary lowered) L

def slot0 : SlotId := ⟨"PhaseProductSlot"⟩

def M0 : ModuleProvider E0 where
  slot := slot0
  lowerer := PL0
  phi := phi0
  x := xR
  z := zR
  contract := c0
  fits := fun ctx => c0.peak ctx.live ≤ ctx.capacity slot0
  fits_spec := fun _ h => h
  den_eq := rfl

/-- The all-zeros ket of the standard model. -/
noncomputable def ψ0 : Shor.Model.qs.State := Shor.Model.qs.ket (fun _ => false)

theorem M0_ws : WorkspaceOKOf M0.lowerer.need M0.x M0.z := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ExtReg.OwnedDisjoint, ExtReg.ownedQubits, M0, xR, zR, ExtReg.ofReg, Reg.empty]
  · simp [M0, PL0, PhaseProductLowerer.ofPolicy, ShorLoweringPolicy.choose, P0]
  · simp [M0, PL0, PhaseProductLowerer.ofPolicy, ShorLoweringPolicy.choose, P0]

theorem M0_clean : RecursiveWorkspaceCleanState Shor.Model.qs M0.x M0.z ψ0 := by
  refine CleanClosure.ket _ ⟨?_, ?_⟩ <;>
    simp [ExtReg.FreshFor, FreshZero, ExtReg.newBits, M0, xR, zR, ExtReg.ofReg, Reg.empty,
      ExtReg.capacity, regSize] <;> rfl

/-- `module_compat` applied at the ground instance. -/
theorem nv_module_compat :
    PhaseLoweringOffersReady Shor.Model.qs (M0.lowerer.plan M0.phi M0.x M0.z) ψ0 ∧
      unitaryOf M0.contract.den = some (M0.lowerer.lowerSignedPhaseProd M0.phi M0.x M0.z) ∧
      LowerGateClass.evalL (qs := Shor.Model.qs)
          (M0.lowerer.lowerSignedPhaseProd M0.phi M0.x M0.z) ψ0
        = Shor.Model.qs.eval (Gate.SignedPhaseProd M0.phi M0.x M0.z) ψ0 :=
  module_compat M0 Shor.Model.qs P0_admissible ψ0 M0_ws M0_clean

end ModuleNV


/-! ## Factor-one transfer at the standard model

Every class (`RegEncoding`, `MeasureClass`, `GateSemanticsCore`) is resolved at
`Shor.Model.qs`; the states are the one-qubit `TwoLevel.psi` states of
`TransferSharp.lean`. -/

namespace TransferNV

open Shor

/-- `probMeas_weighted_dist_one` at `|0⟩`, `|1⟩` on qubit `0`, weight the
indicator of outcome `1`: every hypothesis holds, the states differ, the
left side is `1`, the distance is `√2`, and the conclusion is the theorem's. -/
theorem nv_probMeas_weighted_dist_one :
    ∃ (r : Reg) (Q : ℕ) (w : Fin Q → ℝ) (ψ φ : Shor.Model.qs.State),
      (∀ o, 0 ≤ w o ∧ w o ≤ 1) ∧ ‖ψ‖ = 1 ∧ ‖φ‖ = 1 ∧ 2 ^ regSize r ≤ Q ∧ ψ ≠ φ ∧
      (|(∑ o : Fin Q, w o * MeasureClass.probMeas (qs := Shor.Model.qs) r o.1 ψ)
          - (∑ o : Fin Q, w o * MeasureClass.probMeas (qs := Shor.Model.qs) r o.1 φ)| = 1) ∧
      ‖ψ - φ‖ = Real.sqrt 2 ∧
      |(∑ o : Fin Q, w o * MeasureClass.probMeas (qs := Shor.Model.qs) r o.1 ψ)
          - (∑ o : Fin Q, w o * MeasureClass.probMeas (qs := Shor.Model.qs) r o.1 φ)|
        ≤ ‖ψ - φ‖ := by
  have hn1 : ‖Shor.Model.TwoLevel.psi 1 0‖ = 1 := by
    have h := Shor.Model.TwoLevel.nsq 1 0
    nlinarith [norm_nonneg (Shor.Model.TwoLevel.psi 1 0)]
  have hn2 : ‖Shor.Model.TwoLevel.psi 0 1‖ = 1 := by
    have h := Shor.Model.TwoLevel.nsq 0 1
    nlinarith [norm_nonneg (Shor.Model.TwoLevel.psi 0 1)]
  have hne : Shor.Model.TwoLevel.psi 1 0 ≠ Shor.Model.TwoLevel.psi 0 1 := fun h => by
    have := Shor.Model.TwoLevel.apply0 1 0
    rw [h, Shor.Model.TwoLevel.apply0] at this
    norm_num at this
  have hdist : ‖Shor.Model.TwoLevel.psi 1 0 - Shor.Model.TwoLevel.psi 0 1‖ = Real.sqrt 2 := by
    rw [Shor.Model.TwoLevel.psi_sub]
    have h := Shor.Model.TwoLevel.nsq (1 - 0) (0 - 1)
    have h2 : ‖Shor.Model.TwoLevel.psi (1 - 0) (0 - 1)‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [h, Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp h2
  have hsum : |(∑ o : Fin 2, (fun o : Fin 2 => (o.1 : ℝ)) o *
        MeasureClass.probMeas (qs := Shor.Model.qs) Shor.Model.TwoLevel.r1 o.1
          (Shor.Model.TwoLevel.psi 1 0))
      - (∑ o : Fin 2, (fun o : Fin 2 => (o.1 : ℝ)) o *
        MeasureClass.probMeas (qs := Shor.Model.qs) Shor.Model.TwoLevel.r1 o.1
          (Shor.Model.TwoLevel.psi 0 1))| = 1 := by
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      zero_mul, one_mul, zero_add]
    rw [Shor.Model.TwoLevel.probMeas1, Shor.Model.TwoLevel.probMeas1]
    norm_num
  have hw : ∀ o : Fin 2, 0 ≤ (fun o : Fin 2 => (o.1 : ℝ)) o ∧ (fun o : Fin 2 => (o.1 : ℝ)) o ≤ 1 := by
    intro o
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have : o.1 ≤ 1 := Nat.lt_succ_iff.mp o.2
    show (o.1 : ℝ) ≤ 1
    exact_mod_cast this
  have hQ : 2 ^ regSize Shor.Model.TwoLevel.r1 ≤ 2 := by
    rw [Shor.Model.TwoLevel.regSize_r1]; norm_num
  refine ⟨Shor.Model.TwoLevel.r1, 2, fun o => (o.1 : ℝ), Shor.Model.TwoLevel.psi 1 0,
    Shor.Model.TwoLevel.psi 0 1, hw, hn1, hn2, hQ, hne, hsum, hdist, ?_⟩
  exact probMeas_weighted_dist_one (qs := Shor.Model.qs) Shor.Model.TwoLevel.r1 2 _ _ _
    hw hn1 hn2 hQ

/-- `probability_of_success_eval_dist_one` and `probability_of_success_pool_delta`
at the model: `Gapprox = id`, `Gideal = X 0` (distinct), input `|0⟩`, `ε` the
actual distance `√2`; both conclusions hold for every `T`, `verify`, `r` on the
one-qubit register with `Q = 2`. -/
theorem nv_eval_dist_one_pool_delta :
    (Gate.id ≠ Gate.X 0) ∧
    ‖Shor.Model.qs.eval Gate.id (Shor.Model.qs.ket Shor.Model.TwoLevel.b0)
        - Shor.Model.qs.eval (Gate.X 0) (Shor.Model.qs.ket Shor.Model.TwoLevel.b0)‖
      = Real.sqrt 2 ∧
    (∀ (T : ℕ → ℕ) (verify : ℕ → Bool) (r : ℕ),
      probability_of_success (qs := Shor.Model.qs) (T := T) (verify := verify)
        (x := Shor.Model.TwoLevel.r1) (r := r) (Q := 2) (evalC := Shor.Model.qs.eval)
        (C := Gate.id) (ψ := Shor.Model.qs.ket Shor.Model.TwoLevel.b0)
      ≥
      probability_of_success (qs := Shor.Model.qs) (T := T) (verify := verify)
        (x := Shor.Model.TwoLevel.r1) (r := r) (Q := 2) (evalC := Shor.Model.qs.eval)
        (C := Gate.X 0) (ψ := Shor.Model.qs.ket Shor.Model.TwoLevel.b0) - Real.sqrt 2) ∧
    (∀ (T : ℕ → ℕ) (verify : ℕ → Bool) (r : ℕ) (δ : ℝ), Real.sqrt 2 < δ →
      probability_of_success (qs := Shor.Model.qs) (T := T) (verify := verify)
        (x := Shor.Model.TwoLevel.r1) (r := r) (Q := 2) (evalC := Shor.Model.qs.eval)
        (C := Gate.id) (ψ := Shor.Model.qs.ket Shor.Model.TwoLevel.b0)
      >
      probability_of_success (qs := Shor.Model.qs) (T := T) (verify := verify)
        (x := Shor.Model.TwoLevel.r1) (r := r) (Q := 2) (evalC := Shor.Model.qs.eval)
        (C := Gate.X 0) (ψ := Shor.Model.qs.ket Shor.Model.TwoLevel.b0) - δ) := by
  have hket : Shor.Model.qs.ket Shor.Model.TwoLevel.b0 = Shor.Model.TwoLevel.psi 1 0 := by
    simp [Shor.Model.TwoLevel.psi, Shor.Model.ket]
  have hx : Shor.Model.xBasis 0 Shor.Model.TwoLevel.b0 = Shor.Model.TwoLevel.b1 := by
    rw [Shor.Model.xBasis_eq]
    funext q
    by_cases h : q = 0
    · subst h; simp [Shor.Model.TwoLevel.b0, Shor.Model.TwoLevel.b1]
    · simp [Shor.Model.TwoLevel.b0, Shor.Model.TwoLevel.b1, h]
  have hX : Shor.Model.qs.eval (Gate.X 0) (Shor.Model.qs.ket Shor.Model.TwoLevel.b0)
      = Shor.Model.TwoLevel.psi 0 1 := by
    have h := PauliXSemantics.eval_X_ket (qs := Shor.Model.qs) 0 Shor.Model.TwoLevel.b0
    rw [h]
    have h2 : (RegEncoding.writeNat (qubitReg 0)
          (if RegEncoding.bit 0 Shor.Model.TwoLevel.b0 then 0 else 1) Shor.Model.TwoLevel.b0 :
            Shor.Model.ModelBasis) = Shor.Model.xBasis 0 Shor.Model.TwoLevel.b0 := rfl
    rw [h2, hx]
    simp [Shor.Model.TwoLevel.psi, Shor.Model.ket]
  have hid : Shor.Model.qs.eval Gate.id (Shor.Model.qs.ket Shor.Model.TwoLevel.b0)
      = Shor.Model.TwoLevel.psi 1 0 := by
    rw [Shor.Model.qs.eval_id, hket]
  have hd : ‖Shor.Model.qs.eval Gate.id (Shor.Model.qs.ket Shor.Model.TwoLevel.b0)
        - Shor.Model.qs.eval (Gate.X 0) (Shor.Model.qs.ket Shor.Model.TwoLevel.b0)‖
      = Real.sqrt 2 := by
    rw [hid, hX]
    have h := Shor.Model.TwoLevel.nsq (1 - 0) (0 - 1)
    have h2 : ‖Shor.Model.TwoLevel.psi (1 - 0) (0 - 1)‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [h, Real.sq_sqrt (by norm_num)]; norm_num
    have h3 := (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp h2
    rw [Shor.Model.TwoLevel.psi_sub]; exact h3
  have hnorm : ‖Shor.Model.qs.ket Shor.Model.TwoLevel.b0‖ = 1 := ket_norm_one _ _
  have hQ : 2 ^ regSize Shor.Model.TwoLevel.r1 ≤ 2 := by
    rw [Shor.Model.TwoLevel.regSize_r1]; norm_num
  refine ⟨fun h => Gate.noConfusion h, hd, ?_, ?_⟩
  · intro T verify r
    exact probability_of_success_eval_dist_one (qs := Shor.Model.qs) T verify
      Shor.Model.TwoLevel.r1 r 2 Gate.id (Gate.X 0) _ _ hnorm hQ hd.le
  · intro T verify r δ hδ
    exact probability_of_success_pool_delta (qs := Shor.Model.qs) T verify
      Shor.Model.TwoLevel.r1 r 2 Gate.id (Gate.X 0) _ _ δ hnorm hQ hd.le hδ

end TransferNV


/-! ## Dispatch at the standard model

C1 is model-free: a one-band policy built from the library's standard `k = 2` table and a
one-node tree satisfy every hypothesis of `policy_and_tree_to_lowerer`. C2, C3 and C4 are
witnessed at `Shor.Model.qs`, where `LowerGateClass`, `RegEncoding`, `MeasureClass` and
`GateSemanticsCore` are all resolved (`Model/Standard/LowGates.lean`). -/

namespace DispatchNV

open Shor ForShor.Lowering.Tree.Dispatch

/-! ### C1: one band from the standard `k = 2` table, one node -/

/-- One band, the library's standard table of arity `k = 2` (admissible by
`Shor.standardPolicy_admissible`). -/
noncomputable abbrev P1 : Shor.ShorLoweringPolicy := Shor.standardPolicy 2 (by decide)

/-- The tree `node 0 (q 2) (fun _ => leaf)`: one node on band 0, `q 2 = 3` leaf children. -/
def t1 : Shor.ShorLoweringTree := .node 0 (Shor.q 2) (fun _ => .leaf)

theorem P1_bands_length : 0 < P1.bands.length := by
  simp [P1, Shor.standardPolicy]

theorem t1_wellFormed : t1.wellFormed P1 = true := by
  have h : P1.tableAt 0 = some (Shor.standardLoweringSetup 2 (by decide)).table := by
    simp [P1, Shor.standardPolicy, Shor.ShorLoweringPolicy.tableAt]
  have hk : (Shor.standardLoweringSetup 2 (by decide)).table.k = 2 := rfl
  have hk' : (Shor.standardLoweringSetup 2 (by decide)).k = 2 := rfl
  simp [t1, Shor.ShorLoweringTree.wellFormed, h, hk, hk', Shor.q]

theorem nv_C1 :
    P1.Admissible ∧ (Shor.PhaseProductLowerer.ofTree P1 t1).policy.Admissible ∧
    (Shor.PhaseProductLowerer.ofTree P1 t1).need = _root_.Shor.Tree.reserveNeed P1 t1 ∧
    ∀ w, P1.choose w = (P1.bands.find? fun b => decide (b.threshold ≤ w)).map Shor.PolicyBand.table ∧
      ∀ T, P1.choose w = some T → T.Admissible :=
  policy_and_tree_to_lowerer P1 t1 P1_bands_length t1_wellFormed
    (fun b hb => Shor.standardPolicy_admissible 2 (by decide) b hb)

/-! ### C2 at `Shor.Model.qs`: `H 0 ; X 0` -/

abbrev gHX : Shor.MLowGate := .seq (.unitary (.H 0)) (.unitary (.X 0))

theorem nv_C2_coherent : ForShor.Lowering.Tree.coherentM gHX = true := by
  simp [gHX, ForShor.Lowering.Tree.coherentM]

theorem nv_C2_unitary :
    ForShor.Lowering.Tree.unitaryOf gHX = some (.seq (.H 0) (.X 0)) := by
  simp [gHX, ForShor.Lowering.Tree.unitaryOf]

theorem nv_C2_has_unitary : ∃ u, ForShor.Lowering.Tree.unitaryOf gHX = some u :=
  coherent_has_unitary gHX nv_C2_coherent

theorem nv_C2_iff : (ForShor.Lowering.Tree.unitaryOf gHX).isSome = true :=
  (coherent_iff_unitaryOf gHX).mp nv_C2_coherent

/-- The unitary body of `gHX` preserves every norm at the standard model. -/
theorem nv_C2_model (ψ : Shor.Model.qs.State) :
    ‖LowerGateClass.evalL (qs := Shor.Model.qs) (.seq (.H 0) (.X 0)) ψ‖ = ‖ψ‖ :=
  unitaryOf_norm (qs := Shor.Model.qs) _ ψ

/-! ### C3 at `Shor.Model.qs`: bits `(c0, c1, t) = (1, 0, 0)` on qubits `0, 1, 2` -/

/-- The basis state with bit 0 set and every other bit clear. -/
def b100 : Shor.Model.ModelBasis := fun n => decide (n = 0)

theorem nv_C3_bits :
    RegEncoding.bit 0 b100 = true ∧ RegEncoding.bit 1 b100 = false ∧
      RegEncoding.bit 2 b100 = false := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

theorem nv_C3_differ :
    LowerGateClass.evalL (qs := Shor.Model.qs)
        (LowGate.seq (LowGate.X 0) (LowGate.seq (LowGate.Toffoli 1 0 2) (LowGate.X 0)))
        (Shor.Model.qs.ket b100)
      ≠ LowerGateClass.evalL (qs := Shor.Model.qs)
        (LowGate.seq (LowGate.X 1) (LowGate.seq (LowGate.Toffoli 0 1 2) (LowGate.X 1)))
        (Shor.Model.qs.ket b100) := by
  obtain ⟨h0, h1, h2⟩ := nv_C3_bits
  have e0 := ordered_two_ctrl_ket (qs := Shor.Model.qs) 0 1 2 0 (by decide) (by decide) (by decide) b100
  have e1 := ordered_two_ctrl_ket (qs := Shor.Model.qs) 0 1 2 1 (by decide) (by decide) (by decide) b100
  simp only [zero_ne_one, one_ne_zero, ↓reduceIte] at e0 e1
  rw [e0, e1]
  simp only [h0, h1, true_and, Bool.false_eq_true, and_false, and_true, ↓reduceIte]
  intro h
  exact sf_flip_ne 2 b100 (Shor.Model.qs.ket_inj h).symm

/-- `ordered_two_ctrl_swap` at the standard model, qubits `0, 1, 2`. -/
theorem nv_C3_swap :
    ∃ b : Shor.Model.qs.Basis,
      LowerGateClass.evalL (qs := Shor.Model.qs)
        (LowGate.seq (LowGate.X 0) (LowGate.seq (LowGate.Toffoli 1 0 2) (LowGate.X 0)))
        (Shor.Model.qs.ket b)
      ≠ LowerGateClass.evalL (qs := Shor.Model.qs)
        (LowGate.seq (LowGate.X 1) (LowGate.seq (LowGate.Toffoli 0 1 2) (LowGate.X 1)))
        (Shor.Model.qs.ket b) :=
  ordered_two_ctrl_swap (qs := Shor.Model.qs) 0 1 2 (by decide) (by decide) (by decide)

/-! ### C4 at `Shor.Model.qs`: `m = 1`

`η = 1/3200` (so `stepErr 1600 η = 1`), `ρ 0 = 1/2`, `δ = 2`; the pool is `3/2 < 2`;
`Gapprox = id`, `Gideal = X 0` on `|0⟩`, at distance `√2 ≤ 3/2`. -/

theorem nv_C4_model (T : ℕ → ℕ) (verify : ℕ → Bool) (r : ℕ) :
    probability_of_success (qs := Shor.Model.qs) (T := T) (verify := verify)
        (x := Shor.Model.TwoLevel.r1) (r := r) (Q := 2) (evalC := Shor.Model.qs.eval)
        (C := Gate.id) (ψ := Shor.Model.qs.ket Shor.Model.TwoLevel.b0)
      >
    probability_of_success (qs := Shor.Model.qs) (T := T) (verify := verify)
        (x := Shor.Model.TwoLevel.r1) (r := r) (Q := 2) (evalC := Shor.Model.qs.eval)
        (C := Gate.X 0) (ψ := Shor.Model.qs.ket Shor.Model.TwoLevel.b0) - 2 := by
  have hs : Shor.stepErr 1600 ((3200 : ℝ)⁻¹) = 1 := by unfold Shor.stepErr; norm_num
  have hd := TransferNV.nv_eval_dist_one_pool_delta.2.1
  have hQ : 2 ^ regSize Shor.Model.TwoLevel.r1 ≤ 2 := by
    rw [Shor.Model.TwoLevel.regSize_r1]; norm_num
  have hsq : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  exact delta_budget_sound_one (qs := Shor.Model.qs) T verify Shor.Model.TwoLevel.r1 r 2
    Gate.id (Gate.X 0) (Shor.Model.qs.ket Shor.Model.TwoLevel.b0) 1 ((3200 : ℝ)⁻¹) 2
    (fun _ => 1 / 2) (by norm_num) (by norm_num) (fun _ _ => by norm_num) (ket_norm_one _ _) hQ
    (by simp only [Finset.sum_range_one, Nat.cast_one, hs]; norm_num)
    (by rw [hd]; simp only [Finset.sum_range_one, hs]; linarith)

end DispatchNV

end ForShor.Lowering.Tree.NonVacuity

/-! # Channel layer at the standard model -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ForShor.Lowering.Tree
open Shor Shor.Model
namespace NonVacuityChannel

/-- The standard model's low gates are unitary. -/
theorem nv_lowUnitary : LowUnitary Shor.Model.qs :=
  ⟨fun g ψ => (Shor.Model.evalLG g).norm_map ψ, fun g φ => (Shor.Model.evalLG g).apply_symm_apply φ⟩

theorem sf_opNormErr_two {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] (U : LowUnitary qs) (u û : LowGate) : OpNormErr qs 2 u û := by
  intro ψ
  have h := norm_sub_le (LowerGateClass.evalL (qs := qs) u ψ) (LowerGateClass.evalL (qs := qs) û ψ)
  rw [U.norm_eval, U.norm_eval] at h
  push_cast; linarith

theorem sf_opNormErr_self {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] (u : LowGate) : OpNormErr qs 0 u u := by
  intro ψ; simp

theorem sf_close_one {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] (U : LowUnitary qs) (g i : MLowGate) : Close qs 1 g i := by
  intro b c hb
  have h := sf_tvB_le_half_mass (sf_Nn_evalCh (g := c) (sf_Nn_evalCh (g := g) hb))
    (sf_Nn_evalCh (g := c) (sf_Nn_evalCh (g := i) hb))
  rw [evalCh_mass U, evalCh_mass U, evalCh_mass U, evalCh_mass U] at h
  push_cast; linarith

/-! ## the kappa gadget -/
noncomputable abbrev z0 : Model.qs.Basis := RegEncoding.zero
noncomputable def k0 : Model.qs.State := Model.qs.ket z0
noncomputable def b₀ : Branch Model.qs := [⟨1, [], k0⟩]
def actG : MLowGate := .measureReset 0
def idlG : MLowGate := .seq (.unitary (LowGate.X 0)) (.measureReset 0)

theorem k0_norm : ‖k0‖ = 1 := ket_norm_one Model.qs z0

theorem b₀_mass : b₀.mass = 1 := by
  simp only [b₀, Branch.mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, k0_norm]; norm_num
theorem b₀_Nn : b₀.Nn := by intro l hl; simp [b₀] at hl; subst hl; norm_num

theorem toNat_z0 : RegEncoding.toNat (qubitReg 0) z0 = 0 := by
  have hlt := RegEncoding.toNat_lt_ASize (qubitReg 0) z0
  have hbit := RegEncoding.bit_eq_testBit_toNat (qubitReg 0) z0 ⟨0, Nat.zero_lt_one⟩
  change RegEncoding.bit 0 _ = _ at hbit
  rw [RegEncoding.bit_zero] at hbit
  generalize RegEncoding.toNat (qubitReg 0) z0 = n at hlt hbit ⊢
  change n < 2 ^ 1 at hlt
  interval_cases n
  · rfl
  · simp at hbit


noncomputable def z1 : Model.qs.Basis := RegEncoding.writeNat (qubitReg 0) 1 z0

theorem toNat_z1 : RegEncoding.toNat (qubitReg 0) z1 = 1 :=
  RegEncoding.toNat_writeNat_of_lt _ _ _ (by simp [ASize, regSize_qubitReg])

theorem evalX_k0 : LowerGateClass.evalL (qs := Model.qs) (LowGate.X 0) k0 = Model.qs.ket z1 := by
  have := LowerGateClass.evalL_X_ket (qs := Model.qs) 0 z0
  simpa [k0, z1, RegEncoding.bit_zero] using this

theorem proj0_k0 : MeasureClass.measProj (qs := Model.qs) (qubitReg 0) 0 k0 = k0 := by
  rw [k0, MeasureClass.measProj_ket, toNat_z0]; simp
theorem proj1_k0 : MeasureClass.measProj (qs := Model.qs) (qubitReg 0) 1 k0 = 0 := by
  rw [k0, MeasureClass.measProj_ket, toNat_z0]; simp

theorem pr_act_false : (evalCh actG b₀).pr [false] = 1 := by
  simp [actG, b₀, evalCh, Branch.pr, measureResetBranchL]
  rw [proj0_k0, k0_norm]; simp


theorem evalL_zero (g : LowGate) : LowerGateClass.evalL (qs := Model.qs) g 0 = 0 := by
  have := nv_lowUnitary.norm_eval g 0
  simpa using this

theorem pr_act_true : (evalCh actG b₀).pr [true] = 0 := by
  simp [actG, b₀, evalCh, Branch.pr, measureResetBranchL]
  rw [proj1_k0, evalL_zero]

theorem proj0_k1 : MeasureClass.measProj (qs := Model.qs) (qubitReg 0) 0 (Model.qs.ket z1) = 0 := by
  rw [MeasureClass.measProj_ket, toNat_z1]; simp
theorem proj1_k1 : MeasureClass.measProj (qs := Model.qs) (qubitReg 0) 1 (Model.qs.ket z1)
    = Model.qs.ket z1 := by
  rw [MeasureClass.measProj_ket, toNat_z1]; simp

theorem norm_k1 : ‖Model.qs.ket z1‖ = 1 := ket_norm_one Model.qs z1
theorem norm_k1' : ‖Shor.Model.ket z1‖ = 1 := ket_norm_one Model.qs z1

theorem pr_idl_false : (evalCh idlG b₀).pr [false] = 0 := by
  simp only [idlG, b₀, evalCh, evalX_k0, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Branch.pr, measureResetBranchL, Bool.false_eq_true,
    ite_false, proj0_k1]
  simp

theorem pr_idl_true : (evalCh idlG b₀).pr [true] = 1 := by
  simp only [idlG, b₀, evalCh, evalX_k0, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Branch.pr, measureResetBranchL, ite_true, proj1_k1]
  simp [nv_lowUnitary.norm_eval, norm_k1']

theorem tv_gadget : tvB (evalCh actG b₀) (evalCh idlG b₀) = 1 := by
  rw [sf_tvB_eq _ _ {[false], [true]}]
  · rw [Finset.sum_pair (by decide), pr_act_false, pr_act_true, pr_idl_false, pr_idl_true]
    norm_num
  · intro l hl
    simp [actG, b₀, evalCh] at hl
    rcases hl with h | h <;> simp [h]
  · intro l hl
    simp [idlG, b₀, evalCh] at hl
    rcases hl with h | h <;> simp [h]

theorem close_gadget : Close Model.qs 1 actG idlG := sf_close_one nv_lowUnitary _ _

/-- The kappa term of the channel bound is attained: `tvB = 1 = κ * mass` with `κ = 1`. Honesty
note: the epsilon term of the bound is tight only in the limit (phase `e^{iθ}`: tv `= sin θ`
versus `ε = 2 sin(θ/2)`), never attained exactly for `ε > 0`. -/
theorem nv_kappa_attained :
    tvB (evalCh actG b₀) (evalCh idlG b₀) = ((1 : ℚ) : ℝ) * b₀.mass ∧ Close Model.qs 1 actG idlG := by
  refine ⟨?_, close_gadget⟩
  rw [tv_gadget, b₀_mass]; norm_num

def stG : List (ChStage Model.qs) := [ChStage.ins actG idlG 1 close_gadget]

end NonVacuityChannel

theorem channel_seq_L1_literal_false :
    ¬ (2 * tvB (runCh (NonVacuityChannel.stG.map ChStage.act) NonVacuityChannel.b₀)
        (runCh (NonVacuityChannel.stG.map ChStage.ideal) NonVacuityChannel.b₀)
      ≤ ((2 * sumEps NonVacuityChannel.stG + sumKap NonVacuityChannel.stG : ℚ) : ℝ)
          * NonVacuityChannel.b₀.mass) := by
  intro h
  have e : tvB (runCh (NonVacuityChannel.stG.map ChStage.act) NonVacuityChannel.b₀)
        (runCh (NonVacuityChannel.stG.map ChStage.ideal) NonVacuityChannel.b₀) = 1 :=
    NonVacuityChannel.tv_gadget
  rw [e, NonVacuityChannel.b₀_mass] at h
  simp [NonVacuityChannel.stG, sumEps, sumKap, ChStage.eps, ChStage.kap] at h


namespace NonVacuityChannel

theorem diagLift_apply' (φ : ModelBasis → ℂ) (hφ : ∀ b, ‖φ b‖ = 1) (ψ : Model.State) (b : ModelBasis) :
    diagLift φ hφ ψ b = φ b * ψ b := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg, mul_add]
  | single a c =>
    have : (Finsupp.single a c : State) = c • ket a := by rw [ket, Finsupp.smul_single]; simp
    rw [this, map_smul, diagLift_ket]
    by_cases h : a = b
    · subst h; simp [ket]; ring
    · simp [ket, Finsupp.single_apply, h]

theorem phase_diff_apply (q : ℕ) (θ θ' : Angle) (ψ : Model.State) (b : ModelBasis) :
    (diagLift (lowPhaseDiag q θ') (lowPhaseDiag_norm q θ') ψ
      - diagLift (lowPhaseDiag q θ) (lowPhaseDiag_norm q θ) ψ) b
      = (lowPhaseDiag q θ' b - lowPhaseDiag q θ b) * ψ b := by
  rw [Finsupp.sub_apply, diagLift_apply', diagLift_apply']; ring

theorem phase_pt (q : ℕ) (θ θ' : Angle) (ε : ℝ) (h : |Angle.toReal θ' - Angle.toReal θ| ≤ ε)
    (b : ModelBasis) : ‖lowPhaseDiag q θ' b - lowPhaseDiag q θ b‖ ≤ ε := by
  unfold lowPhaseDiag
  split_ifs
  · have e : Complex.exp (((Angle.toReal θ' : ℝ) : ℂ) * Complex.I)
        - Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I)
        = Complex.exp (((Angle.toReal θ : ℝ) : ℂ) * Complex.I)
          * (Complex.exp (Complex.I * ((Angle.toReal θ' - Angle.toReal θ : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2; push_cast; ring
    rw [e, norm_mul, norm_exp_real_mul_I, one_mul]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (by simpa using h)
  · simp
    exact le_trans (abs_nonneg _) h

theorem phase_opNorm_state (q : ℕ) (θ θ' : Angle) (ε : ℝ)
    (h : |Angle.toReal θ' - Angle.toReal θ| ≤ ε) (ψ : Model.State) :
    ‖diagLift (lowPhaseDiag q θ') (lowPhaseDiag_norm q θ') ψ
      - diagLift (lowPhaseDiag q θ) (lowPhaseDiag_norm q θ) ψ‖ ≤ ε * ‖ψ‖ := by
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) h
  set f := diagLift (lowPhaseDiag q θ') (lowPhaseDiag_norm q θ') ψ
      - diagLift (lowPhaseDiag q θ) (lowPhaseDiag_norm q θ) ψ with hf
  have hfb : ∀ b, f b = (lowPhaseDiag q θ' b - lowPhaseDiag q θ b) * ψ b :=
    fun b => phase_diff_apply q θ θ' ψ b
  have hsq : ‖f‖ ^ 2 ≤ (ε * ‖ψ‖) ^ 2 := by
    rw [norm_sq_eq_sum, mul_pow, norm_sq_eq_sum ψ, Finset.mul_sum]
    have hsub : f.support ⊆ ψ.support := by
      intro b hb
      rw [Finsupp.mem_support_iff] at hb ⊢
      intro h0; apply hb; rw [hfb, h0, mul_zero]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Complex.normSq_nonneg _)) ?_
    refine Finset.sum_le_sum (fun b _ => ?_)
    rw [hfb, map_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq (ψ b)]
    have := phase_pt q θ θ' ε h b
    have h0 := norm_nonneg (lowPhaseDiag q θ' b - lowPhaseDiag q θ b)
    have h1 : ‖lowPhaseDiag q θ' b - lowPhaseDiag q θ b‖ ^ 2 ≤ ε ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖ψ b‖]
  exact le_of_sq_le_sq hsq (by positivity) 

theorem phase_opNorm (q : ℕ) (θ θ' : Angle) (ε : ℚ)
    (h : |Angle.toReal θ' - Angle.toReal θ| ≤ (ε : ℝ)) :
    OpNormErr Model.qs ε (LowGate.Phase q θ') (LowGate.Phase q θ) := by
  intro ψ
  exact phase_opNorm_state q θ θ' ε h ψ

theorem phase_65_64 (q : ℕ) :
    OpNormErr Model.qs (1/20) (LowGate.Phase q (65/64)) (LowGate.Phase q 1) := by
  apply phase_opNorm
  have hp := Real.pi_lt_d2
  have e : Angle.toReal (65/64 : ℚ) - Angle.toReal (1 : ℚ) = Real.pi / 64 := by
    simp only [Angle.toReal]; push_cast; ring
  rw [e, abs_of_pos (by positivity)]
  push_cast
  norm_num at hp ⊢
  linarith

def site0 : SamplingSite where
  n := 2
  hn := by norm_num
  B := 2
  hB := by norm_num
  cnt := ![1, 3]
  hsum := by simp [Fin.sum_univ_two]
  circ := ![.unitary (.Phase 0 1), .unitary (.Phase 0 (65/64))]
  ideal := .unitary (.Phase 0 1)

def site1 : SamplingSite where
  n := 2
  hn := by norm_num
  B := 1
  hB := by norm_num
  cnt := ![1, 1]
  hsum := by simp [Fin.sum_univ_two]
  circ := ![.unitary (.Phase 1 1), .unitary (.Phase 1 (65/64))]
  ideal := .unitary (.Phase 1 1)

def S : Fin 2 → SamplingSite := ![site0, site1]

theorem site0_w0 : site0.weight (0 : Fin 2) = 1/4 := by simp [SamplingSite.weight, site0]; norm_num
theorem site0_w1 : site0.weight (1 : Fin 2) = 3/4 := by simp [SamplingSite.weight, site0]; norm_num
theorem site1_w0 : site1.weight (0 : Fin 2) = 1/2 := by simp [SamplingSite.weight, site1]
theorem site1_w1 : site1.weight (1 : Fin 2) = 1/2 := by simp [SamplingSite.weight, site1]

theorem nv_weights :
    (S 0).B = 2 ∧ (S 1).B = 1 ∧ (S 0).n = 2 ∧ (S 1).n = 2 ∧ (S 0).B ≤ 168 ∧ (S 1).B ≤ 168 ∧
    site0.weight (0 : Fin 2) = 1/4 ∧ site0.weight (1 : Fin 2) = 3/4 ∧ site1.weight (0 : Fin 2) = 1/2 ∧ site1.weight (1 : Fin 2) = 1/2 :=
  ⟨rfl, rfl, rfl, rfl, by decide, by decide, site0_w0, site0_w1, site1_w0, site1_w1⟩

def onesB : Model.ModelBasis := fun _ => true

theorem nv_c7_differs : ∃ ψ : Model.qs.State,
    LowerGateClass.evalL (qs := Model.qs) (LowGate.Phase 0 (65/64)) ψ
      ≠ LowerGateClass.evalL (qs := Model.qs) (LowGate.Phase 0 1) ψ := by
  refine ⟨Model.qs.ket onesB, ?_⟩
  have hb : RegEncoding.bit 0 (onesB : Model.qs.Basis) = true := rfl
  rw [LowerGateClass.evalL_Phase_ket, LowerGateClass.evalL_Phase_ket, if_pos hb]
  intro h
  have hk : Model.qs.ket onesB ≠ 0 := by
    intro h0; have := ket_norm_one Model.qs onesB; rw [h0] at this; simp at this
  have h2 := smul_left_injective ℂ hk h
  have h3 := congrArg Complex.im h2
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at h3
  have e1 : Angle.toReal (65/64 : ℚ) = Real.pi / 64 + Real.pi := by
    simp only [Angle.toReal]; push_cast; ring
  have e2 : Angle.toReal (1 : ℚ) = Real.pi := by simp only [Angle.toReal]; push_cast; ring
  rw [e1, e2, Real.sin_add_pi, Real.sin_pi] at h3
  have := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 64) (by positivity)
    (by linarith [Real.pi_pos])
  linarith

theorem eps_nn : ∀ j : Fin 2, (0:ℚ) ≤ (![0, 1/20] : Fin 2 → ℚ) j := by
  intro j; fin_cases j
  · change (0:ℚ) ≤ 0; norm_num
  · change (0:ℚ) ≤ 1/20; norm_num

def κv : Fin 2 → ℚ := ![3/40, 1/20]

theorem mix0 : MixClose Model.qs (3/40) site0 := by
  have h := mixClose_of_opNorm (qs := Model.qs) nv_lowUnitary site0 (LowGate.Phase 0 1)
    (![LowGate.Phase 0 1, LowGate.Phase 0 (65/64)]) rfl
    (fun j => by fin_cases j <;> rfl) (![0, 1/20])
    (fun j => by
      fin_cases j
      · exact sf_opNormErr_self _
      · exact phase_65_64 _)
    eps_nn
  have e : (2 : ℚ) * ∑ j : Fin site0.n, site0.weight j * (![0, 1/20] : Fin 2 → ℚ) j = 3/40 := by
    show (2 : ℚ) * ∑ j : Fin 2, site0.weight j * (![0, 1/20] : Fin 2 → ℚ) j = 3/40
    rw [Fin.sum_univ_two, site0_w0, site0_w1]; norm_num
  rwa [e] at h

theorem mix1 : MixClose Model.qs (1/20) site1 := by
  have h := mixClose_of_opNorm (qs := Model.qs) nv_lowUnitary site1 (LowGate.Phase 1 1)
    (![LowGate.Phase 1 1, LowGate.Phase 1 (65/64)]) rfl
    (fun j => by fin_cases j <;> rfl) (![0, 1/20])
    (fun j => by
      fin_cases j
      · exact sf_opNormErr_self _
      · exact phase_65_64 _)
    eps_nn
  have e : (2 : ℚ) * ∑ j : Fin site1.n, site1.weight j * (![0, 1/20] : Fin 2 → ℚ) j = 1/20 := by
    show (2 : ℚ) * ∑ j : Fin 2, site1.weight j * (![0, 1/20] : Fin 2 → ℚ) j = 1/20
    rw [Fin.sum_univ_two, site1_w0, site1_w1]; norm_num
  rwa [e] at h

theorem nv_mixClose : ∀ k, MixClose Model.qs (κv k) (S k) := by
  intro k; fin_cases k
  · exact mix0
  · exact mix1

theorem κv_pos : ∀ k, 0 < κv k := by
  intro k; fin_cases k <;> simp [κv]

def D : DrawModel 2 where
  Ω := Fin 4 × Fin 2
  μ := fun _ => 1 / 8
  μ_nn := fun _ => by norm_num
  μ_sum := by simp [Finset.sum_const]
  d := ![fun ω => (ω.1 : ℕ), fun ω => (ω.2 : ℕ)]

theorem D_marg0 (x : ℕ) : D.marg 0 x = if x < 4 then 1/4 else 0 := by
  by_cases hx : x < 4
  · rw [if_pos hx]
    show ∑ ω : Fin 4 × Fin 2, (if (ω.1 : ℕ) = x then (1:ℚ)/8 else 0) = 1/4
    rw [Fintype.sum_prod_type]
    interval_cases x <;> simp [Fin.sum_univ_four, Fin.sum_univ_two] <;> norm_num
  · rw [if_neg hx]
    show ∑ ω : Fin 4 × Fin 2, (if (ω.1 : ℕ) = x then (1:ℚ)/8 else 0) = 0
    apply Finset.sum_eq_zero
    intro ω _
    have := ω.1.isLt
    rw [if_neg (by omega)]

theorem D_marg1 (x : ℕ) : D.marg 1 x = if x < 2 then 1/2 else 0 := by
  by_cases hx : x < 2
  · rw [if_pos hx]
    show ∑ ω : Fin 4 × Fin 2, (if (ω.2 : ℕ) = x then (1:ℚ)/8 else 0) = 1/2
    rw [Fintype.sum_prod_type]
    interval_cases x <;> simp [Fin.sum_univ_four, Fin.sum_univ_two] <;> norm_num
  · rw [if_neg hx]
    show ∑ ω : Fin 4 × Fin 2, (if (ω.2 : ℕ) = x then (1:ℚ)/8 else 0) = 0
    apply Finset.sum_eq_zero
    intro ω _
    have := ω.2.isLt
    rw [if_neg (by omega)]

theorem D_law (x : Fin 2 → ℕ) : D.law x = D.marg 0 (x 0) * D.marg 1 (x 1) := by
  rw [D_marg0, D_marg1]
  show ∑ ω : Fin 4 × Fin 2, (if (∀ k : Fin 2, (![fun ω : Fin 4 × Fin 2 => (ω.1 : ℕ),
      fun ω : Fin 4 × Fin 2 => (ω.2 : ℕ)] : Fin 2 → Fin 4 × Fin 2 → ℕ) k ω = x k)
      then (1:ℚ)/8 else 0) = _
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h : x 0 < 4 ∧ x 1 < 2
  · obtain ⟨h0, h1⟩ := h
    rw [if_pos h0, if_pos h1, Fintype.sum_prod_type]
    obtain ⟨a, ha⟩ : ∃ a, x 0 = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, x 1 = b := ⟨_, rfl⟩
    rw [ha] at h0 ⊢; rw [hb] at h1 ⊢
    interval_cases a <;> interval_cases b <;> simp [Fin.sum_univ_four, Fin.sum_univ_two] <;> norm_num
  · have hz : (∑ ω : Fin 4 × Fin 2, (if ((ω.1 : ℕ) = x 0 ∧ (ω.2 : ℕ) = x 1)
        then (1:ℚ)/8 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro ω _
      have a1 := ω.1.isLt
      have a2 := ω.2.isLt
      rw [if_neg]
      rintro ⟨e1, e2⟩
      exact h ⟨by omega, by omega⟩
    rw [hz]
    by_cases h0 : x 0 < 4
    · have h1 : ¬ x 1 < 2 := fun h1 => h ⟨h0, h1⟩
      simp [h1]
    · simp [h0]

theorem nv_D_indep : IndepPerSite D S := by
  refine ⟨?_, ?_⟩
  · intro k x
    fin_cases k
    · rw [show (⟨0, by norm_num⟩ : Fin 2) = 0 from rfl, D_marg0]
      simp [S, site0]; norm_num
    · rw [show (⟨1, by norm_num⟩ : Fin 2) = 1 from rfl, D_marg1]
      simp [S, site1]
  · intro x
    rw [D_law, Fin.prod_univ_two]

theorem nv_shared_not_indep : ¬ IndepPerSite sharedD S := by
  rintro ⟨h1, -⟩
  have h := h1 1 2
  have e : sharedD.marg 1 2 = 1 / 4 := by
    show ∑ ω : Fin 4, (if (ω : ℕ) = 2 then (1:ℚ)/4 else 0) = 1 / 4
    simp [Fin.sum_univ_four]
  rw [e] at h
  simp [S, site1] at h

/-- Shared-draw model with the correct marginals: `Ω = Fin 4` uniform, `d 0 = ω` (so `B = 2`),
`d 1 = ω % 2` (so `B = 1`), but the two draws are functions of the same `ω`. -/
def sharedD' : DrawModel 2 where
  Ω := Fin 4
  μ := fun _ => 1 / 4
  μ_nn := fun _ => by norm_num
  μ_sum := by simp
  d := ![fun ω => (ω : ℕ), fun ω => (ω : ℕ) % 2]

theorem sharedD'_marg0 (x : ℕ) : sharedD'.marg 0 x = if x < 4 then 1/4 else 0 := by
  show ∑ ω : Fin 4, (if (ω : ℕ) = x then (1:ℚ)/4 else 0) = _
  by_cases hx : x < 4
  · rw [if_pos hx]
    interval_cases x <;> simp [Fin.sum_univ_four]
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro ω _
    have := ω.isLt
    rw [if_neg (by omega)]

theorem sharedD'_marg1 (x : ℕ) : sharedD'.marg 1 x = if x < 2 then 1/2 else 0 := by
  show ∑ ω : Fin 4, (if (ω : ℕ) % 2 = x then (1:ℚ)/4 else 0) = _
  by_cases hx : x < 2
  · rw [if_pos hx]
    interval_cases x <;> simp [Fin.sum_univ_four] <;> norm_num
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro ω _
    rw [if_neg (by omega)]

/-- The first conjunct of `IndepPerSite` holds for `sharedD'` at the sites `S`. -/
theorem sharedD'_marg_ok :
    ∀ k x, sharedD'.marg k x = if x < 2 ^ (S k).B then 1 / 2 ^ (S k).B else 0 := by
  intro k x
  fin_cases k
  · rw [show (⟨0, by norm_num⟩ : Fin 2) = 0 from rfl, sharedD'_marg0]
    simp [S, site0]; norm_num
  · rw [show (⟨1, by norm_num⟩ : Fin 2) = 1 from rfl, sharedD'_marg1]
    simp [S, site1]

/-- Fails only because the draws are shared: the marginals are right, the joint law is not the
product (`law (0,1) = 0` but `marg 0 0 * marg 1 1 = 1/8`). -/
theorem sharedD'_not_indep : ¬ IndepPerSite sharedD' S := by
  rintro ⟨-, h2⟩
  have h := h2 ![0, 1]
  have hl : sharedD'.law ![0, 1] = 0 := by
    apply Finset.sum_eq_zero
    intro ω _
    rw [if_neg]
    intro hall
    have a := hall 0
    have b := hall 1
    simp [sharedD'] at a b
    omega
  rw [hl, Fin.prod_univ_two, sharedD'_marg0, sharedD'_marg1] at h
  simp at h

end NonVacuityChannel

theorem nv_mixed_fallback_two_sites :
    LowUnitary Shor.Model.qs ∧
    -- the two sites: B, n, weights
    ((NonVacuityChannel.S 0).B = 2 ∧ (NonVacuityChannel.S 1).B = 1 ∧
      (NonVacuityChannel.S 0).n = 2 ∧ (NonVacuityChannel.S 1).n = 2 ∧
      (NonVacuityChannel.S 0).B ≤ 168 ∧ (NonVacuityChannel.S 1).B ≤ 168 ∧
      NonVacuityChannel.site0.weight (0 : Fin 2) = 1/4 ∧
      NonVacuityChannel.site0.weight (1 : Fin 2) = 3/4 ∧
      NonVacuityChannel.site1.weight (0 : Fin 2) = 1/2 ∧
      NonVacuityChannel.site1.weight (1 : Fin 2) = 1/2) ∧
    -- candidate 1 (fallback) differs from candidate 0 = ideal as a map on the states
    (∃ ψ : Shor.Model.qs.State,
      LowerGateClass.evalL (qs := Shor.Model.qs) (LowGate.Phase 0 (65/64)) ψ
        ≠ LowerGateClass.evalL (qs := Shor.Model.qs) (LowGate.Phase 0 1) ψ) ∧
    -- fresh draws
    IndepPerSite NonVacuityChannel.D NonVacuityChannel.S ∧
    (∀ k, 0 < NonVacuityChannel.κv k) ∧
    (∀ k, MixClose Shor.Model.qs (NonVacuityChannel.κv k) (NonVacuityChannel.S k)) ∧
    NonVacuityChannel.b₀.mass = 1 ∧
    tvB (evalCh (.unitary .id) (sampledRun NonVacuityChannel.D NonVacuityChannel.S NonVacuityChannel.b₀))
        (evalCh (.unitary .id) (idealRun NonVacuityChannel.S NonVacuityChannel.b₀))
      ≤ ((NonVacuityChannel.κv 0 + NonVacuityChannel.κv 1 : ℚ) : ℝ) * NonVacuityChannel.b₀.mass ∧
    NonVacuityChannel.κv 0 + NonVacuityChannel.κv 1 < 1 / 4 ∧
    (∀ k x, NonVacuityChannel.sharedD'.marg k x
        = if x < 2 ^ (NonVacuityChannel.S k).B then 1 / 2 ^ (NonVacuityChannel.S k).B else 0) ∧
    ¬ IndepPerSite NonVacuityChannel.sharedD' NonVacuityChannel.S := by
  refine ⟨NonVacuityChannel.nv_lowUnitary, NonVacuityChannel.nv_weights,
    NonVacuityChannel.nv_c7_differs, NonVacuityChannel.nv_D_indep, NonVacuityChannel.κv_pos,
    NonVacuityChannel.nv_mixClose, NonVacuityChannel.b₀_mass, ?_, ?_,
    NonVacuityChannel.sharedD'_marg_ok, NonVacuityChannel.sharedD'_not_indep⟩
  swap
  · simp [NonVacuityChannel.κv]; norm_num
  have h := channel_mixture_fresh NonVacuityChannel.nv_lowUnitary NonVacuityChannel.D
    NonVacuityChannel.S NonVacuityChannel.nv_D_indep NonVacuityChannel.κv
    NonVacuityChannel.nv_mixClose NonVacuityChannel.b₀ NonVacuityChannel.b₀_Nn (.unitary .id)
  rw [Fin.sum_univ_two] at h
  simpa using h


/-! ## C3r witness: tExact 5/2 and 7/2 -/

namespace NonVacuityChannel

def cT1 : Cost := { tExact := 5 / 2 }
def cT2 : Cost := { tExact := 7 / 2 }

/-- `⌈6⌉ = 6` at the root, per-node rounding would give `3 + 4 = 7`. -/
theorem nv_review_case :
    (Cost.seq cT1 cT2).tExact = 6 ∧ ⌈(Cost.seq cT1 cT2).tExact⌉ = 6 ∧
      ⌈cT1.tExact⌉ + ⌈cT2.tExact⌉ = 7 :=
  channel_expected_t_review_case cT1 cT2 rfl rfl

/-! ## `channelCostEnv` at the standard model -/

/-- The channel cost environment with the identity leaf/instrument maps. -/
noncomputable def EC : CostEnv :=
  channelCostEnv ForShor.Lowering.Tree.NonVacuity.NV.E0 nv_lowUnitary (fun l => l) (fun m => m)

theorem idealLow_id (g : LowGate) : idealLow (fun l => l) g = g := by
  induction g <;> simp_all [idealLow]

theorem idealM_id (m : MLowGate) : idealM (fun l => l) (fun m => m) m = m := by
  induction m <;> simp_all [idealM, idealLow_id]

theorem close_self (m : MLowGate) : Close Model.qs 0 m m := by
  intro b c hb
  rw [sf_tvB_self]; simp

theorem EC_errNil (m : MLowGate) : EC.errSound [] m := by
  show Close Model.qs (ledgerTV []) m (idealM (fun l => l) (fun m => m) m)
  rw [idealM_id]
  simpa [ledgerTV] using close_self m

theorem EC_negation : EC.negation = ForShor.Lowering.Tree.NonVacuity.NV.E0.negation := rfl

/-- `Sat` under `EC` of the library cost with an empty ledger. -/
theorem EC_sat_costOf (L : Finset ℕ) (g : MLowGate) :
    Sat EC L (ForShor.Lowering.Tree.NonVacuity.NV.costOf L g) g :=
  ⟨rfl, rfl, rfl, EC_errNil g⟩

/-! ### `conn_seq` with a two-item ledger (one `OperatorNorm`, one `HalfDiamond`) -/

def gA : MLowGate := .unitary (.Phase 0 1)
def gB : MLowGate := .measureReset 0
def LL : Finset ℕ := {0}

/-- Cost of `gA` carrying the `OperatorNorm` item. -/
def cA : Cost :=
  { ForShor.Lowering.Tree.NonVacuity.NV.costOf LL gA with
    errorItems := [⟨"eps", ErrUnit.OperatorNorm, 2⟩] }
/-- Cost of `gB` (after `gA`) carrying the `HalfDiamond` item. -/
def cB : Cost :=
  { ForShor.Lowering.Tree.NonVacuity.NV.costOf (MLowGate.after gA LL) gB with
    errorItems := [⟨"kappa", ErrUnit.HalfDiamond, 1⟩] }

theorem EC_sat_A : Sat EC LL cA gA :=
  ⟨rfl, rfl, rfl,
    errSound_of_opNorm ForShor.Lowering.Tree.NonVacuity.NV.E0 nv_lowUnitary (fun l => l)
      (fun m => m) "eps" (by norm_num) (sf_opNormErr_two nv_lowUnitary _ _)⟩

theorem EC_sat_B : Sat EC (MLowGate.after gA LL) cB gB :=
  ⟨rfl, rfl, rfl,
    errSound_of_halfDiamond ForShor.Lowering.Tree.NonVacuity.NV.E0 nv_lowUnitary (fun l => l)
      (fun m => m) "kappa" (sf_close_one nv_lowUnitary _ _)⟩

/-- `conn_seq` applies unchanged under `channelCostEnv`; the composite ledger is the two items
and its TV budget is `2 * 2 + 1 * 1 = 5`. -/
theorem nv_EC_conn_seq :
    Sat EC LL (Cost.seq cA cB) (.seq gA gB) ∧
      (Cost.seq cA cB).errorItems =
        [⟨"eps", ErrUnit.OperatorNorm, 2⟩, ⟨"kappa", ErrUnit.HalfDiamond, 1⟩] ∧
      ledgerTV (Cost.seq cA cB).errorItems = 5 := by
  refine ⟨conn_seq EC_sat_A EC_sat_B, rfl, ?_⟩
  simp [Cost.seq, cA, cB, ledgerTV]
  norm_num

/-! ### `conn_ctrl` at the identity node -/

theorem nv_EC_conn_ctrl (q : ℕ) (L : Finset ℕ) (hq : q ∉ L) :
    Honours EC (ForShor.Lowering.Tree.NonVacuity.idCC q L) ∧
      (ForShor.Lowering.Tree.NonVacuity.idCC q L).controlled = true ∧
      (ForShor.Lowering.Tree.NonVacuity.idCC q L).inLive
        = insert q (ForShor.Lowering.Tree.NonVacuity.idNode q L).inLive ∧
      coherentM (ForShor.Lowering.Tree.NonVacuity.idNode q L).den = true ∧
      coherentM (ForShor.Lowering.Tree.NonVacuity.idCC q L).den = true ∧
      Sat EC (ForShor.Lowering.Tree.NonVacuity.idCC q L).inLive
        (ForShor.Lowering.Tree.NonVacuity.idCC q L).cost
        (ForShor.Lowering.Tree.NonVacuity.idCC q L).den :=
  conn_ctrl q (ForShor.Lowering.Tree.NonVacuity.idNode q L)
    (ForShor.Lowering.Tree.NonVacuity.idCC q L) rfl
    (ForShor.Lowering.Tree.NonVacuity.honours_idC EC L)
    (ForShor.Lowering.Tree.NonVacuity.ctrlSpec_id EC q L hq)


/-! ### `conn_tree_node` and `conn_window_step` under `EC` -/

open ForShor.Lowering.Tree.NonVacuity in
theorem EC_honours_base : Honours EC NV.cBase where
  cost_exact := EC_sat_costOf _ _
  peak_def := fun _ => rfl
  live_out := by decide
  coherent_spec := fun _ => by decide
  adjointable_spec := fun _ => ⟨rfl, by decide⟩
  clean_spec := fun _ => rfl
  wf_den := by show LowGate.usedQubits (.X 0) ⊆ ({0} : Finset ℕ); decide

open ForShor.Lowering.Tree.NonVacuity in
theorem nv_EC_tree_node :
    Sat EC (nodeEntry NV.csT NV.cBase ∪ NV.Bt)
      { tExact := NV.cBase.tExact + (NV.csT.map (·.tExact)).sum
        toffoli := NV.cBase.toffoli + (NV.csT.map (·.toffoli)).sum
        peakQubits :=
          max ((NV.csT.map fun c => c.peak c.inLive).foldr max 0) (NV.cBase.peak NV.cBase.inLive)
            + (1 + 1)
        errorItems := (NV.csT.map (·.err)).flatten ++ NV.cBase.err }
      (.seq (denOfChildren NV.csT) NV.cBase.den) := by
  obtain ⟨h1, h2, h3, -, -⟩ := NV.nv_tree_hyps
  exact conn_tree_node NV.cBase NV.csT NV.Bt 1 1 h1 _ rfl h2 h3 EC_honours_base
    (by
      intro c hc
      simp only [NV.csT, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact EC_honours_base)

open ForShor.Lowering.Tree.NonVacuity in
theorem nv_EC_window_step :
    Sat EC (NV.Wsch.live 0)
      { tExact := ((List.range 4).map fun i => NV.Wsch.windowT i).sum
        toffoli := ((List.range 4).map fun i => NV.Wsch.windowToffoli i).sum
        peakQubits := max (NV.Wsch.live 0).card
          ((Finset.range 4).sup fun i =>
            MLowGate.peakQubitsFor EC.negation (NV.Wsch.step i) (NV.Wsch.live i))
        errorItems := ((List.range 4).map fun i => NV.Wsch.windowErr i).flatten }
      (NV.Wsch.schedule 4) :=
  conn_window_step NV.Wsch 4 (fun _ _ => EC_sat_costOf _ _) NV.nv_win_hclean NV.nv_win_hlive

end NonVacuityChannel
end ForShor.Lowering.Tree
