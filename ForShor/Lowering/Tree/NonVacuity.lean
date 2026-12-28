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

end ForShor.Lowering.Tree.NonVacuity
