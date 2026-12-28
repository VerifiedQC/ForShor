import ForShor.Lowering.Tree.Receipt
import ForShor.ShorVerification.Implementation.Lowerer.AF
import ForShor.ShorVerification.Implementation.AF.Tree

/-!
# The shave walk with Gidney adders (`node_sound_shave_gidney`)

The ancilla-free (shaved) walk of a design node, with every in-place addition built
as Gidney's AND-based adder and its clean ancillas charged for the whole add.

* **Exact construction**: the circuit is the library's own shaved tree lowering,
  `(PhaseProductLowerer.ofTreeShavedOf P t _ _).lowerSignedPhaseProd phi x z`
  (`Implementation/Lowerer/AF.lean:107`, plan `AF.treeSignedPlan`,
  `Implementation/AF/Tree.lean:63`). The two readiness arguments are
  `Shor.AF.treePlan_ready` (`Implementation/Lowerer/AFTreeClosed.lean`); they are
  arguments here so this module does not pull that proof file into its closure.
* **Exact cost**: the adder tariff is a *parameter* pair named after the Rust spec
  functions `add_units` and `add_ancilla` (`crates/kernel/tariffs`), with their
  Gidney laws as hypotheses: `e - 1` units and `e - 1` clean ancillas at an add of
  effective width `e`. Nothing here is a second pricer: the walk's cost is the sum
  over its own sites, and the peak is the operands plus the largest site's charge
  (the adds run one at a time along the walk).
* **Compatibility**: the node is `TreeNodeReady`, which is what `conn_tree_node`
  (and `conn_seq`) consume.

The Lean target language has no separate AND gate: an AND is a `Toffoli` whose
uncomputation is measured, so the contract carries the same number in `toffoli`
(priced by `CostEnv.tOfToffoli`) and in `andCount` (which records the form).
-/

namespace ForShor.Lowering.Tree

open Shor

/-- The adder tariff, as parameters named after the Rust spec functions
`add_units` and `add_ancilla`, with the Gidney laws they satisfy. A parameter, not
an axiom: the caller supplies the pair and the proofs. -/
structure AdderTariff where
  addUnits : ℕ → Bool → ℕ
  addAncilla : ℕ → Bool → ℕ
  /-- Gidney 2018: `e - 1` temporary ANDs at an add of effective width `e ≥ 2`. -/
  gidney_units : ∀ e, 2 ≤ e → addUnits e true = e - 1
  /-- and `e - 1` clean ancillas, live for the whole add. -/
  gidney_ancilla : ∀ e, 2 ≤ e → addAncilla e true = e - 1
  /-- A one-bit add is a CNOT: no unit, no ancilla. -/
  small_units : ∀ e, e < 2 → addUnits e true = 0
  small_ancilla : ∀ e, e < 2 → addAncilla e true = 0

/-- One in-place add of the walk as a provider: its own construction, its own exact
cost, its own interface. The `sound` field is `node_sound_adder` in its Gidney
form. -/
structure GidneyAdderProvider (E : CostEnv) (T : AdderTariff) where
  /-- The contract of one add of effective width `e`, entered at the live set `L`. -/
  contract : ℕ → Finset ℕ → CoreContract
  -- discharged by `node_sound_adder` once it lands
  sound : ∀ e L, Honours E (contract e L)
  entry : ∀ e L, (contract e L).inLive = L
  /-- The ANDs of the add, as `Toffoli`s of the target language. -/
  toffoli : ∀ e L, (contract e L).toffoli = T.addUnits e true
  /-- The same count, recorded as the AND (measured-uncompute) form. -/
  ands : ∀ e L, (contract e L).andCount = T.addUnits e true
  /-- Its clean ancillas are charged for the whole add. -/
  charged : ∀ e L, (contract e L).cleanBorrow = T.addAncilla e true
  /-- so its peak is the live set plus that charge. -/
  peak : ∀ e L, (contract e L).peak L = L.card + T.addAncilla e true
  /-- The add returns its workspace clean and applies no synthesised phase. -/
  clean : ∀ e L, (contract e L).clean = true
  phase_exact : ∀ e L, (contract e L).phaseExact = true
  /-- No rotation and no error item: the add is exact. -/
  err : ∀ e L, (contract e L).err = []

/-- The shave walk of a node: the effective widths of the in-place adds it builds,
in the order it builds them. Delivered by `node_sound_shave`. -/
structure ShaveWalk (P : ShorLoweringPolicy) (t : ShorLoweringTree) where
  -- discharged by `node_sound_shave` once it lands
  siteWidths : ExtReg → ExtReg → List ℕ

/-- **The walk's unit count**: one `add_units` per site. -/
def walkUnits (T : AdderTariff) (ws : List ℕ) : ℕ :=
  (ws.map fun e => T.addUnits e true).sum

/-- **The walk's clean-ancilla charge**: the largest site's charge, because the
adds run one at a time along the walk (`conn_seq`: the peak is the max). -/
def walkCharge (T : AdderTariff) (ws : List ℕ) : ℕ :=
  (ws.map fun e => T.addAncilla e true).foldr max 0

/-- Each site of the walked circuit **is** the provider's add at that site's width:
the circuit sits in a one-hole sequential context around it, and the parts around
the hole are exactly costed where they run (`CCtx`, `Connector/Statements.lean`). -/
def WalkUsesAdders (E : CostEnv) (T : AdderTariff) (A : GidneyAdderProvider E T)
    (g : MLowGate) (L : Finset ℕ) (ws : List ℕ) : Prop :=
  ∀ e ∈ ws, ∃ K : CCtx,
    g = K.fill (A.contract e (K.holeLive L)).den ∧
    K.SidesSat E L (A.contract e (K.holeLive L)).den

-- The binders are the statement's interface; the proof is the round that follows.
set_option linter.unusedVariables false in
/-- **`node_sound_shave_gidney`.** For every width in range, the shaved walk with
Gidney adders honours its contract, its receipt row is the walk's own count (no
error item, the units and the peak charge of its sites), and the node is
`TreeNodeReady`, so it plugs into `conn_tree_node` unchanged. -/
theorem node_sound_shave_gidney
    (E : CostEnv) (T : AdderTariff) (A : GidneyAdderProvider E T)
    (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (hr : Shor.AF.TreePlanReadyStmt P t) (hc : Shor.AF.TreeCPlanReadyStmt P t)
    (W : ShaveWalk P t)
    (n : ℕ) (hn : inRange n) (phi : Angle) (x z : ExtReg)
    (hx : x.width = n) (hz : z.width = n) (hxz : ExtReg.OwnedDisjoint x z)
    (c : NodeContract) (R : Receipt)
    (hden : c.den = .unitary
      ((PhaseProductLowerer.ofTreeShavedOf P t hr hc).lowerSignedPhaseProd phi x z))
    (hlive : c.inLive = regQubitSet x.active ∪ regQubitSet z.active)
    (hclean : c.clean = true)
    (hsites : WalkUsesAdders E T A c.den c.inLive (W.siteWidths x z))
    (hR : MatchesReceipt c.toCoreContract R) :
    Honours E c.toCoreContract ∧
      TreeNodeReady E c.toCoreContract ∧
      R.toffoli = walkUnits T (W.siteWidths x z) ∧
      R.andCount = walkUnits T (W.siteWidths x z) ∧
      R.peakQubits = x.width + z.width + walkCharge T (W.siteWidths x z) ∧
      R.tExact = E.tOfToffoli * (walkUnits T (W.siteWidths x z) : ℚ) ∧
      R.errorItems = [] := by
  sorry

end ForShor.Lowering.Tree
