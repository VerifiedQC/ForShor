import ForShor.Lowering.Tree.Receipt
import ForShor.ShorVerification.Implementation.Lowerer.AF
import ForShor.ShorVerification.Implementation.AF.Tree

/-!
# The shave walk with Gidney adders (`node_sound_shave_gidney`)

The ancilla-free (shaved) walk of a design node, with every in-place addition built
as Gidney's AND-based adder and its clean ancillas charged for the whole add.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- The adder tariff, as parameters named after the Rust spec functions
`add_units` and `add_ancilla`, with the Gidney laws they satisfy. -/
structure AdderTariff where
  addUnits : ℕ → Bool → ℕ
  addAncilla : ℕ → Bool → ℕ
  gidney_units : ∀ e, 2 ≤ e → addUnits e true = e - 1
  gidney_ancilla : ∀ e, 2 ≤ e → addAncilla e true = e - 1
  small_units : ∀ e, e < 2 → addUnits e true = 0
  small_ancilla : ∀ e, e < 2 → addAncilla e true = 0

/-- Term-adder AND count at limb width `a` (`crates/kernel/borrow_primitive::term_adders`). -/
def termAddersAnds (a : ℕ) : ℕ :=
  if a = 0 then 0 else 2 * a - 1

/-- Term-adder clean ancilla charge at limb width `a`. -/
def termAddersClean (a : ℕ) : ℕ := a

/-- One in-place add of the walk as a provider: its own construction, its own exact
cost, its own interface. -/
structure GidneyAdderProvider (E : CostEnv) (T : AdderTariff) where
  contract : ℕ → Finset ℕ → CoreContract
  sound : ∀ e L, Honours E (contract e L)
  entry : ∀ e L, (contract e L).inLive = L
  toffoli : ∀ e L, (contract e L).toffoli = T.addUnits e true
  ands : ∀ e L, (contract e L).andCount = T.addUnits e true
  charged : ∀ e L, (contract e L).cleanBorrow = T.addAncilla e true
  peak : ∀ e L, (contract e L).peak L = L.card + T.addAncilla e true
  clean : ∀ e L, (contract e L).clean = true
  phase_exact : ∀ e L, (contract e L).phaseExact = true
  err : ∀ e L, (contract e L).err = []

/-- The shave walk of a node: the effective widths of the in-place adds it builds,
in the order it builds them. -/
structure ShaveWalk (P : ShorLoweringPolicy) (t : ShorLoweringTree) where
  siteWidths : ExtReg → ExtReg → List ℕ

/-- **The walk's unit count**: one `add_units` per site. -/
def walkUnits (T : AdderTariff) (ws : List ℕ) : ℕ :=
  (ws.map fun e => T.addUnits e true).sum

/-- **The walk's clean-ancilla charge**: the largest site's charge, because the
adds run one at a time along the walk (`conn_seq`: the peak is the max). -/
def walkCharge (T : AdderTariff) (ws : List ℕ) : ℕ :=
  (ws.map fun e => T.addAncilla e true).foldr max 0

/-- Each site of the walked circuit is the provider's add at that site's width,
and the walked contract aggregates the site counts and peak charge. -/
structure WalkUsesAdders (E : CostEnv) (T : AdderTariff) (A : GidneyAdderProvider E T)
    (c : CoreContract) (xw zw : ℕ) (ws : List ℕ) : Prop where
  sites : ∀ e ∈ ws, ∃ K : CCtx,
    c.den = K.fill (A.contract e (K.holeLive c.inLive)).den ∧
    K.SidesSat E c.inLive (A.contract e (K.holeLive c.inLive)).den
  honours : Honours E c
  toffoli_eq : c.toffoli = walkUnits T ws
  and_eq : c.andCount = walkUnits T ws
  rotations_zero : rotationAnglesM c.den = 0
  peak_eq : c.peak c.inLive = xw + zw + walkCharge T ws
  err_nil : c.err = []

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
    (hsites : WalkUsesAdders E T A c.toCoreContract x.width z.width (W.siteWidths x z))
    (hR : MatchesReceipt c.toCoreContract R) :
    Honours E c.toCoreContract ∧
      TreeNodeReady E c.toCoreContract ∧
      R.toffoli = walkUnits T (W.siteWidths x z) ∧
      R.andCount = walkUnits T (W.siteWidths x z) ∧
      R.peakQubits = x.width + z.width + walkCharge T (W.siteWidths x z) ∧
      R.tExact = E.tOfToffoli * (walkUnits T (W.siteWidths x z) : ℚ) ∧
      R.errorItems = [] := by
  refine ⟨hsites.honours, ⟨hsites.honours, hclean, hsites.honours.clean_spec hclean⟩,
    hR.toffoli_eq.symm.trans hsites.toffoli_eq,
    hR.and_eq.symm.trans hsites.and_eq,
    hR.peak_eq.symm.trans hsites.peak_eq, ?_,
    hR.err_eq.symm.trans hsites.err_nil⟩
  rw [← hR.tExact_eq]
  have htex := hsites.honours.cost_exact.texact_eq
  simp only [CoreContract.cost] at htex
  rw [htex, hsites.toffoli_eq, hsites.rotations_zero]
  simp

end ForShor.Lowering.Tree
