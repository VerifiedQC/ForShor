import ForShor.Lowering.Tree.ShaveGidney
import ForShor.Lowering.Tree.Connector.Ctrl

/-!
# The every-node-shaved PhaseProduct tree (`node_sound_pp_shave_tree`)

* **Exact construction**: the all-shave tree lowering
  `(PhaseProductLowerer.ofTreeShavedOf P t _ _).lowerSignedPhaseProd phi x z`
  (`Implementation/Lowerer/AF.lean:107`), i.e. the AF-walked tree circuit.
* **Exact cost**: the peak is the operand qubits `x.width + z.width` plus the
  adder walk charge; `tExact`, Toffoli and the error items are the receipt's.
* **Compatibility**: `TreeNodeReady`, so `conn_tree_node` applies; and where the
  walk applies kicks it is measured, so `conn_ctrl_refuses_measured`
  (`Connector/Ctrl.lean:132`) gives `ctrl? = none` — control on a shaved tree is
  refused, not derived.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- **Narrowing invariant for shave-tree children (PP and PTP).** Whenever the
working width `w ≥ 2` and band arity `k ≥ 2`, the ceil-divided limb width
`(w + k - 1) / k` is at least `1` and strictly smaller than `w`, guaranteeing
termination of the recursive shave-tree walk without a root fallback. -/
theorem shave_child_narrows (w k : ℕ) (hw : 2 ≤ w) (hk : 2 ≤ k) :
    1 ≤ (w + k - 1) / k ∧ (w + k - 1) / k < w := by
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).2 (by omega), ?_⟩
  refine Nat.div_lt_of_lt_mul ?_
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 2 := ⟨w - 2, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hmul : (w' + 2) + (k' + 2) ≤ (k' + 2) * (w' + 2) := by nlinarith
  omega

set_option linter.unusedVariables false in
/-- **`node_sound_pp_shave_tree`.** -/
theorem node_sound_pp_shave_tree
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
    (hctrlSpec : ∀ cc ∈ c.ctrl?, ∃ q, CtrlSpec E q c.toCoreContract cc)
    (hsites : WalkUsesAdders E T A c.toCoreContract x.width z.width (W.siteWidths x z))
    (hR : MatchesReceipt c.toCoreContract R) :
    Honours E c.toCoreContract ∧
      TreeNodeReady E c.toCoreContract ∧
      R.peakQubits = x.width + z.width + walkCharge T (W.siteWidths x z) ∧
      R.toffoli = walkUnits T (W.siteWidths x z) ∧
      (coherentM c.den = false → c.ctrl? = none) := by
  have hsg := node_sound_shave_gidney E T A P t hr hc W n hn phi x z hx hz hxz c R
    hden hlive hclean hsites hR
  exact ⟨hsg.1, hsg.2.1, hsg.2.2.2.2.1, hsg.2.2.1,
    fun hm => conn_ctrl_refuses_measured c hctrlSpec hm⟩

end ForShor.Lowering.Tree
