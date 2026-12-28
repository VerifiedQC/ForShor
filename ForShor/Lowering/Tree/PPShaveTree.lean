import ForShor.Lowering.Tree.ShaveGidney

/-!
# The every-node-shaved PhaseProduct tree (`node_sound_pp_shave_tree`)

* **Exact construction**: the all-shave tree lowering
  `(PhaseProductLowerer.ofTreeShavedOf P t _ _).lowerSignedPhaseProd phi x z`
  (`Implementation/Lowerer/AF.lean:107`), i.e. the AF-walked tree circuit.
* **Exact cost**: the peak is the `ofTreeShaved` qubit count — `x.width + z.width`,
  the content of `PhaseProductLowerer.ofTreeShaved_signedPhaseProductQubits`
  (`Implementation/Lowerer/AFTreeClosed.lean:51`), which is a hypothesis here so
  that this module does not pull that proof file into its closure — plus whatever
  the node's own adders charge; `tExact`, Toffoli and the error items are the
  receipt's.
* **Compatibility**: `TreeNodeReady`, so `conn_tree_node` applies; and where the
  walk applies kicks it is measured, so `conn_ctrl_refuses_measured`
  (`Connector/Ctrl.lean:132`) gives `ctrl? = none` — control on a shaved tree is
  refused, not derived.
-/

namespace ForShor.Lowering.Tree

open Shor

-- The binders are the statement's interface; the proof is the round that follows.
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
    -- the walked circuit's own qubit count (`ofTreeShaved_signedPhaseProductQubits`)
    (hwalkPeak :
      ((PhaseProductLowerer.ofTreeShavedOf P t hr hc).lowerSignedPhaseProd phi x z).peakQubitsFor
          P.negation (regQubitSet x.active ∪ regQubitSet z.active)
        = x.width + z.width)
    (hsites : WalkUsesAdders E T A c.den c.inLive (W.siteWidths x z))
    (hR : MatchesReceipt c.toCoreContract R) :
    Honours E c.toCoreContract ∧
      TreeNodeReady E c.toCoreContract ∧
      R.peakQubits = x.width + z.width + walkCharge T (W.siteWidths x z) ∧
      R.toffoli = walkUnits T (W.siteWidths x z) ∧
      (coherentM c.den = false → c.ctrl? = none) := by
  sorry

end ForShor.Lowering.Tree
