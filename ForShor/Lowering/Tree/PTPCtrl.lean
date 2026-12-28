import ForShor.Lowering.Tree.Receipt
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Statement

/-!
# The controlled PhaseTripleProduct leaf (`node_sound_ptp_ctrl`)

* **Exact construction**: the controlled form is the library's own masked gate
  `Shor.PTP.ctlGate c (X 0).active Y.active (G φ)`
  (`Implementation/PhaseTripleProduct/Statement.lean:892`) over the body `G φ` that
  `ptp_ctl_lowerExact_correct` (`PhaseTripleProduct/Main.lean:34`, assertion
  `PTPCtlLowerExactCorrect`) delivers. It is ctrl(PTP leaf): the body is run
  between a mask and its uncomputation.
* **Exact cost**: the library's `PTPCtlExactCensus` is the exact-board census of
  the uncontrolled recursion plus `2n` Toffoli (`n` of them `†Toffoli`) and
  `n + 1` qubits, so the receipt's Toffoli row is
  `(ptpResourcesX P n).toffoli + 2 * n` and its peak is within
  `4n + ptpWorkspaceX P n + 1`.
* **Compatibility**: the node supplies the `ctrl?` field `conn_ctrl`
  (`Connector/Ctrl.lean:146`) requires, through `CtrlSpec` — the controlled form
  carries its own `Honours` and its own `CtrlSem` construction, never a cost
  derived from the body (`Connector/Statements.lean`, correction C1).

The PhaseProduct counterpart is `node_sound_ppLeafCtrl`; this module states only
the PhaseTripleProduct instance.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- What the uncontrolled PTP leaf provider delivers for the body. -/
structure PTPBodySound (E : CostEnv) (c : NodeContract) : Prop where
  -- discharged by `node_sound_ptp` once it lands
  honours : Honours E c.toCoreContract
  coherent : c.coherent = true
  /-- The body applies the PTP phase exactly, which is what the controlled form
  masks; `conn_ctrl` over a body that is not phase-exact is not derivable (its
  controlled form has other rotations, `Connector/Statements.lean`). -/
  phase_exact : c.phaseExact = true

-- The binders are the statement's interface; the proof is the round that follows.
set_option linter.unusedVariables false in
/-- **`node_sound_ptp_ctrl`.** For every width in range, the controlled PTP leaf
lowers to `ctlGate` over the leaf, its receipt row is the controlled census, and it
is the `ctrl?` field `conn_ctrl` consumes. -/
theorem node_sound_ptp_ctrl
    (E : CostEnv) (Pt : Shor.PTP.PTPPolicy) (n : ℕ) (hn : inRange n)
    (X : Fin 3 → ExtReg) (Y : ExtReg) (ctrl base : ℕ)
    (Wq : List ℕ) (G : Angle → LowGate) (φ : Angle)
    (hcheck : Pt.check = true) (hwidth : ∀ s, (X s).width = n)
    (hgood : Shor.PTP.Good (Function.update X 0 Y) n base)
    (hshifts : Pt.ShiftsFitX n)
    -- the body and its census are the library's (`ptp_ctl_lowerExact_correct`)
    (himpl : Shor.PTP.PolicyImplX Pt (Function.update X 0 Y) n Wq G)
    (hcensus : ∀ θ : Angle, Shor.PTP.PTPCtlExactCensus Pt n
      (Shor.PTP.ctlGate ctrl (X 0).active Y.active (G θ)))
    (c : NodeContract) (cc : CoreContract) (R : Receipt)
    (hbody : PTPBodySound E c)
    (hden : c.den = .unitary (G φ))
    (hctrl : c.ctrl? = some cc)
    (hccden : cc.den = .unitary (Shor.PTP.ctlGate ctrl (X 0).active Y.active (G φ)))
    (hcclive : cc.inLive = insert ctrl c.inLive)
    (hfresh : ctrl ∉ MLowGate.reach c.den ∧ ctrl ∉ c.inLive)
    (hR : MatchesReceipt cc R) :
    CtrlReady E c ∧ Honours E cc ∧ cc.controlled = true ∧
      R.toffoli = (Shor.PTP.ptpResourcesX Pt n).toffoli + 2 * n ∧
      R.peakQubits ≤ 4 * n + Shor.PTP.ptpWorkspaceX Pt n + 1 := by
  sorry

end ForShor.Lowering.Tree
