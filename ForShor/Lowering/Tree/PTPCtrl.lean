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
  derived from the body.

The PhaseProduct counterpart is `node_sound_ppLeafCtrl`; this module states the
PhaseTripleProduct instance and the exact controlled peak law for both boards.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- Exact controlled leaf peak law: `operands + maskWidth + ctrlWorkspace + 1`. -/
def ctrlLeafPeak (operands n maskWidth ctrlWorkspace : ℕ) : ℕ :=
  operands * n + maskWidth + ctrlWorkspace + 1

/-- What the uncontrolled PTP leaf provider and its controlled mask deliver. -/
structure PTPBodySound (E : CostEnv) (Pt : Shor.PTP.PTPPolicy) (n ctrl : ℕ)
    (c : NodeContract) (cc : CoreContract) : Prop where
  honours : Honours E c.toCoreContract
  coherent : c.coherent = true
  phase_exact : c.phaseExact = true
  ctrl_spec : CtrlSpec E ctrl c.toCoreContract cc
  neg_eq : E.negation = Pt.negation
  peak_le : cc.peak cc.inLive ≤ 4 * n + Shor.PTP.ptpWorkspaceX Pt n + 1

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
    (himpl : Shor.PTP.PolicyImplX Pt (Function.update X 0 Y) n Wq G)
    (hcensus : ∀ θ : Angle, Shor.PTP.PTPCtlExactCensus Pt n
      (Shor.PTP.ctlGate ctrl (X 0).active Y.active (G θ)))
    (c : NodeContract) (cc : CoreContract) (R : Receipt)
    (hbody : PTPBodySound E Pt n ctrl c cc)
    (hden : c.den = .unitary (G φ))
    (hctrl : c.ctrl? = some cc)
    (hccden : cc.den = .unitary (Shor.PTP.ctlGate ctrl (X 0).active Y.active (G φ)))
    (hcclive : cc.inLive = insert ctrl c.inLive)
    (hfresh : ctrl ∉ MLowGate.reach c.den ∧ ctrl ∉ c.inLive)
    (hR : MatchesReceipt cc R) :
    CtrlReady E c ∧ Honours E cc ∧ cc.controlled = true ∧
      R.toffoli = (Shor.PTP.ptpResourcesX Pt n).toffoli + 2 * n ∧
      R.peakQubits ≤ 4 * n + Shor.PTP.ptpWorkspaceX Pt n + 1 := by
  refine ⟨⟨cc, hctrl, ctrl, hbody.ctrl_spec⟩, hbody.ctrl_spec.honours,
    hbody.ctrl_spec.controlled, ?_, ?_⟩
  · rw [← hR.toffoli_eq]
    have htof := hbody.ctrl_spec.honours.cost_exact.toffoli_eq
    simp only [CoreContract.cost] at htof
    rw [htof, hccden, toffoliCount, resourcesM, hbody.neg_eq]
    exact ((hcensus φ).1 hshifts).2.1
  · rw [← hR.peak_eq]
    exact hbody.peak_le

end ForShor.Lowering.Tree
