import ForShor.Lowering.Tree.NonVacuity
import ForShor.Lowering.Tree.PTPCtrl

/-!
# Concrete witnesses for the controlled PhaseTripleProduct leaf

* `CtrlReady` is inhabited: the identity node with its controlled form meets
  `CtrlSpec`, so the shape the statement concludes is not empty;
* the width window at `n = 128`, `n = 2048`, `n = 16384`;
* the controlled leaf peak law evaluates to `4302` on PP and `7580` on PTP at `n = 2048`;
* the negative: a body that is not phase-exact because it is measured has no
  controlled form — `CtrlReady` over it is not derivable.
-/

namespace ForShor.Lowering.Tree.NonVacuity

open Shor ForShor.Lowering.Tree

theorem nv_ctrl_width_min : inRange 128 := by decide
theorem nv_ctrl_width_mid : inRange 2048 := by decide
theorem nv_ctrl_width_max : inRange 16384 := by decide

/-- **`CtrlReady` is inhabited** at the worked identity node: it offers a
controlled form that meets `CtrlSpec`. -/
theorem nv_ctrlReady_id (q : ℕ) (L : Finset ℕ) (hq : q ∉ L) :
    CtrlReady NV.E0 (idNode q L) :=
  ⟨idCC q L, rfl, q, ctrlSpec_id NV.E0 q L hq⟩

/-- Controlled PP peak at `n = 2048` (`4302` qubits) and controlled PTP peak at
`n = 2048` (`7580` qubits), and the controlled census bound `4n + workspace + 1`. -/
theorem nv_pp_ctrl_q_2048_eq : ctrlLeafPeak 2 2048 205 0 = 4302 := by decide

theorem nv_ptp_ctrl_q_2048_eq : ctrlLeafPeak 3 2048 1435 0 = 7580 := by decide

theorem nv_ptp_ctrl_q_2048 : (7580 : ℕ) ≤ 4 * 2048 + 0 + 1 := by decide

/-! ## The negative -/

/-- A body that measures: the sampled-synthesis form of a leaf, which is not
phase-exact. -/
def measuredBody (L : Finset ℕ) : NodeContract where
  den := .measureReset 0
  inLive := L
  outLive := L
  phaseExact := false
  coherent := false
  adjointable := false
  peak := fun L' => MLowGate.peakQubitsFor NV.E0.negation (.measureReset 0) L'
  ctrl? := some (idCC 0 L)

/-- **Negative.** `conn_ctrl` over a body that is not phase-exact (here: a measured
body) is not derivable: `CtrlSpec` forces the body to be coherent, and a measured
body is not. -/
theorem nv_ctrl_refuses_measured_body (L : Finset ℕ) :
    ¬ CtrlReady NV.E0 (measuredBody L) := by
  rintro ⟨cc, hcc, q, hspec⟩
  have h := (hspec.sem.coherent).1
  change coherentM (.measureReset 0) = true at h
  exact absurd h (by decide)

end ForShor.Lowering.Tree.NonVacuity
