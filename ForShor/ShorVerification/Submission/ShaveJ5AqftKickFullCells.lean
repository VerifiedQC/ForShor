import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickFull
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickCells
import ForShor.ShorVerification.Submission.ShaveMenuPilot

/-!
# The whole coherent J5 + driver + kick run at the menu cells (lane B, build 20)

`cell_full` applies `PolicyFit.coherentK_full` at a cell that PolicyFit's `Eligible` admits. It uses the cell's policy,
scope map (`PolicyFit.scopes`) and canonical driver; no eligibility is re-derived here. `pp19ku_full` and
`pp19kc_full` instantiate it at the printed coherent pilots PP-19ku and PP-19kc. They hold for every 2048-bit
instance, at lane G's printed widths (W = 47 and W = 48, g = 0). Those widths are the printer's choice
(`KickBoardQ.choose`), not proved here; the bound holds at every `4 ≤ W ≤ 64`.

Each bound is the chain ledger (per multiplication `kickEps + coreQFTBudget + stepErr 1600 η`) plus the kicked
exponent IQFT's ledger `sf_budget`. It is the state distance of the actual circuit `j5AqftCoherentK`, run from the
catalyst-attached all-zero ket, to the catalyst-attached ideal `orderFindingIdeal`. It is not a numerical value of
those ledgers and not a success probability.
-/

namespace Hybrid.J5Aqft.KickCert.PolicyFit.FullCells

open Shor Shor.MenuPilot Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.SF16 Shor.AFSym.Driver
open PhaseProductLowerer

local notation "lvl" => Shor.Reference.m2048

/-- The whole coherent run's bound at a cell `c` with driver `a`, instance `inst` and gradient `p`. -/
def FullEstimate (c : PolicyCell) (a : AqftDriver) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (p : KParams) : Prop :=
  let P := c.policy.policy
  let hP := c.policy.policy_admissible
  let b := coBoard P hP inst lvl (size2048 inst hN)
  let k := j5Run (scopes c) p b.rl
  ‖LowerGateClass.evalL (qs := Model.qs)
      (j5AqftCoherentK P (scopes c) p (roleChoice a) inst lvl (iqft_workspace P hP inst hN)
        (co_workspace P hP inst hN))
      (att k zeroKet) -
    att k (Model.qs.eval (orderFindingIdeal Model.qs inst.a inst.N b.rl.x b.rl.data) zeroKet)‖ ≤
    (∑ i ∈ Finset.range b.rl.x.active.qubits.length,
        b.error (scopes c) p (roleChoice a) (0 + i) (b.rl.x.active.qubits.getD i 0)) +
      sf_budget P .bands k 1 (j5Classifier b.rl) (IQFT b.rl.x) (iqft_workspace P hP inst hN)

/-- **The whole coherent run at an eligible cell**, every 2048-bit instance, every gradient with `4 ≤ W ≤ 64`. -/
theorem cell_full (c : PolicyCell) (a : AqftDriver) (hc : Eligible c a)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (p : KParams) (hw : 4 ≤ p.W ∧ p.W ≤ 64) :
    FullEstimate c a inst hN p :=
  coherentK_full _ c.policy.policy_admissible inst hN (scopes c) p (roleChoice a) hw
    (parameters hc.driver hc.parameter)

/-- PP-19ku: the uniform leaf (AF-B2u on every scope), the driver `scratch := .directCT 40`, coherent readout. -/
def ku : PolicyCell := { sh with leaf := .uniform, aqft := some { scratch := .directCT 40 } }

/-- PP-19kc: the catalytic B2 primitive, the driver `work := .directCT 40`, coherent readout. -/
def kc : PolicyCell := { sh with primitive := .catalyticB2, aqft := some { work := .directCT 40 } }

private def lookup (id : String) := (cells.find? (·.id == id)).map fun c => (c.board, c.args)

/-- `ku` and `kc` are the printed cells PP-19ku and PP-19kc, both coherent. -/
theorem pilot_cells : lookup "PP-19ku" = some (.pp ku false, bal) ∧ lookup "PP-19kc" = some (.pp kc false, bal) ∧
    ku.readout = .coherent ∧ kc.readout = .coherent := ⟨rfl, rfl, rfl, rfl⟩

#guard [ku, kc].all fun c => (failing (.pp c false)).isEmpty

private theorem kicked (c : PolicyCell) (h : scopes c .step1 = some .b2u) :
    (AF.KickDoc.fullBoardScopes ("j5-" ++ c.readout.label)).any (fun s => (scopes c s).isSome) = true := by
  apply List.any_eq_true.mpr
  refine ⟨.step1, ?_, by rw [h]; rfl⟩
  simp only [AF.KickDoc.fullBoardScopes]
  split_ifs <;> simp

/-- **PP-19ku, whole coherent run**, every 2048-bit instance, at G's printed W = 47, g = 0. -/
theorem pp19ku_full (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    FullEstimate ku { scratch := .directCT 40 } inst hN { W := 47, g := 0 } :=
  cell_full _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, kicked ku rfl⟩ _ _ _ (by decide)

/-- **PP-19kc, whole coherent run**, every 2048-bit instance, at G's printed W = 48, g = 0. -/
theorem pp19kc_full (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    FullEstimate kc { work := .directCT 40 } inst hN { W := 48, g := 0 } :=
  cell_full _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, kicked kc rfl⟩ _ _ _ (by decide)

end Hybrid.J5Aqft.KickCert.PolicyFit.FullCells
