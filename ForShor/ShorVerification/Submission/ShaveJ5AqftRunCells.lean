import ForShor.ShorVerification.Submission.ShaveMenuPilot
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftRun

/-!
# The J5 + driver run bound at the pilot cells (lane B, build 20; non-vacuity witnesses)

The six printed cells PP-19j, PP-19jm, PP-19a, PP-19as, PP-20jd and PP-20jf use the shipped policy. Its negation is
`.oneQubit`, and each driver has positive parameters, so `j5AqftR_runPeak2048_oneQubit` applies to each with no
premise left. Both readouts are given: the bound covers the run of the cell's driver under either readout.
Synthesis-only designs (PP-20jd direct, PP-20jf mixed fallback) price rotations; they do not change the Lean circuit.
The `#guard`s tie each driver to the printed cell.
-/

namespace Shor.MenuPilot.RunCells

open Hybrid.J5Aqft

def drivers : List (String × AqftDriver) :=
  [("PP-19j", { work := .directCT 40, dataCarry := .directCT 40, scratch := .directCT 40 }),
   ("PP-19jm", { scratch := .directCT 40 }), ("PP-19a", { work := .arithmeticCT 40 }),
   ("PP-19as", { scratch := .arithmeticCT 40 }), ("PP-20jd", { dataCarry := .arithmeticCT 45 }),
   ("PP-20jf", { dataCarry := .arithmeticCT 45 })]

-- each driver is the printed cell's, the cells use the shipped policy and pass the menu rules
#guard drivers.all fun (id, a) => (cells.find? (·.id == id)).any fun c => match c.board with
  | .pp pc _ => pc.aqft == some a && (failing c.board).isEmpty
  | _ => false

theorem negation_oneQubit : PolicySubmission.policy.policy.negation = .oneQubit := by decide

/-- **Witness**: the bound at every pilot driver, both readouts, every 2048-bit instance. -/
theorem pilot_bounds : ∀ p ∈ drivers, ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
    (j5AqftSemiclassical PolicySubmission.policy.policy (AFSym.Driver.roleChoice p.2) inst Reference.m2048
        (scCtx_wsOK _ inst _)).peakQubitsFor PolicySubmission.policy.policy.negation
        (scBase PolicySubmission.policy.policy inst Reference.m2048) ≤ 8799 ∧
    (Reference.referenceXWidth inst = 4095 →
      (j5AqftCoherent PolicySubmission.policy.policy (AFSym.Driver.roleChoice p.2) inst Reference.m2048
          (coIqft_wsOK _ inst _) (coCtx_wsOK _ inst _)).peakQubitsFor PolicySubmission.policy.policy.negation
          (PhaseProductLowerer.ReferenceAF.baseSet (PhaseProductLowerer.ofPolicyShaved PolicySubmission.policy.policy)
            inst Reference.m2048) ≤ 12893) := by
  intro p hp inst hN
  have ha : ParamsOK p.2 := by
    simp only [drivers, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  exact j5AqftR_runPeak2048_oneQubit _ PolicySubmission.policy.policy_admissible negation_oneQubit p.2 ha inst hN

end Shor.MenuPilot.RunCells
