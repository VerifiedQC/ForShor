import ForShor.Extensions.VE2.Windowed.MeasuredPhysical
import ForShor.Extensions.VE2.Windowed.ExactPrefixDefs
import ForShor.Extensions.VE2.Windowed.SpanAppend

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
open Shor.VE2.Native.Installed

variable {P : Installed} {R : RunLayout} {i : ℕ} {extras : List ℕ}
  {before after : NProg}

theorem physical56_context_cut (hw : R.FixedHardware)
    (splice : P.u2 i = before ++ physical56 R extras ++ after)
    (legs : ∀ r : Record,
      let x := exactRefAt R i 4 r
      ∃ (n : ℕ) (a u : ℕ → ℂ) (b : ℕ → Model.qs.Basis) (y : ℕ → ℕ),
        0 < n ∧
        MeasuredAction before x (∑ j ∈ Finset.range n, a j • Model.qs.ket (b j)) ∧
        (∀ j < n, Clean R extras (b j)) ∧
        (∀ j < n, Middle56 R extras (b j) (y j) (u j)) ∧
        MeasuredAction after
          (∑ j ∈ Finset.range n, a j • (u j • shiftedKet R (b j) (y j)))
          (LowerGateClass.evalL (qs := Model.qs) (R.site2 i) x)) :
    CutTerms (P.u2 i) (R.site2 i) (exactRefAt R i 4) := by
  intro r
  let input := exactRefAt R i 4 r
  let output := LowerGateClass.evalL (qs := Model.qs) (R.site2 i) input
  refine ⟨1, fun _ => 1, fun _ => input, fun _ => output, Nat.zero_lt_one, ?_, ?_, ?_⟩
  · intro _ _
    obtain ⟨n, a, u, b, y, hn, enter, clean, middle, leave⟩ := legs r
    have block := measuredAction_linear hn a (fun j => Model.qs.ket (b j))
      (fun j => u j • shiftedKet R (b j) (y j))
      (fun j hj => physical56_term hw (clean j hj) (middle j hj))
    have hpre := (measuredAction_append enter block).1
    rw [splice]
    exact (measuredAction_append hpre leave).1
  · rw [Finset.range_one, Finset.sum_singleton]
    exact (one_smul ℂ input).symm
  · rw [Finset.range_one, Finset.sum_singleton]
    exact (one_smul ℂ output).symm

theorem physical56_context_ledger
    (splice : P.u2 i = before ++ physical56 R extras ++ after) :
    (P.u2 i).tcost = before.tcost + (physical56 R extras).tcost + after.tcost ∧
    (P.u2 i).numMeas = before.numMeas + (physical56 R extras).numMeas + after.numMeas := by
  rw [splice]
  constructor
  · rw [NProg.tcost_append, NProg.tcost_append]
  · rw [NProg.numMeas_append, NProg.numMeas_append]

#print axioms physical56_context_cut
#print axioms physical56_context_ledger

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
