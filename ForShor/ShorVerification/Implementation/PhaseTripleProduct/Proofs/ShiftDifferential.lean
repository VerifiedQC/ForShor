import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Recursion.Census
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.ShiftCertificate

/-! Compare the standard PTP grow census at identical widths and choices,
including sign extension. No synthesis, shave or kick pricing is implied. -/
namespace Shor.PTP.ShiftDifferential

def actual (P : PTPPolicy) (wd : WidthRule) (n : ℕ) : Census :=
  { ptpResourcesD P wd n with cnot := ptpCnotFullD P wd n }

private def step (P : PTPPolicy) (T : PTPTable) (n C S : ℕ) (ch : Census) : Census :=
  let c := nodeCensusFor P.negation C (addCount T.ops) (negCount T.ops) (cpCount T.ops) S ch
  { c with cnot := c.cnot + 6 * (C - topLimbWidth n T.k) }

/-- Full-width baseline and sum of shift distances over the recursive calls.
`S = 0` changes only the charge, not the program that selects the next width. -/
def baseline (P : PTPPolicy) (wd : WidthRule) (n : ℕ) : Census × ℕ :=
  match P.choose n with
  | none => (leafCensus n, 0)
  | some T =>
    if _h : wd T n < n then
      let ch := baseline P wd (wd T n)
      (step P T n (wd T n) 0 ch.1, shiftSum T.ops + cpCount T.ops * ch.2)
    else (leafCensus n, 0)
termination_by n

/-- Three operand slots; a distance of one contributes (2,5,2) per slot. -/
def restore (c : Census) (s : ℕ) : Census :=
  { c with x := c.x + 6*s, cnot := c.cnot + 15*s, toffoli := c.toffoli + 6*s }

private theorem step_restore (P : PTPPolicy) (T : PTPTable) (n C : ℕ) (fit : ShiftsFit C T.ops)
    (ch : Census) (s : ℕ) :
    step P T n C 0 (restore ch s) =
      restore (step P T n C (shiftSum T.ops) ch) (shiftSum T.ops + cpCount T.ops * s) := by
  obtain ⟨hx, hc, ht⟩ := shiftSum_le_fields C T.ops fit
  simp only [step, restore, nodeCensusFor, Nat.mul_zero, Nat.sub_zero, Nat.mul_add,
    Nat.mul_left_comm (cpCount T.ops) 6, Nat.mul_left_comm (cpCount T.ops) 15]
  congr 1 <;> omega

private theorem actual_step {P : PTPPolicy} {wd : WidthRule} {n : ℕ} {T : PTPTable}
    (hc : P.choose n = some T) (hlt : wd T n < n) :
    actual P wd n = step P T n (wd T n) (shiftSum T.ops) (actual P wd (wd T n)) := by
  unfold actual
  rw [ptpResourcesD, ptpCnotFullD, hc]
  simp only [hlt, ↓reduceDIte, step, nodeCensusFor]
  congr 1 <;> omega

theorem differential (P : PTPPolicy) (wd : WidthRule) (n : ℕ) (fit : P.ShiftsFitD wd n) :
    (baseline P wd n).1 = restore (actual P wd n) (baseline P wd n).2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases hc : P.choose n with _ | T
    · unfold actual
      rw [baseline, ptpResourcesD, ptpCnotFullD, hc]
      rfl
    by_cases hlt : wd T n < n
    · have below : P.ShiftsFitD wd (wd T n) := fun m hm => fit m (hm.trans hlt.le)
      have sub := ih _ hlt below
      rw [actual_step hc hlt, baseline, hc]
      simp only [hlt, ↓reduceDIte, sub]
      exact step_restore P T n _ (fit n le_rfl T hc hlt) _ _
    · unfold actual
      rw [baseline, ptpResourcesD, ptpCnotFullD, hc]
      simp only [hlt, ↓reduceDIte]
      rfl

theorem exact_grow (P : PTPPolicy) (N : ℕ) (h : P.growShiftCheck N = true) :
    (baseline P exactRule N).1 = restore (actual P exactRule N) (baseline P exactRule N).2 :=
  differential P exactRule N ((P.growShiftCheck_iff N).mp h)

/-- Domain regression for a primitive, not a T-count delta. -/
theorem full_width_boundary :
    (cuccaroModAddResources 4).totalGates = 20 ∧
    (cuccaroModAddResources (shiftedAddWidth 4 1)).totalGates = 11 ∧
    (cuccaroModAddResources (shiftedAddWidth 4 0)).totalGates = 20 := by decide

end Shor.PTP.ShiftDifferential
