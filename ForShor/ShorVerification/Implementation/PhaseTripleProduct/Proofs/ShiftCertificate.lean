import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Values.Exact
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Table.Contract

/-! A sufficient shifted-adder certificate without enumerating operand widths.
The starting unsigned limb is already in the exact demand, irrespective of the
program's later states. Failure of this test is not evidence of non-fit. -/
namespace Shor.PTP
open Operations Finset

private theorem start_demand {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (ops : Prog k) :
    2 ^ (n / k) ≤ maxDemand k n (reachRows State.start_state ops) := by
  let i : Fin k := ⟨0, by omega⟩
  have mem : State.start_state i ∈ reachRows State.start_state ops := by
    cases ops with
    | nil => exact List.mem_ofFn.mpr ⟨i, rfl⟩
    | cons op ops => exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hi : rowHi k n (State.start_state i) = (2 : ℤ) ^ (n / k) - 1 := by
    rw [rowHi_eq, Finset.sum_eq_single i]
    · have low : i.val + 1 ≠ k := by change 0 + 1 ≠ k; omega
      have hpow : (1 : ℤ) ≤ 2 ^ (n / k) := one_le_pow₀ (by norm_num)
      rw [show State.start_state i i = 1 by simp [State.start_state], one_mul, one_mul,
        limbLo, limbHi, ite_eq_right low, ite_eq_right low]
      exact max_eq_right (by omega)
    · intro j _ hji
      simp [State.start_state, hji]
    · simp
  apply le_trans _ (le_maxDemand n mem)
  unfold rowDemand
  apply le_trans _ (le_max_right _ _)
  rw [hi, sub_add_cancel]
  simp

/-- The signed working register holds the full unsigned low limb. -/
theorem ptpTightWidth_lower (T : PTPTable) (hk : 2 ≤ T.k) (n : ℕ) :
    n / T.k + 1 ≤ ptpTightWidth T n := by
  have bound := (start_demand hk n T.ops).trans (ptpTightWidth_spec T n).1
  have pos := ptpTightWidth_pos T n
  by_contra bad
  exact (not_lt_of_ge bound) (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (by omega))

namespace PTPPolicy

/-- Linear in the bands and their instruction lists, independent of the target width. -/
def shiftCertificate (P : PTPPolicy) : Bool :=
  P.bands.all fun b => decide (2 ≤ b.table.k) &&
    decide (ShiftsFit (b.threshold / b.table.k + 1) b.table.ops)

theorem shiftsFitX_of_certificate (P : PTPPolicy) (h : P.shiftCertificate = true) (N : ℕ) :
    P.ShiftsFitX N := by
  intro m _ T chosen _
  unfold choose at chosen
  rcases hb : P.bands.find? (fun b => decide (b.threshold ≤ m)) with _ | b
  · rw [hb] at chosen; cases chosen
  rw [hb] at chosen
  have table : b.table = T := by simpa using chosen
  subst T
  have threshold : b.threshold ≤ m := by simpa using List.find?_some hb
  unfold shiftCertificate at h
  have checks := List.all_eq_true.mp h b (List.mem_of_find?_eq_some hb)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
  have lower := ptpTightWidth_lower b.table checks.1 m
  intro sh hs
  exact (checks.2 sh hs).trans ((Nat.succ_le_succ (Nat.div_le_div_right threshold)).trans lower)

/-- The same certificate works for a wider rule only with an explicit dominance proof. -/
theorem shiftsFitD_of_exact {P : PTPPolicy} {wd : WidthRule} {N : ℕ}
    (h : P.ShiftsFitX N) (hw : Admissible P wd) : P.ShiftsFitD wd N := by
  intro m hm T chosen shrinks
  obtain ⟨b, hb, rfl⟩ := choose_mem chosen
  have le := hw b hb m (by omega)
  intro sh hs
  exact (h m hm _ chosen (lt_of_le_of_lt le shrinks) sh hs).trans le

/-- A band can fail the sufficient test yet still fit. Only compute the exact
width where even the low-limb bound at this particular operand is inconclusive. -/
def growShiftAt (P : PTPPolicy) (m : ℕ) : Bool :=
  match P.choose m with
  | none => true
  | some T =>
    (decide (2 ≤ T.k) && decide (ShiftsFit (m / T.k + 1) T.ops)) ||
      decide (ptpTightWidth T m < m → ShiftsFit (ptpTightWidth T m) T.ops)

theorem growShiftAt_iff (P : PTPPolicy) (m : ℕ) : P.growShiftAt m = true ↔
    ∀ T, P.choose m = some T → exactRule T m < m → ShiftsFit (exactRule T m) T.ops := by
  unfold growShiftAt
  cases hc : P.choose m with
  | none => simp
  | some T =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq,
      forall_eq', exactRule]
    constructor
    · rintro (⟨hk, hf⟩ | h)
      · intro _ sh hs
        exact (hf sh hs).trans (ptpTightWidth_lower T hk m)
      · exact h
    · exact Or.inr

/-- Complete finite decision for the exact grow census, including choices off the ladder. -/
def growShiftCheck (P : PTPPolicy) (N : ℕ) : Bool :=
  P.shiftCertificate || (List.range (N + 1)).all P.growShiftAt

theorem growShiftCheck_iff (P : PTPPolicy) (N : ℕ) : P.growShiftCheck N = true ↔ P.ShiftsFitX N := by
  rw [growShiftCheck, Bool.or_eq_true, List.all_eq_true]
  constructor
  · rintro (cert | checked)
    · exact P.shiftsFitX_of_certificate cert N
    · intro m hm
      exact (P.growShiftAt_iff m).mp (checked m (List.mem_range.mpr (Nat.lt_succ_of_le hm)))
  · intro fit
    right
    intro m hm
    exact (P.growShiftAt_iff m).mpr (fit m (Nat.le_of_lt_succ (List.mem_range.mp hm)))

end PTPPolicy
end Shor.PTP
