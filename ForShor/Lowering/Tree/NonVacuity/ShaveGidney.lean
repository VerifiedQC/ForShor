import ForShor.Lowering.Tree.NonVacuity
import ForShor.Lowering.Tree.ShaveGidney

/-!
# Concrete witnesses for the shaved walk with Gidney adders

The statement's hypotheses are jointly satisfiable at a ground instance, and the
shapes it concludes are inhabited by real values:

* the adder tariff is a concrete pair of functions (`gidneyTariff`), with both
  Gidney laws proved, not assumed;
* the width window is witnessed at `n = 128`, `n = 2048` and `n = 16384`;
* the peak law is evaluated at the two measured rows of the live boards, at
  `n = 2048` only (the only width at which a measured row exists);
* the negative: a walk that returns one fewer clean ancilla than it borrowed is
  not `clean`, and no contract that claims it is honours its own construction.
-/

namespace ForShor.Lowering.Tree.NonVacuity

open Shor ForShor.Lowering.Tree

/-! ## The tariff is inhabited by a real pair of functions -/

/-- The adder tariff of `crates/kernel/tariffs` as a concrete pair:
Gidney `e - 1` units and `e - 1` ancillas, Cuccaro `2e - 3` and `1`. -/
def gidneyTariff : AdderTariff where
  addUnits := fun e g => if e < 2 then 0 else if g then e - 1 else 2 * e - 3
  addAncilla := fun e g => if e < 2 then 0 else if g then e - 1 else 1
  gidney_units := by intro e he; simp [Nat.not_lt.2 he]
  gidney_ancilla := by intro e he; simp [Nat.not_lt.2 he]
  small_units := by intro e he; simp [he]
  small_ancilla := by intro e he; simp [he]

/-! ## The width window -/

theorem nv_shave_width_min : inRange 128 := by decide
theorem nv_shave_width_mid : inRange 2048 := by decide
theorem nv_shave_width_max : inRange 16384 := by decide

/-! ## The walk's laws evaluate -/

/-- The walk's unit and charge laws evaluate at the two site widths the boards'
measured rows use. -/
theorem nv_walkUnits_two_operand : walkUnits gidneyTariff [682] = 681 := by decide

theorem nv_walkCharge_two_operand : walkCharge gidneyTariff [682] = 681 := by decide

theorem nv_walkUnits_three_operand : walkUnits gidneyTariff [512] = 511 := by decide

theorem nv_walkCharge_three_operand : walkCharge gidneyTariff [512] = 511 := by decide

/-- Term-adder law (`2a - 1` ANDs, `a` clean ancillas) at `a = 681` and `a = 511`. -/
theorem nv_termAdders_two_operand :
    termAddersAnds 681 = 1361 ∧ termAddersClean 681 = 681 := by decide

theorem nv_termAdders_three_operand :
    termAddersAnds 511 = 1021 ∧ termAddersClean 511 = 511 := by decide

/-- Two sites in one walk: the units add, the charge is the larger site's. -/
theorem nv_walkUnits_pair : walkUnits gidneyTariff [682, 512] = 1192 := by decide

theorem nv_walkCharge_pair : walkCharge gidneyTariff [682, 512] = 681 := by decide

/-- The measured peak of the two-operand board at `n = 2048`: the operands plus
the widest add's charge. -/
theorem nv_peak_two_operand :
    2 * 2048 + walkCharge gidneyTariff [682] = 4777 := by decide

/-- The measured peak of the three-operand board at `n = 2048`. -/
theorem nv_peak_three_operand :
    3 * 2048 + walkCharge gidneyTariff [512] = 6655 := by decide

/-! ## The negative: one fewer clean ancilla is not `clean` -/

/-- A register with one reserve qubit: activating it makes qubit `1` live. -/
def rG : ExtReg := ⟨⟨[0], by simp⟩, ⟨[1], by simp⟩, by simp [Shor.Disjoint]⟩

/-- A walk that borrows a clean ancilla and does not return it. -/
def shortG : MLowGate := .unitary (.zeroExtend rG 1)

theorem allocBits_rG : QubitCount.allocBits rG 1 = {1} := by decide

theorem nv_short_after : MLowGate.after shortG ∅ = {1} := by
  simp [shortG, MLowGate.after, QubitCount.after, QubitCount.move, allocBits_rG]

/-- The contract that claims the short walk is clean. -/
def shortC : CoreContract where
  den := shortG
  inLive := ∅
  outLive := ∅
  clean := true
  peak := fun L => MLowGate.peakQubitsFor NV.E0.negation shortG L

/-- **Negative.** A walk that returns one fewer clean ancilla than it borrowed
leaves a qubit live, so no contract claiming `clean = true` for it honours its own
construction: `clean_spec` and `live_out` cannot both hold. -/
theorem nv_short_not_honoured : ¬ Honours NV.E0 shortC := by
  intro h
  have h1 : MLowGate.after shortC.den shortC.inLive = shortC.outLive := h.live_out
  rw [show shortC.den = shortG from rfl, show shortC.inLive = (∅ : Finset ℕ) from rfl,
    nv_short_after] at h1
  exact absurd h1 (by decide)

end ForShor.Lowering.Tree.NonVacuity
