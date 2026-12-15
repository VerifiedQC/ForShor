/-
Provenance (VE-2 Q1 composition, lane VE-Q1, D8; by hand). The canonical interior invariants of window `i`
(`scope/handoffs/Q1/INTERIOR_API.md`), for `WinHyp.I`, `Ia`, `Ib`.
-/
import ForShor.Extensions.VE2.LoweredWinInterior

/-!
# Canonical window invariants

All are catalyst-prepared spans `Prep qs R.cat Q`. Data, carry, work and address are arbitrary: there is no ideal
valid span, so each is an exact invariant of the actual compact prefix.
* `winJ`: helpers 0, bank = the junk `B(A)`, lookup ancillas 0, erase helper 0, U4 workspace clean. The flag is
  free.
* `winInv j`: `j ∈ {0, 1, 12, 13}`: `Scratch` (bank 0). `j ∈ 2…7` and `9…11`: `winJ ∧ flag = 0`. `j = 8` (after
  U3): `winJ`.
* `winIa` (after `H flag`) is `winJ`. `winIb v` (after the flag's measure-reset, either outcome) is
  `winJ ∧ flag = 0`.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

section

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- Scratch with the bank holding the junk of the address (between lookup and erase); flag free. -/
def RunLayout.winJ {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) (i : ℕ) (b : qs.Basis) : Prop :=
  RegEncoding.toNat R.hp b = 0 ∧ RegEncoding.toNat R.bank b = (S i).B (RegEncoding.toNat (S i).w.A b) ∧
    RegEncoding.toNat (S i).w.anc b = 0 ∧ RegEncoding.bit (S i).fq b = false ∧ (S i).U4Clean qs b

/-- **The canonical invariants** `I₀ … I₁₃` of window `i`. -/
def RunLayout.winInv {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) (i : ℕ) (j : Fin 14) : qs.State → Prop :=
  if j.val ≤ 1 ∨ 12 ≤ j.val then Prep qs R.cat (R.Scratch qs S i)
  else if j.val = 8 then Prep qs R.cat (R.winJ qs S i)
  else Prep qs R.cat (fun b => R.winJ qs S i b ∧ RegEncoding.bit R.flag b = false)

/-- `Ia`: after the U4 `H flag`. -/
def RunLayout.winIa {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) (i : ℕ) : qs.State → Prop :=
  Prep qs R.cat (R.winJ qs S i)

/-- `Ib v`: after the flag's measure-reset with outcome `v` (both outcomes reset the flag). -/
def RunLayout.winIb {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) (i : ℕ) (_ : Bool) : qs.State → Prop :=
  Prep qs R.cat (fun b => R.winJ qs S i b ∧ RegEncoding.bit R.flag b = false)

omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem RunLayout.winInv_zero {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) (i : ℕ) :
    R.winInv qs S i 0 = R.Boundary qs S i := by
  simp only [RunLayout.winInv]; rfl

omit [GateSemanticsFacts qs] [MeasureClass qs] in
theorem RunLayout.winInv_thirteen {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) (i : ℕ) :
    R.winInv qs S i 13 = R.Boundary qs S i := by
  simp only [RunLayout.winInv]; rfl

end

end Shor.VE2.Native
