import ForShor.ShorVerification.Implementation.AF.Quotient.Census

/-!
# Dirty-adder census bridge (`census_spec_agrees`, `dirty_adder_census_eq`, `numerals_agree`, `bound_is_not_count`)

Proves that the transcribed Verus specification functions (`RustSpec.*`) of
`crates/kernel/dirty_adder` equal `Shor.AF.Quotient.Census` at every argument
(an S4 specification bridge over the transcription), verifies the pinned
numerals at `n = 128, 2048, 16384` without `native_decide`, and proves the
mandatory negative control `bound_is_not_count`.
-/

namespace ForShor.Lowering.Tree.CensusBridge

open Shor.AF.Quotient

namespace RustSpec

/-- `mcx_s`. -/
def mcx (k : ℕ) : ℕ := if 2 < k then 4 * (k - 2) else if k = 2 then 1 else 0

/-- `ctrl_tof_s`. -/
def ctrlTof (c : Bool) : ℕ := if c then 4 else 1

/-- `chain_s`, with natural subtraction. -/
def chain (i : ℕ) (k0 : Bool) : ℕ := 2 * (i - 1) + (if k0 then 1 else 0)

/-- `takahashi_s`. -/
def takahashi (n : ℕ) : ℕ := if n ≤ 1 then 0 else 2 * n - 2

/-- `increment_s`. -/
def increment (n : ℕ) : ℕ := if n ≤ 1 then 0 else 2 * takahashi n

/-- `carry_s`, the modulus-free bound. -/
def carryUB (n : ℕ) (ctrl : Bool) : ℕ :=
  let c := if ctrl then 1 else 0
  if n = 0 then 0 else if n = 1 then c else if n = 2 then c + ctrlTof ctrl
  else c + 2 * ctrlTof ctrl + 2 * chain (n - 2) true

/-- `off_aux_s`. -/
def offsetUBAux : ℕ → ℕ → Bool → ℕ
  | 0, _, _ => 0
  | fuel + 1, n, ctrl =>
    if n ≤ 1 then 0
    else
      let L := (n + 1) / 2
      2 * carryUB L ctrl + 2 * increment (n - L + 1) + offsetUBAux fuel L ctrl +
        offsetUBAux fuel (n - L) ctrl

/-- `offset_s`. -/
def offsetUB (n : ℕ) (ctrl : Bool) : ℕ := offsetUBAux n n ctrl

/-- `ctrl_mod_add_s`. -/
def ctrlModAddUB (n : ℕ) : ℕ := 2 * carryUB n true + 2 * offsetUB n true

end RustSpec

/-- The release's width range. -/
def inRangeWidth (n : ℕ) : Prop := 128 ≤ n ∧ n ≤ 16384

/-- **C1.** Every transcribed spec function is the library's own census
definition, at every argument. -/
def CensusSpecAgrees : Prop :=
  (∀ k, RustSpec.mcx k = Census.mcx k) ∧
  (∀ c, RustSpec.ctrlTof c = Census.ctrlTof c) ∧
  (∀ i k0, RustSpec.chain i k0 = Census.chain i k0) ∧
  (∀ n, RustSpec.takahashi n = Census.takahashi n) ∧
  (∀ n, RustSpec.increment n = Census.increment n) ∧
  (∀ n c, RustSpec.carryUB n c = Census.carryUB n c) ∧
  (∀ fuel n c, RustSpec.offsetUBAux fuel n c = Census.offsetUBAux fuel n c) ∧
  (∀ n c, RustSpec.offsetUB n c = Census.offsetUB n c)

/-- **C2.** The adder's declared Toffoli cost is the same number on both sides,
at every width in the release's range. -/
def CtrlModAddUBAgrees : Prop :=
  ∀ n, inRangeWidth n →
    RustSpec.ctrlModAddUB n = 2 * Census.carryUB n true + 2 * Census.offsetUB n true

/-- **C3.** The numerals the Rust test suite pins are the Lean census's own
values. -/
def NumeralsAgree : Prop :=
  Census.carryUB 2048 true = 8191 ∧
  Census.offsetUB 2048 true = 169986 ∧
  Census.takahashi 2048 = 4094 ∧
  Census.increment 2048 = 8188 ∧
  2 * Census.carryUB 128 true + 2 * Census.offsetUB 128 true = 14082 ∧
  2 * Census.carryUB 2048 true + 2 * Census.offsetUB 2048 true = 356354 ∧
  2 * Census.carryUB 16384 true + 2 * Census.offsetUB 16384 true = 3637250

/-- **Negative control.** The bound is not the exact count: there is a modulus
at which the census's own `carry` is strictly below `carryUB`. -/
def BoundIsNotCount : Prop :=
  ∃ n k, Census.carry n k false < Census.carryUB n false

theorem ctrlTof_eq (c : Bool) : RustSpec.ctrlTof c = Census.ctrlTof c := by
  cases c <;> rfl

theorem carryUB_eq (n : ℕ) (c : Bool) : RustSpec.carryUB n c = Census.carryUB n c := by
  unfold RustSpec.carryUB Census.carryUB
  rw [ctrlTof_eq]
  rfl

theorem offsetUBAux_eq (fuel : ℕ) :
    ∀ n c, RustSpec.offsetUBAux fuel n c = Census.offsetUBAux fuel n c := by
  induction fuel with
  | zero => intro n c; rfl
  | succ fuel ih =>
    intro n c
    dsimp only [RustSpec.offsetUBAux, Census.offsetUBAux]
    rw [carryUB_eq, ih, ih]
    rfl

/-- **`census_spec_agrees` (C1).** -/
theorem census_spec_agrees : CensusSpecAgrees :=
  ⟨fun _ => rfl,
   ctrlTof_eq,
   fun _ _ => rfl,
   fun _ => rfl,
   fun _ => rfl,
   carryUB_eq,
   offsetUBAux_eq,
   fun n c => offsetUBAux_eq n n c⟩

/-- **`dirty_adder_census_eq` (C2).** -/
theorem dirty_adder_census_eq : CtrlModAddUBAgrees := by
  intro n _hn
  unfold RustSpec.ctrlModAddUB RustSpec.offsetUB Census.offsetUB
  rw [carryUB_eq, offsetUBAux_eq]

/-- **`numerals_agree` (C3).** -/
theorem numerals_agree : NumeralsAgree := by
  unfold NumeralsAgree
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **`bound_is_not_count` (Negative control).** At `n = 2, k = 0`,
`Census.carry 2 0 false = 0 < 1 = Census.carryUB 2 false`. -/
theorem bound_is_not_count : BoundIsNotCount :=
  ⟨2, 0, by decide⟩

end ForShor.Lowering.Tree.CensusBridge
