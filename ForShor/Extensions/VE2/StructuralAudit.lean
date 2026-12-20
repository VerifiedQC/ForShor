import ForShor.Extensions.VE2.LayoutWitness

/-! # W04 · warning-free audit of the changed-schedule structural witnesses -/

open Shor.VE2.Native
open Shor.VE2.Native.LayoutNV
open Shor.VE2.Native.Participant

set_option maxRecDepth 100000 in
theorem short_first_fits :
    FitsWindows (25 :: (List.replicate 15 27 ++ List.replicate 141 26)) := by
  unfold FitsWindows
  decide +kernel

set_option maxRecDepth 100000 in
theorem changed_count_fits : FitsWindows (List.replicate 256 16) := by
  unfold FitsWindows
  decide +kernel

theorem short_first_instance :
    ∃ (S : ℕ → Shor.VE2.Setup (Shor.Reference.referencePrecision Shor.W1.RunENV.ℓe))
      (R : RunLayout) (b : Shor.Model.qs.Basis),
      R.FixedHardware ∧
      R.ForInstanceOn S (25 :: (List.replicate 15 27 ++ List.replicate 141 26))
        Shor.VE2.Native.LayoutNV.fixture ∧
      R.Prepared S Shor.Model.qs b ∧ R.SharedScratch S ∧ 27 ≤ (S 0).w.anc.width ∧
      (∀ q ∉ R.data.qubits, Shor.RegEncoding.bit q b = false) ∧
      ∀ i < (25 :: (List.replicate 15 27 ++ List.replicate 141 26)).length,
        R.T i = Participant.table (25 :: (List.replicate 15 27 ++ List.replicate 141 26)) i :=
  Shor.VE2.Native.LayoutNV.structural_on _ short_first_fits

theorem changed_count_instance :
    ∃ (S : ℕ → Shor.VE2.Setup (Shor.Reference.referencePrecision Shor.W1.RunENV.ℓe))
      (R : RunLayout) (b : Shor.Model.qs.Basis),
      R.FixedHardware ∧ R.ForInstanceOn S (List.replicate 256 16)
        Shor.VE2.Native.LayoutNV.fixture ∧
      R.Prepared S Shor.Model.qs b ∧ R.SharedScratch S ∧ 27 ≤ (S 0).w.anc.width ∧
      (∀ q ∉ R.data.qubits, Shor.RegEncoding.bit q b = false) ∧
      ∀ i < (List.replicate 256 16).length,
        R.T i = Participant.table (List.replicate 256 16) i :=
  Shor.VE2.Native.LayoutNV.structural_on _ changed_count_fits

#print axioms short_first_fits
#print axioms changed_count_fits
#print axioms short_first_instance
#print axioms changed_count_instance