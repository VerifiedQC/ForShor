import ForShor.Extensions.VE2.Windowed.ArchiveMeasured

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Visit.Geo

open GeneralLeaf

theorem live_zero (w wz : ℕ) (heap : Wired.Heap) :
    Live w wz heap (fun _ => false) (fun _ => false)
      (show Model.qs.Basis from fun _ => false) where
  control := fun _ _ => rfl
  source := fun _ _ => rfl
  clean := fun _ _ _ => rfl
  scratch := fun _ _ => rfl

theorem ordered_live_327 (τ : ℚ) :
    w 130 5 4 = 654 ∧ Ordered τ 327 130 5 4 370 7828 ∧
    Live 327 654 (H 130 5 4 370 τ) (fun _ => false) (fun _ => false)
      (fun _ => false) := by
  have spec := ordered_erase_327 τ
  exact ⟨spec.1, spec.2, live_zero 327 654 (H 130 5 4 370 τ)⟩

theorem ordered_live_89 (τ : ℚ) :
    w 44 4 2 = 178 ∧ Ordered τ 89 44 4 2 130 1236 ∧
    Live 89 178 (H 44 4 2 130 τ) (fun _ => false) (fun _ => false)
      (fun _ => false) := by
  have spec := ordered_erase_89 τ
  exact ⟨spec.1, spec.2, live_zero 89 178 (H 44 4 2 130 τ)⟩

#print axioms live_zero
#print axioms ordered_live_327
#print axioms ordered_live_89

end Shor.VE2.Native.Visit.Geo
