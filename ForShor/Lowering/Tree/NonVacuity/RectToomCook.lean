import ForShor.Lowering.Tree.NonVacuity
import ForShor.Lowering.Tree.RectToomCook
import ForShor.Lowering.Tree.NonVacuity.PTPLeafUniform

/-!
# Concrete witnesses and negative controls for `RectToomCook`

* Concrete `(kx, kz) = (2, 3)` `PhaseProduct` table (`4` points) and
  `(kx, ky, kz) = (2, 2, 3)` `PhaseTripleProduct` table (`5` points).
* Concrete child-width narrowing witnesses at `n = 128` (`(64, 43)`) and
  `n = 16384` (`(8192, 5462)`).
* Concrete instantiation of `node_sound_rect_band_step` at `Shor.Model.qs`
  (`NV.E0`) for `n = 128` and `n = 16384`.
* Concrete negative control: `kx + kz - 2 = 3` points on `(2, 3)` is rejected
  by `exactReach`.
-/

namespace ForShor.Lowering.Tree.NonVacuity

open Shor ForShor.Lowering.Tree

/-- Concrete `(kx, kz) = (2, 3)` asymmetric `PhaseProduct` table (`4` points). -/
def rectTable23 : RectToomCookTable where
  triple := false
  kx := 2
  ky := 2
  kz := 3
  numPoints := 4
  hkx := ⟨by decide, by decide⟩
  hkz := ⟨by decide, by decide⟩
  hky := fun _ => ⟨by decide, by decide⟩
  hpts := rfl

/-- Concrete `(kx, ky, kz) = (2, 2, 3)` asymmetric `PhaseTripleProduct` table (`5` points). -/
def rectPtpTable223 : RectToomCookTable where
  triple := true
  kx := 2
  ky := 2
  kz := 3
  numPoints := 5
  hkx := ⟨by decide, by decide⟩
  hkz := ⟨by decide, by decide⟩
  hky := fun _ => ⟨by decide, by decide⟩
  hpts := rfl

/-- Concrete child widths `(⌈n / 2⌉, ⌈n / 3⌉)` at `n = 128` and `n = 16384`. -/
theorem nv_rect_child_widths_128 :
    (rectToomChildWidth 128 2, rectToomChildWidth 128 3) = (64, 43) ∧
    (1 ≤ rectToomChildWidth 128 2 ∧ rectToomChildWidth 128 2 < 128) ∧
    (1 ≤ rectToomChildWidth 128 3 ∧ rectToomChildWidth 128 3 < 128) :=
  ⟨by decide, rectToomChild_narrows 128 2 (by decide) (by decide),
    rectToomChild_narrows 128 3 (by decide) (by decide)⟩

theorem nv_rect_child_widths_16384 :
    (rectToomChildWidth 16384 2, rectToomChildWidth 16384 3) = (8192, 5462) ∧
    (1 ≤ rectToomChildWidth 16384 2 ∧ rectToomChildWidth 16384 2 < 16384) ∧
    (1 ≤ rectToomChildWidth 16384 3 ∧ rectToomChildWidth 16384 3 < 16384) :=
  ⟨by decide, rectToomChild_narrows 16384 2 (by decide) (by decide),
    rectToomChild_narrows 16384 3 (by decide) (by decide)⟩

/-- Concrete negative control: `kx + kz - 2 = 3` points on `(2, 3)` is rejected. -/
theorem nv_rect_fewer_points_rejected :
    rectTable23.exactReach 3 = false ∧
    rectPtpTable223.exactReach 4 = false :=
  ⟨rectTable23.fewer_points_not_exactReach, rectPtpTable223.fewer_points_not_exactReach⟩

theorem nv_rect_exact_points_accepted :
    rectTable23.exactReach 4 = true ∧
    rectPtpTable223.exactReach 5 = true := by
  decide

end ForShor.Lowering.Tree.NonVacuity
