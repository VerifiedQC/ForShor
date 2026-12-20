import ForShor.Extensions.VE2.Windowed.GeoFinish
import ForShor.Extensions.VE2.Windowed.VisitMeasured

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Visit.Geo

open GeneralLeaf

/-- The forward pass is the prefix of `H.prog`. Only the sparse suffix is
    adjointed; the final pass visits the same blocks in reverse order. -/
def Ordered (τ : ℚ) (x d k r A C : ℕ) : Prop :=
  let wz := w d k r
  let e := E d k r A τ
  let xs := bs d k r A e.bits.reverse
  let f := Q (src d k r A) τ wz A xs
  let u := U (src d k r A) τ wz A xs
  let h := H d k r A τ
  let p := eraseProgram x A h e.prog u
  let cols := ChunkLaw.columns τ wz A (chunks d k r) (fun _ => false)
  let counts := Leaf.HeapProfile.census (cols.map List.length) 0
  Static (n d k r A + δ r) C f ∧ Static e.next C u ∧
    h.next = n d k r A + A + counts.2 ∧
    Within (fun q => q < n d k r A + A + counts.2 + x + 64) p ∧
    p.tcost = 4 * C + 4 * counts.1 + 122 * (x + 1) + 4 * C ∧
    p.numMeas = C + 30 * (x + 1) + counts.1 + C ∧
    MeasuredOn τ x wz A h p

theorem ordered_erase (τ : ℚ) (x d k r A : ℕ)
    (hx : 77 ≤ x) (hA : x + 40 ≤ A) (hr : 0 < r) (hrk : r ≤ k)
    (hk : k - 1 ≤ A) :
    Ordered τ x d k r A (d * c k + c r) := by
  have hpos : 0 < A := by omega
  let e := E d k r A τ
  let xs := bs d k r A e.bits.reverse
  obtain ⟨part, mono, fits, good, room, hc⟩ := geometry d k r A τ hr hrk hpos hk
  have joined := measured_visits (src d k r A) τ (w d k r) A (n d k r A) (δ r)
    e.next xs x hx hA part mono fits good room
  have hm : xs.map Block.B = chunks d k r := map_blocks d k r A hr hrk e.bits.reverse
  rw [hm] at joined
  exact Eq.mp (congrArg (Ordered τ x d k r A) hc) joined

#print axioms ordered_erase

theorem ordered_erase_327 (τ : ℚ) :
    w 130 5 4 = 654 ∧ Ordered τ 327 130 5 4 370 7828 := by
  have hc : 130 * c 5 + c 4 = 7828 := by norm_num [c]
  exact ⟨rfl, Eq.mp (congrArg (Ordered τ 327 130 5 4 370) hc)
    (ordered_erase τ 327 130 5 4 370 (by decide) (by decide) (by decide) (by decide) (by decide))⟩

#print axioms ordered_erase_327

theorem ordered_erase_89 (τ : ℚ) :
    w 44 4 2 = 178 ∧ Ordered τ 89 44 4 2 130 1236 := by
  have hc : 44 * c 4 + c 2 = 1236 := by norm_num [c]
  exact ⟨rfl, Eq.mp (congrArg (Ordered τ 89 44 4 2 130) hc)
    (ordered_erase τ 89 44 4 2 130 (by decide) (by decide) (by decide) (by decide) (by decide))⟩

#print axioms ordered_erase_89

end Shor.VE2.Native.Visit.Geo
