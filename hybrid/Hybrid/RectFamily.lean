import Hybrid.RectPhase
import Hybrid.KMYGeometry

namespace Hybrid
open PhaseProduct.Physical

/-- An optional rectangle policy. Its square size is an explicit supplied
choice, and the remaining strips use certified literal grids. -/
def rectangleKMY (site : PhaseSite) (a : site.Apart) (k : Nat) (hk : 2 ≤ k)
    (hx : 2*k ≤ site.left.length) (hz : 2*k ≤ site.right.length) : PhaseProvider site := by
  let r := Rectangle.split site (2*k)
  have hl : r.lower.left.length = 2*k := by
    simp [r,Rectangle.split,Rectangle.lower,Rectangle.subsite,List.length_take,Nat.min_eq_left hx]
  have hr : r.lower.right.length = 2*k := by
    simp [r,Rectangle.split,Rectangle.lower,Rectangle.subsite,List.length_take,Nat.min_eq_left hz]
  let p := KMYGeometry.plan r.lower k
    (Rectangle.sub_apart a _ _ r.x0_sub r.z0_sub _ _) hk hl hr
  exact r.provider a p.provider rfl

theorem rectangleKMY_root (site : PhaseSite) (a : site.Apart) (k : Nat) (hk : 2 ≤ k)
    (hx : 2*k ≤ site.left.length) (hz : 2*k ≤ site.right.length) :
    (rectangleKMY site a k hk hx hz).authority = site.rootAuthority := rfl

/-- This is one reproducible policy, not an eligibility restriction on the
resolver interface: select the largest eligible even lower square, otherwise
the explicit exact grid fallback. -/
def largestSquarePolicy (site : PhaseSite) (a : site.Apart) : PhaseProvider site :=
  let k := min site.left.length site.right.length / 2
  if hk : 2 ≤ k then
    rectangleKMY site a k hk (by dsimp [k]; omega) (by dsimp [k]; omega)
  else site.grid a

theorem largestSquarePolicy_root (site : PhaseSite) (a : site.Apart) :
    (largestSquarePolicy site a).authority = site.rootAuthority := by
  unfold largestSquarePolicy
  dsimp only
  split <;> rfl

theorem largestSquarePolicy_internal (site : PhaseSite) (a : site.Apart)
    (hx : 4 ≤ site.left.length) (hz : 4 ≤ site.right.length) :
    largestSquarePolicy site a = rectangleKMY site a
      (min site.left.length site.right.length / 2) (by omega) (by omega) (by omega) := by
  unfold largestSquarePolicy
  dsimp only
  split
  · rfl
  · omega

theorem largestSquarePolicy_noClean (site : PhaseSite) (a : site.Apart) :
    (largestSquarePolicy site a).NoClean := by
  unfold PhaseProvider.NoClean
  rw [largestSquarePolicy_root]
  exact site.root_noClean

#print axioms rectangleKMY
#print axioms largestSquarePolicy_root
#print axioms largestSquarePolicy_internal
#print axioms largestSquarePolicy_noClean
end Hybrid
