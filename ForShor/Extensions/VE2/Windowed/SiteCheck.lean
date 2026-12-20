import ForShor.Extensions.VE2.Windowed.SpliceCost

namespace Shor.VE2.Native.Installed

#check comps_exact
#check run_window
#check window_bodyT
#check windows_sum
#check run_tcount

namespace SiteCheck

-- Structural T counts only. No claim about semantics, allocation or clean-state preparation.
def baseline : Installed where
  u1 i := [.and 0 1 (2 + 10 * i) true true]
  u2 i := if i = 0 then [] else [.and 3 4 (5 + 10 * i) true true]
  u5 _ := [.h 6]

def revised : Installed :=
  { baseline with u1 := fun i => baseline.u1 i ++ [.and 0 1 (7 + 10 * i) true true] }

theorem native_prices :
    baseline.insertedT 0 = 4 ∧ revised.insertedT 0 = 8 ∧
    baseline.insertedT 1 = 8 ∧ revised.insertedT 1 = 12 := by
  decide

-- A replacement summary must agree with the actual native bodies at both indices.
theorem summary_forced (price : ℕ → ℕ) (h : ∀ i, revised.insertedT i = price i) :
    price 0 = 8 ∧ price 1 = 12 := by
  rw [← h 0, ← h 1]
  decide

#print axioms native_prices
#print axioms summary_forced

end SiteCheck
end Shor.VE2.Native.Installed
