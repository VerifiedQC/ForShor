import CoreFixture
import PeakCore

/-!
# Fixture check: the general peak theorem on the N = 3, c = 2 core, and a negative control
-/

namespace Hybrid.CoreFixture
open Shor ArithmeticAQFT ArithmeticAQFT.ValidCoreChecks

/-- The general theorem, instantiated at the fixture: from its owned allocation the emitted core peaks at 15 (the
`#eval` in `scripts/hybrid_peak_fixture.lean` measured the same 15 by evaluation). -/
theorem emitted_peak_eq_kept :
    emitted.peakQubits (coreOwned (configContext cfg)).toFinset = 15 := by
  rw [emitted_eq, largestSquareCore_peak_eq_owned cfg profile iso]
  exact (coreOwned_register_count (ctx := configContext cfg) iso).symm.trans kept_width

theorem emitted_primOnly : emitted.primOnly = true := by
  rw [emitted_eq]; exact largestSquareCore_primOnly cfg profile iso

-- the property is computed independently of the proof, and the old baseline (AddScaled / extension gates) fails it
#eval emitted.primOnly
#eval baseline.primOnly

#print axioms emitted_peak_eq_kept
#print axioms emitted_primOnly

end Hybrid.CoreFixture
