/-
Provenance (VE-2 Q3/T, lane VE-Q1; by hand). IF's public fixture modulus `N`, copied from IF (read-only)
`rsa_full_construction.2026-10-08T204849Z/coord/instance_run.2026-10-08T211800/PUBLIC_RSA_INSTANCE.json` (sha256
`af3c41525ec441f2684008d1d7594a6af30a4f170cf95d3c91e95e522e1f7924`, field `N`, 2048 bits, leading `0xa924…`).
-/
import ForShor.Extensions.VE2.LoweredU4

/-!
# The (e) fixture and IF's signed-U4 row plan at it

* `ifN`: IF's fixture modulus.
* `u4Wc_fixture`: the comparison width at `n = 2048`, `m = 2106`, `g = 14` is `n + g + 2 = 2064` (the final row
  width is 2063), so the helpers are `5·2064 − 2048 − 2 = 8270` (IF's `4n + 5g + 8`).
* `u4Rows_fixture`: every row width is between 1 and 2064.
* `u4T_fixture`: IF's T formula `8 Σ(wᵢ − 1) + 4(2wc − 1)` at the fixture is `5,748,596` (`TCount.u4NativeT`).
-/

namespace Shor.VE2.Native

/-- IF's public fixture modulus (2048 bits). -/
def ifN : ℕ :=
  0xa92417dd1c4d5205d10c822c4d9eab0b08cff80bf64a8c26d8c3f212ec0d0fa917e15a96295470a570c08e36e7fd2babc79b3ce80fb9d24171b729a604f202a9cf1f17824114caa4f05dfc1e4c69abd5a55be97aab019dd964124972b597d954b9f597fd57be57b9520f6cdbb8604675710096dea11886911314cc8f71c394dab678167342545da1f6d3ceba80f3962b5fd28d7e3a6b6c2b1d433d3a645f9309a34dd12c4d1d0ec4257eda39b577c035b627d9304b8160acb1158b54ab61721a44e041e156751894f00af2f8fe2c24a1c5193dc9799238b430eb3448f6abffcc8509c92a4cf8e3fac140d4011bbc70dd2fc5331394e367cbf7d75acd78d923d9

set_option maxRecDepth 100000 in
theorem ifN_bits : 2 ^ 2047 ≤ ifN ∧ ifN < 2 ^ 2048 := by decide +kernel

set_option maxRecDepth 100000 in
theorem u4Wc_fixture : u4Wc 2048 2106 ifN 14 = 2064 := by decide +kernel

set_option maxRecDepth 100000 in
theorem u4T_fixture : u4TFormula 2048 2106 ifN 14 = TCount.u4NativeT := by decide +kernel

set_option maxRecDepth 100000 in
theorem u4Rows_fixture : ∀ r ∈ u4RowPlan 2048 2106 ifN 14, 1 ≤ r.w ∧ r.w ≤ 2064 := by decide +kernel

end Shor.VE2.Native
