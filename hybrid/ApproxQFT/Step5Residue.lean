import ForShor.ShorVerification.Implementation.ModularExponentiation.Proofs.Core
import Mathlib.Data.Nat.ModEq

namespace ArithmeticAQFT

/-- Reduced Step 5 multiplier using the Bézout coefficient from extended Euclid. -/
def step5Residue (c N : ℕ) : ℕ := (1 + N - (c.gcdA N % (N : ℤ)).toNat) % N

/-- The compiler's cleanup parameter and the Euclidean computation select the same residue. -/
theorem step5Residue_eq (c N : ℕ) (hN : 1 < N) (hc : c.Coprime N) :
    step5Residue c N = Shor.step5Constant c N % N := by
  let v := (c.gcdA N % (N : ℤ)).toNat
  have hNZ : (N : ℤ) ≠ 0 := by omega
  have hv : v < N := by
    dsimp [v]
    rw [Int.toNat_lt (Int.emod_nonneg _ hNZ)]
    exact Int.emod_lt _ hNZ
  have hcv : c * v % N = 1 := by
    have key := congr(($(Nat.gcd_eq_gcd_ab c N) % N).toNat)
    rw [Int.add_mul_emod_self_left, ← Int.natCast_mod, Int.toNat_natCast,
      hc.gcd_eq_one, Nat.mod_eq_of_lt hN] at key
    refine (Int.ofNat_inj.1 ?_).trans key.symm
    dsimp [v]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hNZ),
      Int.toNat_of_nonneg (Int.emod_nonneg _ hNZ), Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  obtain ⟨t, ht, hct, hk⟩ := Shor.step5Constant_ok c N hN hc
  have hmod : c * v ≡ c * t [MOD N] := hcv.trans ((Nat.mod_eq_of_lt hN).symm.trans hct.symm)
  have heq := (hmod.cancel_left_of_coprime hc.symm.gcd_eq_one).eq_of_lt_of_lt hv ht
  change (1 + N - v) % N = _
  rw [heq, hk]

end ArithmeticAQFT
