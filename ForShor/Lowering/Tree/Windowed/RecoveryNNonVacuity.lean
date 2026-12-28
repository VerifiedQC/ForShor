import ForShor.Lowering.Tree.Windowed.RecoveryN

namespace NVWitness

open ForShor.Lowering.Tree.Windowed

theorem minWindows_128 : minWindows 128 = 10 := by decide
theorem minWindows_2086 : minWindows 2086 = 155 := by decide
theorem minWindows_2048 : minWindows 2048 = 152 := by decide

/-- (i) a concrete certified pair at `n = 128`. -/
theorem witness_128 : CertifiedCount_n 128 (minWindows 128) := by
  rw [certifiedCount_n_iff (by decide) (by decide)]
  exact ⟨le_refl _, recovery_range_nonempty 128 (by decide) (by decide)⟩

theorem witness_128_ten : CertifiedCount_n 128 10 := by
  have := witness_128
  rwa [minWindows_128] at this

/-- (ii) a concrete certified pair at `n = 2086 = RECOVERY_MAX_N`. -/
theorem witness_2086 : CertifiedCount_n 2086 (minWindows 2086) := by
  rw [certifiedCount_n_iff (by decide) (by decide)]
  exact ⟨le_refl _, recovery_range_nonempty 2086 (by decide) (by decide)⟩

theorem witness_2086_155 : CertifiedCount_n 2086 155 := by
  have := witness_2086
  rwa [minWindows_2086] at this

/-- (iii) `maxWindows 2048 = 158` is usable: the maximum count at `2048` is certified. -/
theorem witness_2048_max : CertifiedCount_n 2048 (maxWindows 2048) := by
  rw [certifiedCount_n_iff (by decide) (by decide)]
  exact ⟨by rw [maxWindows_2048, minWindows_2048]; decide, le_refl _⟩

theorem witness_2048_158 : CertifiedCount_n 2048 158 := by
  have := witness_2048_max
  rwa [maxWindows_2048] at this

/-- (v) no certified count exists at `n = 2087`. -/
theorem no_witness_2087 : ¬ ∃ m, CertifiedCount_n 2087 m := by
  rintro ⟨m, hm⟩
  rw [certifiedCount_n_iff (by decide) (by decide)] at hm
  have h := recovery_max_n_sharp
  have e : RECOVERY_MAX_N + 1 = 2087 := rfl
  rw [e] at h
  exact absurd (le_trans hm.1 hm.2) (not_le.2 h)

end NVWitness
