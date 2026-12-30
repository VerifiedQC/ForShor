import ForShor.Lowering.Tree.Windowed.RecoverySchedule

namespace NVWitness

open ForShor.Lowering.Tree.Windowed

theorem kMin_4096 : kMin 4096 = 3 := by decide +kernel
theorem maxWindowsK_3_4096 : maxWindowsK 3 4096 = 586 := by decide +kernel
theorem kMin_16384 : kMin 16384 = 7 := by decide +kernel
theorem maxWindowsK_7_16384 : maxWindowsK 7 16384 = 1369 := by decide +kernel

/-- (i) `n = 4096` under `kMin = 3`: certified at `586` and refused at `587`. -/
theorem witness_4096_pair :
    maxWindowsK 3 4096 = 586 ∧
    CertifiedCount_nk 4096 3 (maxWindowsK 3 4096) ∧
    ¬ CertifiedCount_nk 4096 3 (maxWindowsK 3 4096 + 1) := by
  refine ⟨maxWindowsK_3_4096, ?_, ?_⟩
  · rw [certifiedCount_nk_iff (by decide) (by decide) (by decide),
      minWindows_4096, maxWindowsK_3_4096]
    exact ⟨by decide, le_rfl⟩
  · rw [certifiedCount_nk_iff (by decide) (by decide) (by decide)]
    intro h
    exact Nat.not_succ_le_self _ h.2

def ws4096 : List ℕ := List.replicate 288 27 ++ List.replicate 16 26

theorem witness_4096_runs_ok :
    runs_ok ws4096 8192 (maxWindowsK (kMin 4096) 4096) := by
  rw [kMin_4096, maxWindowsK_3_4096]
  unfold runs_ok ws4096
  refine ⟨?_, ?_, ?_⟩
  · rw [List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul]
  · intro c hc
    simp only [List.mem_append, List.mem_replicate] at hc
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · rw [List.length_append, List.length_replicate, List.length_replicate]
    decide

/-- (ii) `n = 16384` under `kMin = 7`: certified at `1369` and refused at `1370`. -/
theorem witness_16384_pair :
    maxWindowsK 7 16384 = 1369 ∧
    CertifiedCount_nk 16384 7 (maxWindowsK 7 16384) ∧
    ¬ CertifiedCount_nk 16384 7 (maxWindowsK 7 16384 + 1) := by
  refine ⟨maxWindowsK_7_16384, ?_, ?_⟩
  · rw [certifiedCount_nk_iff (by decide) (by decide) (by decide),
      minWindows_16384, maxWindowsK_7_16384]
    exact ⟨by decide, le_rfl⟩
  · rw [certifiedCount_nk_iff (by decide) (by decide) (by decide)]
    intro h
    exact Nat.not_succ_le_self _ h.2

def ws16384 : List ℕ := List.replicate 1204 27 ++ List.replicate 10 26

theorem witness_16384_runs_ok :
    runs_ok ws16384 32768 (maxWindowsK (kMin 16384) 16384) := by
  rw [kMin_16384, maxWindowsK_7_16384]
  unfold runs_ok ws16384
  refine ⟨?_, ?_, ?_⟩
  · rw [List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul]
  · intro c hc
    simp only [List.mem_append, List.mem_replicate] at hc
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · rw [List.length_append, List.length_replicate, List.length_replicate]
    decide

/-- (iii) `kMin - 1` failure at `4096`. -/
theorem witness_4096_kMin_minus_one :
    kMin 4096 = 3 ∧ maxWindowsK 2 4096 < minWindows 4096 := by
  refine ⟨kMin_4096, ?_⟩
  rw [maxWindowsK_2_4096, minWindows_4096]
  decide

/-- (iv) `k = 0` corollary at `2048`. -/
theorem witness_2048_k0 :
    kMin 2048 = 0 ∧ maxWindowsK (kMin 2048) 2048 = 158 :=
  ⟨kMin_2048, maxWindowsK_kMin_2048⟩

end NVWitness
