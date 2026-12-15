import ForShor.Extensions.VE2.LoweredSites
import ForShor.Extensions.VE2.SiteCensus

/-! Identity U1 passes the structural frame but fails D4. Use an actual basis
assignment on the setup operands to force a turn close to one half. -/
namespace Shor.VE2.Native.RunLayout
open Leaf

private theorem small (a b c : ℚ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 157 * (2 * Real.pi * ((a + b + c : ℚ) : ℝ)) ≤ 1.30400e-3) : a < 1 / 4 := by
  by_contra! ha
  have hx : (1 : ℝ) / 4 ≤ ((a + b + c : ℚ) : ℝ) := by
    have hx := (Rat.cast_le (K := ℝ)).mpr (show (1 : ℚ) / 4 ≤ a + b + c by linarith)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hx
  have hy := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * Real.pi by positivity)
  linarith [Real.pi_gt_three]

private theorem total : 157 * (2 * Real.pi *
    ((allowanceFor 1 + allowanceFor 2 + allowanceFor 5 : ℚ) : ℝ)) ≤ 1.30400e-3 := by
  unfold allowanceFor
  rw [selected31_phase]
  have h7 := (Rat.cast_le (K := ℝ)).mpr Shor.VE2.Reference.ve_p9_bound
  have h8 := Shor.VE2.Reference.ve_p9_real
  push_cast at h7
  unfold Budget.ephaseReal
  unfold EphaseRealClaim at h8
  push_cast at h8
  linarith

private theorem apart (x : ℚ) (n : ℤ) (lo : 1 / 4 ≤ x) (hi : x ≤ 1 / 2) :
    1 / 4 ≤ distZ (n - x) := by
  unfold distZ
  let k := round ((n : ℚ) - x)
  change 1 / 4 ≤ |(n : ℚ) - x - k|
  by_cases hn : n ≤ k
  · have hk : (n : ℚ) ≤ k := by exact_mod_cast hn
    exact le_trans (by linarith) (neg_le_abs _)
  · have hk : (k : ℚ) + 1 ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
    exact le_trans (by linarith) (le_abs_self _)

variable {η : ℝ} {qs : QSemantics} [RegEncoding qs.Basis]

private theorem half (s : Setup η) (hwork : s.w.env.work.active.width = 2106) : ∃ b : qs.Basis,
    let t := ptpTurn s.w.L1 s.w.env.data.active s.workR (1 / s.w.env.N) b
    1 / 4 ≤ t ∧ t ≤ 1 / 2 := by
  have hn := s.w.env.modulus_gt_one
  have hn' : 0 < (s.w.env.N : ℚ) := by exact_mod_cast s.w.N_pos
  have hx : s.w.env.N / 2 < ASize s.w.L1 := by
    unfold ASize regSize
    rw [s.w.L1_width]
    exact (Nat.div_lt_self s.w.N_pos (by decide)).trans_le s.w.N_le_two_pow
  have hy : 1 < ASize s.w.env.data.active := hn.trans_le s.w.N_le_two_pow
  have hz : 1 < ASize s.workR := by
    unfold ASize regSize Setup.workR GradQFT.revReg Reg.width
    simp only [List.length_reverse]
    apply Nat.one_lt_two_pow
    exact ne_of_eq_of_ne hwork (by decide)
  have hd : s.w.L1.qubits.Disjoint s.w.env.data.active.qubits :=
    fun _ hl hd => s.w.L_data (s.w.L1_sub hl) (s.w.data_owned hd)
  have hl : s.w.L1.qubits.Disjoint s.workR.qubits := fun _ hl hw =>
    s.w.L_work (s.w.L1_sub hl) (s.w.work_owned (List.mem_reverse.mp hw))
  have hw : s.w.env.data.active.qubits.Disjoint s.workR.qubits := fun _ hd hw =>
    s.w.data_work_disj (s.w.data_owned hd) (s.w.work_owned (List.mem_reverse.mp hw))
  refine ⟨RegEncoding.writeNat s.workR 1 (RegEncoding.writeNat s.w.env.data.active 1
    (RegEncoding.writeNat s.w.L1 (s.w.env.N / 2) RegEncoding.zero)), ?_⟩
  simp only [ptpTurn, W1.Lookup.toNat_writeNat_disjoint hl, W1.Lookup.toNat_writeNat_disjoint hd,
    W1.Lookup.toNat_writeNat_disjoint hw, RegEncoding.toNat_writeNat_of_lt _ _ _ hx,
    RegEncoding.toNat_writeNat_of_lt _ _ _ hy, RegEncoding.toNat_writeNat_of_lt _ _ _ hz,
    Nat.cast_one, mul_one, one_div, inv_mul_eq_div]
  rw [le_div_iff₀ hn', div_le_iff₀ hn']
  have a : (s.w.env.N : ℚ) ≤ 4 * ↑(s.w.env.N / 2) := by exact_mod_cast
    (show s.w.env.N ≤ 4 * (s.w.env.N / 2) by omega)
  have c : 2 * (↑(s.w.env.N / 2) : ℚ) ≤ s.w.env.N := by exact_mod_cast
    (show 2 * (s.w.env.N / 2) ≤ s.w.env.N by omega)
  constructor <;> linarith

omit [RegEncoding qs.Basis] in
private theorem integral (D : DiagPhase qs) (id : ∀ φ, D.op φ = φ) (b : qs.Basis) :
    ∃ n : ℤ, D.turn b = n := by
  have he := D.op_ket b
  rw [id] at he
  have e : Complex.exp (2 * Real.pi * Complex.I * ((D.turn b : ℝ) : ℂ)) = 1 := by
    apply sub_eq_zero.mp
    apply (smul_eq_zero.mp (show (_ : ℂ) • qs.ket b = 0 by rw [sub_smul, one_smul, ← he, sub_self])).resolve_right
    exact qs.ket_ne_zero b
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp e
  rw [mul_comm (n : ℂ)] at hn
  have ha : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  refine ⟨n, ?_⟩
  exact_mod_cast mul_left_cancel₀ ha hn

theorem reject_identity [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    {R : RunLayout} {S : ℕ → Setup η} {i : ℕ} (link : R.Linked S) (hi : i < R.sched.length)
    (bad : R.site1 i = .id) : ¬ R.PhaseInputs S qs i := by
  intro d
  obtain ⟨D, _, _, e, _, _, a, a2, a5⟩ := d.diagonal
  have h := small _ _ _ ((abs_nonneg _).trans (a2 RegEncoding.zero))
    ((abs_nonneg _).trans (a5 RegEncoding.zero)) total
  obtain ⟨b, hlo, hhi⟩ := half (qs := qs) (S i) (by rw [← (link.window i hi).work, link.shape.work])
  obtain ⟨n, hn⟩ := integral D (fun φ => by rw [← e, bad, LowerGateClass.evalL_id]) b
  have ha := a b
  rw [hn] at ha
  exact (not_le.mpr h) ((apart _ n hlo hhi).trans ha)

#print axioms reject_identity
end Shor.VE2.Native.RunLayout
