import ForShor.Extensions.VE2.D4TreeData

namespace Shor.VE2.Native.RunLayout
open D4 D4.Interpolation Leaf

private def args1 (v : ℕ × ℕ × ℕ) : Args := ⟨v.2.1, v.1, v.2.2⟩
private def args2 (v : ℕ × ℕ) : Args := ⟨v.1, 0, v.2⟩
private def args5 (v : ℕ × ℕ × ℕ) : Args := ⟨v.1, v.2.1, v.2.2⟩

set_option exponentiation.threshold 2106 in
private theorem inputFits {B : Type} [RegEncoding B] (b : B) (r : Reg)
    (h : r.width ≤ 2106) : Fits 2107 (RegEncoding.toNat r b) := by
  refine ⟨le_trans (neg_nonpos.mpr (by positivity)) (by positivity), ?_⟩
  have hlt : RegEncoding.toNat r b < 2^2106 :=
    lt_of_lt_of_le (RegEncoding.toNat_lt_ASize r b) (Nat.pow_le_pow_right (by decide) h)
  change (RegEncoding.toNat r b : ℤ) < (2:ℤ)^2106
  exact_mod_cast hlt

private theorem reversed (r : Reg) : (GradQFT.revReg r).width = r.width := by
  simp only [GradQFT.revReg, Reg.width, List.length_reverse]

section
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

-- The records are the actual `recI` constants in depth-first order. Definitional
-- equality suffices here, including the filter, multiplicities and every field.
theorem ledger1 : ((Tree.rows true 3 tree1 args1).map Row.r).Perm
    (occurrences (selected31Records.filter fun r => r.role = 1)) := List.Perm.refl _

theorem ledger2 : ((Tree.rows false 3 tree2 args2).map Row.r).Perm
    (occurrences (selected31Records.filter fun r => r.role = 2)) := List.Perm.refl _

theorem ledger5 : ((Tree.rows true 3 tree5 args5).map Row.r).Perm
    (occurrences (selected31Records.filter fun r => r.role = 5)) := List.Perm.refl _

end

variable {η : ℝ}

/-- Only the classical fixture and the two active widths are needed. This
can be used before choosing the three reference gates in a `Setup`. -/
def selectedArithmetic (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis]
    (hn : s.w.env.N = ifN) (hd : s.w.env.data.active.width = 2048)
    (hw : s.w.env.work.active.width = 2106) : SiteArithmetic s qs := by
  have ha : s.w.L1.width ≤ 2106 := by rw [s.w.L1_width, regSize, hd]; decide
  have he : s.w.L5.width ≤ 2106 := by rw [s.w.L5_width, regSize, hd]; decide
  have hr : s.workR.width ≤ 2106 := by rw [Setup.workR, reversed]; exact hw.le
  have hc : (s.w.env.data.grow 1).active.width ≤ 2106 := by
    change (s.w.env.data.active.qubits ++ (s.w.env.data.reserve.qubits.take 1)).length ≤ 2106
    change s.w.env.data.active.qubits.length = 2048 at hd
    rw [List.length_append, List.length_take, hd]
    omega
  refine ⟨⟨Tree.rows true 3 tree1 args1, ledger1, ?_⟩,
          ⟨Tree.rows false 3 tree2 args2, ledger2, ?_⟩,
          ⟨Tree.rows true 3 tree5 args5, ledger5, ?_⟩⟩
  · intro b
    have h : (args1 (read1 s b)).inRange 2107 :=
      ⟨inputFits b _ (hd.le.trans (by decide)), inputFits b _ ha, inputFits b _ hr⟩
    obtain ⟨k,hk⟩ := Tree.identity 3 tree1 args1 (read1 s b) checked1 h
    refine ⟨k,hk.trans ?_⟩
    simp only [ptpTurn, hn, Args.prod, args1, read1, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
    ring
  · intro b
    have hcr : s.dcR.width ≤ 2106 := by rw [Setup.dcR, reversed]; exact hc
    have h : (args2 (read2 s b)).inRange 2107 :=
      ⟨inputFits b _ hw.le, by change Fits 2107 0; unfold Fits; decide +kernel, inputFits b _ hcr⟩
    obtain ⟨k,hk⟩ := Tree.identity 3 tree2 args2 (read2 s b) checked2 h
    refine ⟨k,hk.trans ?_⟩
    simp only [ppTurn, hn, regSize, hd, hw, Args.prod, args2, read2, Bool.false_eq_true,
      ↓reduceIte, Int.cast_mul, Int.cast_natCast, show 2106 + 2048 + 1 = 4155 by decide, mul_assoc]
  · intro b
    have h : (args5 (read5 s b)).inRange 2107 :=
      ⟨inputFits b _ hc, inputFits b _ he, inputFits b _ hr⟩
    obtain ⟨k,hk⟩ := Tree.identity 3 tree5 args5 (read5 s b) checked5 h
    refine ⟨k,hk.trans ?_⟩
    simp only [ptpTurn, hn, Args.prod, args5, read5, ↓reduceIte, Int.cast_mul, Int.cast_natCast,
      mul_assoc]

def Linked.selectedArithmetic {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}
    (h : R.Linked S) (hi : i < R.sched.length) (qs : QSemantics) [RegEncoding qs.Basis] :
    SiteArithmetic (S i) qs :=
  RunLayout.selectedArithmetic (S i) qs ((h.window i hi).modulus.symm.trans h.shape.N)
    (by rw [← (h.window i hi).data, h.shape.data])
    (by rw [← (h.window i hi).work, h.shape.work])

#print axioms selectedArithmetic
#print axioms Linked.selectedArithmetic
end Shor.VE2.Native.RunLayout
