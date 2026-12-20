import ForShor.Extensions.VE2.Windowed.SignedProduct

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.PTPMultiply.Signed
open D4.Interpolation D4.Receipt

variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
  (s y c : Reg) (f w : ℕ) (a b : ℕ → ℕ) (x : qs.Basis)

set_option exponentiation.threshold 2106
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open D4 Leaf in
theorem selected {η : ℝ} (S : Setup η) (first : Bool)
    (v := (if first then u1 (RunLayout.read1 S x) else u5 (RunLayout.read5 S x)).atForm
      triple7 triple7_3)
    (he : v = (if first then u1 (RunLayout.read1 S x) else u5 (RunLayout.read5 S x)).atForm
      triple7 triple7_3)
    (hd : S.w.env.data.active.width = 2048)
    (h : Ready qs s y c f 327 a b x v)
    (hp : ∀ j < 654, gq y.qubits j = GeneralLeaf.zWire 654 j) :
    Produces qs s y c f 327 a b x (v.right true) ∧
    ∀ j < 654, RegEncoding.bit (GeneralLeaf.zWire 654 j)
      (RegEncoding.writeNat y (residue 654 (v.right true)) x) = bits (v.right true) j := by
  have room : triple7.Room 2107 := by unfold Shape.Room; decide +kernel
  have safe : triple7.Safe triple7_3.form := by unfold Shape.Safe; decide +kernel
  have input (r : Reg) (hr : r.width ≤ 2106) : Fits 2107 (RegEncoding.toNat r x) := by
    refine ⟨le_trans (neg_nonpos.mpr (by positivity)) (by positivity), ?_⟩
    have lt : RegEncoding.toNat r x < 2^2106 :=
      lt_of_lt_of_le (RegEncoding.toNat_lt_ASize r x) (Nat.pow_le_pow_right (by decide) hr)
    change (RegEncoding.toNat r x : ℤ) < (2:ℤ)^2106
    exact_mod_cast lt
  have fit : Fits 327 v.x ∧ Fits 327 v.y := by
    rw [he]
    split
    · have hl : S.w.L1.width ≤ 2106 := by rw [S.w.L1_width, regSize, hd]; decide
      exact ⟨Shape.fits room safe (input S.w.env.data.active (hd.le.trans (by decide))),
        Shape.fits room safe (input S.w.L1 hl)⟩
    · have hl : S.w.L5.width ≤ 2106 := by rw [S.w.L5_width, regSize, hd]; decide
      have hg : (S.w.env.data.grow 1).active.width ≤ 2106 := by
        change (S.w.env.data.active.qubits ++ (S.w.env.data.reserve.qubits.take 1)).length ≤ 2106
        change S.w.env.data.active.qubits.length = 2048 at hd
        rw [List.length_append, List.length_take, hd]
        omega
      exact ⟨Shape.fits room safe (input (S.w.env.data.grow 1).active hg),
        Shape.fits room safe (input S.w.L5 hl)⟩
  have run := signed_runs qs s y c f 327 a b x v (by decide) fit.1 fit.2 h
  refine ⟨run, ?_⟩
  intro j hj
  rw [← hp j hj]
  exact run.2.2.2.1 j hj

open Example in
theorem negative_witness :
    let t : Model.qs.Basis := fun q => decide (12 ≤ q ∧ q ≤ 14 ∨ q = 16)
    Ready Model.qs scratch target carries 11 2 lhsWire rhsWire t ⟨-1,1,0⟩ ∧
    Produces Model.qs scratch target carries 11 2 lhsWire rhsWire t (-1) := by
  intro t
  have h : Ready Model.qs scratch target carries 11 2 lhsWire rhsWire t ⟨-1,1,0⟩ := by
    refine ⟨⟨⟨rfl, by decide, rfl, by decide⟩, ?_, by decide, rfl, rfl, rfl⟩,
      rfl, rfl, ?_, ?_, ?_⟩
    · unfold EncodeY.Free
      decide
    · intro i hi j hj
      have li : i = 0 ∨ i = 1 := by omega
      have rj : j = 0 ∨ j = 1 := by omega
      unfold Separated EncodeY.Free
      rcases li with rfl | rfl <;> rcases rj with rfl | rfl <;> decide
    · intro i hi
      have li : i = 0 ∨ i = 1 := by omega
      rcases li with rfl | rfl <;> rfl
    · intro j hj
      have rj : j = 0 ∨ j = 1 := by omega
      rcases rj with rfl | rfl <;> rfl
  exact ⟨h, signed_runs Model.qs scratch target carries 11 2 lhsWire rhsWire t
    ⟨-1,1,0⟩ (by decide) (by unfold Fits; decide) (by unfold Fits; decide) h⟩

#print axioms selected
#print axioms negative_witness

end Shor.VE2.Native.PTPMultiply.Signed
