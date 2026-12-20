import ForShor.Extensions.VE2.Windowed.SignedDefs

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.PTPMultiply.Signed
open D4.Interpolation D4.Receipt

private theorem cast_residue (n : ℕ) (v : ℤ) :
    (residue n v : ℤ) = v % 2^n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem residue_bit (v : ℤ) (n i : ℕ) (hi : i < n) :
    (residue n v).testBit i = bits v i := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n by omega)
  let t := (2:ℤ)^k * (v / 2^n)
  have splitV : v = (residue n v : ℤ) + 2^i * (2*t) := by
    rw [cast_residue]
    calc
      v = v % 2^n + 2^n * (v / 2^n) := (Int.emod_add_mul_ediv v _).symm
      _ = _ := by unfold t; rw [hk, pow_add, pow_succ]; ring
  have divV : v / 2^i = (residue n v : ℤ) / 2^i + 2*t := by
    calc
      _ = ((residue n v : ℤ) + 2^i * (2*t)) / 2^i := congrArg (· / 2^i) splitV
      _ = _ := by rw [Int.add_mul_ediv_left _ _ (by positivity)]
  have digit : ((↑(residue n v / 2^i % 2) : ℤ)) = v / 2^i % 2 := by
    rw [Int.natCast_emod, Int.natCast_ediv, Nat.cast_pow, Nat.cast_ofNat, divV]
    omega
  have cast_bit (d : ℕ) : decide (d = 1) = decide ((d : ℤ) = 1) := by
    by_cases h : d = 1
    · subst d; rfl
    · have h' : (d : ℤ) ≠ 1 := by omega
      rw [decide_eq_false h, decide_eq_false h']
  rw [Nat.testBit_eq_decide_div_mod_eq, bits, ← digit]
  exact cast_bit _

#print axioms residue_bit

theorem repeat_sign {w : ℕ} (hw : 0 < w) {v : ℤ} (hv : Fits w v) (i : ℕ) :
    bits v (min i (w-1)) = bits v i := by
  rcases le_total i (w-1) with h | h
  · rw [min_eq_left h]
  have stable (j : ℕ) (hj : w-1 ≤ j) : v / 2^j = if v < 0 then -1 else 0 := by
    have hp : (2:ℤ)^(w-1) ≤ 2^j := pow_le_pow_right₀ (by decide) hj
    have lo : -1 ≤ v / 2^j := by
      rw [Int.le_ediv_iff_mul_le (by positivity), neg_one_mul]
      exact (neg_le_neg hp).trans hv.1
    have hi : v / 2^j < 1 := by
      rw [Int.ediv_lt_iff_lt_mul (by positivity), one_mul]
      exact hv.2.trans_le hp
    have sign : v / 2^j < 0 ↔ v < 0 := by
      rw [Int.ediv_lt_iff_lt_mul (by positivity), zero_mul]
    split <;> omega
  rw [min_eq_right h]
  unfold bits
  rw [stable _ le_rfl, stable i h]

#print axioms repeat_sign

variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
  (s y c : Reg) (f w : ℕ) (a b : ℕ → ℕ) (x : qs.Basis)

theorem signed_runs (v : Args) (hw : 0 < w) (hx : Fits w v.x) (hy : Fits w v.y)
    (h : Ready qs s y c f w a b x v) :
    Produces qs s y c f w a b x (v.right true) := by
  let d := 2*w
  have bound (u : ℤ) : residue d u < 2^d := by
    have lt : (residue d u : ℤ) < 2^d := by
      rw [cast_residue]
      exact Int.emod_lt_of_pos _ (by positivity)
    exact_mod_cast lt
  have product : residue d v.x * residue d v.y % 2^d = residue d (v.x*v.y) := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      cast_residue, cast_residue, cast_residue, ← Int.mul_emod]
  have clamp (i : ℕ) : min i (w-1) < w := by omega
  have run := accumulate_runs qs s y c f (extend w a) (extend w b) d d
    (residue d v.x) (residue d v.y) x h.work
    (fun i _ j _ => h.apart _ (clamp i) _ (clamp j))
    (fun i hi => by rw [extend, h.lhs _ (clamp i), repeat_sign hw hx, residue_bit _ _ _ hi])
    (fun i hi => by rw [extend, h.rhs _ (clamp i), repeat_sign hw hy, residue_bit _ _ _ hi])
  rw [h.zero, Nat.add_zero, h.width, Nat.mod_eq_of_lt (bound v.x),
    Nat.mod_eq_of_lt (bound v.y), product] at run
  let p := v.x*v.y
  let z := RegEncoding.writeNat y (residue d p) x
  have readBit (j : ℕ) (hj : j < d) : RegEncoding.bit (gq y.qubits j) z = bits p j := by
    exact (sf_bit_gq_writeNat y (residue d p) x j (by rw [h.width]; exact hj)
      (by rw [h.width]; exact bound p)).trans (residue_bit p d j hj)
  refine ⟨run, ?_, sf_bit_writeNat_out y (residue d p) x, readBit, ?_⟩
  · have work := h.work
    have distinct := work.layout.distinct
    rw [List.nodup_append, List.nodup_append] at distinct
    obtain ⟨⟨_, _, dsy⟩, _, dc⟩ := distinct
    refine ⟨work.layout, work.free, work.outsideCarry, ?_, ?_, ?_⟩
    · exact (sf_bit_writeNat_out y (residue d p) x f work.free.2).trans work.flag
    · exact (sf_toNat_writeNat_disj s y (residue d p) x
        (fun q hq e => dsy q hq q e rfl)).trans work.load
    · exact (sf_toNat_writeNat_disj c y (residue d p) x
        (fun q hq e => dc q (List.mem_append_right _ e) q hq rfl)).trans work.carry
  · refine Eq.trans ?_ (sval_bits (by omega : 0 < 2*w) (fits_product hw hx hy))
    unfold Leaf.sval
    congr 1
    apply List.map_congr_left
    intro j hj
    exact congrArg (fun bit : Bool => if bit then Leaf.sw (2*w) j else 0)
      (readBit j (List.mem_range.mp hj))

#print axioms signed_runs

end Shor.VE2.Native.PTPMultiply.Signed
