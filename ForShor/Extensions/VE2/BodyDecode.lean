import ForShor.Extensions.VE2.BodyGeometry

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.NativeBody

open BasisTrace Borrowed Leaf
open scoped Classical

variable {B : Type*} [RegEncoding B]

theorem read_masked (bs : List Bool) (n : ℕ) (m : Bool)
    (hb : ∀ j : Fin bs.length, bs.get j = (n.testBit j.val ^^ m)) :
    HeapSweep.value bs = if m then 2 ^ bs.length - 1 - n % 2 ^ bs.length
      else n % 2 ^ bs.length := by
  induction bs generalizing n with
  | nil => simp [HeapSweep.value, Nat.mod_one]
  | cons b bs ih =>
    have head : b = (n.testBit 0 ^^ m) := hb ⟨0, Nat.zero_lt_succ _⟩
    have tail : ∀ j : Fin bs.length, bs.get j = ((n / 2).testBit j.val ^^ m) := by
      intro j
      have h := hb ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      change bs.get j = (n.testBit (j.val + 1) ^^ m) at h
      rw [Nat.testBit_succ] at h
      exact h
    have low : (n.testBit 0).toNat = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.testBit_zero, h]
    have split : (n.testBit 0).toNat + 2 * (n / 2) = n := by
      rw [low, Nat.mod_add_div]
    have residue := HeapSweep.low_bit_mod (n.testBit 0) (n / 2) bs.length
    rw [split] at residue
    have bound := Nat.mod_lt (n / 2) (show 0 < 2 ^ bs.length from Nat.pow_pos (by decide))
    have fold : HeapSweep.value (b :: bs) = b.toNat + 2 * HeapSweep.value bs := rfl
    rw [fold, head, ih (n / 2) tail, List.length_cons, residue]
    cases m <;> cases n.testBit 0 <;> simp [Nat.pow_succ] <;> omega

private theorem masked_slice (q : ℕ → ℕ) (i Y : ℕ) (x : ℕ → Bool) (m : Bool) (s u : B)
    (hi : i < 77) (hs : Reads q x Y s) (hm : Masked q i m s u) (d : ℕ) (hd : d < 32) :
    RegEncoding.bit (q (108 + i - d)) u = ((PhaseRows.kept Y i).testBit d ^^ m) := by
  have hit : Hit q i (q (108 + i - d)) := Or.inl ⟨d, hd, rfl⟩
  rw [hm _, if_pos hit, show 108 + i - d = 77 + (31 + i - d) by omega,
    hs.heap (31 + i - d) (by omega)]
  change (Y.testBit (116 - (31 + i - d)) ^^ m) =
    ((Y % 2 ^ (117 - i) / 2 ^ (117 - i - 32)).testBit d ^^ m)
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  have cut (k : ℕ) (hk : k = 116 - (31 + i - d)) :
      Y.testBit (116 - (31 + i - d)) = (Y % 2 ^ (117 - i)).testBit k := by
    have lt : k < 117 - i := by omega
    simp only [Nat.testBit_mod_two_pow, lt, decide_true, Bool.true_and, ← hk]
  apply congrArg (fun t : Bool => t ^^ m)
  apply cut
  omega

-- The zero extension participates in the same complement as the two heap bits.
private theorem read_high (n : ℕ) (m a b c : Bool) (hn : n < 2 ^ 32)
    (ha : a = (n.testBit 30 ^^ m)) (hb : b = (n.testBit 31 ^^ m))
    (hc : c = (false ^^ m)) :
    a.toNat + 2 * b.toNat + 4 * c.toNat =
      if m then 7 - n / 2 ^ 30 else n / 2 ^ 30 := by
  have top : n.testBit 32 = false := by
    have h := Nat.testBit_mod_two_pow n 32 32
    rw [Nat.mod_eq_of_lt hn] at h
    simpa using h
  have bits : ∀ j : Fin [a, b, c].length,
      [a, b, c].get j = ((n / 2 ^ 30).testBit j.val ^^ m) := by
    rintro ⟨j, hj⟩
    change j < 3 at hj
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    have index : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases index with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc.trans (congrArg (fun t => t ^^ m) top.symm)
  have h := read_masked [a, b, c] (n / 2 ^ 30) m bits
  have fold : HeapSweep.value [a, b, c] = a.toNat + 2 * b.toNat + 4 * c.toNat := by
    change a.toNat + 2 * (b.toNat + 2 * (c.toNat + 2 * 0)) = _
    ring
  rw [fold, show [a, b, c].length = 3 from rfl,
    Nat.mod_eq_of_lt (show n / 2 ^ 30 < 2 ^ 3 by omega)] at h
  exact h

theorem decode (q : ℕ → ℕ) (i Y L : ℕ) (x : ℕ → Bool) (m : Bool) (s u : B)
    (hq : Distinct q) (hi : i < 77) (hs : Reads q x Y s) (hl : Low q s L)
    (hm : Masked q i m s u) :
    let p := PhaseJoint.operand Y i m
    Low q u L ∧ Clear q u ∧ RegEncoding.bit (q (109+i)) u = p.2 ∧
      RippleLaw.word RippleLaw.Cell.a (cells q i) u +
        2 ^ 30 * digit (RippleLaw.high q i) u = p.1 := by
  have unchanged (j : ℕ) (hlo : 197 ≤ j) (hhi : j < 258) (hne : j ≠ 227) :
      RegEncoding.bit (q j) u = RegEncoding.bit (q j) s := by
    rw [hm _]
    apply if_neg
    rintro (⟨d, hd, e⟩ | e | e)
    · have := hq j hhi (108 + i - d) (by omega) e
      omega
    · exact hne (hq j hhi 227 (by decide) e)
    · have := hq j hhi (109 + i) (by omega) e
      omega
  dsimp only
  refine ⟨⟨hl.bound, ?_⟩, ?_, ?_, ?_⟩
  · intro d hd
    rw [unchanged (226 - d) (by omega) (by omega) (by omega), hl.bits d hd]
  · intro d hd
    rw [unchanged (228 + d) (by omega) (by omega) (by omega), hs.clear d hd]
  · have hit : Hit q i (q (109 + i)) := Or.inr (Or.inr rfl)
    rw [hm _, if_pos hit, show 109 + i = 77 + (32 + i) by omega,
      hs.heap (32 + i) (by omega), show 116 - (32 + i) = 117 - i - 32 - 1 by omega]
    cases m <;> simp [PhaseJoint.operand, PhaseRows.guardBit]
  · have slice := masked_slice q i Y x m s u hi hs hm
    have bound := (PhaseRows.guard_units Y i hi).2.1
    have lo : RippleLaw.word RippleLaw.Cell.a (cells q i) u =
        if m then 2 ^ 30 - 1 - PhaseRows.kept Y i % 2 ^ 30
        else PhaseRows.kept Y i % 2 ^ 30 := by
      rw [(geometry q i hq hi).2.2, RippleLaw.word]
      let bs := ((List.range 30).map (RippleLaw.port q i)).map fun t => RegEncoding.bit t.a u
      have len : bs.length = 30 := by simp [bs]
      have bits : ∀ j : Fin bs.length, bs.get j = ((PhaseRows.kept Y i).testBit j.val ^^ m) := by
        intro j
        have hj : j.val < 30 := lt_of_lt_of_eq j.isLt len
        simp only [bs, List.get_eq_getElem, List.getElem_map, List.getElem_range]
        exact slice j.val (by omega)
      simpa only [len] using read_masked bs (PhaseRows.kept Y i) m bits
    have high : digit (RippleLaw.high q i) u =
        if m then 7 - PhaseRows.kept Y i / 2 ^ 30 else PhaseRows.kept Y i / 2 ^ 30 := by
      refine read_high (PhaseRows.kept Y i) m (RegEncoding.bit (q (78 + i)) u)
        (RegEncoding.bit (q (77 + i)) u) (RegEncoding.bit (q 227) u) bound ?_ ?_ ?_
      · simpa only [show 108 + i - 30 = 78 + i by omega] using slice 30 (by decide)
      · simpa only [show 108 + i - 31 = 77 + i by omega] using slice 31 (by decide)
      · have hit : Hit q i (q 227) := Or.inr (Or.inl rfl)
        rw [hm _, if_pos hit, hs.extension]
    rw [lo, high]
    cases m <;> simp only [PhaseJoint.operand, Bool.false_eq_true, if_false, if_true] <;> omega

end Shor.VE2.Native.NativeBody
