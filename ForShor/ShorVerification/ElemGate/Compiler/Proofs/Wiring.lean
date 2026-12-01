import ForShor.ShorVerification.ElemGate.Compiler.Proofs.Classical
import ForShor.ShorVerification.Model.Standard.Arith

/-!
# Simulation of sign extension, shifts and radix reversal
-/

namespace Shor

open RegEncoding ElemGate

section Bits

variable {Basis : Type*} [RegEncoding Basis]

/-- The top bit of a number below `2 ^ (w + 1)` says whether it reaches `2 ^ w`. -/
theorem testBit_top {n w : ℕ} (h : n < 2 ^ (w + 1)) : n.testBit w = decide (2 ^ w ≤ n) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hle : 2 ^ w ≤ n
  · have : n / 2 ^ w = 1 := Nat.div_eq_of_lt_le (by omega) (by rw [pow_succ] at h; omega)
    simp [this, hle]
  · have : n / 2 ^ w = 0 := Nat.div_eq_of_lt (by omega)
    simp [this, hle]

/-- The top qubit of a register, as a position. -/
theorem getLast?_eq_get {r : Reg} {s : ℕ} (hs : r.qubits.getLast? = some s) :
    ∃ w, ∃ h : w + 1 = r.width, r.get ⟨w, by omega⟩ = s := by
  rw [List.getLast?_eq_getElem?] at hs
  have hlt : r.qubits.length - 1 < r.qubits.length := by
    by_contra hcon
    rw [List.getElem?_eq_none (by omega)] at hs
    exact absurd hs (by simp)
  refine ⟨r.qubits.length - 1, by simp only [Reg.width]; omega, ?_⟩
  rw [List.getElem?_eq_getElem hlt] at hs
  exact Option.some.inj hs

/-- A register is negative exactly when its top qubit is set. -/
theorem extToInt_neg_iff (r : ExtReg) (b : Basis) {s : ℕ} (hs : r.active.qubits.getLast? = some s) :
    extToInt r b < 0 ↔ bit s b = true := by
  obtain ⟨w, hw, rfl⟩ := getLast?_eq_get hs
  have hlt : toNat r.active b < 2 ^ (w + 1) := by
    have : toNat r.active b < 2 ^ r.active.width := toNat_lt_ASize r.active b
    rwa [← hw] at this
  have hbit : bit (r.active.get ⟨w, by omega⟩) b = (toNat r.active b).testBit w :=
    bit_eq_testBit_toNat r.active b ⟨w, by show w < r.active.width; omega⟩
  rw [hbit, testBit_top hlt]
  have hwidth : r.width = w + 1 := hw.symm
  unfold extToInt ExtReg.toNat
  rw [hwidth]
  simp only [tcDecodeWidth]
  split
  · simp; omega
  · simp only [decide_eq_true_eq]
    constructor
    · intro; omega
    · intro
      have : ((toNat r.active b : ℕ) : ℤ) < ((2 ^ (w + 1) : ℕ) : ℤ) := by exact_mod_cast hlt
      omega

/-- An empty register is never negative. -/
theorem extToInt_nonneg_of_getLast? (r : ExtReg) (b : Basis) (hs : r.active.qubits.getLast? = none) :
    ¬ extToInt r b < 0 := by
  have hw : r.width = 0 := by
    simp only [ExtReg.width, regSize, Reg.width, List.getLast?_eq_none_iff.1 hs, List.length_nil]
  unfold extToInt
  rw [hw]
  simp [tcDecodeWidth]

/-- The sign fan-out is `signExtendBasis`. -/
theorem basisMap_signFan (r : ExtReg) (n : ℕ) (b : Basis) :
    basisMap (signFan r.active.qubits (r.newBits n).qubits) b = signExtendBasis r n b := by
  unfold signExtendBasis signFan
  cases hs : r.active.qubits.getLast? with
  | none =>
    refine eq_writeNat_of_bits _ _ _ _ (signExtendNewValue_lt r n b) (fun i => ?_) (fun _ _ => rfl)
    show bit ((r.newBits n).get i) b = _
    rw [bit_eq_testBit_toNat, signExtendNewValue, ite_eq_right (extToInt_nonneg_of_getLast? r b hs)]
  | some s =>
    have hsn : s ∉ (r.newBits n).qubits := fun h =>
      List.disjoint_left.1 (ExtReg.active_newBits_disjoint r n) (List.mem_of_getLast? hs) h
    refine eq_writeNat_of_bits _ _ _ _ (signExtendNewValue_lt r n b) (fun i => ?_) (fun q hq => ?_)
    · show bit ((r.newBits n).get i) (basisMap (fanOut s (r.newBits n).qubits) b) = _
      have hmem : (r.newBits n).get i ∈ (r.newBits n).qubits := List.get_mem _ _
      rw [bit_fanOut s _ (r.newBits n).nodup hsn, ite_eq_left hmem, bit_eq_testBit_toNat, signExtendNewValue]
      by_cases hneg : extToInt r b < 0
      · have hhi := toNat_lt_ASize (r.newBits n) b
        rw [ite_eq_left hneg, (extToInt_neg_iff r b hs).1 hneg, ASize, Nat.sub_sub, Nat.add_comm 1,
          Nat.testBit_two_pow_sub_succ hhi]
        simp [i.2]
      · have hbit : bit s b = false := by
          rw [← Bool.not_eq_true]; exact fun h => hneg ((extToInt_neg_iff r b hs).2 h)
        rw [ite_eq_right hneg, hbit]
        simp
    · show bit q (basisMap (fanOut s (r.newBits n).qubits) b) = _
      rw [bit_fanOut s _ (r.newBits n).nodup hsn, ite_eq_right hq]

/-- Where rotation by `n` takes the bit at position `i` from. -/
theorem rot_index {w n i : ℕ} (hn : n ≤ w) (hi : i < w) :
    (i + (w - 1) * n) % w = if n ≤ i then i - n else i + w - n := by
  have hA : (w - 1) * n + n = w * n := by
    rw [Nat.sub_mul, Nat.one_mul]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left n (by omega))
  split
  · rw [show i + (w - 1) * n = (i - n) + w * n by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have hC : w * (n - 1) + w = w * n := by
      rw [Nat.mul_sub_one]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right w (by omega))
    rw [show i + (w - 1) * n = (i + w - n) + w * (n - 1) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

theorem Reg.get_eq_getD (r : Reg) (i : Fin r.width) : r.get i = r.qubits.getD i 0 := by
  rw [List.getD_eq_getElem _ _ i.2]; rfl

/-- A qubit of a register reads the matching bit of its value. -/
theorem bit_getD (r : Reg) (b : Basis) (i : ℕ) (hi : i < r.width) :
    bit (r.qubits.getD i 0) b = (toNat r b).testBit i := by
  rw [← Reg.get_eq_getD r ⟨i, hi⟩]
  exact bit_eq_testBit_toNat r b ⟨i, hi⟩

theorem getD_drop (l : List ℕ) (m i : ℕ) : (l.drop m).getD i 0 = l.getD (m + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_take (l : List ℕ) {m i : ℕ} (hi : i < m) : (l.take m).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- In a duplicate-free list, position `i` lies in the first `n` entries exactly when `i < n`. -/
theorem getD_mem_take_iff {l : List ℕ} (hl : l.Nodup) {i n : ℕ} (hi : i < l.length) :
    l.getD i 0 ∈ l.take n ↔ i < n := by
  rw [List.getD_eq_getElem _ _ hi]
  constructor
  · intro h
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 h
    rw [List.getElem_take] at hjeq
    have hjn : j < n := by rw [List.length_take] at hj; omega
    have := (List.Nodup.getElem_inj_iff hl).1 hjeq
    omega
  · intro h
    exact List.mem_iff_getElem.2 ⟨i, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩

/-- The rotation circuit of `radixReverse` is `radixReverseBasis`. -/
theorem basisMap_radixReverse (r : Reg) (m : ℕ) (b : Basis) :
    basisMap (radixReverse r.qubits m) b = radixReverseBasis r m b := by
  unfold radixReverse radixReverseBasis
  by_cases hm : m ≤ regSize r
  · rw [ite_eq_left (show m ≤ r.qubits.length from hm), dite_eq_left hm]
    have hw : r.qubits.length = r.width := rfl
    have hLw : (r.take m).width = m := by simp [Reg.take, Reg.width]; exact hm
    have hRw : (r.drop m).width = r.width - m := by simp [Reg.drop, Reg.width]
    have hkL : toNat (r.take m) b < 2 ^ m := by
      have := toNat_lt_ASize (r.take m) b; rwa [ASize, regSize, hLw] at this
    have hkH : toNat (r.drop m) b < 2 ^ (r.width - m) := by
      have := toNat_lt_ASize (r.drop m) b; rwa [ASize, regSize, hRw] at this
    have hv : 2 ^ (r.width - m) * toNat (r.take m) b + toNat (r.drop m) b < ASize r := by
      have hsplit : (2 : ℕ) ^ r.width = 2 ^ (r.width - m) * 2 ^ m := by
        rw [← pow_add]; congr 1; have : m ≤ r.width := hm; omega
      rw [ASize, regSize, hsplit]
      calc _ < 2 ^ (r.width - m) * toNat (r.take m) b + 2 ^ (r.width - m) := by omega
        _ = 2 ^ (r.width - m) * (toNat (r.take m) b + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hkL
    have hidx : radixReverseIndex r m hm (toNat (splitLeft r ⟨m, hm⟩) b) (toNat (splitRight r ⟨m, hm⟩) b) =
        2 ^ (r.width - m) * toNat (r.take m) b + toNat (r.drop m) b := by
      simp only [radixReverseIndex, ASize, regSize, splitLeft, splitRight, hRw]
    show basisMap (rotateUp r.qubits (r.qubits.length - m)) b = writeNat r _ b
    rw [hidx]
    obtain ⟨hrot₁, hrot₂⟩ := bit_rotateUp r.qubits r.nodup (r.qubits.length - m) b
    refine eq_writeNat_of_bits r _ b _ hv (fun i => ?_) (fun q hq => hrot₁ q hq)
    have hi : (i : ℕ) < r.width := i.2
    have hmw : m ≤ r.width := hm
    rw [Reg.get_eq_getD r i, hrot₂ i hi, hw, rot_index (Nat.sub_le _ _) hi, Nat.testBit_two_pow_mul_add _ hkH]
    by_cases hlt : (i : ℕ) < r.width - m
    · rw [ite_eq_right (by omega), ite_eq_left hlt, ← bit_getD (r.drop m) b i (by omega)]
      show _ = bit ((r.qubits.drop m).getD i 0) b
      rw [getD_drop]
      congr 2; omega
    · rw [ite_eq_left (by omega), ite_eq_right hlt, ← bit_getD (r.take m) b _ (by omega)]
      show _ = bit ((r.qubits.take m).getD _ 0) b
      rw [getD_take _ (by omega)]
  · rw [ite_eq_right (show ¬ m ≤ r.qubits.length from hm), dite_eq_right hm]
    rfl

theorem shiftLBasis_eq_raw (r : ExtReg) (n : ℕ) (b : Basis) : shiftLBasis r n b = shiftLBasisRaw r n b := by
  have hu : r.toNat b < 2 ^ r.width := toNat_lt_ASize r.active b
  rw [shiftLBasis]
  by_cases h : FitsSignedWidth r.width ((2 : ℤ) ^ n * extToInt r b)
  · rw [dite_eq_left h, shiftLBasisRaw]
    congr 1
    exact Model.shiftLWord_fits_eq hu h
  · rw [dite_eq_right h]

theorem shiftRBasis_eq_raw (r : ExtReg) (n : ℕ) (b : Basis) : shiftRBasis r n b = shiftRBasisRaw r n b := by
  have hu : r.toNat b < 2 ^ r.width := toNat_lt_ASize r.active b
  rw [shiftRBasis]
  by_cases h : ∃ q : ℤ, extToInt r b = (2 : ℤ) ^ n * q ∧ FitsSignedWidth r.width q
  · rw [dite_eq_left h, shiftRBasisRaw]
    congr 1
    obtain ⟨hq1, hq2⟩ := Classical.choose_spec h
    exact Model.shiftRWord_fits_eq hu hq1 hq2
  · rw [dite_eq_right h]

/-- A nonempty register has a top qubit, at its last position. -/
theorem exists_top (r : Reg) (hw : 0 < r.width) :
    ∃ s w', r.qubits.getLast? = some s ∧ w' + 1 = r.width ∧ s = r.qubits.getD w' 0 := by
  cases h : r.qubits.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at h
    rw [show r.width = 0 by simp [Reg.width, h]] at hw
    omega
  | some s =>
    obtain ⟨w', hw', hget⟩ := getLast?_eq_get h
    exact ⟨s, w', rfl, hw', by rw [← hget, Reg.get_eq_getD]⟩

/-- The bits of a register after rotation by `n ≤ width`, in terms of its value before. -/
theorem bit_rotateUp_toNat (r : Reg) (n : ℕ) (b : Basis) (hn : n ≤ r.width) (x : ℕ) (hx : x < r.width) :
    bit (r.qubits.getD x 0) (basisMap (rotateUp r.qubits n) b) =
      (toNat r b).testBit (if n ≤ x then x - n else x + r.width - n) := by
  have hlen : r.qubits.length = r.width := rfl
  rw [(bit_rotateUp r.qubits r.nodup n b).2 x hx, hlen, rot_index hn hx]
  exact bit_getD r b _ (by split <;> omega)

theorem mask_lt (c : Bool) (n : ℕ) : (if c then 2 ^ n - 1 else 0) < 2 ^ n := by
  have := Nat.two_pow_pos n
  split <;> omega

theorem testBit_mask (c : Bool) {n i : ℕ} (hi : i < n) : (if c then 2 ^ n - 1 else 0).testBit i = c := by
  cases c <;> simp [Nat.testBit_two_pow_sub_one, hi]

/-- The shift circuit is `shiftLBasis`. -/
theorem basisMap_shiftL (r : ExtReg) (n : ℕ) (b : Basis) :
    basisMap (shiftL r.active.qubits n) b = shiftLBasis r n b := by
  rw [shiftLBasis_eq_raw]
  show _ = writeNat r.active (signedShiftLWord r.active.width n (toNat r.active b)) b
  have hu : toNat r.active b < 2 ^ r.active.width := toNat_lt_ASize r.active b
  have hlen : r.active.qubits.length = r.active.width := rfl
  unfold shiftL
  by_cases hn : n < r.active.width
  · rw [ite_eq_left (show n < r.active.qubits.length from hn)]
    obtain ⟨s, w', hs, hw', hsD⟩ := exists_top r.active (by omega)
    have hrot := bit_rotateUp_toNat r.active n b hn.le
    have hsn : s ∉ r.active.qubits.take n := by
      rw [hsD, getD_mem_take_iff r.active.nodup (by rw [hlen]; omega)]; omega
    have hmap : basisMap (.seq (rotateUp r.active.qubits n) (signFan r.active.qubits (r.active.qubits.take n))) b =
        basisMap (fanOut s (r.active.qubits.take n)) (basisMap (rotateUp r.active.qubits n) b) := by
      show basisMap (signFan _ _) _ = _
      unfold signFan; rw [hs]
    rw [hmap]
    refine eq_writeNat_of_bits r.active _ b _ (Model.signedShiftLWord_lt hu) (fun i => ?_) (fun q hq => ?_)
    · have hi : (i : ℕ) < r.active.width := i.2
      have hrots : bit s (basisMap (rotateUp r.active.qubits n) b) =
          (toNat r.active b).testBit (if n ≤ w' then w' - n else w' + r.active.width - n) := by
        rw [hsD]; exact hrot w' (by omega)
      rw [Reg.get_eq_getD r.active i, bit_fanOut s _ (r.active.nodup.sublist (List.take_sublist _ _)) hsn,
        hrot i hi, hrots, Model.signedShiftLWord_of_lt hn]
      have hD : toNat r.active b / 2 ^ (r.active.width - n) < 2 ^ n := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
        rwa [show n + (r.active.width - n) = r.active.width by omega]
      have hx := Nat.xor_lt_two_pow hD (mask_lt ((toNat r.active b).testBit (r.active.width - n - 1)) n)
      by_cases hin : (i : ℕ) < n
      · rw [ite_eq_left ((getD_mem_take_iff r.active.nodup (by rw [hlen]; exact hi)).2 hin),
          Model.testBit_add_mul_low hx hin, Nat.testBit_xor, Model.testBit_div_pow, testBit_mask _ hin,
          ite_eq_right (by omega), ite_eq_left (by omega : n ≤ w'),
          show (i : ℕ) + r.active.width - n = r.active.width - n + i by omega,
          show w' - n = r.active.width - n - 1 by omega]
      · have key := Model.testBit_add_mul_high (c := toNat r.active b % 2 ^ (r.active.width - n)) (j := i - n) hx
        rw [show n + ((i : ℕ) - n) = i by omega] at key
        rw [ite_eq_right (mt (getD_mem_take_iff r.active.nodup (by rw [hlen]; exact hi)).1 hin),
          ite_eq_left (by omega), key, Model.testBit_mod_pow_of_lt (by omega)]
    · rw [bit_fanOut s _ (r.active.nodup.sublist (List.take_sublist _ _)) hsn,
        ite_eq_right fun h => hq (List.mem_of_mem_take h)]
      exact (bit_rotateUp r.active.qubits r.active.nodup n b).1 q hq
  · rw [ite_eq_right (show ¬ n < r.active.qubits.length from hn), Model.signedShiftLWord_of_ge hn,
      Nat.mod_eq_of_lt hu, writeNat_toNat]
    rfl

/-- The inverse shift circuit is `shiftRBasis`. -/
theorem basisMap_shiftR (r : ExtReg) (n : ℕ) (b : Basis) :
    basisMap (shiftR r.active.qubits n) b = shiftRBasis r n b := by
  rw [shiftRBasis_eq_raw]
  show _ = writeNat r.active (signedShiftRWord r.active.width n (toNat r.active b)) b
  have hu : toNat r.active b < 2 ^ r.active.width := toNat_lt_ASize r.active b
  have hlen : r.active.qubits.length = r.active.width := rfl
  unfold shiftR
  by_cases hn : n < r.active.width
  · rw [ite_eq_left (show n < r.active.qubits.length from hn)]
    obtain ⟨s, w', hs, hw', hsD⟩ := exists_top r.active (by omega)
    have hsn : s ∉ r.active.qubits.take n := by
      rw [hsD, getD_mem_take_iff r.active.nodup (by rw [hlen]; omega)]; omega
    have hmap : basisMap (.seq (signFan r.active.qubits (r.active.qubits.take n))
        (rotateUp r.active.qubits (r.active.qubits.length - n))) b =
        basisMap (rotateUp r.active.qubits (r.active.width - n)) (basisMap (fanOut s (r.active.qubits.take n)) b) := by
      show basisMap (rotateUp _ _) (basisMap (signFan _ _) _) = _
      unfold signFan; rw [hs]; rfl
    rw [hmap]
    obtain ⟨hrot₁, hrot₂⟩ := bit_rotateUp r.active.qubits r.active.nodup (r.active.width - n)
      (basisMap (fanOut s (r.active.qubits.take n)) b)
    have hfan : ∀ x, x < r.active.width → bit (r.active.qubits.getD x 0) (basisMap (fanOut s (r.active.qubits.take n)) b) =
        if x < n then xor ((toNat r.active b).testBit x) ((toNat r.active b).testBit w')
        else (toNat r.active b).testBit x := by
      intro x hx
      rw [bit_fanOut s _ (r.active.nodup.sublist (List.take_sublist _ _)) hsn, hsD, bit_getD r.active b x hx,
        bit_getD r.active b w' (by omega)]
      by_cases hxn : x < n
      · rw [ite_eq_left ((getD_mem_take_iff r.active.nodup (by rw [hlen]; exact hx)).2 hxn), ite_eq_left hxn]
      · rw [ite_eq_right (mt (getD_mem_take_iff r.active.nodup (by rw [hlen]; exact hx)).1 hxn), ite_eq_right hxn]
    refine eq_writeNat_of_bits r.active _ b _ (Model.signedShiftRWord_lt hu) (fun i => ?_) (fun q hq => ?_)
    · have hi : (i : ℕ) < r.active.width := i.2
      rw [Reg.get_eq_getD r.active i, hrot₂ i hi, hlen, rot_index (Nat.sub_le _ _) hi, Model.signedShiftRWord_of_lt hn]
      have hK : toNat r.active b / 2 ^ n < 2 ^ (r.active.width - n) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
        rwa [show r.active.width - n + n = r.active.width by omega]
      by_cases hlt : (i : ℕ) < r.active.width - n
      · rw [ite_eq_right (by omega), hfan _ (by omega), ite_eq_right (by omega),
          Model.testBit_add_mul_low hK hlt, Model.testBit_div_pow]
        congr 1; omega
      · have key := Model.testBit_add_mul_high
          (c := (toNat r.active b % 2 ^ n) ^^^ (if (toNat r.active b).testBit (r.active.width - 1) then 2 ^ n - 1 else 0))
          (j := i - (r.active.width - n)) hK
        rw [show r.active.width - n + ((i : ℕ) - (r.active.width - n)) = i by omega] at key
        rw [ite_eq_left (by omega), hfan _ (by omega), ite_eq_left (by omega), key, Nat.testBit_xor,
          Model.testBit_mod_pow_of_lt (by omega), testBit_mask _ (by omega),
          show w' = r.active.width - 1 by omega]
    · rw [hrot₁ q hq, bit_fanOut s _ (r.active.nodup.sublist (List.take_sublist _ _)) hsn,
        ite_eq_right fun h => hq (List.mem_of_mem_take h)]
  · rw [ite_eq_right (show ¬ n < r.active.qubits.length from hn), Model.signedShiftRWord_of_ge hn,
      Nat.mod_eq_of_lt hu, writeNat_toNat]
    rfl

end Bits

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [ElemGateClass qs]
variable {pool : Reg}

namespace Simulates

/-- A gate whose circuit permutes the basis is simulated when that circuit's basis map is the gate's. -/
theorem of_classical {g : LowGate} (f f' : qs.Basis → qs.Basis)
    (hL : ∀ b, LowerGateClass.evalL g (qs.ket b) = qs.ket (f b))
    (hc : g.circuit.Classical) (hmap : ∀ b : qs.Basis, g.circuit.basisMap b = f b)
    (hinv : ∀ b, f (f' b) = b)
    (hf : ∀ b, ∀ p ∈ pool.qubits, bit p (f b) = bit p b)
    (hf' : ∀ b, ∀ p ∈ pool.qubits, bit p (f' b) = bit p b) : Simulates qs pool g :=
  of_perm f f' hL (fun b _ => by rw [evalE_ket_of_classical _ hc, hmap]) hinv hf hf'

/-- A gate whose circuit permutes the basis and avoids the pool is simulated when the circuit's basis
map is the gate's; the reversed circuit supplies the inverse. -/
theorem of_wiring {g : LowGate} (f : qs.Basis → qs.Basis)
    (hL : ∀ b, LowerGateClass.evalL g (qs.ket b) = qs.ket (f b))
    (hc : g.circuit.Classical) (hmap : ∀ b : qs.Basis, g.circuit.basisMap b = f b)
    (hq : ∀ p ∈ pool.qubits, p ∉ g.circuit.qubits) : Simulates qs pool g :=
  of_classical f (basisMap (rev g.circuit)) hL hc hmap
    (fun b => by rw [← hmap, basisMap_rev _ hc])
    (fun b p hp => by rw [← hmap, bit_basisMap_of_not_mem _ hc b p (hq p hp)])
    (fun b p hp => bit_basisMap_of_not_mem _ (classical_rev _ hc) b p fun h => hq p hp (mem_qubits_rev _ p h))

theorem signExtend (r : ExtReg) (n : ℕ) (hdisj : ∀ p ∈ pool.qubits, p ∉ (LowGate.signExtend r n).support) :
    Simulates qs pool (.signExtend r n) := by
  have hout : ∀ (b : qs.Basis), ∀ p ∈ pool.qubits, bit p (signExtendBasis r n b) = bit p b := fun b p hp =>
    PTP.bit_signExtendBasis_out r n b fun h => hdisj p hp (List.mem_append_right _ h)
  exact of_classical (signExtendBasis r n) (signExtendBasis r n) (LowerGateClass.evalL_signExtend_ket_total r n)
    (classical_signFan _ _) (basisMap_signFan r n) (signExtendBasis_involutive r n) hout hout

theorem signDealloc (r : ExtReg) (n : ℕ) (hdisj : ∀ p ∈ pool.qubits, p ∉ (LowGate.signDealloc r n).support) :
    Simulates qs pool (.signDealloc r n) := by
  have hout : ∀ (b : qs.Basis), ∀ p ∈ pool.qubits, bit p (signExtendBasis r n b) = bit p b := fun b p hp =>
    PTP.bit_signExtendBasis_out r n b fun h => hdisj p hp (List.mem_append_right _ h)
  exact of_classical (signExtendBasis r n) (signExtendBasis r n) (LowerGateClass.evalL_signDealloc_ket_total r n)
    (classical_signFan _ _) (basisMap_signFan r n) (signExtendBasis_involutive r n) hout hout

theorem ShiftL (r : ExtReg) (n : ℕ) (hdisj : ∀ p ∈ pool.qubits, p ∉ (LowGate.ShiftL r n).support) :
    Simulates qs pool (.ShiftL r n) := by
  refine of_wiring (shiftLBasis r n) (LowerGateClass.evalL_shiftL_ket_total r n) ?_
    (basisMap_shiftL r n) fun p hp h => hdisj p hp ?_
  · show (shiftL r.active.qubits n).Classical
    unfold shiftL; split
    · exact ⟨classical_rotateUp _ _, classical_signFan _ _⟩
    · trivial
  · have h' : p ∈ (shiftL r.active.qubits n).qubits := h
    unfold shiftL at h'; split at h'
    · rcases List.mem_append.1 h' with h' | h'
      · exact mem_qubits_rotateUp _ _ _ h'
      · rcases mem_qubits_signFan _ _ _ h' with h' | h'
        · exact h'
        · exact List.mem_of_mem_take h'
    · exact absurd h' (by simp [qubits])

theorem ShiftR (r : ExtReg) (n : ℕ) (hdisj : ∀ p ∈ pool.qubits, p ∉ (LowGate.ShiftR r n).support) :
    Simulates qs pool (.ShiftR r n) := by
  refine of_wiring (shiftRBasis r n) (LowerGateClass.evalL_shiftR_ket_total r n) ?_
    (basisMap_shiftR r n) fun p hp h => hdisj p hp ?_
  · show (shiftR r.active.qubits n).Classical
    unfold shiftR; split
    · exact ⟨classical_signFan _ _, classical_rotateUp _ _⟩
    · trivial
  · have h' : p ∈ (shiftR r.active.qubits n).qubits := h
    unfold shiftR at h'; split at h'
    · rcases List.mem_append.1 h' with h' | h'
      · rcases mem_qubits_signFan _ _ _ h' with h' | h'
        · exact h'
        · exact List.mem_of_mem_take h'
      · exact mem_qubits_rotateUp _ _ _ h'
    · exact absurd h' (by simp [qubits])

theorem RadixReverse (r : Reg) (m : ℕ) (hdisj : ∀ p ∈ pool.qubits, p ∉ (LowGate.RadixReverse r m).support) :
    Simulates qs pool (.RadixReverse r m) := by
  refine of_wiring (radixReverseBasis r m) (LowerGateClass.evalL_radixReverse_ket_total r m) ?_
    (basisMap_radixReverse r m) fun p hp h => hdisj p hp ?_
  · show (radixReverse r.qubits m).Classical
    unfold radixReverse; split
    · exact classical_rotateUp _ _
    · trivial
  · have h' : p ∈ (radixReverse r.qubits m).qubits := h
    unfold radixReverse at h'; split at h'
    · exact mem_qubits_rotateUp _ _ _ h'
    · exact absurd h' (by simp [qubits])

end Simulates
end Shor
