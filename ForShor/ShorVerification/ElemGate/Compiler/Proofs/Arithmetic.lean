import ForShor.ShorVerification.ElemGate.Compiler.Proofs.Wiring
import ForShor.ShorVerification.ElemGate.Compiler.Proofs.Compiles

/-!
# Compilation of negation and scaled addition by a correct design
-/

namespace Shor

open RegEncoding ElemGate

section Bits

variable {Basis : Type*} [RegEncoding Basis]

/-- A register whose qubits are all unset reads zero. -/
theorem toNat_eq_zero_of_bits (r : Reg) (b : Basis) (h : ∀ q ∈ r.qubits, bit q b = false) : toNat r b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < r.width
  · rw [← bit_getD r b i hi]
    exact h _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)
  · exact Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le (toNat_lt_ASize r b) (Nat.pow_le_pow_right (by norm_num) (by simpa [regSize] using hi)))

/-- Every part of a clean register is clean. -/
theorem toNat_eq_zero_of_subset {pool r : Reg} (b : Basis) (hb : toNat pool b = 0)
    (hsub : ∀ q ∈ r.qubits, q ∈ pool.qubits) : toNat r b = 0 :=
  toNat_eq_zero_of_bits r b fun q hq => bit_of_toNat_zero_of_mem pool b hb (hsub q hq)

theorem neg_neg_mod {u N : ℕ} (hu : u < N) : (N - (N - u) % N) % N = u := by
  rcases Nat.eq_zero_or_pos u with rfl | hpos
  · simp
  · rw [Nat.mod_eq_of_lt (by omega : N - u < N), Nat.sub_sub_self hu.le, Nat.mod_eq_of_lt hu]

/-- Negation writes `2 ^ w - u` reduced mod `2 ^ w`. -/
theorem negateBasis_eq (r : ExtReg) (b : Basis) :
    negateBasis r b = writeNat r.active ((2 ^ regSize r.active - toNat r.active b) % 2 ^ regSize r.active) b := by
  have hu : toNat r.active b < 2 ^ regSize r.active := toNat_lt_ASize r.active b
  unfold negateBasis
  congr 1
  show tcModWidth (regSize r.active) (-tcDecodeWidth (regSize r.active) (toNat r.active b)) = _
  rw [← Model.tcModWidth_natCast]
  apply Model.tcModWidth_modEq
  refine (Model.tcDecodeWidth_modEq _ _).neg.trans ?_
  rw [Int.modEq_iff_dvd]
  push_cast [Nat.cast_sub hu.le]
  ring_nf
  exact dvd_rfl

theorem negateBasis_involutive (r : ExtReg) (b : Basis) : negateBasis r (negateBasis r b) = b := by
  have hu : toNat r.active b < 2 ^ regSize r.active := toNat_lt_ASize r.active b
  have hv : (2 ^ regSize r.active - toNat r.active b) % 2 ^ regSize r.active < ASize r.active :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [negateBasis_eq r (negateBasis r b), negateBasis_eq r b, toNat_writeNat_of_lt _ _ _ hv,
    writeNat_overwrite_same_reg, neg_neg_mod hu, writeNat_toNat]

/-! ### Scaled addition -/

theorem activeDisjoint_iff (dst src : ExtReg) :
    dst.active.qubits.all (fun q => !src.active.qubits.contains q) = true ↔ ExtReg.ActiveDisjoint dst src := by
  simp [ExtReg.ActiveDisjoint, Disjoint, List.disjoint_left, List.all_eq_true]

/-- The value scaled addition writes, in terms of the low part `L` of the target, its high part `A` and the
result `R` of adding to the high part. -/
theorem addScaled_value {W sh w' L A R : ℕ} {c σ : ℤ} (hW : sh + w' = W) (hL : L < 2 ^ sh) (hR : R < 2 ^ w')
    (h : Int.ModEq (2 ^ w') (R : ℤ) (A + σ * c)) :
    tcModWidth W (tcDecodeWidth W (L + 2 ^ sh * A) + σ * 2 ^ sh * c) = L + 2 ^ sh * R := by
  have hu : L + 2 ^ sh * R < 2 ^ W := by
    rw [← hW, pow_add]
    calc L + 2 ^ sh * R < 2 ^ sh + 2 ^ sh * R := by omega
      _ = 2 ^ sh * (R + 1) := by ring
      _ ≤ 2 ^ sh * 2 ^ w' := Nat.mul_le_mul_left _ hR
  refine Model.tcModWidth_eq_self hu (((Model.tcDecodeWidth_modEq W _).add_right _).trans ?_)
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h
  rw [Int.modEq_iff_dvd]
  refine ⟨-k, ?_⟩
  push_cast
  rw [← hW, pow_add]
  linear_combination (-(2 : ℤ) ^ sh) * hk

/-- The bit a sign fan-out copies: the top qubit of `l`, or `false` for an empty `l`. -/
def topBit (l : List ℕ) (b : Basis) : Bool :=
  match l.getLast? with
  | some s => bit s b
  | none => false

theorem topBit_congr (l : List ℕ) {b b' : Basis} (h : ∀ q ∈ l, bit q b = bit q b') : topBit l b = topBit l b' := by
  unfold topBit
  cases hs : l.getLast? with
  | none => rfl
  | some s => exact h s (List.mem_of_getLast? hs)

theorem bit_signFan (l ts : List ℕ) (hts : ts.Nodup) (hl : ∀ s ∈ l, s ∉ ts) (b : Basis) (q : ℕ) :
    bit q (basisMap (signFan l ts) b) = if q ∈ ts then xor (bit q b) (topBit l b) else bit q b := by
  unfold signFan topBit
  cases hs : l.getLast? with
  | none => show bit q b = _; simp
  | some s => exact bit_fanOut s ts hts (hl s (List.mem_of_getLast? hs)) b q

/-- A register all of whose qubits hold the bit `c`. -/
theorem toNat_of_const_bits (r : Reg) (b : Basis) (c : Bool) (h : ∀ q ∈ r.qubits, bit q b = c) :
    toNat r b = if c then 2 ^ r.width - 1 else 0 := by
  have hlt : toNat r b < 2 ^ r.width := toNat_lt_ASize r b
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < r.width
  · rw [← bit_getD r b i hi, h _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _), testBit_mask c hi]
  · have h1 : (toNat r b).testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : (if c then 2 ^ r.width - 1 else 0 : ℕ).testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (mask_lt c r.width) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h1, h2]

/-- The signed value of a register is its unsigned value, less `2 ^ width` when the top qubit is set. -/
theorem extToInt_eq_topBit (r : ExtReg) (b : Basis) :
    extToInt r b = (toNat r.active b : ℤ) - (if topBit r.active.qubits b then 2 ^ r.active.width else 0 : ℕ) := by
  unfold topBit
  cases hs : r.active.qubits.getLast? with
  | none =>
    have hw : r.width = 0 := by
      simp only [ExtReg.width, regSize, Reg.width, List.getLast?_eq_none_iff.1 hs, List.length_nil]
    have hlt : toNat r.active b < 2 ^ r.width := toNat_lt_ASize r.active b
    rw [hw] at hlt
    have h0 : toNat r.active b = 0 := by simpa using hlt
    unfold extToInt ExtReg.toNat
    rw [hw]
    simp [tcDecodeWidth, h0]
  | some s =>
    have hneg := extToInt_neg_iff r b hs
    obtain ⟨w, hw, -⟩ := getLast?_eq_get hs
    have hlt : toNat r.active b < 2 ^ (w + 1) := by
      have : toNat r.active b < 2 ^ r.active.width := toNat_lt_ASize r.active b
      rwa [← hw] at this
    have hwidth : r.width = w + 1 := hw.symm
    simp only
    unfold extToInt ExtReg.toNat at hneg ⊢
    rw [hwidth] at hneg ⊢
    rw [← hw]
    simp only [tcDecodeWidth] at hneg ⊢
    have hlt' : ((toNat r.active b : ℕ) : ℤ) < ((2 ^ (w + 1) : ℕ) : ℤ) := by exact_mod_cast hlt
    by_cases hc : toNat r.active b < 2 ^ w
    · rw [dite_eq_left hc] at hneg ⊢
      have ht : ¬ bit s b = true := fun h => by have := hneg.2 h; omega
      rw [ite_eq_right ht]
      simp
    · rw [dite_eq_right hc] at hneg ⊢
      have ht : bit s b = true := hneg.1 (by omega)
      rw [ite_eq_left ht]

theorem Reg.take_of_width_le (r : Reg) {n : ℕ} (h : r.width ≤ n) : r.take n = r := by
  cases r with
  | mk qubits nodup => simp only [Reg.take, Reg.mk.injEq]; exact List.take_of_length_le h

theorem bit_addScaledBasis_out (dst src : ExtReg) (negSrc : Bool) (sh : ℕ) (b : Basis) {q : ℕ}
    (hq : q ∉ dst.active.qubits) : bit q (addScaledBasis dst src negSrc sh b) = bit q b := by
  by_cases hd : ExtReg.ActiveDisjoint dst src
  · rw [addScaledBasis_eq _ _ _ _ _ hd]; exact bit_writeNat_out _ _ _ _ hq
  · simp [addScaledBasis, hd]

/-- Scaled addition with the opposite sign is a right inverse. -/
theorem addScaledBasis_inv (dst src : ExtReg) (negSrc : Bool) (sh : ℕ) (b : Basis) :
    addScaledBasis dst src negSrc sh (addScaledBasis dst src (!negSrc) sh b) = b := by
  by_cases hd : ExtReg.ActiveDisjoint dst src
  · have hu : toNat dst.active b < 2 ^ dst.width := toNat_lt_ASize dst.active b
    rw [addScaledBasis_eq _ _ negSrc _ _ hd, addScaledValue, extToInt_addScaledBasis_dst _ _ _ _ _ hd,
      extToInt_addScaledBasis_src _ _ _ _ _ hd, addScaledBasis_eq _ _ _ _ _ hd, writeNat_overwrite_same_reg]
    have hval : tcModWidth dst.width (tcWrapInt dst.width (addScaledValue dst src (!negSrc) sh b) +
        (if negSrc then (-1 : ℤ) else 1) * 2 ^ sh * extToInt src b) = toNat dst.active b := by
      refine Model.tcModWidth_eq_self hu (((Model.tcDecodeWidth_tcModWidth_modEq _ _).add_right _).trans ?_)
      have : addScaledValue dst src (!negSrc) sh b + (if negSrc then (-1 : ℤ) else 1) * 2 ^ sh * extToInt src b =
          extToInt dst b := by
        unfold addScaledValue
        cases negSrc <;> simp
      rw [this]
      exact Model.tcDecodeWidth_modEq _ _
    rw [hval, writeNat_toNat]
  · simp [addScaledBasis, hd]

/-- A shift at or past the width of the target adds nothing. -/
theorem addScaledBasis_of_width_le (dst src : ExtReg) (negSrc : Bool) (sh : ℕ) (b : Basis)
    (hsh : dst.width ≤ sh) : addScaledBasis dst src negSrc sh b = b := by
  by_cases hd : ExtReg.ActiveDisjoint dst src
  · have hu : toNat dst.active b < 2 ^ dst.width := toNat_lt_ASize dst.active b
    rw [addScaledBasis_eq _ _ _ _ _ hd, addScaledValue]
    have hval : tcModWidth dst.width (extToInt dst b + (if negSrc then (-1 : ℤ) else 1) * 2 ^ sh * extToInt src b) =
        toNat dst.active b := by
      refine Model.tcModWidth_eq_self hu ?_
      have h0 : Int.ModEq (2 ^ dst.width) ((if negSrc then (-1 : ℤ) else 1) * 2 ^ sh * extToInt src b) 0 :=
        (Int.modEq_zero_iff_dvd).2 (Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow 2 hsh) _) _)
      have h := (Model.tcDecodeWidth_modEq dst.width (toNat dst.active b)).add h0
      rw [add_zero] at h
      exact h
    rw [hval, writeNat_toNat]
  · simp [addScaledBasis, hd]

theorem pow_mod_modEq (x w : ℕ) : Int.ModEq (2 ^ w) ((x % 2 ^ w : ℕ) : ℤ) x := by
  rw [Int.ModEq]
  push_cast
  exact Int.emod_emod_of_dvd _ dvd_rfl

/-- Scaled addition, as a write to the part of the target above the shift. -/
theorem addScaledBasis_eq_writeNat_drop (dst src : ExtReg) (negSrc : Bool) (sh : ℕ) (b : Basis)
    (hd : ExtReg.ActiveDisjoint dst src) (hsh : sh < dst.width) (R : ℕ) (hR : R < 2 ^ (dst.width - sh))
    (h : Int.ModEq (2 ^ (dst.width - sh)) (R : ℤ)
      (toNat (dst.active.drop sh) b + (if negSrc then (-1 : ℤ) else 1) * extToInt src b)) :
    addScaledBasis dst src negSrc sh b = writeNat (dst.active.drop sh) R b := by
  have hm : sh ≤ regSize dst.active := hsh.le
  have hLsize : regSize (splitLeft dst.active ⟨sh, hm⟩) = sh := by simp
  have hRsize : regSize (splitRight dst.active ⟨sh, hm⟩) = dst.width - sh := by simp [ExtReg.width]
  have hAL : ASize (splitLeft dst.active ⟨sh, hm⟩) = 2 ^ sh := by rw [ASize, hLsize]
  have hL : toNat (splitLeft dst.active ⟨sh, hm⟩) b < 2 ^ sh := by
    rw [← hAL]; exact toNat_lt_ASize _ _
  have hsplit := toNat_split dst.active ⟨sh, hm⟩ b
  simp only [hAL] at hsplit
  have hval := addScaled_value (W := dst.width) (sh := sh) (w' := dst.width - sh)
    (L := toNat (splitLeft dst.active ⟨sh, hm⟩) b) (A := toNat (dst.active.drop sh) b) (R := R)
    (c := extToInt src b) (σ := if negSrc then (-1 : ℤ) else 1) (by omega) hL hR h
  rw [addScaledBasis_eq _ _ _ _ _ hd, addScaledValue]
  have hdst : extToInt dst b = tcDecodeWidth dst.width
      (toNat (splitLeft dst.active ⟨sh, hm⟩) b + 2 ^ sh * toNat (dst.active.drop sh) b) := by
    unfold extToInt ExtReg.toNat
    rw [hsplit]; rfl
  rw [hdst, hval, ← hAL, writeNat_split dst.active ⟨sh, hm⟩ R _ b (toNat_lt_ASize _ _)
    (by rw [ASize, hRsize]; exact hR), writeNat_toNat]
  rfl

/-- The source cut or sign-extended to `w'` qubits reads the source's signed value mod `2 ^ w'`. -/
theorem signExtended_modEq (src : ExtReg) (w' : ℕ) (ext : Reg) (hdsx : Disjoint (src.active.take w') ext)
    (hew : ext.width = w' - src.active.width) (b b₁ : Basis)
    (hsame : ∀ q ∈ src.active.qubits, bit q b₁ = bit q b)
    (hext : ∀ q ∈ ext.qubits, bit q b₁ = topBit src.active.qubits b) :
    Int.ModEq (2 ^ w') (toNat (Reg.append (src.active.take w') ext hdsx) b₁ : ℤ) (extToInt src b) := by
  have hT : toNat (src.active.take w') b₁ = toNat (src.active.take w') b :=
    PTP.toNat_congr _ fun q hq => hsame q (List.mem_of_mem_take hq)
  have hX := toNat_of_const_bits ext b₁ _ hext
  rw [toNat_append, hT, hX, hew, extToInt_eq_topBit, Int.modEq_iff_dvd]
  by_cases hle : src.active.width ≤ w'
  · rw [Reg.take_of_width_le _ hle, show ASize src.active = 2 ^ src.active.width from rfl]
    cases topBit src.active.qubits b
    · simp
    · refine ⟨-1, ?_⟩
      have hp : (2 : ℤ) ^ w' = 2 ^ src.active.width * 2 ^ (w' - src.active.width) := by
        rw [← pow_add]; congr 1; omega
      have h1 : 1 ≤ 2 ^ (w' - src.active.width) := Nat.one_le_two_pow
      simp only [ite_true]
      push_cast [Nat.cast_sub h1]
      rw [hp]; ring
  · have hw0 : w' - src.active.width = 0 := by omega
    have hm : w' ≤ regSize src.active := by simp only [regSize]; omega
    have hsplit := toNat_split src.active ⟨w', hm⟩ b
    have hAL : ASize (splitLeft src.active ⟨w', hm⟩) = 2 ^ w' := by rw [ASize]; simp
    simp only [hAL] at hsplit
    have hmask : ((2 : ℤ) ^ w') ∣ ((if topBit src.active.qubits b then 2 ^ src.active.width else 0 : ℕ) : ℤ) := by
      cases topBit src.active.qubits b
      · simp
      · simp only [ite_true]; push_cast; exact pow_dvd_pow 2 (by omega)
    rw [hw0, hsplit]
    have he : (toNat (src.active.take w') b + ASize (src.active.take w') * (if topBit src.active.qubits b then 2 ^ 0 - 1 else 0) : ℕ) =
        toNat (src.active.take w') b := by cases topBit src.active.qubits b <;> simp
    rw [he]
    have : ((toNat (splitLeft src.active ⟨w', hm⟩) b + 2 ^ w' * toNat (splitRight src.active ⟨w', hm⟩) b : ℕ) : ℤ) -
        ((if topBit src.active.qubits b then 2 ^ src.active.width else 0 : ℕ) : ℤ) - (toNat (src.active.take w') b : ℤ) =
        2 ^ w' * (toNat (splitRight src.active ⟨w', hm⟩) b : ℤ) -
          ((if topBit src.active.qubits b then 2 ^ src.active.width else 0 : ℕ) : ℤ) := by
      have : splitLeft src.active ⟨w', hm⟩ = src.active.take w' := rfl
      rw [this]; push_cast; ring
    rw [this]
    exact dvd_sub (dvd_mul_right _ _) hmask

theorem sub_add_mod {A B N : ℕ} (hA : A < N) (hB : B < N) : ((A + (N - B)) % N + B) % N = A := by
  by_cases h : A + (N - B) < N
  · rw [Nat.mod_eq_of_lt h, show A + (N - B) + B = A + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hA]
  · have h1 : (A + (N - B)) % N = A - B := by
      rw [show A + (N - B) = (A - B) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show A - B + B = A by omega, Nat.mod_eq_of_lt hA]

theorem Reg.ofList_append (l r : Reg) (h : Disjoint l r) : Reg.ofList (l.qubits ++ r.qubits) = Reg.append l r h := by
  simp only [Reg.ofList, Reg.append, Reg.mk.injEq]
  exact (List.Nodup.append l.nodup r.nodup h).dedup

end Bits

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [ElemGateClass qs] [MeasureClass qs]
variable {D : DesignParam} {pool : Reg}

namespace Compiles

theorem Negate (hD : D.Correct qs) (r : ExtReg) (hdisj : ∀ p ∈ pool.qubits, p ∉ (LowGate.Negate r).support)
    (hsize : (LowGate.Negate r).scratch D ≤ regSize pool) : Compiles qs D pool (.Negate r) := by
  have hout : ∀ (b : qs.Basis), ∀ p ∈ pool.qubits, bit p (negateBasis r b) = bit p b := fun b p hp =>
    bit_writeNat_out _ _ _ _ (hdisj p hp)
  have hprog : (D.negate r.active (pool.take (D.negateAnc r.width))).Implements qs (fun b => toNat pool b = 0)
      (negateBasis r) := by
    refine ((hD.negate r.active (pool.take (D.negateAnc r.width)) ?_ ?_).mono fun b hb =>
      toNat_eq_zero_of_subset b hb fun q hq => List.mem_of_mem_take hq).congr fun b _ => (negateBasis_eq r b).symm
    · exact List.disjoint_left.2 fun q hq ht => hdisj q (List.mem_of_mem_take ht) hq
    · have hsz : D.negateAnc r.width ≤ pool.qubits.length := hsize
      simp only [regSize, Reg.width, Reg.take, List.length_take]
      exact Nat.min_eq_left hsz
  exact of_implements (negateBasis r) (negateBasis r) (LowerGateClass.evalL_negate_ket_total r)
    (negateBasis_involutive r) hout hout hprog hprog

omit [LowerGateClass qs] in
/-- The program for a scaled addition implements it on the clean kets. -/
theorem implements_addScaled (hD : D.Correct qs) (dst src : ExtReg) (s : Bool) (sh : ℕ)
    (hpd : ∀ p ∈ pool.qubits, p ∉ dst.active.qubits) (hps : ∀ p ∈ pool.qubits, p ∉ src.active.qubits)
    (hsize : (dst.width - sh - src.width) + D.addAnc (dst.width - sh) ≤ regSize pool) :
    (LowGate.addScaled D pool s dst src sh).Implements qs (fun b => toNat pool b = 0) (addScaledBasis dst src s sh) := by
  by_cases hG : (dst.active.qubits.all (fun q => !src.active.qubits.contains q) && decide (sh < dst.width)) = true
  swap
  · have hc : LowGate.addScaled D pool s dst src sh = .skip := by
      unfold LowGate.addScaled; rw [ite_eq_right hG]
    rw [hc]
    refine (Prog.Implements.skip _).congr fun b _ => ?_
    show b = _
    symm
    by_cases hd : ExtReg.ActiveDisjoint dst src
    · refine addScaledBasis_of_width_le dst src s sh b ?_
      by_contra hlt
      exact hG (by rw [Bool.and_eq_true, activeDisjoint_iff, decide_eq_true_eq]; exact ⟨hd, by omega⟩)
    · simp [addScaledBasis, hd]
  have hG' := hG
  rw [Bool.and_eq_true, activeDisjoint_iff, decide_eq_true_eq] at hG'
  obtain ⟨hd, hsh⟩ := hG'
  have hds : ∀ q ∈ dst.active.qubits, q ∉ src.active.qubits := fun q hq hq' => List.disjoint_left.1 hd hq hq'
  -- the registers of the wrapper
  obtain ⟨a, ha⟩ : ∃ a : Reg, a = dst.active.drop sh := ⟨_, rfl⟩
  obtain ⟨ext, hext⟩ : ∃ ext : Reg, ext = pool.take (regSize a - src.width) := ⟨_, rfl⟩
  obtain ⟨anc, hanc⟩ : ∃ anc : Reg, anc = (pool.drop (regSize a - src.width)).take (D.addAnc (regSize a)) := ⟨_, rfl⟩
  have hwa : regSize a = dst.width - sh := by
    rw [ha]; simp [regSize, Reg.width, Reg.drop, ExtReg.width]
  have hpool : (regSize a - src.width) + D.addAnc (regSize a) ≤ pool.qubits.length := by
    rw [hwa]; exact hsize
  have hext_w : ext.width = regSize a - src.active.width := by
    rw [hext]; simp only [Reg.width, Reg.take, List.length_take]
    exact Nat.min_eq_left (by have : src.width = src.active.qubits.length := rfl; omega)
  have hanc_w : regSize anc = D.addAnc (regSize a) := by
    have hpool' : (a.qubits.length - src.active.qubits.length) + D.addAnc a.qubits.length ≤ pool.qubits.length :=
      hpool
    rw [hanc]
    show ((pool.qubits.drop (a.qubits.length - src.active.qubits.length)).take (D.addAnc a.qubits.length)).length =
      D.addAnc a.qubits.length
    rw [List.length_take, List.length_drop]
    exact Nat.min_eq_left (by omega)
  have hext_sub : ∀ q ∈ ext.qubits, q ∈ pool.qubits := fun q hq => by
    rw [hext] at hq; exact List.mem_of_mem_take hq
  have hanc_sub : ∀ q ∈ anc.qubits, q ∈ pool.qubits := fun q hq => by
    rw [hanc] at hq; exact List.mem_of_mem_drop (List.mem_of_mem_take hq)
  have ha_sub : ∀ q ∈ a.qubits, q ∈ dst.active.qubits := fun q hq => by
    rw [ha] at hq; exact List.mem_of_mem_drop hq
  have hext_anc : ∀ q ∈ ext.qubits, q ∉ anc.qubits := fun q hq hq' => by
    rw [hext] at hq; rw [hanc] at hq'
    exact List.disjoint_left.1 (List.disjoint_take_drop pool.nodup (le_refl _)) hq (List.mem_of_mem_take hq')
  have hdsx : Disjoint (src.active.take (regSize a)) ext :=
    List.disjoint_left.2 fun q hq hq' => hps q (hext_sub q hq') (List.mem_of_mem_take hq)
  obtain ⟨breg, hbreg⟩ : ∃ breg : Reg, breg = Reg.append (src.active.take (regSize a)) ext hdsx := ⟨_, rfl⟩
  have hbq : ∀ q ∈ breg.qubits, q ∈ src.active.qubits ∨ q ∈ ext.qubits := fun q hq => by
    rw [hbreg] at hq
    rcases List.mem_append.1 hq with h | h
    · exact .inl (List.mem_of_mem_take h)
    · exact .inr h
  have hd_ab : Disjoint a breg := List.disjoint_left.2 fun q hq hq' => by
    rcases hbq q hq' with h | h
    · exact hds q (ha_sub q hq) h
    · exact hpd q (hext_sub q h) (ha_sub q hq)
  have hd_aanc : Disjoint a anc := List.disjoint_left.2 fun q hq hq' => hpd q (hanc_sub q hq') (ha_sub q hq)
  have hd_banc : Disjoint breg anc := List.disjoint_left.2 fun q hq hq' => by
    rcases hbq q hq with h | h
    · exact hps q (hanc_sub q hq') h
    · exact hext_anc q h hq'
  have hbw : regSize breg = regSize a := by
    rw [hbreg]
    simp only [regSize, Reg.width, Reg.append, Reg.take, List.length_append, List.length_take]
    have h1 : ext.qubits.length = a.qubits.length - src.active.qubits.length := hext_w
    omega
  have hcomp : LowGate.addScaled D pool s dst src sh =
      .seq (.gate (signFan src.active.qubits ext.qubits))
        (.seq (D.add s a breg anc) (.gate (signFan src.active.qubits ext.qubits))) := by
    rw [hbreg, ← Reg.ofList_append, hanc, hext, ha]
    unfold LowGate.addScaled
    rw [ite_eq_left hG]
  have hfanc : (signFan src.active.qubits ext.qubits).Classical := classical_signFan _ _
  have hfanbit : ∀ (β : qs.Basis) (q : ℕ), bit q (basisMap (signFan src.active.qubits ext.qubits) β) =
      if q ∈ ext.qubits then xor (bit q β) (topBit src.active.qubits β) else bit q β :=
    bit_signFan _ _ ext.nodup fun s hs h => hps s (hext_sub s h) hs
  have hanc_fan : ∀ b : qs.Basis, toNat pool b = 0 →
      toNat anc (basisMap (signFan src.active.qubits ext.qubits) b) = 0 := fun b hb =>
    toNat_eq_zero_of_bits anc _ fun q hq => by
      rw [hfanbit, ite_eq_right fun h => hext_anc q h hq]
      exact bit_of_toNat_zero_of_mem pool b hb (hanc_sub q hq)
  rw [hcomp]
  refine ((implements_classical hfanc _).seq ((hD.add s a breg anc hd_ab hd_aanc hd_banc hbw hanc_w).seq
    (implements_classical hfanc fun _ => True) fun _ _ => trivial) hanc_fan).congr fun b hb => ?_
  show basisMap (signFan src.active.qubits ext.qubits) (writeNat a (addMod s (regSize a)
      (toNat a (basisMap (signFan src.active.qubits ext.qubits) b))
      (toNat breg (basisMap (signFan src.active.qubits ext.qubits) b)))
      (basisMap (signFan src.active.qubits ext.qubits) b)) = _
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : qs.Basis, b₁ = basisMap (signFan src.active.qubits ext.qubits) b := ⟨_, rfl⟩
  have hb₁_ext : ∀ q ∈ ext.qubits, bit q b₁ = topBit src.active.qubits b := fun q hq => by
    rw [hb₁, hfanbit, ite_eq_left hq, bit_of_toNat_zero_of_mem pool b hb (hext_sub q hq)]; simp
  have hb₁_out : ∀ q, q ∉ ext.qubits → bit q b₁ = bit q b := fun q hq => by
    rw [hb₁, hfanbit, ite_eq_right hq]
  have hA₁ : toNat a b₁ = toNat a b := PTP.toNat_congr a fun q hq =>
    hb₁_out q fun h => hpd q (hext_sub q h) (ha_sub q hq)
  have hB_lt : toNat breg b₁ < 2 ^ regSize a := by
    have := toNat_lt_ASize breg b₁; rwa [ASize, hbw] at this
  have hA_lt : toNat a b₁ < 2 ^ regSize a := toNat_lt_ASize a b₁
  have hBc : Int.ModEq (2 ^ regSize a) (toNat breg b₁ : ℤ) (extToInt src b) := by
    rw [hbreg]
    exact signExtended_modEq src (regSize a) ext hdsx hext_w b b₁
      (fun q hq => hb₁_out q fun h => hps q (hext_sub q h) hq) hb₁_ext
  rw [← hb₁]
  -- the adder
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = if s then (toNat a b₁ + (2 ^ regSize a - toNat breg b₁)) % 2 ^ regSize a
      else (toNat a b₁ + toNat breg b₁) % 2 ^ regSize a := ⟨_, rfl⟩
  have hR_lt : R < 2 ^ regSize a := by
    rw [hRdef]; split <;> exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hRmod : Int.ModEq (2 ^ regSize a) (R : ℤ)
      (toNat a b₁ + (if s then (-1 : ℤ) else 1) * toNat breg b₁) := by
    rw [hRdef]
    cases s
    · simp only [Bool.false_eq_true, ite_false, one_mul]
      exact_mod_cast pow_mod_modEq (toNat a b₁ + toNat breg b₁) (regSize a)
    · simp only [ite_true]
      refine (pow_mod_modEq _ _).trans ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨-1, ?_⟩
      push_cast [Nat.cast_sub hB_lt.le]
      ring
  have hR : addMod s (regSize a) (toNat a b₁) (toNat breg b₁) = R := by rw [hRdef]; rfl
  rw [hR]
  -- the state after the second fan-out
  have hb₃ : basisMap (signFan src.active.qubits ext.qubits) (writeNat a R b₁) = writeNat a R b := by
    apply basis_ext
    intro q
    have htop : topBit src.active.qubits (writeNat a R b₁) = topBit src.active.qubits b :=
      topBit_congr _ fun s hs => by
        rw [bit_writeNat_out _ _ _ _ fun h => hds s (ha_sub s h) hs]
        exact hb₁_out s fun h => hps s (hext_sub s h) hs
    rw [hfanbit, htop]
    by_cases hq : q ∈ ext.qubits
    · have hqa : q ∉ a.qubits := fun h => hpd q (hext_sub q hq) (ha_sub q h)
      rw [ite_eq_left hq, bit_writeNat_out _ _ _ _ hqa, bit_writeNat_out _ _ _ _ hqa, hb₁_ext q hq,
        bit_of_toNat_zero_of_mem pool b hb (hext_sub q hq)]
      simp
    · rw [ite_eq_right hq]
      by_cases hqa : q ∈ a.qubits
      · exact bit_writeNat_in a R b₁ b q hqa
      · rw [bit_writeNat_out _ _ _ _ hqa, bit_writeNat_out _ _ _ _ hqa, hb₁_out q hq]
  rw [hb₃]
  symm
  rw [hwa] at hR_lt hRmod hBc
  rw [ha]
  refine addScaledBasis_eq_writeNat_drop dst src s sh b hd hsh R hR_lt ?_
  rw [ha] at hA₁ hRmod
  rw [← hA₁]
  exact hRmod.trans ((hBc.mul_left _).add_left _)


theorem AddScaled (hD : D.Correct qs) (dst src : ExtReg) (negSrc : Bool) (sh : ℕ)
    (hdisj : ∀ p ∈ pool.qubits, p ∉ (LowGate.AddScaled dst src negSrc sh).support)
    (hsize : (LowGate.AddScaled dst src negSrc sh).scratch D ≤ regSize pool) :
    Compiles qs D pool (.AddScaled dst src negSrc sh) := by
  have hpd : ∀ p ∈ pool.qubits, p ∉ dst.active.qubits := fun p hp h => hdisj p hp (List.mem_append_left _ h)
  have hps : ∀ p ∈ pool.qubits, p ∉ src.active.qubits := fun p hp h => hdisj p hp (List.mem_append_right _ h)
  have hout : ∀ (ns : Bool) (b : qs.Basis), ∀ p ∈ pool.qubits, bit p (addScaledBasis dst src ns sh b) = bit p b :=
    fun ns b p hp => bit_addScaledBasis_out dst src ns sh b (hpd p hp)
  have hP := fun s => implements_addScaled (pool := pool) hD dst src s sh hpd hps hsize
  refine of_implements (addScaledBasis dst src negSrc sh) (addScaledBasis dst src (!negSrc) sh)
    (LowerGateClass.evalL_addScaled_ket_total dst src negSrc sh) (addScaledBasis_inv dst src negSrc sh)
    (hout negSrc) (hout (!negSrc)) ?_ ?_
  · show (LowGate.addScaled D pool (xor negSrc false) dst src sh).Implements _ _ _
    rw [Bool.xor_false]
    exact hP negSrc
  · show (LowGate.addScaled D pool (xor negSrc true) dst src sh).Implements _ _ _
    rw [Bool.xor_true]
    exact hP (!negSrc)

end Compiles
end Shor
