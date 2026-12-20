import ForShor.Extensions.VE2.FamilyDefs

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open Borrowed Leaf NativeBody BasisTrace
open scoped Classical
noncomputable section

section AViews
variable (w A : ℕ) (H : Wired.Heap)

theorem window (i : ℕ) (hw : 77 ≤ w) (hA : w + 40 ≤ A) (hi : i < w) :
    base w i + 77 ≤ w ∧ base w i + 117 ≤ A ∧ base w i + slot w i = i ∧
      slot w i < 77 ∧ (slot w i = 76 ↔ i = w - 1) := by
  unfold slot base
  rcases le_total i (w - 77) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

theorem slice_bit (Y a j : ℕ) (ha : a + 117 ≤ A) (hj : j < 117) :
    (slice A Y a).testBit (116 - j) = Y.testBit (A - 1 - (a + j)) := by
  have h : 116 - j < 117 := by omega
  simp only [slice, Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and,
    Nat.testBit_div_two_pow]
  congr 1 <;> omega

theorem operand_slice (Y i : ℕ) (inv : Bool) (hw : 77 ≤ w) (hA : w + 40 ≤ A) (hi : i < w) :
    PhaseJoint.operand (slice A Y (base w i)) (slot w i) inv =
      PhaseFamily.operand A Y i inv := by
  obtain ⟨_, ha, hsum, hs, _⟩ := window w A i hw hA hi
  have kept : PhaseRows.kept (slice A Y (base w i)) (slot w i) = PhaseFamily.kept A Y i := by
    apply Nat.eq_of_testBit_eq
    intro d
    have cut (Z n : ℕ) (hn : 32 ≤ n) :
        (Z % 2 ^ n / 2 ^ (n - 32)).testBit d =
          if d < 32 then Z.testBit (d + (n - 32)) else false := by
      rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
      by_cases hd : d < 32
      · have lt : d + (n - 32) < n := by omega
        simp only [lt, decide_true, Bool.true_and, if_pos hd]
      · have ge : ¬ d + (n - 32) < n := by omega
        simp only [ge, decide_false, Bool.false_and, if_neg hd]
    dsimp only [PhaseRows.kept, PhaseFamily.kept]
    rw [cut _ (117 - slot w i) (by omega), cut _ (A - i) (by omega)]
    split
    · rw [show d + (117 - slot w i - 32) = 116 - (slot w i + 31 - d) by omega,
        slice_bit A Y (base w i) (slot w i + 31 - d) ha (by omega)]
      congr 1 <;> omega
    · rfl
  have guardEq : PhaseRows.guardBit (slice A Y (base w i)) (slot w i) =
      PhaseFamily.guardBit A Y i := by
    unfold PhaseRows.guardBit PhaseFamily.guardBit
    rw [show 117 - slot w i - 32 - 1 = 116 - (slot w i + 32) by omega,
      slice_bit A Y (base w i) (slot w i + 32) ha (by omega)]
    congr 1 <;> omega
  simp only [PhaseJoint.operand, PhaseFamily.operand, kept, guardEq]

theorem view_valid (i : ℕ) (hw : 77 ≤ w) (hA : w + 40 ≤ A) (hi : i < w) (hp : Ports A H) :
    Distinct (view w A H i) ∧ ∀ j < 258, view w A H i j < catStart w H + 64 := by
  obtain ⟨hx, hy, _⟩ := window w A i hw hA hi
  have index (j : ℕ) (hj : j < A) : A - 1 - j < H.bits.length := by
    rw [hp.length]
    omega
  have inj (j k : ℕ) (hj : j < A) (hk : k < A) (e : yWire A H j = yWire A H k) : j = k := by
    unfold yWire at e
    rw [List.getD_eq_getElem _ _ (index j hj), List.getD_eq_getElem _ _ (index k hk)] at e
    have eq : A - 1 - j = A - 1 - k := (List.Nodup.getElem_inj_iff hp.nodup).1 e
    omega
  -- The three images lie in [H.next, H.next+w), below H.next, and above the X block.
  have region (j : ℕ) :
      (j < 77 ∧ view w A H i j = H.next + (w - 77 - base w i + j)) ∨
      (77 ≤ j ∧ j < 194 ∧ view w A H i j = yWire A H (base w i + (j - 77)) ∧
        view w A H i j < H.next) ∨
      (194 ≤ j ∧ view w A H i j = H.next + w + (j - 194)) := by
    unfold view
    split
    · exact Or.inl ⟨by omega, rfl⟩
    · split
      · refine Or.inr (Or.inl ⟨by omega, by omega, rfl, hp.bound _ ?_⟩)
        have h := index (base w i + (j - 77)) (by omega)
        unfold yWire
        rw [List.getD_eq_getElem _ _ h]
        exact List.getElem_mem h
      · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
  constructor
  · intro j hj k hk e
    rcases region j with ⟨_, _⟩ | ⟨jlo, jhi, ej, _⟩ | ⟨_, _⟩ <;>
      rcases region k with ⟨_, _⟩ | ⟨klo, khi, ek, _⟩ | ⟨_, _⟩ <;> try omega
    have eq := inj (base w i + (j - 77)) (base w i + (k - 77)) (by omega) (by omega)
      (ej.symm.trans (e.trans ek))
    omega
  · intro j hj
    unfold catStart
    rcases region j with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ <;> omega

theorem view_reads (i Y : ℕ) (x : ℕ → Bool) (s : Model.qs.Basis)
    (hw : 77 ≤ w) (hA : w + 40 ≤ A) (hi : i < w) (hs : BodyReads w A H x Y s) :
    Reads (view w A H i) (fun j => x (base w i + j)) (slice A Y (base w i)) s := by
  obtain ⟨hx, hy, _⟩ := window w A i hw hA hi
  constructor
  · intro j hj
    have port : view w A H i (76 - j) = xWire w H (base w i + j) := by
      unfold view xWire
      rw [if_pos (show 76 - j < 77 by omega)]
      omega
    rw [port]
    exact hs.control _ (by omega)
  · intro j hj
    rw [view, if_neg (show ¬ 77 + j < 77 by omega), if_pos (show 77 + j < 194 by omega),
      Nat.add_sub_cancel_left, hs.heap (base w i + j) (by omega), slice_bit A Y (base w i) j hy hj]
  · exact hs.scratch 0 (by decide)
  · intro d hd
    rw [view, if_neg (show ¬ 228 + d < 77 by omega), if_neg (show ¬ 228 + d < 194 by omega),
      show catStart w H + (228 + d - 194) = catStart w H + 33 + (d + 1) by omega]
    exact hs.scratch (d + 1) (by omega)

theorem low_port (i d : ℕ) (hd : d < 30) :
    view w A H i (226 - d) = catStart w H + (32 - d) := by
  rw [view, if_neg (show ¬ 226 - d < 77 by omega), if_neg (show ¬ 226 - d < 194 by omega)]
  omega

theorem row_trace (i Y L : ℕ) (x : ℕ → Bool) (corr : Bool) (s : Model.qs.Basis)
    (hw : 77 ≤ w) (hA : w + 40 ≤ A) (hi : i < w) (hp : Ports A H)
    (hs : BodyReads w A H x Y s) (hl : Low (view w A H 0) s L) :
    let p := inputRow w A Y x i corr
    let t := sf_runB (emitRow w A H i corr) s
    Trace (emitRow w A H i corr) s t (Grad.kick 3 (PhaseFuse.eighth L p.1 p.2 : ℤ)) ∧
      Frame (view w A H 0) s t ∧ Low (view w A H 0) t (PhaseFuse.low L p.1 p.2) := by
  obtain ⟨_, _, hsum, hslot, hsign⟩ := window w A i hw hA hi
  have same (d : ℕ) (hd : d < 30) : view w A H i (226 - d) = view w A H 0 (226 - d) :=
    (low_port w A H i d hd).trans (low_port w A H 0 d hd).symm
  have localLow : Low (view w A H i) s L := by
    refine ⟨hl.bound, ?_⟩
    intro d hd
    rw [same d hd, hl.bits d hd]
  have operandEq : PhaseJoint.operand (slice A Y (base w i)) (slot w i)
      (if corr then true else if slot w i = 76 then x (base w i + slot w i)
        else !(x (base w i + slot w i))) = inputRow w A Y x i corr := by
    rw [operand_slice w A Y i _ hw hA hi, hsum]
    cases corr <;> simp [inputRow, PhaseFamily.dataRow, hsign]
  have step := NativeBody.row_step (view w A H i) (slot w i) (slice A Y (base w i)) L
    (fun j => x (base w i + j)) corr s (view_valid w A H i hw hA hi hp).1 hslot
    (view_reads w A H i Y x s hw hA hi hs) localLow
  simp only [operandEq] at step
  obtain ⟨trace, frame, low⟩ := step
  refine ⟨trace, ?_, low.bound, ?_⟩
  · intro r hr
    apply frame r
    intro d hd
    rw [same d hd]
    exact hr d hd
  · intro d hd
    rw [← same d hd]
    exact low.bits d hd

end AViews

end
end Shor.VE2.Native.GeneralLeaf
