import ForShor.Extensions.VE2.Windowed.GatherLive
import ForShor.Extensions.VE2.Windowed.Materialize
import ForShor.Extensions.VE2.FamilyLedger
import Mathlib.Tactic.NormNum

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf.Rec56.Fixture

noncomputable section

-- Two external 2048-bit words, starting just beyond the consumer's scratch.
def work (H : Wired.Heap) (i : ℕ) := catStart 77 H + 64 + i
def dcR (H : Wired.Heap) (i : ℕ) := catStart 77 H + 64 + 2048 + i

def input (H : Wired.Heap) : Model.qs.Basis := fun q =>
  decide (q = work H 1848 ∨ q = dcR H 1848)

theorem bit_input (H : Wired.Heap) (q : ℕ) :
    RegEncoding.bit q (input H) = decide (q = work H 1848 ∨ q = dcR H 1848) := rfl

theorem domain (H : Wired.Heap) (hm : 77 ≤ H.next) :
    Inputs H (work H) (dcR H) (input H) := by
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj he
    simp only [src, work, dcR] at he
    split_ifs at he <;> omega
  · intro i hi
    simp only [src, work, dcR]
    split <;> omega
  all_goals
    intros
    rw [bit_input, decide_eq_false_iff_not]
    simp only [work, dcR, catStart, xWire, zWire]
    omega

def Witness (H : Wired.Heap) : Prop :=
  let b := input H
  let p := gather H (work H) (dcR H)
  let out := sf_runB p b
  Inputs H (work H) (dcR H) b ∧
    (∀ i < 2048, RegEncoding.bit (work H i) b = (2 ^ 1848 : ℕ).testBit i ∧
      RegEncoding.bit (dcR H i) b = (2 ^ 1848 : ℕ).testBit i) ∧
    EncodeY.Runs Model.qs p b out ∧
    Live 77 77 H (operand b (work H)) (operand b (dcR H)) out ∧
    RegEncoding.bit (xWire 77 H 0) out = true ∧
    RegEncoding.bit (zWire 77 0) out = true ∧
    Frame 144 (dst H) b out ∧ EncodeY.Runs Model.qs (NProg.adj p) out b

theorem witness (H : Wired.Heap) (hm : 77 ≤ H.next) : Witness H := by
  have h := domain H hm
  obtain ⟨run, live, frame, inv⟩ := gather_ready H (work H) (dcR H) (input H) h
  refine ⟨h, ?_, run, live, (live.control 0 (by decide)).trans ?_,
    (live.source 0 (by decide)).trans ?_, frame, inv⟩
  · intro i hi
    rw [Nat.testBit_two_pow, bit_input, bit_input]
    by_cases he : i = 1848
    · subst i
      simp
    · have hw : work H i ≠ work H 1848 := by unfold work; omega
      have hd : dcR H i ≠ dcR H 1848 := by unfold dcR; omega
      have hwd : work H i ≠ dcR H 1848 := by unfold work dcR; omega
      have hdw : dcR H i ≠ work H 1848 := by unfold work dcR; omega
      simp [hw, hd, hwd, hdw, he, Ne.symm he]
  · simp [operand, input]
  · simp [operand, input]

-- Specialize symbolically: no reduction of the compiled heap or gate list.
theorem rec56_example : Witness (Visit.Geo.H 9 8 5 117 Leaf.rec56.τ) := by
  exact witness _ (Visit.Geo.canonical_realized Leaf.rec56.τ 9 8 5 117
    (by decide) (by decide) (by decide) (by decide)).mono

#print axioms rec56_example

theorem rec56_direct_example : Witness (GeneralLeaf.direct Leaf.rec56.τ 77 117) := by
  exact witness (GeneralLeaf.direct Leaf.rec56.τ 77 117)
    (GeneralLeaf.direct_realized Leaf.rec56.τ 77 117 (by decide)).1.mono

#print axioms rec56_direct_example

end
end Shor.VE2.Native.GeneralLeaf.Rec56.Fixture

namespace Shor.VE2.Native.PTPMultiply

-- Both high input bits matter; truncating either operand one bit earlier loses the product.
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
theorem rec0_arithmetic_control :
    let a : ℕ := 2 ^ 300
    let v := (a % 2 ^ 301) * (a % 2 ^ 301)
    v = 2 ^ 600 ∧ v < 2 ^ 654 ∧ (a % 2 ^ 300) * (a % 2 ^ 301) = 0 := by
  norm_num

#print axioms rec0_arithmetic_control

end Shor.VE2.Native.PTPMultiply
