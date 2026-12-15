import ForShor.Extensions.VE2.IFWordData
import ForShor.Extensions.VE2.Proofs.Grad
import ForShor.Extensions.VE2.Proofs.GradQFT
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowLocality

/-! D5. IF `pool_adapter.2026-10-08T160400.py`:49–61,69–101. The operator
certificate includes a scalar; the actual LowGate is the ordered pulse string.
We accumulate the inverse scalars on the reference, including the two short
words' P15 interval allowances. No cleanup/export charge enters this ket bound. -/

open Shor Shor.W1 Shor.VE2.Grad Shor.VE2.GradQFT

namespace Shor.VE2.Native.Words

/-- Only k=2..33 indexes the frozen pool. Bit k=1 is a direct Z. -/
def entry (k : ℕ) : IFWord := ifWords.getD (k - 2) ⟨"", 0, 0⟩

def dyadic (q k : ℕ) : LowGate := LowGate.Phase q ((-2 : ℚ) / 2 ^ k)

private def pulse (q : ℕ) : Char → LowGate
  | 'h' => LowGate.H q
  | 'x' => LowGate.X q
  | 's' => LowGate.Phase q (1 / 2)
  | 't' => LowGate.Phase q (1 / 4)
  | 'z' => LowGate.Phase q 1
  | _ => LowGate.id

def actualWord (q k : ℕ) : LowGate :=
  if k = 1 then dyadic q k else
    (entry k).pulses.toList.foldr (fun c tail => pulse q c ;; tail) LowGate.id

def wordError (k : ℕ) : ℚ := if k = 1 then 0 else (entry k).error

/-- **H_syn (D5), semantic input.** Per IF word, the exact rational scalar
times the pulses approximates the ideal phase in absolute operator norm. The
P15 Frobenius upper bound is used on the full register, including spectators.
This assumption does not follow from either scalar budget or the T table. -/
def WordAccuracy (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 33 → ∀ (q : ℕ) (ψ : qs.State),
    ‖sf_ex ((entry k).phasePi : ℝ) • LowerGateClass.evalL (actualWord q k) ψ -
      LowerGateClass.evalL (dyadic q k) ψ‖ ≤ ((entry k).error : ℝ) * ‖ψ‖

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

private theorem pulse_isom (q : ℕ) (c : Char) : sf_Iso qs (pulse q c) := by
  unfold pulse
  split
  · exact sf_norm_evalL_H _
  · exact Shor.Readout.norm_evalL_X _
  · exact sf_norm_evalL_Phase _ _
  · exact sf_norm_evalL_Phase _ _
  · exact sf_norm_evalL_Phase _ _
  · exact sf_Iso_Frag .id

theorem word_isom (q k : ℕ) : sf_Iso qs (actualWord q k) := by
  unfold actualWord
  split
  · exact sf_norm_evalL_Phase _ _
  · induction (entry k).pulses.toList with
    | nil => exact sf_Iso_Frag .id
    | cons c cs ih => exact sf_Iso_seq (pulse_isom q c) ih

theorem word_aligned (H_syn : WordAccuracy qs) (q k : ℕ) (hk : 1 ≤ k) (hw : k ≤ 33) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ sf_Ins qs z (wordError k : ℝ) (dyadic q k) (actualWord q k) := by
  by_cases h : k = 1
  · simp only [actualWord, wordError, h, ↓reduceIte, Rat.cast_zero]
    exact ⟨1, norm_one, sf_Ins_refl _⟩
  · have hs : sf_Ins qs (sf_ex ((entry k).phasePi : ℝ)) ((entry k).error : ℝ)
        (actualWord q k) (dyadic q k) := by
      intro ψ
      rw [norm_sub_rev]
      exact H_syn k (by omega) hw q ψ
    simp only [wordError, h, ↓reduceIte]
    exact ⟨_, by rw [norm_inv, sf_norm_ex, inv_one], sf_Ins_swap hs (sf_norm_ex _)⟩

/-- Readout only on an already classical outcome. The witness can vary by branch.
This is not an operator estimate on a coherently controlled word. -/
theorem classical_word (H_syn : WordAccuracy qs) (q k : ℕ) (hk : 2 ≤ k) (hw : k ≤ 26)
    (f : Record → Bool) (r : Record) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ sf_Ins qs z (if f r then (wordError k : ℝ) else 0)
      (if f r then dyadic q k else LowGate.id) (if f r then actualWord q k else LowGate.id) := by
  cases f r
  · exact ⟨1, norm_one, sf_Ins_refl _⟩
  · exact word_aligned H_syn q k (by omega) (by omega)

def stepWord (B : Reg) (i : ℕ) : LowGate :=
  LowGate.H (Lookup.qAt B i) ;; actualWord (Lookup.qAt B i) (B.width - i)

def actualPrefix (B : Reg) (n : ℕ) : LowGate :=
  (List.range n).foldl (fun acc i => acc ;; stepWord B i) LowGate.id

/-- Same LSB-indexed word assignment as `RunLayout.prepP`: k = w, ..., 1. -/
def actualPrep (B : Reg) : LowGate := actualPrefix B B.width

theorem prefix_succ (B : Reg) (n : ℕ) :
    actualPrefix B (n + 1) = actualPrefix B n ;; stepWord B n := by
  simp [actualPrefix, List.range_succ, List.foldl_append]

private theorem step_isom (B : Reg) (i : ℕ) : sf_Iso qs (stepWord B i) :=
  sf_Iso_seq (sf_norm_evalL_H _) (word_isom _ _)

theorem actualPrep_isom (B : Reg) : sf_Iso qs (actualPrep B) := by
  have aux (i : ℕ) : sf_Iso qs (actualPrefix B i) := by
    induction i with
    | zero => exact sf_Iso_Frag .id
    | succ i ih => rw [prefix_succ]; exact sf_Iso_seq ih (step_isom B i)
  exact aux B.width

private theorem ideal_frag (B : Reg) (i : ℕ) : sf_IsoFrag (sf_pre B i) := by
  induction i with
  | zero => exact .id
  | succ i ih => rw [sf_pre_succ]; exact .seq ih (.seq (.h _) (.phase _ _))

private theorem step_aligned (H_syn : WordAccuracy qs) (B : Reg) (hw : B.width ≤ 33)
    (i : ℕ) (hi : i < B.width) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ sf_Ins qs z (wordError (B.width - i) : ℝ) (sf_step B i) (stepWord B i) := by
  obtain ⟨z, hz, h⟩ := word_aligned H_syn (Lookup.qAt B i) (B.width - i) (by omega) (by omega)
  have he : (-2 : ℚ) / 2 ^ (B.width - i) = -(2 ^ (i + 1) : ℚ) / 2 ^ B.width := by
    rw [show (2 : ℚ) ^ B.width = 2 ^ i * 2 ^ (B.width - i) by
      rw [← pow_add, Nat.add_sub_of_le hi.le], pow_succ]
    field_simp
  unfold dyadic at h
  rw [he] at h
  exact ⟨z, hz, sf_Ins_pre (.h _) h⟩

def prefixError (w n : ℕ) : ℚ := ((List.range n).map fun i => wordError (w - i)).sum

/-- VE-P18's `sf_Ins_seq` telescopes on the ideal prefix via actual suffix
isometries. The scalar is common to every input, not chosen after observing it. -/
theorem prep_operator (H_syn : WordAccuracy qs) (B : Reg) (hw : B.width ≤ 33) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ sf_Ins qs z (prefixError B.width B.width : ℝ) (prepGrad B) (actualPrep B) := by
  have aux (n : ℕ) (hn : n ≤ B.width) :
      ∃ z : ℂ, ‖z‖ = 1 ∧ sf_Ins qs z (prefixError B.width n : ℝ) (sf_pre B n) (actualPrefix B n) := by
    induction n with
    | zero =>
      rw [show prefixError B.width 0 = 0 by rfl, Rat.cast_zero]
      exact ⟨1, norm_one, sf_Ins_refl LowGate.id⟩
    | succ n ih =>
      obtain ⟨a, ha, hA⟩ := ih (by omega)
      obtain ⟨b, hb, hB⟩ := step_aligned H_syn B hw n hn
      have he : prefixError B.width (n + 1) = prefixError B.width n + wordError (B.width - n) := by
        simp [prefixError, List.range_succ]
      rw [sf_pre_succ, prefix_succ, he, Rat.cast_add]
      exact ⟨a * b, by rw [norm_mul, ha, hb, one_mul],
        sf_Ins_seq hA hB ha (sf_Iso_Frag (ideal_frag B n)) (step_isom B n)⟩
  exact aux B.width le_rfl

noncomputable def prepError : ℝ := (prefixError 33 33 : ℝ)

theorem prepError_le : prepError ≤ 8.6e-12 := by
  have h : prefixError 33 33 ≤ 4314 / 10 ^ 15 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  unfold prepError
  push_cast at hr
  exact hr.trans (by norm_num)

/-- Argument `H_syn_aligned` of `Catalyst.lifetime_selected31_aligned`, with
`L = actualPrep cat.val` and `Ecat = prepError`. Cleanliness is only needed by
the consumer to identify the reference with `gradState`. -/
theorem prep_aligned (H_syn : WordAccuracy qs) (cat : {B : Reg // B.width = 33}) (b : qs.Basis) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖LowerGateClass.evalL (actualPrep cat.val) (qs.ket b) -
      z • LowerGateClass.evalL (prepGrad cat.val) (qs.ket b)‖ ≤ prepError := by
  obtain ⟨z, hz, h⟩ := prep_operator H_syn cat.val cat.property.le
  refine ⟨z, hz, ?_⟩
  simpa only [ket_norm_one, mul_one, cat.property, prepError] using h (qs.ket b)

end Shor.VE2.Native.Words

#print axioms Shor.VE2.Native.Words.actualPrep_isom
#print axioms Shor.VE2.Native.Words.classical_word
#print axioms Shor.VE2.Native.Words.prep_operator
#print axioms Shor.VE2.Native.Words.prepError_le
#print axioms Shor.VE2.Native.Words.prep_aligned
