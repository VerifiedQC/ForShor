import ForShor.Extensions.VE2.InverseOps
import ForShor.Extensions.VE2.HeapCompress

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.HeapHalf

/-- The non-top, two-bit branch of heap.py:309–317. -/
def word (a b s t : ℕ) : NProg :=
  [.cx a s, .cx b s, .and a b t true true]

theorem word_spec (a b s t : ℕ) :
    word a b s t = [.cx a s, .cx b s, .and a b t true true] ∧
    NProg.adj (word a b s t) = [.andAdj a b t true true, .cx b s, .cx a s] ∧
    NProg.tcost (word a b s t) = 4 ∧
    NProg.tcost (NProg.adj (word a b s t)) = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem distinct {a b s t : ℕ} (hd : [a, b, s, t].Nodup) :
    a ≠ b ∧ a ≠ s ∧ a ≠ t ∧ b ≠ s ∧ b ≠ t ∧ s ≠ t := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hd
  obtain ⟨⟨hab, has, hat, _⟩, ⟨hbs, hbt, _⟩, ⟨hst, _⟩, _⟩ := hd
  exact ⟨hab, has, hat, hbs, hbt, hst⟩

theorem classical_ops (a b s t : ℕ) (hd : [a, b, s, t].Nodup) :
    ∀ o ∈ word a b s t, sf_Cl o := by
  obtain ⟨hab, has, hat, hbs, hbt, _⟩ := distinct hd
  intro o ho
  simp only [word, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact has
  · exact hbs
  · exact ⟨hab, hat, hbt⟩

section Basis

variable {B : Type*} [RegEncoding B]

def Ready (a b s t : ℕ) (x : B) : Prop :=
  [a, b, s, t].Nodup ∧ RegEncoding.bit s x = false ∧ RegEncoding.bit t x = false

noncomputable def result (a b s t : ℕ) (x : B) : B :=
  sf_stepB (.and a b t true true) (sf_stepB (.cx b s) (sf_stepB (.cx a s) x))

-- Retain the incoming target bits so that the same calculation covers dirty inputs.
private theorem targets (a b s t : ℕ) (x : B) (hd : [a, b, s, t].Nodup) :
    RegEncoding.bit s (result a b s t x) =
      ((RegEncoding.bit s x ^^ RegEncoding.bit a x) ^^ RegEncoding.bit b x) ∧
    RegEncoding.bit t (result a b s t x) =
      (RegEncoding.bit t x ^^ (RegEncoding.bit a x && RegEncoding.bit b x)) := by
  obtain ⟨_, has, _, hbs, _, hst⟩ := distinct hd
  constructor
  · simp [result, Function.update, hst, hbs]
  · cases ha : RegEncoding.bit a x <;> cases hb : RegEncoding.bit b x <;>
      simp [result, Function.update, hst.symm, has, hbs, ha, hb]

theorem output_bits (a b s t : ℕ) (x : B) (h : Ready a b s t x) :
    let y := result a b s t x
    RegEncoding.bit s y = (RegEncoding.bit a x ^^ RegEncoding.bit b x) ∧
    RegEncoding.bit t y = (RegEncoding.bit a x && RegEncoding.bit b x) ∧
    RegEncoding.bit a y = RegEncoding.bit a x ∧
    RegEncoding.bit b y = RegEncoding.bit b x ∧
    ∀ r, r ≠ s → r ≠ t → RegEncoding.bit r y = RegEncoding.bit r x := by
  obtain ⟨_, has, hat, hbs, hbt, _⟩ := distinct h.1
  have frame : ∀ r, r ≠ s → r ≠ t → RegEncoding.bit r (result a b s t x) = RegEncoding.bit r x := by
    intro r hrs hrt
    simp [result, Function.update, hrs, hrt]
  obtain ⟨hs, ht⟩ := targets a b s t x h.1
  refine ⟨?_, ?_, frame a has hat, frame b hbs hbt, frame⟩
  · simpa [h.2.1] using hs
  · simpa [h.2.2] using ht

theorem column_link (a b s t : ℕ) (x : B) (h : Ready a b s t x) :
    let y := result a b s t x
    let col := HeapColumn.compress false [RegEncoding.bit a x, RegEncoding.bit b x]
    col.garbage = [RegEncoding.bit a y, RegEncoding.bit b y] ∧
    col.fullAnds = 0 ∧ col.halfAnds = 1 ∧
    (RegEncoding.bit a x).toNat + (RegEncoding.bit b x).toNat =
      (RegEncoding.bit s y).toNat + 2 * (RegEncoding.bit t y).toNat := by
  obtain ⟨hs, ht, ha, hb, _⟩ := output_bits a b s t x h
  dsimp only
  rw [HeapColumn.compress, ha, hb, hs, ht]
  refine ⟨rfl, rfl, rfl, ?_⟩
  have parity (u v : Bool) : (u ^^ v) = (u != v) := by cases u <;> cases v <;> rfl
  rw [parity]
  exact HeapColumn.half_value _ _

theorem refuse_dirty (a b s t : ℕ) (x : B)
    (hd : RegEncoding.bit s x = true ∨ RegEncoding.bit t x = true) :
    ¬ Ready a b s t x := by
  intro h
  simp [h.2.1, h.2.2] at hd

theorem refuse_alias (a b s t : ℕ) (x : B)
    (ha : a = b ∨ a = s ∨ a = t ∨ b = s ∨ b = t ∨ s = t) :
    ¬ Ready a b s t x := by
  intro h
  obtain ⟨hab, has, hat, hbs, hbt, hst⟩ := distinct h.1
  simp [hab, has, hat, hbs, hbt, hst] at ha

theorem dirty_result (a b s t : ℕ) (x : B) (hd : [a, b, s, t].Nodup)
    (dirty : RegEncoding.bit s x = true ∨ RegEncoding.bit t x = true) :
    let y := result a b s t x
    ¬ (RegEncoding.bit s y = (RegEncoding.bit a x ^^ RegEncoding.bit b x) ∧
       RegEncoding.bit t y = (RegEncoding.bit a x && RegEncoding.bit b x)) := by
  obtain ⟨hs, ht⟩ := targets a b s t x hd
  dsimp only
  rw [hs, ht]
  have cancel (u v w : Bool) : (u ^^ w) = (v ^^ w) → u = v := by
    cases u <;> cases v <;> cases w <;> decide
  rintro ⟨sum, carry⟩
  have clean (u v : Bool) (e : (u ^^ v) = v) : u = false :=
    cancel u false v (by simpa using e)
  exact refuse_dirty a b s t x dirty ⟨hd, clean _ _ (cancel _ _ _ sum), clean _ _ carry⟩

theorem matched_refusals (x : B) (h : Ready 0 1 2 3 x) :
    ¬ Ready 0 1 2 3 (sf_stepB (.x 2) x) ∧
    ¬ Ready 0 1 2 3 (sf_stepB (.x 3) x) ∧
    ¬ Ready 0 1 2 2 x ∧ ¬ Ready 0 0 2 3 x := by
  refine ⟨refuse_dirty _ _ _ _ _ (.inl ?_), refuse_dirty _ _ _ _ _ (.inr ?_),
    refuse_alias _ _ _ _ _ (by decide), refuse_alias _ _ _ _ _ (by decide)⟩
  · simp [h.2.1]
  · simp [h.2.2]

private theorem prepare (x : B) (q : ℕ) (v : Bool) :
    ∃ y : B, ∀ r, RegEncoding.bit r y = if r = q then v else RegEncoding.bit r x := by
  by_cases h : RegEncoding.bit q x = v
  · refine ⟨x, fun r => ?_⟩
    split
    · subst r; exact h
    · rfl
  · refine ⟨sf_stepB (.x q) x, fun r => ?_⟩
    have flip : (!RegEncoding.bit q x) = v := by
      cases hv : RegEncoding.bit q x <;> cases v <;> simp_all
    by_cases hr : r = q
    · subst r; simpa using flip
    · simp [Function.update, hr]

end Basis

variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]

theorem forward (a b s t : ℕ) (x : qs.Basis) (h : Ready a b s t x) :
    EncodeY.Runs qs (word a b s t) x (result a b s t x) := by
  obtain ⟨hab, has, hat, hbs, hbt, hst⟩ := distinct h.1
  constructor
  · rw [word, result, NProg.coh, LowerGateClass.evalL_seq, sf_coh_ket_op (.cx a s) has,
      NProg.coh, LowerGateClass.evalL_seq, sf_coh_ket_op (.cx b s) hbs,
      NProg.coh, LowerGateClass.evalL_seq, sf_coh_ket_op (.and a b t true true) ⟨hab, hat, hbt⟩,
      NProg.coh, LowerGateClass.evalL_id]
  · exact ⟨trivial, trivial, trivial, trivial⟩
  · refine ⟨trivial, trivial, ⟨hab, hat, hbt, ?_⟩, trivial⟩
    rw [sf_coh_ket_op (.cx a s) has, sf_coh_ket_op (.cx b s) hbs]
    refine CleanClosure.ket _ ?_
    simp [Function.update, hst.symm, h.2.2]

theorem backward (a b s t : ℕ) (x : qs.Basis) (h : Ready a b s t x) :
    EncodeY.Runs qs (NProg.adj (word a b s t)) (result a b s t x) x := by
  exact EncodeY.inverse_runs qs (classical_ops a b s t h.1) (forward qs a b s t x h)

theorem witness [Nonempty qs.Basis] :
    ∃ x : qs.Basis, Ready 0 1 2 3 x ∧
      RegEncoding.bit 0 x = true ∧ RegEncoding.bit 1 x = true ∧
      RegEncoding.bit 2 (result 0 1 2 3 x) = false ∧
      RegEncoding.bit 3 (result 0 1 2 3 x) = true ∧
      EncodeY.Runs qs (word 0 1 2 3) x (result 0 1 2 3 x) ∧
      EncodeY.Runs qs (NProg.adj (word 0 1 2 3)) (result 0 1 2 3 x) x := by
  obtain ⟨seed⟩ := (inferInstance : Nonempty qs.Basis)
  obtain ⟨x₀, h₀⟩ := prepare seed 0 true
  obtain ⟨x₁, h₁⟩ := prepare x₀ 1 true
  obtain ⟨x₂, h₂⟩ := prepare x₁ 2 false
  obtain ⟨x, h₃⟩ := prepare x₂ 3 false
  have bits : RegEncoding.bit 0 x = true ∧ RegEncoding.bit 1 x = true ∧
      RegEncoding.bit 2 x = false ∧ RegEncoding.bit 3 x = false := by
    simp [h₃, h₂, h₁, h₀]
  obtain ⟨ha, hb, hs, ht⟩ := bits
  have ready : Ready 0 1 2 3 x := ⟨by decide, hs, ht⟩
  obtain ⟨sum, carry, _⟩ := output_bits 0 1 2 3 x ready
  refine ⟨x, ready, ha, hb, ?_, ?_, forward qs _ _ _ _ x ready, backward qs _ _ _ _ x ready⟩
  · simpa [ha, hb] using sum
  · simpa [ha, hb] using carry

end Shor.VE2.Native.HeapHalf
