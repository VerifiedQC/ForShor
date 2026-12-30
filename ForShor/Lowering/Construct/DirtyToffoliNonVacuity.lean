import ForShor.Lowering.Construct.DirtyToffoli
import ForShor.ShorVerification.Model.Standard.LowGates

namespace ForShor.Lowering.Construct.DirtyToffoliNonVacuity

open Shor Shor.VE2 ForShor.Lowering.Tree ForShor.Lowering.Construct.X
open ForShor.Lowering.Construct.DirtyToffoli

abbrev B := Shor.Model.qs.Basis

/-- The dirty-target witness: both controls and the target set. -/
noncomputable def bSet (c₁ c₂ t : ℕ) : B :=
  wset t true (wset c₂ true (wset c₁ true (RegEncoding.zero : B)))

theorem bit_bSet {c₁ c₂ t h : ℕ} (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t)
    (h1h : c₁ ≠ h) (h2h : c₂ ≠ h) (hth : t ≠ h) :
    RegEncoding.bit c₁ (bSet c₁ c₂ t) = true ∧ RegEncoding.bit c₂ (bSet c₁ c₂ t) = true ∧
    RegEncoding.bit t (bSet c₁ c₂ t) = true ∧ RegEncoding.bit h (bSet c₁ c₂ t) = false := by
  unfold bSet
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bit_wset_ne h1t, bit_wset_ne h12, bit_wset_self]
  · rw [bit_wset_ne h2t, bit_wset_self]
  · rw [bit_wset_self]
  · rw [bit_wset_ne hth.symm, bit_wset_ne h2h.symm, bit_wset_ne h1h.symm, RegEncoding.bit_zero]

theorem bit_zero_h (h : ℕ) : RegEncoding.bit h (RegEncoding.zero : B) = false :=
  RegEncoding.bit_zero h

/-- A register whose first reserve bit is `h`. -/
def resOf (h : ℕ) : ExtReg :=
  ⟨⟨[], by simp⟩, ⟨[h], by simp⟩, by simp [Shor.Disjoint, Reg.empty]⟩

theorem allocBits_resOf (h : ℕ) : QubitCount.allocBits (resOf h) 1 = {h} := by
  simp [QubitCount.allocBits, regQubitSet, ExtReg.newBits, resOf, Reg.take]

-- Placement 1: (0,1,2,3)
theorem nv1_zero :
    evalChX (measured (resOf 3) 0 1 2 3) [⟨1, [], Shor.Model.qs.ket (RegEncoding.zero : B)⟩]
      = [⟨1, [false], ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
            Shor.Model.qs.ket (toffoliBasis 0 1 2 (RegEncoding.zero : B))⟩,
         ⟨1, [true], ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
            Shor.Model.qs.ket (toffoliBasis 0 1 2 (RegEncoding.zero : B))⟩] :=
  measured_construction Shor.Model.qs (resOf 3) 0 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) _ (bit_zero_h 3)

theorem nv1_set :
    evalChX (measured (resOf 3) 0 1 2 3) [⟨1, [], Shor.Model.qs.ket (bSet 0 1 2)⟩]
      = [⟨1, [false], ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
            Shor.Model.qs.ket (toffoliBasis 0 1 2 (bSet 0 1 2))⟩,
         ⟨1, [true], ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
            Shor.Model.qs.ket (toffoliBasis 0 1 2 (bSet 0 1 2))⟩] :=
  measured_construction Shor.Model.qs (resOf 3) 0 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) _
    (bit_bSet (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2

example : RegEncoding.bit 2 (bSet 0 1 2) = true ∧ RegEncoding.bit 0 (bSet 0 1 2) = true ∧
    RegEncoding.bit 1 (bSet 0 1 2) = true ∧ RegEncoding.bit 3 (bSet 0 1 2) = false := by
  obtain ⟨a, b, c, d⟩ := bit_bSet (c₁ := 0) (c₂ := 1) (t := 2) (h := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨c, a, b, d⟩

-- Placement 2: (0,1,16383,16384)
theorem nv2_zero :
    evalChX (measured (resOf 16384) 0 1 16383 16384)
        [⟨1, [], Shor.Model.qs.ket (RegEncoding.zero : B)⟩]
      = [⟨1, [false], ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
            Shor.Model.qs.ket (toffoliBasis 0 1 16383 (RegEncoding.zero : B))⟩,
         ⟨1, [true], ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
            Shor.Model.qs.ket (toffoliBasis 0 1 16383 (RegEncoding.zero : B))⟩] :=
  measured_construction Shor.Model.qs (resOf 16384) 0 1 16383 16384 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ (bit_zero_h 16384)

theorem nv2_set :
    evalChX (measured (resOf 16384) 0 1 16383 16384)
        [⟨1, [], Shor.Model.qs.ket (bSet 0 1 16383)⟩]
      = [⟨1, [false], ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
            Shor.Model.qs.ket (toffoliBasis 0 1 16383 (bSet 0 1 16383))⟩,
         ⟨1, [true], ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
            Shor.Model.qs.ket (toffoliBasis 0 1 16383 (bSet 0 1 16383))⟩] :=
  measured_construction Shor.Model.qs (resOf 16384) 0 1 16383 16384 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _
    (bit_bSet (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2

example : RegEncoding.bit 16383 (bSet 0 1 16383) = true ∧ RegEncoding.bit 0 (bSet 0 1 16383) = true ∧
    RegEncoding.bit 1 (bSet 0 1 16383) = true ∧ RegEncoding.bit 16384 (bSet 0 1 16383) = false := by
  obtain ⟨a, b, c, d⟩ := bit_bSet (c₁ := 0) (c₂ := 1) (t := 16383) (h := 16384)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨c, a, b, d⟩

-- negative control, at a non-degenerate placement: distinct wires 0..3, both controls set, the
-- helper the register's one allocated bit
theorem nv_needs_correction :
    QubitCount.allocBits (resOf 3) 1 = {3} ∧
    evalChX (measuredNoFix (resOf 3) 0 1 2 3) [⟨1, [], Shor.Model.qs.ket (bSet 0 1 2)⟩]
      ≠ [⟨1, [false], ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
            Shor.Model.qs.ket (toffoliBasis 0 1 2 (bSet 0 1 2))⟩,
         ⟨1, [true], ((1 / Real.sqrt (2 : ℝ) : ℂ)) •
            Shor.Model.qs.ket (toffoliBasis 0 1 2 (bSet 0 1 2))⟩] := by
  obtain ⟨h0, h1, -, h3⟩ := bit_bSet (c₁ := 0) (c₂ := 1) (t := 2) (h := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨allocBits_resOf 3, measured_needs_correction Shor.Model.qs (resOf 3) 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ h0 h1 h3⟩

-- cost half
def envX : CostEnvX where
  negation := .oneQubit
  tOfAngle := fun _ => 1
  tOfToffoli := 0
  tOfAngle_neg := fun _ => rfl
  errSound := fun e _ => e = []
  errSound_id := rfl
  errSound_exact := fun _ => rfl
  errSound_seq := by
    intro e f a b ha hb; subst ha; subst hb; rfl
  errSound_adj := fun ha _ => ha
  errSoundX := fun e _ => e = []
  errSoundX_toX := fun _ _ => Iff.rfl
  errSoundX_seq := by
    intro e f a b ha hb; subst ha; subst hb; rfl

theorem honours_1 :
    HonoursX envX (contractMeasured envX (resOf 3) 0 1 2 3 {0, 1, 2}) :=
  honoursX_contractMeasured envX (allocBits_resOf 3) (by decide) (by decide) (by decide)
    (by decide) rfl

theorem honours_2 :
    HonoursX envX (contractMeasured envX (resOf 16384) 0 1 16383 16384 {0, 1, 16383}) :=
  honoursX_contractMeasured envX (allocBits_resOf 16384) (by decide) (by decide) (by decide)
    (by decide) rfl

end ForShor.Lowering.Construct.DirtyToffoliNonVacuity
