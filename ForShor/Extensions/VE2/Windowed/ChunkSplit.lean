import ForShor.Extensions.VE2.Windowed.ChunkGates

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.ChunkProgram

def Effect (p : NProg) (x : Model.qs.Basis) (R : List ℕ) (e : Bool) (k : ℕ) : Prop :=
  ∃ y, EncodeY.Runs Model.qs p x y ∧ ∀ i, RegEncoding.bit i y =
    (RegEncoding.bit i x ^^ (e && (decide (i ∈ R) && k.testBit (R.idxOf i))))

theorem split_effect (q : ℕ) (A S R : List ℕ) (T : List Bool → ℕ)
    (g : Model.qs.Basis → Bool) (p : Bool → NProg)
    (hqA : q ∉ A) (hqS : q ∉ S) (hqR : q ∉ R)
    (hAR : ∀ i ∈ A, i ∉ R) (hSR : ∀ i ∈ S, i ∉ R)
    (hg : ∀ x y : Model.qs.Basis,
      (∀ i : ℕ, i ≠ q → i ∉ R → RegEncoding.bit i y = RegEncoding.bit i x) → g y = g x)
    (hp : ∀ (v : Bool) (a : Model.qs.Basis), (∀ i ∈ S, RegEncoding.bit i a = false) →
      Effect (p v) a R (g a && RegEncoding.bit q a)
        (T (v :: A.map (fun i => RegEncoding.bit i a))))
    (x : Model.qs.Basis) (clean : ∀ i ∈ S, RegEncoding.bit i x = false) :
    Effect ((([NOp.x q] : NProg) ++ p false) ++ (([NOp.x q] : NProg) ++ p true))
      x R (g x) (T (RegEncoding.bit q x :: A.map (fun i => RegEncoding.bit i x))) := by
  -- At either arm, read the enable and remaining address from the initial state.
  have arm (v : Bool) (a : Model.qs.Basis)
      (frame : ∀ i : ℕ, i ≠ q → i ∉ R → RegEncoding.bit i a = RegEncoding.bit i x) :
      Effect (p v) a R (g x && RegEncoding.bit q a)
        (T (v :: A.map (fun i => RegEncoding.bit i x))) := by
    have cleanA : ∀ i ∈ S, RegEncoding.bit i a = false := by
      intro i hi
      have hne : i ≠ q := fun e => hqS (e ▸ hi)
      exact (frame i hne (hSR i hi)).trans (clean i hi)
    have addr : A.map (fun i => RegEncoding.bit i a) =
        A.map (fun i => RegEncoding.bit i x) := by
      apply List.map_congr_left
      intro i hi
      have hne : i ≠ q := fun e => hqA (e ▸ hi)
      exact frame i hne (hAR i hi)
    rw [← hg x a frame, ← addr]
    exact hp v a cleanA

  obtain ⟨a, runA, ha⟩ := gateX q x
  have haq : RegEncoding.bit q a = !RegEncoding.bit q x := by simp [ha]
  have frameA : ∀ i : ℕ, i ≠ q → i ∉ R → RegEncoding.bit i a = RegEncoding.bit i x := by
    intro i hi _
    rw [ha i, if_neg hi]
  obtain ⟨b, runB, hb⟩ := arm false a frameA
  obtain ⟨c, runC, hc⟩ := gateX q b
  have hcq : RegEncoding.bit q c = RegEncoding.bit q x := by
    simp [hc, hb, hqR, haq]
  have frameC : ∀ i : ℕ, i ≠ q → i ∉ R → RegEncoding.bit i c = RegEncoding.bit i x := by
    intro i hi hR
    rw [hc i, if_neg hi, hb i]
    simp [hR, frameA i hi hR]
  obtain ⟨d, runD, hd⟩ := arm true c frameC
  refine ⟨d, (runA.append runB).append (runC.append runD), ?_⟩
  intro i
  by_cases hi : i = q
  · subst i
    simp [hd, hqR, hcq]
  · rw [hd i, hcq, hc i, if_neg hi, hb i, haq, ha i, if_neg hi]
    cases RegEncoding.bit q x <;> simp

end Shor.VE2.Native.ChunkProgram
