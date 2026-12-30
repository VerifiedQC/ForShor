import ForShor.Lowering.Construct.GidneyIncrementProofs
import ForShor.ShorVerification.Model.Standard.LowGates
import ForShor.Lowering.Tree.NonVacuity

/-!
# Gidney increment: non-vacuity and the ket law at the concrete standard model

`GidneyIncrementProofs.increment_correct_at_qs` is stated for an arbitrary `LowerGateClass`. Here
the instance is the concrete `Shor.Model.instLowerGateClass` (`evalL L ψ := evalLG L ψ`), given
explicitly, and the statement mentions only the standard model's evaluator `Shor.Model.evalLG`.
We also exhibit the concrete cost and `Honours` witnesses at `n = 128` and `n = 16384` in
`NonVacuityChannel.EC`.
-/

namespace ForShor.Lowering.Construct.GidneyIncrement

open Shor Shor.AF.Quotient ForShor.Lowering.Tree ForShor.Lowering.Construct

/-- The concrete instance is the standard model's evaluator. -/
theorem evalL_concrete (L : LowGate) (ψ : Shor.Model.qs.State) :
    @LowerGateClass.evalL Shor.Model.qs _ Shor.Model.instLowerGateClass L ψ =
      Shor.Model.evalLG L ψ := rfl

/-- C1 at the standard model, any width: the evaluator `Shor.Model.evalLG` sends a ket to a ket
whose bits are incremented. -/
theorem increment_ket_concrete (v : List ℕ) (anc : ℕ) (b : Shor.Model.qs.Basis)
    (hnd : (v ++ [anc]).Nodup) (h1 : 1 ≤ v.length) :
    ∃ b' : Shor.Model.qs.Basis,
      Shor.Model.evalLG (toLow (increment v anc)) (Shor.Model.qs.ket b) = Shor.Model.qs.ket b' ∧
      Construct.bits b' =
        writeList v ((Model.toNatList v (Construct.bits b) + 1) % 2 ^ v.length)
          (Construct.bits b) :=
  @increment_correct_at_qs Shor.Model.qs Shor.Model.instRegEncodingQs
    Shor.Model.instLowerGateClass v anc b hnd h1

theorem nodup_range_snoc' (n : ℕ) : ((List.range n) ++ [n]).Nodup := by
  rw [List.nodup_append]
  refine ⟨List.nodup_range, List.nodup_singleton _, ?_⟩
  intro a ha b hb
  simp only [List.mem_range] at ha
  simp only [List.mem_singleton] at hb
  omega

/-- n = 128 at the concrete model (register `0..127`, ancilla `128`). -/
theorem increment_ket_128 (b : Shor.Model.qs.Basis) :
    ∃ b' : Shor.Model.qs.Basis,
      Shor.Model.evalLG (toLow (increment (List.range 128) 128)) (Shor.Model.qs.ket b) =
        Shor.Model.qs.ket b' ∧
      Construct.bits b' =
        writeList (List.range 128)
          ((Model.toNatList (List.range 128) (Construct.bits b) + 1) % 2 ^ 128)
          (Construct.bits b) := by
  have h := increment_ket_concrete (List.range 128) 128 b (nodup_range_snoc' 128)
    (by rw [List.length_range]; omega)
  rw [List.length_range] at h
  exact h

/-- n = 16384 at the concrete model. -/
theorem increment_ket_16384 (b : Shor.Model.qs.Basis) :
    ∃ b' : Shor.Model.qs.Basis,
      Shor.Model.evalLG (toLow (increment (List.range 16384) 16384)) (Shor.Model.qs.ket b) =
        Shor.Model.qs.ket b' ∧
      Construct.bits b' =
        writeList (List.range 16384)
          ((Model.toNatList (List.range 16384) (Construct.bits b) + 1) % 2 ^ 16384)
          (Construct.bits b) := by
  have h := increment_ket_concrete (List.range 16384) 16384 b (nodup_range_snoc' 16384)
    (by rw [List.length_range]; omega)
  rw [List.length_range] at h
  exact h

/-- `n = 128`: hypotheses jointly satisfiable and the costs evaluate to literals. -/
theorem witness_128 :
    ((List.range 128) ++ [128]).Nodup ∧ 1 ≤ (List.range 128).length ∧
    gc (increment (List.range 128) 128) = (509, 2154, 1508) ∧
    (gc (negate (List.range 128) 128)).1 = 637 ∧
    (gc (negate (List.range 128) 128)) = (637, 2154, 1508) ∧
    rotationAngles (toLow (increment (List.range 128) 128)) = 0 ∧
    rotationAngles (toLow (negate (List.range 128) 128)) = 0 := by
  have hlen : (List.range 128).length = 128 := List.length_range
  have h7 : 7 ≤ (List.range 128).length := by rw [hlen]; omega
  refine ⟨nodup_range_snoc' 128, by rw [hlen]; omega, ?_, ?_, ?_,
    rotationAngles_increment _ _, rotationAngles_negate _ _⟩
  · rw [gc_increment _ _ h7, hlen]; rfl
  · rw [gc_negate _ _ h7, hlen]; rfl
  · rw [gc_negate _ _ h7, hlen]; rfl

/-- `n = 16384`: hypotheses jointly satisfiable and the costs evaluate to literals. -/
theorem witness_16384 :
    ((List.range 16384) ++ [16384]).Nodup ∧ 1 ≤ (List.range 16384).length ∧
    gc (increment (List.range 16384) 16384) = (65533, 278506, 196580) ∧
    (gc (negate (List.range 16384) 16384)).1 = 81917 ∧
    rotationAngles (toLow (increment (List.range 16384) 16384)) = 0 ∧
    rotationAngles (toLow (negate (List.range 16384) 16384)) = 0 := by
  have hlen : (List.range 16384).length = 16384 := List.length_range
  have h7 : 7 ≤ (List.range 16384).length := by rw [hlen]; omega
  refine ⟨nodup_range_snoc' 16384, by rw [hlen]; omega, ?_, ?_,
    rotationAngles_increment _ _, rotationAngles_negate _ _⟩
  · rw [gc_increment _ _ h7, hlen]; rfl
  · rw [gc_negate _ _ h7, hlen]; rfl

/-- The `Honours` obligation at `n = 128` in the concrete channel environment `EC`. -/
theorem honours_128 :
    Honours NonVacuityChannel.EC
      (classicalContract (E := NonVacuityChannel.EC)
        (increment (List.range 128) 128) (List.range 128 ++ [128]).toFinset) :=
  honours_increment NonVacuityChannel.EC (List.range 128) 128
    (List.range 128 ++ [128]).toFinset (Finset.Subset.refl _)
    (NonVacuityChannel.EC_errNil _)

#print axioms increment_ket_128
#print axioms increment_ket_16384
#print axioms increment_ket_concrete
#print axioms witness_128
#print axioms witness_16384
#print axioms honours_128

end ForShor.Lowering.Construct.GidneyIncrement
