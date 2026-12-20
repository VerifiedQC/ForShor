import ForShor.Extensions.VE2.HeapCopies
import ForShor.Extensions.VE2.HeapSweep
import ForShor.Extensions.VE2.LeafRecords

namespace Shor.VE2.HeapSemantic

theorem mass_eq_weighted (cols : List (List Bool)) :
    (HeapSweep.mass cols : ℤ) =
      HeapCopies.weighted cols.length (fun c => (cols[c]?).getD []) := by
  induction cols with
  | nil => simp [HeapSweep.mass, HeapCopies.weighted]
  | cons entries rest ih =>
    change ((entries.count true + 2 * HeapSweep.mass rest : ℕ) : ℤ) = _
    rw [Nat.cast_add, Nat.cast_mul, ih]
    unfold HeapCopies.weighted
    -- Split off index zero; each successor reads the tail at twice its old weight.
    rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ', mul_assoc] <;> exact add_comm _ _

theorem offset_toNat (τ : ℚ) (wz A : ℕ) :
    ((HeapCopies.offset τ wz A).toNat : ℤ) = HeapCopies.offset τ wz A := by
  apply Int.toNat_of_nonneg
  unfold HeapCopies.offset
  exact Int.emod_nonneg _ (pow_ne_zero A (by decide : (2 : ℤ) ≠ 0))

theorem columns_lengths (τ : ℚ) (wz A : ℕ) (z z' : ℕ → Bool) :
    (HeapCopies.columns τ wz A z).map List.length =
      (HeapCopies.columns τ wz A z').map List.length := by
  simp only [HeapCopies.columns, List.map_map]
  apply congrArg (fun f : ℕ → ℕ => (List.range A).map f)
  funext c
  exact (HeapCopies.entries_length τ wz A z c).trans
    (HeapCopies.entries_length τ wz A z' c).symm

theorem sweep_eq_encY (τ : ℚ) (wz A : ℕ) (z : ℕ → Bool) (hA : 1 ≤ A) :
    let cols := HeapCopies.columns τ wz A z
    let K := (HeapCopies.offset τ wz A).toNat
    let out := HeapSweep.sweep cols [] K
    out.bits.length = A ∧ HeapSweep.value out.bits = Leaf.encY τ wz A z := by
  intro cols K out
  have hlen : cols.length = A := HeapCopies.columns_length τ wz A z
  have hK : (K : ℤ) = HeapCopies.offset τ wz A := offset_toNat τ wz A
  have hmass := mass_eq_weighted cols
  rw [hlen] at hmass
  obtain ⟨hbits, hvalue⟩ := HeapSweep.sweep_spec cols K
  refine ⟨hbits.trans hlen, hvalue.trans ?_⟩
  have castModulus : ((2 ^ A : ℕ) : ℤ) = (2 : ℤ) ^ A := by simp
  apply Int.ofNat_inj.mp
  rw [hlen, Int.natCast_emod, Nat.cast_add, hmass, hK, castModulus]
  exact HeapCopies.columns_eq_encY τ wz A z hA

theorem rec60_sweep_eq_encY (z z' : ℕ → Bool) :
    let r := Leaf.rec60
    let cols := HeapCopies.columns r.τ r.wz r.A z
    let K := (HeapCopies.offset r.τ r.wz r.A).toNat
    let out := HeapSweep.sweep cols [] K
    out.bits.length = 117 ∧ HeapSweep.value out.bits = Leaf.encY r.τ r.wz r.A z ∧
      cols.map List.length = (HeapCopies.columns r.τ r.wz r.A z').map List.length := by
  intro r cols K out
  have hA : 1 ≤ r.A := by
    change 1 ≤ (117 : ℕ)
    decide
  have spec := sweep_eq_encY r.τ r.wz r.A z hA
  exact ⟨spec.1, spec.2, columns_lengths r.τ r.wz r.A z z'⟩

end Shor.VE2.HeapSemantic
