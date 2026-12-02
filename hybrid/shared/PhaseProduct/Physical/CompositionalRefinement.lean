import PhaseProduct.Physical.Compositional

namespace PhaseProduct.Physical.Compositional

variable {Q : Type}

theorem value_append (s : Bits Q) (low high : List Q) :
    ScaledAdd.value s (low ++ high) = ScaledAdd.value s low +
      (2:ℤ)^low.length * ScaledAdd.value s high := by
  induction low with
  | nil => simp [ScaledAdd.value]
  | cons q low ih => simp only [List.cons_append,List.length_cons,ScaledAdd.value,ih,pow_succ]; ring

/-- Source truncation takes the low physical wires. Its signed or unsigned
interpretation before truncation gives the identical destination residue. -/
theorem truncate_source [DecidableEq Q] (s : Bits Q) (low high : List Q) (signed : Bool) :
    Int.ModEq ((2:ℤ)^low.length)
      (decode ⟨(low++high).length,signed⟩ (fun i => s ((low++high).get i)))
      (ScaledAdd.value s low) := by
  have divisible : (2:ℤ)^low.length ∣ 2^(low++high).length :=
    ⟨2^high.length,by simp [pow_add]⟩
  apply ((RationalLowering.decode_modular (low++high) signed s).of_dvd divisible).trans
  unfold Int.ModEq
  rw [value_append,Int.add_mul_emod_self_left]

/-- Raw modular arithmetic becomes exact integer arithmetic once the
chronological source and destination encodings and the desired range are proved. -/
theorem exact_residue {modulus low result desired : ℤ}
    (equiv : Int.ModEq modulus result desired)
    (rlo : low ≤ result) (rhi : result < low + modulus)
    (dlo : low ≤ desired) (dhi : desired < low + modulus) : result = desired := by
  have offset := equiv.sub (Int.ModEq.refl (n := modulus) low)
  change (result-low) % _ = (desired-low) % _ at offset
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at offset
  omega

theorem paddedAdd_exact [DecidableEq Q] (copies : List (Q × Q)) (c : Q) (ext dst : List Q)
    (terms : List ScaledAdd.Term) (s : Bits Q) (good : ScaledAdd.Good c ext dst)
    (valid : Valid (copyProgram copies)) (separate : Supported (copyProgram copies) {q | q ∉ dst})
    (carry : (run (copyProgram copies) s).1 c = false)
    (x y result low : ℤ)
    (source : Int.ModEq ((2:ℤ)^dst.length) x (ScaledAdd.value (run (copyProgram copies) s).1 ext))
    (destination : Int.ModEq ((2:ℤ)^dst.length) y (ScaledAdd.value s dst))
    (out : Int.ModEq ((2:ℤ)^dst.length) result
      (ScaledAdd.value (run (paddedAdd copies c ext dst terms) s).1 dst))
    (rlo : low ≤ result) (rhi : result < low + (2:ℤ)^dst.length)
    (dlo : low ≤ y + PhaseProduct.ScaledAdd.coefficient terms * x)
    (dhi : y + PhaseProduct.ScaledAdd.coefficient terms * x < low + (2:ℤ)^dst.length) :
    result = y + PhaseProduct.ScaledAdd.coefficient terms * x := by
  have core := (paddedAdd_run copies c ext dst terms s good valid separate carry).2.2
  have raw : Int.ModEq ((2:ℤ)^dst.length)
      (ScaledAdd.value (run (paddedAdd copies c ext dst terms) s).1 dst)
      (ScaledAdd.value s dst + PhaseProduct.ScaledAdd.coefficient terms *
        ScaledAdd.value (run (copyProgram copies) s).1 ext) := by
    unfold Int.ModEq
    rw [core,Int.emod_emod]
  exact exact_residue ((out.trans raw).trans (destination.add (source.mul_left _)).symm) rlo rhi dlo dhi

#print axioms truncate_source
#print axioms paddedAdd_exact

theorem decode_interval (dst : List Q) (signed : Bool) (s : Bits Q)
    (positive : 0 < dst.length) :
    let low : ℤ := if signed then -(2:ℤ)^(dst.length-1) else 0
    low ≤ decode ⟨dst.length,signed⟩ (s ∘ dst.get) ∧
      decode ⟨dst.length,signed⟩ (s ∘ dst.get) < low + 2^dst.length := by
  have bounds (n : ℕ) (b : Bool) (x : PhaseProduct.Bits ⟨n+1,b⟩) :
      let low : ℤ := if b then -(2:ℤ)^n else 0
      low ≤ decode ⟨n+1,b⟩ x ∧ decode ⟨n+1,b⟩ x < low + 2^(n+1) := by
    cases b with
    | false => simpa using RationalLowering.unsigned_bounds (n+1) x
    | true =>
      have h := RationalLowering.signed_bounds n x
      dsimp only
      refine ⟨h.1,?_⟩
      rw [pow_succ]
      omega
  cases dst with
  | nil => simp at positive
  | cons q qs => exact bounds qs.length signed _

theorem raw_of_decode_eq [DecidableEq Q] (dst : List Q) (signed : Bool)
    (s t : Bits Q) (h : decode ⟨dst.length,signed⟩ (s ∘ dst.get) =
      decode ⟨dst.length,signed⟩ (t ∘ dst.get)) :
    ScaledAdd.value s dst = ScaledAdd.value t dst := by
  have a := RationalLowering.decode_modular dst signed s
  have b := RationalLowering.decode_modular dst signed t
  have mid : Int.ModEq ((2:ℤ)^dst.length)
      (decode ⟨dst.length,signed⟩ (s ∘ dst.get)) (decode ⟨dst.length,signed⟩ (t ∘ dst.get)) :=
    congrArg (· % ((2:ℤ)^dst.length)) h
  have eqv := (a.symm.trans mid).trans b
  change ScaledAdd.value s dst % _ = ScaledAdd.value t dst % _ at eqv
  rw [Int.emod_eq_of_lt (ScaledAdd.value_bounds s dst).1 (ScaledAdd.value_bounds s dst).2,
    Int.emod_eq_of_lt (ScaledAdd.value_bounds t dst).1 (ScaledAdd.value_bounds t dst).2] at eqv
  exact eqv

#print axioms decode_interval
#print axioms raw_of_decode_eq

end PhaseProduct.Physical.Compositional
