import ForShor.Extensions.VE2.Windowed.PairAdd

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.PTPMultiply

private def digitWeight (a i : ℕ) : ℕ := if a.testBit i then 2 ^ i else 0

private theorem prefix_succ (a i : ℕ) :
    a % 2 ^ (i + 1) = a % 2 ^ i + digitWeight a i := by
  rw [Nat.mod_pow_succ, digitWeight, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with h | h <;> simp [h]

variable (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]

theorem accumulate_runs (s y c : Reg) (f : ℕ) (left right : ℕ → ℕ)
    (m n A B : ℕ) (x : qs.Basis) (hw : Workspace qs s y c f x)
    (hd : ∀ i < m, ∀ j < n, Separated s y c f (left i) (right j))
    (hl : ∀ i < m, RegEncoding.bit (left i) x = A.testBit i)
    (hr : ∀ j < n, RegEncoding.bit (right j) x = B.testBit j) :
    EncodeY.Runs qs (accumulate s y c f left right m n) x
      (RegEncoding.writeNat y
        (((A % 2 ^ m) * (B % 2 ^ n) + RegEncoding.toNat y x) % 2 ^ y.width) x) := by
  let block := fun i j => pair s y c f (left i) (right j) i j
  let row := fun i => (List.range n).flatMap (block i)
  -- Keep the unreduced prefix sum separate from the initial accumulator.
  let out := fun k : ℕ => RegEncoding.writeNat y
    ((k + RegEncoding.toNat y x) % 2 ^ y.width) x
  have initial : out 0 = x := by
    dsimp only [out]
    rw [Nat.zero_add, Nat.mod_eq_of_lt (sf_toNat_lt y x), RegEncoding.writeNat_toNat]
  have step (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n) (k : ℕ) :
      EncodeY.Runs qs (block i j) (out k) (out (k + digitWeight A i * digitWeight B j)) := by
    let v := (k + RegEncoding.toNat y x) % 2 ^ y.width
    let b := RegEncoding.writeNat y v x
    have distinct := hw.layout.distinct
    rw [List.nodup_append, List.nodup_append] at distinct
    obtain ⟨⟨_, _, dsy⟩, _, dc⟩ := distinct
    have clean : Workspace qs s y c f b := by
      refine ⟨hw.layout, hw.free, hw.outsideCarry, ?_, ?_, ?_⟩
      · exact (sf_bit_writeNat_out y v x f hw.free.2).trans hw.flag
      · exact (sf_toNat_writeNat_disj s y v x
          (fun q hq e => dsy q hq q e rfl)).trans hw.load
      · exact (sf_toNat_writeNat_disj c y v x
          (fun q hq e => dc q (List.mem_append_right _ e) q hq rfl)).trans hw.carry
    have sep := hd i hi j hj
    have lbit : RegEncoding.bit (left i) b = A.testBit i :=
      (sf_bit_writeNat_out y v x _ sep.2.2.2.1.2).trans (hl i hi)
    have rbit : RegEncoding.bit (right j) b = B.testBit j :=
      (sf_bit_writeNat_out y v x _ sep.2.2.2.2.1.2).trans (hr j hj)
    have value : RegEncoding.toNat y b = v :=
      sf_toNat_writeNat y v x (Nat.mod_lt _ (Nat.two_pow_pos _))
    have weight : (if A.testBit i && B.testBit j then 2 ^ (i + j) else 0) =
        digitWeight A i * digitWeight B j := by
      cases ha : A.testBit i <;> cases hb : B.testBit j <;>
        simp [digitWeight, ha, hb, pow_add]
    have combine (d : ℕ) : (d + v) % 2 ^ y.width =
        (k + d + RegEncoding.toNat y x) % 2 ^ y.width := by
      unfold v
      rw [Nat.add_mod d _ (2 ^ y.width), Nat.mod_mod, ← Nat.add_mod,
        ← Nat.add_assoc, Nat.add_comm d k]
    have overwrite (w : ℕ) : RegEncoding.writeNat y w b = RegEncoding.writeNat y w x := by
      apply RegEncoding.basis_ext
      intro q
      by_cases hq : q ∈ y.qubits
      · exact RegEncoding.bit_writeNat_in y w b x q hq
      · rw [sf_bit_writeNat_out y w b q hq, sf_bit_writeNat_out y w x q hq]
        exact sf_bit_writeNat_out y v x q hq
    have run := pair_runs qs s y c f (left i) (right j) i j b clean sep
    rw [lbit, rbit, value, weight, combine, overwrite] at run
    exact run
  have runRow (i : ℕ) (hi : i < m) (k t : ℕ) (ht : t ≤ n) :
      EncodeY.Runs qs ((List.range t).flatMap (block i)) (out k)
        (out (k + digitWeight A i * (B % 2 ^ t))) := by
    induction t with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, pow_zero, Nat.mod_one,
        Nat.mul_zero, Nat.add_zero]
      exact ⟨LowerGateClass.evalL_id _, trivial, trivial⟩
    | succ t ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, prefix_succ B t, Nat.mul_add, ← Nat.add_assoc]
      exact EncodeY.Runs.append (ih (Nat.le_of_succ_le ht)) (step i hi t ht _)
  have runRows (t : ℕ) (ht : t ≤ m) :
      EncodeY.Runs qs ((List.range t).flatMap row) x
        (out ((A % 2 ^ t) * (B % 2 ^ n))) := by
    induction t with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, pow_zero, Nat.mod_one,
        Nat.zero_mul, initial]
      exact ⟨LowerGateClass.evalL_id _, trivial, trivial⟩
    | succ t ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, prefix_succ A t, Nat.add_mul]
      exact EncodeY.Runs.append (ih (Nat.le_of_succ_le ht)) (runRow t ht _ n le_rfl)
  exact runRows m le_rfl

#print axioms accumulate_runs

end Shor.VE2.Native.PTPMultiply
