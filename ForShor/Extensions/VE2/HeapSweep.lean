import ForShor.Extensions.VE2.HeapColumn

namespace Shor.VE2.HeapSweep

structure Output where
  bits : List Bool
  garbage : List Bool
  ands : Nat

/-- The head column has unit weight. The initial incoming queue is `[]`. -/
def sweep : List (List Bool) → List Bool → Nat → Output
  | [], _, _ => ⟨[], [], 0⟩
  | entries :: rest, incoming, K =>
      let col := HeapColumn.column rest.isEmpty (K % 2 == 1) (entries ++ incoming)
      let tail := sweep rest col.carries (K / 2)
      { bits := col.y :: tail.bits
        garbage := col.garbage ++ tail.garbage
        ands := col.fullAnds + col.halfAnds + tail.ands }

/-- Input mass before adding the offset or any incoming bits. -/
def mass (cols : List (List Bool)) : Nat :=
  cols.foldr (fun entries acc => entries.count true + 2 * acc) 0

def value (bits : List Bool) : Nat :=
  bits.foldr (fun b acc => b.toNat + 2 * acc) 0

theorem low_bit_mod (b : Bool) (n w : Nat) :
    (b.toNat + 2 * n) % 2 ^ (w + 1) = b.toNat + 2 * (n % 2 ^ w) := by
  have hp : 0 < 2 ^ w := Nat.pow_pos (by decide)
  have hr := Nat.mod_lt n hp
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have bound : b.toNat + 2 * (n % 2 ^ w) < 2 ^ (w + 1) := by
    rw [Nat.pow_succ]
    omega
  have split : b.toNat + 2 * n =
      b.toNat + 2 * (n % 2 ^ w) + 2 ^ (w + 1) * (n / 2 ^ w) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ w) 2, Nat.mul_assoc 2,
      Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div]
  rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]

theorem sweep_length (cols : List (List Bool)) (incoming : List Bool) (K : Nat) :
    (sweep cols incoming K).bits.length = cols.length := by
  induction cols generalizing incoming K with
  | nil => rfl
  | cons entries rest ih => simp only [sweep, List.length_cons, ih]

theorem sweep_value (cols : List (List Bool)) (incoming : List Bool) (K : Nat) :
    value (sweep cols incoming K).bits =
      (mass cols + incoming.count true + K) % 2 ^ cols.length := by
  induction cols generalizing incoming K with
  | nil => simp [sweep, value, Nat.mod_one]
  | cons entries rest ih =>
    let u := K % 2 == 1
    let xs := entries ++ incoming
    have hu : u.toNat = K % 2 := by
      have h : K % 2 = 0 ∨ K % 2 = 1 := by omega
      rcases h with h | h <;> simp [u, h]
    have total : mass (entries :: rest) + incoming.count true + K =
        xs.count true + u.toNat + 2 * (mass rest + K / 2) := by
      change entries.count true + 2 * mass rest + incoming.count true + K =
        (entries ++ incoming).count true + u.toNat + 2 * (mass rest + K / 2)
      rw [List.count_append, hu]
      omega
    rw [total, List.length_cons]
    cases rest with
    | nil =>
      -- At top the unused quotient contributes a multiple of the entire modulus.
      let r := HeapColumn.column true u xs
      have top : r.y.toNat = (xs.count true + u.toNat) % 2 ∧ r.carries = [] :=
        (HeapColumn.column_spec true u xs).1
      change r.y.toNat + 2 * 0 = (xs.count true + u.toNat + 2 * (0 + K / 2)) % 2
      rw [top.1]
      omega
    | cons next tail =>
      let r := HeapColumn.column false u xs
      have conserved : xs.count true + u.toNat = r.y.toNat + 2 * r.carries.count true :=
        (HeapColumn.column_spec false u xs).1
      have regroup : xs.count true + u.toNat + 2 * (mass (next :: tail) + K / 2) =
          r.y.toNat + 2 * (mass (next :: tail) + r.carries.count true + K / 2) := by
        rw [conserved]
        omega
      change r.y.toNat + 2 * value (sweep (next :: tail) r.carries (K / 2)).bits =
        (xs.count true + u.toNat + 2 * (mass (next :: tail) + K / 2)) %
          2 ^ ((next :: tail).length + 1)
      rw [ih r.carries (K / 2), regroup, low_bit_mod]

/-- HeapSweep, starting with no carries. -/
theorem sweep_spec (cols : List (List Bool)) (K : Nat) :
    let out := sweep cols [] K
    out.bits.length = cols.length ∧
      value out.bits = (mass cols + K) % 2 ^ cols.length := by
  refine ⟨sweep_length cols [] K, ?_⟩
  simpa only [List.count_nil, Nat.add_zero] using sweep_value cols [] K

-- The low column sends [true, false] after the fresh top entry.
theorem sweep_witness : sweep [[true, false], [false]] [] 5 =
    ⟨[false, true], [true, false, false, false, true, false], 1⟩ := by
  simp [sweep, HeapColumn.column, HeapColumn.compress]

-- Two true inputs at top overflow: both wires are consumed but no AND is charged there.
theorem top_carry_witness : sweep [[true, true], [true]] [] 0 =
    ⟨[false, false], [true, true, true, true], 1⟩ := by
  simp [sweep, HeapColumn.column, HeapColumn.compress]

end Shor.VE2.HeapSweep
