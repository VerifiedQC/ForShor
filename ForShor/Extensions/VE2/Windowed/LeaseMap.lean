import ForShor.Extensions.VE2.Windowed.LeaseDefs

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease

variable (R : RunLayout) (extras : List ℕ)

attribute [local irreducible] heap56 C

private theorem interval_bounds (s n q : ℕ) :
    q ∈ (Reg.interval s n).qubits ↔ s ≤ q ∧ q < s + n := by
  simp only [Reg.interval, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨q - s, by omega, by omega⟩

theorem paid_bounds (q : ℕ) : q ∈ (paid R extras).qubits ↔
    start R extras ≤ q ∧ q < start R extras + charge := by
  exact interval_bounds (start R extras) charge q

theorem paid_disjoint : (paid R extras).qubits.Disjoint (R.allQubits ++ extras) := by
  intro q hp hq
  have low := ((paid_bounds R extras q).mp hp).1
  have high : q ≤ (R.allQubits ++ extras).toFinset.sup id :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr hq)
  exact (Nat.not_lt_of_ge high) low

theorem paid_cost : (paid R extras).width = C + 31 ∧
    ((R.allQubits ++ extras ++ (paid R extras).qubits).toFinset.card =
      (R.allQubits ++ extras).toFinset.card + (C + 31)) := by
  have len (s n : ℕ) : (Reg.interval s n).width = n := by
    simp only [Reg.width, Reg.interval, List.length_map, List.length_range]
  have width : (paid R extras).width = C + 31 := len (start R extras) charge
  have sep : _root_.Disjoint (R.allQubits ++ extras).toFinset (paid R extras).qubits.toFinset := by
    apply Finset.disjoint_left.mpr
    intro q hq hp
    exact paid_disjoint R extras (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq)
  refine ⟨width, ?_⟩
  rw [List.toFinset_append, Finset.card_union_of_disjoint sep,
    List.toFinset_card_of_nodup (paid R extras).nodup]
  exact congrArg ((R.allQubits ++ extras).toFinset.card + ·) width

private theorem helpers_at (c s : ℕ) (f : ℕ → ℕ) :
    Set.BijOn (fun q => if q < c then s + q else if q < c + 33 then
      f (32 - (q - c)) else s + (q - 33))
      {q | q < c ∨ c + 33 ≤ q ∧ q < c + 64}
      {y | s ≤ y ∧ y < s + (c + 31)} := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    simp only [Set.mem_ofPred_eq] at hq ⊢
    split_ifs <;> omega
  · intro p hp q hq he
    simp only [Set.mem_ofPred_eq] at hp hq
    dsimp only at he
    split_ifs at he <;> omega
  · intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    by_cases small : y - s < c
    · refine ⟨y - s, Or.inl small, ?_⟩
      simp [small]
      omega
    · refine ⟨y - s + 33, Or.inr ⟨by omega, by omega⟩, ?_⟩
      dsimp only
      split_ifs <;> omega

theorem helper_bij : Set.BijOn (place R extras) helperSlots
    {q | q ∈ (paid R extras).qubits} := by
  simp only [paid_bounds]
  exact helpers_at C (start R extras) (W1.Lookup.qAt R.cat)

private theorem port_at (c s i : ℕ) (f : ℕ → ℕ) (hi : i < 33) :
    (if c + (32 - i) < c then s + (c + (32 - i)) else
      if c + (32 - i) < c + 33 then f (32 - (c + (32 - i) - c))
      else s + (c + (32 - i) - 33)) = f i := by
  split_ifs <;> first | omega | exact congrArg f (by omega)

private theorem port_image (i : ℕ) (hi : i < 33) :
    place R extras (C + (32 - i)) = W1.Lookup.qAt R.cat i :=
  port_at C (start R extras) i (W1.Lookup.qAt R.cat) hi

theorem cat_port (i : ℕ) (hi : i < 33) :
    place R extras (W1.Lookup.qAt (cat 77 heap56) i) = W1.Lookup.qAt R.cat i := by
  have port : W1.Lookup.qAt (cat 77 heap56) i = C + (32 - i) := by
    unfold C
    exact (cat_ports 77 117 heap56).2.1 i hi
  exact (congrArg (place R extras) port).trans (port_image R extras i hi)

private theorem partition_at (c q : ℕ) : q < c + 64 ↔
    (q < c ∨ c + 33 ≤ q ∧ q < c + 64) ∨ ∃ i < 33, q = c + (32 - i) := by
  constructor
  · intro h
    by_cases a : q < c ∨ c + 33 ≤ q ∧ q < c + 64
    · exact Or.inl a
    · exact Or.inr ⟨32 - (q - c), by omega, by omega⟩
  · rintro (h | ⟨i, hi, e⟩) <;> omega

theorem place_bij (hc : R.cat.width = 33) :
    Set.BijOn (place R extras) (Set.Iio (C + 64))
      {q | q ∈ (paid R extras).qubits ++ R.cat.qubits} := by
  have helpers := helper_bij R extras
  have classify (q : ℕ) (hq : q < C + 64) : q ∈ helperSlots ∨
      ∃ i < R.cat.width, q = C + (32 - i) ∧ place R extras q = W1.Lookup.qAt R.cat i := by
    rcases (partition_at C q).mp hq with h | ⟨i, hi, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, hc.symm ▸ hi, rfl, port_image R extras i hi⟩
  have apart {p q : ℕ} (hp : p ∈ (paid R extras).qubits) (hq : q ∈ R.cat.qubits) : p ≠ q := by
    rintro rfl
    apply paid_disjoint R extras hp
    simp [RunLayout.allQubits, hq]
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    apply List.mem_append.mpr
    rcases classify q hq with h | ⟨i, hi, _, e⟩
    · exact Or.inl (helpers.1 h)
    · rw [e]
      exact Or.inr (W1.Lookup.qAt_mem R.cat hi)
  · intro p hp q hq he
    rcases classify p hp with a | ⟨i, hi, pi, ei⟩ <;>
      rcases classify q hq with b | ⟨j, hj, qj, ej⟩
    · exact helpers.2.1 a b he
    · exact (apart (helpers.1 a) (W1.Lookup.qAt_mem R.cat hj) (he.trans ej)).elim
    · exact (apart (helpers.1 b) (W1.Lookup.qAt_mem R.cat hi) (he.symm.trans ei)).elim
    · rw [ei, ej] at he
      have ij := W1.Lookup.qAt_inj R.cat hi hj he
      rw [pi, qj, ij]
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · obtain ⟨q, hq, eq⟩ := helpers.2.2 h
      exact ⟨q, (partition_at C q).mpr (Or.inl hq), eq⟩
    · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
      have hi' : i < R.cat.width := hi
      rw [hc] at hi'
      refine ⟨C + (32 - i), (partition_at C _).mpr (Or.inr ⟨i, hi', rfl⟩), ?_⟩
      rw [port_image R extras i hi', W1.Lookup.qAt, List.getD_eq_getElem _ _ hi]
      exact e

#print axioms paid_bounds
#print axioms paid_disjoint
#print axioms paid_cost
#print axioms helper_bij
#print axioms cat_port
#print axioms place_bij

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
