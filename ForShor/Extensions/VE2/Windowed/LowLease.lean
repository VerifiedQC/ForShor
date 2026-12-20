import ForShor.Extensions.VE2.Windowed.LowDefs
import ForShor.Extensions.VE2.Windowed.PairAdd

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.PTPMultiply.Low
open D4 D4.Interpolation

variable {η : ℝ} {R : RunLayout} {s : Setup η} {i : ℕ}
  (extra : List ℕ) (five : Bool) (b : Model.qs.Basis)

private theorem interval_mem (a n q : ℕ) :
    q ∈ (Reg.interval a n).qubits ↔ a ≤ q ∧ q < a + n := by
  simp only [Reg.interval, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨q - a, by omega, by omega⟩

theorem allocation (R : RunLayout) (s : Setup η) :
    let a := base R s extra
    let old := R.allQubits ++ reserved s extra
    (paid a).qubits.Disjoint old ∧ (paid a).width = 1962 ∧
    (old ++ (paid a).qubits).toFinset.card = old.toFinset.card + 1962 ∧
    ∀ j < 654, gq (y a).qubits j = a + GeneralLeaf.zWire 654 j := by
  intro a old
  have fresh : (paid a).qubits.Disjoint old := by
    intro q hp hq
    have low := ((interval_mem a 1962 q).mp hp).1
    have high : q ≤ old.toFinset.sup id :=
      Finset.le_sup (f := id) (List.mem_toFinset.mpr hq)
    change old.toFinset.sup id + 1 ≤ q at low
    omega
  have width : (paid a).width = 1962 := by simp [paid, Reg.width, Reg.interval]
  refine ⟨fresh, width, ?_, ?_⟩
  · have sep : _root_.Disjoint old.toFinset (paid a).qubits.toFinset := by
      apply Finset.disjoint_left.mpr
      intro q hq hp
      exact fresh (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq)
    rw [List.toFinset_append, Finset.card_union_of_disjoint sep,
      List.toFinset_card_of_nodup (paid a).nodup]
    exact congrArg (old.toFinset.card + ·) width
  · intro j hj
    rw [sf_gq_eq _ _ (by simpa [y, GradQFT.revReg, Reg.interval] using hj)]
    simp only [y, GradQFT.revReg, Reg.interval, List.getElem_reverse,
      List.length_map, List.length_range, List.getElem_map, List.getElem_range,
      GeneralLeaf.zWire]
    <;> omega

theorem ready (hw : R.FixedHardware) (hm : R.MatchWindow i s)
    (hz : Clean (base R s extra) b) :
    let a := base R s extra
    Workspace Model.qs (load a) (y a) (carry a) (flag a) b ∧
    RegEncoding.toNat (y a) b = 0 ∧
    ∀ j < 301, ∀ k < 301,
      Separated (load a) (y a) (carry a) (flag a) (lhs R five j) (rhs R five k) := by
  intro a
  have L (q : ℕ) : q ∈ (load a).qubits ↔ a + 654 ≤ q ∧ q < a + 1308 :=
    interval_mem _ _ _
  have revReg_qubits (r : Reg) :
      (GradQFT.revReg r).qubits = r.qubits.reverse := by
    simp only [GradQFT.revReg]
  have Y (q : ℕ) : q ∈ (y a).qubits ↔ a ≤ q ∧ q < a + 654 := by
    unfold y
    rw [revReg_qubits, List.mem_reverse]
    exact interval_mem a 654 q
  have C (q : ℕ) : q ∈ (carry a).qubits ↔ a + 1308 ≤ q ∧ q < a + 1961 :=
    interval_mem _ _ _
  have zero (r : Reg) (sub : ∀ q ∈ r.qubits, a ≤ q ∧ q < a + 1962) :
      RegEncoding.toNat r b = 0 := by
    apply sf_toNat_eq_of_bits r b 0 (by positivity)
    intro j hj
    rw [hz _ ((interval_mem a 1962 _).mpr (sub _ (sf_gq_mem _ j hj)))]
    simp
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, zero _ ?_, zero _ ?_⟩, zero _ ?_, ?_⟩
  · simp [load, y, Reg.width, GradQFT.revReg, Reg.interval]
  · simp [y, Reg.width, GradQFT.revReg, Reg.interval]
  · simp [carry, y, Reg.width, GradQFT.revReg, Reg.interval]
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨(load a).nodup, (y a).nodup, ?_⟩, (carry a).nodup, ?_⟩
    · rintro q h _ h' rfl
      have := (L q).mp h
      have := (Y q).mp h'
      omega
    · rintro q h _ h' rfl
      simp only [List.mem_append, L, Y] at h
      have := (C q).mp h'
      omega
  · simp only [EncodeY.Free, L, Y, flag]
    omega
  · simp only [C, flag]
    omega
  · exact hz _ ((interval_mem a 1962 (flag a)).mpr (by unfold flag; omega))
  · intro q h
    have := (L q).mp h
    omega
  · intro q h
    have := (C q).mp h
    omega
  · intro q h
    have := (Y q).mp h
    omega
  · intro j hj k hk
    unfold RunLayout.FixedHardware at hw
    have hd : R.data.qubits.length = 2048 := hw.data
    have hn : R.n = 2048 := hw.n
    have hb : R.bank.qubits.length = 2 ^ 7 * 4096 := hw.bank
    have left : lhs R five j ∈ R.dc := by
      cases five
      · exact List.mem_append_left _ (sf_gq_mem R.data.qubits j (by omega))
      · exact sf_gq_mem R.dc j (by simp [RunLayout.dc, hd] <;> omega)
    have right : rhs R five k ∈ R.bank.qubits := by
      cases five
      · exact List.mem_of_mem_take (sf_gq_mem R.L1 k (by simp [RunLayout.L1, hn, hb] <;> omega))
      · exact List.mem_of_mem_drop (List.mem_of_mem_take
          (sf_gq_mem R.L5 k (by simp [RunLayout.L5, hn, hb] <;> omega)))
    have nd : R.allQubits.Nodup := hw.nodup
    change ((R.dc ++ R.work.qubits) ++ [R.flag] ++ R.bank.qubits ++ R.cat.qubits ++
      R.pool.qubits ++ R.hp.qubits).Nodup at nd
    have front := (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_append.mp nd).1).1).1
    have ne : lhs R five j ≠ rhs R five k := by
      exact (List.nodup_append.mp front).2.2 _
        (List.mem_append_left _ (List.mem_append_left _ left)) _ right
    have below (q : ℕ) (hq : q ∈ R.dc ∨ q ∈ R.bank.qubits) : q < a := by
      have mem : q ∈ R.allQubits ++ reserved s extra := by
        simp only [RunLayout.allQubits, RunLayout.dc, List.mem_append] at hq ⊢
        tauto
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (List.mem_toFinset.mpr mem))
    have hl := below _ (.inl left)
    have hr := below _ (.inr right)
    refine ⟨ne, ?_⟩
    simp only [EncodeY.Free, L, Y, C, flag]
    omega

#print axioms allocation
#print axioms ready

end Shor.VE2.Native.PTPMultiply.Low
