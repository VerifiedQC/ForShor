import ForShor.Extensions.VE2.Windowed.LeaseMap

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease

private theorem heap56_mono : 77 ≤ heap56.next :=
  (GeneralLeaf.direct_realized Leaf.rec56.τ 77 117 (by decide)).1.mono

attribute [local irreducible] heap56

variable (R : RunLayout) (extras : List ℕ)

theorem controls_mem (hw : R.FixedHardware) (k : ℕ) (hk : k < 144) :
    controls R k ∈ R.allQubits := by
  unfold RunLayout.FixedHardware at hw
  have ww : R.work.qubits.length = 2106 := hw.work
  have dd : R.data.qubits.length = 2048 := hw.data
  have len : R.dcQ.length = 2049 := by simp [RunLayout.dcQ, RunLayout.dc, dd]
  have mem : controls R k ∈ R.dc ++ R.work.qubits := by
    rw [controls, src, List.mem_append]
    split
    · exact Or.inr (sf_gq_mem R.work.qubits (1848 + k) (by omega))
    · apply Or.inl
      apply List.mem_reverse.mp
      exact sf_gq_mem R.dcQ (1848 + (k - 72)) (by omega)
  simp only [RunLayout.allQubits, RunLayout.dc, List.mem_append] at mem ⊢
  tauto

theorem controls_apart (hw : R.FixedHardware) (k : ℕ) (hk : k < 144)
    (q : ℕ) (hq : q < C + 64) : controls R k ≠ place R extras q := by
  have mem := controls_mem R hw k hk
  unfold RunLayout.FixedHardware at hw
  have image : place R extras q ∈ (paid R extras).qubits ++ R.cat.qubits :=
    (place_bij R extras hw.cat).1 (show q ∈ Set.Iio (C + 64) from hq)
  intro eq
  rw [← eq] at image
  rcases List.mem_append.mp image with hp | hc
  · exact paid_disjoint R extras hp (List.mem_append.mpr (Or.inl mem))
  · exact (source_separation (R := R) hw.work hw.data hw.nodup).2 k hk
      (List.mem_append.mpr (Or.inr hc))

theorem dst_bound (k : ℕ) (hk : k < 144) : dst heap56 k < C := by
  unfold dst xWire zWire C catStart
  split <;> omega

variable {R extras} {b out : Model.qs.Basis}

theorem copy_layout (hw : R.FixedHardware) (hz : Clean R extras b) :
    Layout 144 (controls R) (targets R extras) b := by
  have mono : 77 ≤ heap56.next := heap56_mono
  have slot (i : ℕ) (hi : i < 144) : dst heap56 i ∈ helperSlots := Or.inl (dst_bound i hi)
  constructor
  · intro i hi j hj eq
    have same : dst heap56 i = dst heap56 j :=
      (helper_bij R extras).2.1 (slot i hi) (slot j hj) eq
    unfold dst xWire zWire at same
    split_ifs at same <;> omega
  · intro i hi j hj
    have := dst_bound j hj
    exact controls_apart R extras hw i hi (dst heap56 j) (by omega)
  · intro i hi
    exact hz _ ((helper_bij R extras).1 (slot i hi))

theorem active_of_effect (hz : Clean R extras b)
    (he : Effect 144 (controls R) (targets R extras) b out) :
    Active R extras (operand b (work R)) (operand b (dcR R)) out := by
  have mono : 77 ≤ heap56.next := heap56_mono
  have untouched (q : ℕ) (hq : q ∈ helperSlots) (hne : ∀ i < 144, q ≠ dst heap56 i) :
      RegEncoding.bit (place R extras q) out = false := by
    refine (he.frame _ ?_).trans (hz _ ((helper_bij R extras).1 hq))
    intro i hi eq
    have slot : dst heap56 i ∈ helperSlots := Or.inl (dst_bound i hi)
    exact hne i hi ((helper_bij R extras).2.1 hq slot eq)
  constructor
  · intro j hj
    by_cases h : j < 72
    · simpa only [targets, Function.comp_apply, controls, dst, src, operand, if_pos h]
        using he.read j (by omega)
    · rw [operand, if_neg h]
      apply untouched
      case hne =>
        intro i hi
        unfold dst xWire zWire
        split <;> omega
      case hq =>
        exact Or.inl (show xWire 77 heap56 j < C by unfold xWire C catStart; omega)
  · intro j hj
    by_cases h : j < 72
    · have idx : ¬ j + 72 < 72 := by omega
      simpa only [targets, Function.comp_apply, controls, dst, src, operand, if_neg idx,
        Nat.add_sub_cancel, if_pos h] using he.read (j + 72) (by omega)
    · rw [operand, if_neg h]
      apply untouched
      case hne =>
        intro i hi
        unfold dst xWire zWire
        split <;> omega
      case hq =>
        exact Or.inl (show zWire 77 j < C by unfold zWire C catStart; omega)
  · intro q lo hi
    apply untouched
    case hne =>
      intro i h
      unfold dst xWire zWire
      split <;> omega
    case hq =>
      exact Or.inl (show q < C by unfold C catStart; omega)
  · intro d hd
    apply untouched
    case hne =>
      intro i hi
      have := dst_bound i hi
      omega
    case hq =>
      exact Or.inr ⟨Nat.le_add_right _ _, by omega⟩

theorem gather_ready {η : ℝ} {s : Setup η} {i : ℕ}
    (hw : R.FixedHardware) (hm : R.MatchWindow i s) (hz : Clean R extras b) :
    let p := gatherP R extras
    let t := sf_runB p b
    let v := RunLayout.read2 s b
    EncodeY.Runs Model.qs p b t ∧ Active R extras (padded v.1) (padded v.2) t ∧
      Frame 144 (targets R extras) b t ∧ EncodeY.Runs Model.qs (NProg.adj p) t b := by
  obtain ⟨cl, run, effect⟩ := copies_run 144 _ _ b (copy_layout hw hz)
  have active := active_of_effect hz effect
  obtain ⟨w, d⟩ := operand_values hw hm b
  rw [w, d] at active
  exact ⟨run, active, effect.frame, EncodeY.inverse_runs Model.qs cl run⟩

#print axioms controls_mem
#print axioms controls_apart
#print axioms dst_bound
#print axioms copy_layout
#print axioms active_of_effect
#print axioms gather_ready

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
