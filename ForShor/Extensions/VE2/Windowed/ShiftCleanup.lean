import ForShor.Extensions.VE2.Windowed.CleanupDefs

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease

attribute [local irreducible] heap56 C

theorem physical_branch (R : RunLayout) (b t : Model.qs.Basis) (y : ℕ) :
    CatBranch R b t (RegEncoding.writeNat R.cat y b) (RegEncoding.writeNat R.cat y t) := by
  constructor
  · exact fun q hq => RegEncoding.bit_writeNat_out R.cat y b q hq
  · exact fun q hq => RegEncoding.bit_writeNat_out R.cat y t q hq
  · exact fun q hq => RegEncoding.bit_writeNat_in R.cat y t b q hq

variable {R : RunLayout} {extras : List ℕ} {b b' t' : Model.qs.Basis}

theorem controls_off_cat (hw : R.FixedHardware) (k : ℕ) (hk : k < 144) :
    controls R k ∉ R.cat.qubits := by
  unfold RunLayout.FixedHardware at hw
  intro hc
  exact (source_separation (R := R) hw.work hw.data hw.nodup).2 k hk
    (List.mem_append.mpr (Or.inr hc))

private theorem paid_off_cat (q : ℕ) (hq : q ∈ (paid R extras).qubits) :
    q ∉ R.cat.qubits := by
  intro hc
  apply paid_disjoint R extras hq
  simp [RunLayout.allQubits, hc]

theorem clean_after_cat (hw : R.FixedHardware) (hp : Clean R extras b)
    (hc : onlyCat R b b') : Clean R extras b' := by
  intro q hq
  exact (hc q (paid_off_cat q hq)).trans (hp q hq)

variable (hw : R.FixedHardware) (hp : Clean R extras b)
    (ha : CatBranch R b (sf_runB (gatherP R extras) b) b' t')
include hw hp ha

theorem regather_after_action : t' = sf_runB (gatherP R extras) b' := by
  have hp' := clean_after_cat hw hp ha.base
  obtain ⟨_, _, firstEffect⟩ := copies_run 144 _ _ b (copy_layout hw hp)
  obtain ⟨_, _, secondEffect⟩ := copies_run 144 _ _ b' (copy_layout hw hp')
  apply RegEncoding.basis_ext
  intro q
  by_cases hit : ∃ k < 144, q = targets R extras k
  · obtain ⟨k, hk, rfl⟩ := hit
    have slot : dst heap56 k ∈ helperSlots := Or.inl (dst_bound k hk)
    have mem : targets R extras k ∈ (paid R extras).qubits := (helper_bij R extras).1 slot
    refine (ha.gathered _ (paid_off_cat _ mem)).trans ?_
    refine (firstEffect.read k hk).trans ?_
    exact (ha.base _ (controls_off_cat hw k hk)).symm.trans (secondEffect.read k hk).symm
  · have away : ∀ k < 144, q ≠ targets R extras k := fun k hk eq => hit ⟨k, hk, eq⟩
    refine Eq.trans ?_ (secondEffect.frame q away).symm
    by_cases hc : q ∈ R.cat.qubits
    · exact ha.agree q hc
    · exact (ha.gathered q hc).trans ((firstEffect.frame q away).trans (ha.base q hc).symm)

theorem cleanup_after_action :
    EncodeY.Runs Model.qs (NProg.adj (gatherP R extras)) t' b' ∧ Clean R extras b' := by
  have hp' := clean_after_cat hw hp ha.base
  obtain ⟨cl, run, _⟩ := copies_run 144 _ _ b' (copy_layout hw hp')
  rw [regather_after_action hw hp ha]
  exact ⟨EncodeY.inverse_runs Model.qs cl run, hp'⟩

#print axioms physical_branch
#print axioms controls_off_cat
#print axioms paid_off_cat
#print axioms clean_after_cat
#print axioms regather_after_action
#print axioms cleanup_after_action

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
