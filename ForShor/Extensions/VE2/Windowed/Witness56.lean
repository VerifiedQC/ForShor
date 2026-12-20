import ForShor.Extensions.VE2.Windowed.WitnessDefs

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
open Borrowed Leaf NativeBody LayoutNV RunLayout Shor.Reference W1.RunENV

theorem physical56_witness (ws : List ℕ) (fit : FitsWindows ws) :
    ∃ (S : ℕ → Setup (referencePrecision ℓe)) (R : RunLayout),
      R.FixedHardware ∧ R.ForInstanceOn S ws fixture ∧ R.sched = ws ∧
      0 < R.sched.length ∧ R.MatchWindow 0 (S 0) ∧
      ∀ seed : Model.qs.Basis, ∃ b : Model.qs.Basis,
        witnessBits R seed b ∧ RegEncoding.toNat R.cat b = RegEncoding.toNat R.cat seed ∧
        let v := RunLayout.read2 (S 0) b
        let x := padded v.1
        let z := padded v.2
        let k := RegEncoding.toNat R.cat b
        x 0 = true ∧ z 0 = true ∧ ∀ extras : List ℕ, Clean R extras b ∧
          MeasuredAction (physical56 R extras) (Model.qs.ket b)
            (phase56 x z k • shiftedKet R b (output56 x z k)) := by
  obtain ⟨S, R, hw, fin, hs, _⟩ := installed_shared_on ws fit
  have pos : 0 < R.sched.length := by
    rw [hs]
    have total := fit.1
    cases ws with
    | nil => simp at total
    | cons => simp
  have hm : R.MatchWindow 0 (S 0) := fin.linked.window 0 pos
  refine ⟨S, R, hw, fin, hs, pos, hm, ?_⟩
  intro seed
  let b : Model.qs.Basis := fun q =>
    if q = controls R 0 ∨ q = controls R 72 then true
    else if q ∈ R.cat.qubits then RegEncoding.bit q seed else false
  have bits : witnessBits R seed b := fun _ => rfl
  refine ⟨b, bits, ?_, ?_⟩
  · have apart (q : ℕ) (hq : q ∈ R.cat.qubits) (j : ℕ) (hj : j < 144) :
        q ≠ controls R j := by
      intro eq
      subst q
      unfold RunLayout.FixedHardware at hw
      exact (source_separation (R := R) hw.work hw.data hw.nodup).2 j hj
        (List.mem_append.mpr (.inr hq))
    apply sf_toNat_eq_of_bits _ _ _ (sf_toNat_lt R.cat seed)
    intro i hi
    have hq := sf_gq_mem R.cat.qubits i hi
    rw [bits, if_neg (not_or.mpr ⟨apart _ hq 0 (by decide), apart _ hq 72 (by decide)⟩),
      if_pos hq]
    exact sf_bit_gq_toNat R.cat seed i hi
  intro v x z k
  obtain ⟨first, second⟩ := operand_values hw hm b
  refine ⟨(congrFun first.symm 0).trans ?_, (congrFun second.symm 0).trans ?_, ?_⟩
  · change RegEncoding.bit (controls R 0) b = true
    rw [bits, if_pos (Or.inl rfl)]
  · change RegEncoding.bit (controls R 72) b = true
    rw [bits, if_pos (Or.inr rfl)]
  intro extras
  have hz : Clean R extras b := by
    intro q hq
    have outside : q ∉ R.allQubits := fun h =>
      paid_disjoint R extras hq (List.mem_append.mpr (.inl h))
    have ne (j : ℕ) (hj : j < 144) : q ≠ controls R j := by
      intro eq
      exact outside (eq.symm ▸ controls_mem R hw j hj)
    have nc : q ∉ R.cat.qubits := by
      intro hc
      apply outside
      simp only [RunLayout.allQubits, List.mem_append]
      tauto
    rw [bits, if_neg (not_or.mpr ⟨ne 0 (by decide), ne 72 (by decide)⟩), if_neg nc]
  exact ⟨hz, physical56_actual hw hm hz⟩

theorem cleared72 {η : ℝ} {s : Setup η} {R : RunLayout} {b : Model.qs.Basis}
    (hw : R.FixedHardware) (hm : R.MatchWindow 0 s)
    (off : RegEncoding.bit (controls R 72) b = false) :
    padded (RunLayout.read2 s b).2 0 = false := by
  rw [← (operand_values hw hm b).2]
  exact off

#print axioms physical56_witness
#print axioms cleared72

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
