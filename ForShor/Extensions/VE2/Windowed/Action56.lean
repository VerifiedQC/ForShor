import ForShor.Extensions.VE2.Windowed.ActionDefs

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
open Borrowed Leaf NativeBody BasisTrace

private theorem heap56_realized : Realized Leaf.rec56.τ 77 117 heap56 := by
  rw [heap56_def]
  exact (direct_realized Leaf.rec56.τ 77 117 (by decide)).1

variable {R : RunLayout} {extras : List ℕ} {b : Model.qs.Basis}
    {η : ℝ} {s : Setup η} {i : ℕ}

section Opaque56

theorem gathered56_cat (hw : R.FixedHardware) (hm : R.MatchWindow i s)
    (hz : Clean R extras b) :
    localK56 (gathered56 R extras b) = RegEncoding.toNat R.cat b := by
  obtain ⟨_, _, frame, _⟩ := gather_ready hw hm hz
  unfold RunLayout.FixedHardware at hw
  have hc : R.cat.width = 33 := hw.cat
  have width := (cat_ports 77 117 heap56).1
  unfold localK56
  apply sf_toNat_eq_of_bits
  · rw [width, ← hc]
    exact sf_toNat_lt R.cat b
  intro d hd
  rw [width] at hd
  have hr : d < R.cat.width := by rw [hc]; exact hd
  change RegEncoding.bit (place R extras (W1.Lookup.qAt (cat 77 heap56) d))
    (sf_runB (gatherP R extras) b) = _
  rw [cat_port R extras d hd]
  refine (frame _ ?_).trans (sf_bit_gq_toNat R.cat b d hr)
  intro j hj eq
  have slot : dst heap56 j ∈ helperSlots := Or.inl (dst_bound j hj)
  have mem : targets R extras j ∈ (paid R extras).qubits := (helper_bij R extras).1 slot
  rw [← eq] at mem
  apply paid_disjoint R extras mem
  simp [RunLayout.allQubits, W1.Lookup.qAt_mem R.cat hr]

theorem local56_low (q : Model.qs.Basis) :
    localK56 q < 2 ^ 33 ∧ Low (view 77 117 heap56 0) q (localK56 q % 2 ^ 30) := by
  obtain ⟨width, _, port⟩ := cat_ports 77 117 heap56
  have bound := sf_toNat_lt (cat 77 heap56) q
  rw [width] at bound
  refine ⟨bound, Nat.mod_lt _ (by positivity), ?_⟩
  intro d hd
  rw [port d hd, Nat.testBit_mod_two_pow]
  simp only [hd, decide_true, Bool.true_and]
  exact sf_bit_gq_toNat (cat 77 heap56) q d (by rw [width]; omega)

end Opaque56

-- `local56_trace` instantiates `HeapState.directTrace` at `direct rec56.τ` and transports it
-- to the sealed `heap56` with `heap56_def`.
theorem local56_trace (x z : ℕ → Bool) (q : Model.qs.Basis)
    (hlive : Live 77 77 heap56 x z q) :
    let k := localK56 q
    Trace (GeneralLeaf.program 77 117 heap56) q
      (RegEncoding.writeNat (cat 77 heap56) (output56 x z k) q) (phase56 x z k) := by
  intro k
  obtain ⟨hk, low⟩ := local56_low q
  have hr : Realized Leaf.rec56.τ 77 117 heap56 := heap56_realized
  obtain ⟨_, _, run, frame, _, finalLow, _⟩ :=
    same_lease Leaf.rec56.τ 77 77 117 heap56 (by decide) (by decide) hr
      x z q (k % 2 ^ 30) hlive low
  have endpoint : sf_runB (GeneralLeaf.program 77 117 heap56) q =
      RegEncoding.writeNat (cat 77 heap56) (output56 x z k) q := by
    refine run.symm.trans (cat_endpoint 77 117 heap56 q _
      (shiftAmount 77 117 (encY Leaf.rec56.τ 77 117 z) x) k hk ?_ finalLow)
    unfold k localK56
    rw [RegEncoding.writeNat_toNat]
    exact frame
  rw [← endpoint]
  -- `heap56` is sealed; transport the direct-heap trace along `heap56_def`.
  have trace := fun (hl : Live 77 77 (direct Leaf.rec56.τ 77 117) x z q)
      (hw : Low (view 77 117 (direct Leaf.rec56.τ 77 117) 0) q (k % 2 ^ 30)) =>
    (HeapState.directTrace Leaf.rec56.τ 77 77 117 (by decide) (by decide)
      x z q (k % 2 ^ 30) hl hw).2.2
  rw [← heap56_def] at trace
  exact trace hlive low

section Opaque56'

theorem middle56_actual (hw : R.FixedHardware) (hm : R.MatchWindow i s)
    (hz : Clean R extras b) :
    let v := RunLayout.read2 s b
    let x := padded v.1
    let z := padded v.2
    let q := gathered56 R extras b
    let k := localK56 q
    Middle56 R extras b (output56 x z k) (phase56 x z k) := by
  intro v x z q k
  have live : Live 77 77 heap56 x z q := pullback_live (gather_ready hw hm hz).2.1
  unfold RunLayout.FixedHardware at hw
  exact middle56_of_trace hw.cat (local56_trace x z q live)

theorem physical56_actual (hw : R.FixedHardware) (hm : R.MatchWindow i s)
    (hz : Clean R extras b) :
    let v := RunLayout.read2 s b
    let x := padded v.1
    let z := padded v.2
    let k := RegEncoding.toNat R.cat b
    MeasuredAction (physical56 R extras) (Model.qs.ket b)
      (phase56 x z k • shiftedKet R b (output56 x z k)) := by
  intro v x z k
  unfold k
  rw [← gathered56_cat hw hm hz]
  exact physical56_term hw hz (middle56_actual hw hm hz)

end Opaque56'

#print axioms gathered56_cat
#print axioms local56_low
#print axioms local56_trace
#print axioms middle56_actual
#print axioms physical56_actual

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic.Lease
