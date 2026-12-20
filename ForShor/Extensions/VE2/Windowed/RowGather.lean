import ForShor.Extensions.VE2.Windowed.RowDefs

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic

private theorem heap56_mono : 77 ≤ heap56.next :=
  (GeneralLeaf.direct_realized Leaf.rec56.τ 77 117 (by decide)).1.mono

attribute [local irreducible] heap56

variable {η : ℝ} {R : RunLayout} {i : ℕ} {s : Setup η} {b : Model.qs.Basis}

theorem source_bits (hw : R.FixedHardware) (hm : R.MatchWindow i s) (b : Model.qs.Basis) :
    (∀ j < 2106, RegEncoding.bit (work R j) b = (RunLayout.read2 s b).1.testBit j) ∧
    (∀ j < 2049, RegEncoding.bit (dcR R j) b = (RunLayout.read2 s b).2.testBit j) := by
  unfold RunLayout.FixedHardware at hw
  have ww : R.work.width = 2106 := hw.work
  have dd : R.data.qubits.length = 2048 := hw.data
  have eq : R.dcQ = s.dcR.qubits := by
    rw [RunLayout.dcQ, hm.dc]
    rfl
  have len : R.dcQ.length = 2049 := by simp [RunLayout.dcQ, RunLayout.dc, dd]
  constructor
  · intro j hj
    rw [hm.work] at ww
    unfold work
    rw [hm.work]
    exact sf_bit_gq_toNat s.w.env.work.active b j (ww.symm ▸ hj)
  · intro j hj
    rw [eq] at len
    unfold dcR
    rw [eq]
    exact sf_bit_gq_toNat s.dcR b j (show j < s.dcR.qubits.length by rw [len]; exact hj)

theorem source_separation (hw : R.work.width = 2106) (hd : R.data.width = 2048)
    (hn : R.allQubits.Nodup) :
    let c := src (work R) (dcR R)
    (∀ k < 144, ∀ l < 144, c k = c l → k = l) ∧
    (∀ k < 144, c k ∉ R.hp.qubits ++ R.cat.qubits) := by
  change R.data.qubits.length = 2048 at hd
  change R.work.qubits.length = 2106 at hw
  have len : R.dcQ.length = 2049 := by simp [RunLayout.dcQ, RunLayout.dc, hd]
  change ((R.dc ++ R.work.qubits) ++ [R.flag] ++ R.bank.qubits ++ R.cat.qubits ++
    R.pool.qubits ++ R.hp.qubits).Nodup at hn
  have hp := List.nodup_append.mp hn
  have cat := List.nodup_append.mp (List.nodup_append.mp hp.1).1
  have roots := List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp cat.1).1).1
  have rev : R.dcQ.Nodup := List.nodup_reverse.mpr roots.1
  have wm (j : ℕ) (hj : j < 72) : work R (1848 + j) ∈ R.work.qubits :=
    sf_gq_mem _ (1848 + j) (by omega)
  have dm (j : ℕ) (hj : j < 72) : dcR R (1848 + j) ∈ R.dc := by
    apply List.mem_reverse.mp
    exact sf_gq_mem R.dcQ (1848 + j) (by omega)
  dsimp only
  constructor
  · intro k hk l hl e
    simp only [src] at e
    split_ifs at e with a b c
    · have := (sf_gq_inj R.work.qubits roots.2.1 (1848 + k) (1848 + l)
        (by omega) (by omega)).mp e
      omega
    · exact False.elim (roots.2.2 _ (dm (l - 72) (by omega)) _ (wm k a) e.symm)
    · exact False.elim (roots.2.2 _ (dm (k - 72) (by omega)) _ (wm l c) e)
    · have := (sf_gq_inj R.dcQ rev (1848 + (k - 72)) (1848 + (l - 72))
        (by omega) (by omega)).mp e
      omega
  · intro k hk he
    have mem : src (work R) (dcR R) k ∈ R.dc ++ R.work.qubits := by
      rw [src, List.mem_append]
      split
      · exact Or.inr (wm k (by omega))
      · exact Or.inl (dm (k - 72) (by omega))
    rcases List.mem_append.mp he with h | h
    · exact hp.2.2 _ (by simp only [List.mem_append] at mem ⊢; tauto) _ h rfl
    · exact cat.2.2 _ (by simp only [List.mem_append] at mem ⊢; tauto) _ h rfl

theorem operand_values (hw : R.FixedHardware) (hm : R.MatchWindow i s) (b : Model.qs.Basis) :
    operand b (work R) = padded (RunLayout.read2 s b).1 ∧
    operand b (dcR R) = padded (RunLayout.read2 s b).2 := by
  obtain ⟨w, d⟩ := source_bits hw hm b
  constructor <;> funext j <;> unfold operand padded <;> split
  · exact w _ (by omega)
  · rfl
  · exact d _ (by omega)
  · rfl

theorem gather_inputs (hw : R.FixedHardware) (hp : Placement R b) :
    Inputs heap56 (work R) (dcR R) b := by
  unfold RunLayout.FixedHardware at hw
  have mono : 77 ≤ heap56.next := heap56_mono
  refine ⟨mono, (source_separation (R := R) hw.work hw.data hw.nodup).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [src]
    split
    · exact (hp.outside k (by omega)).1
    · exact (hp.outside (k - 72) (by omega)).2
  · intro j hj
    apply hp.low
    unfold xWire catStart
    omega
  · intro j hj
    apply hp.low
    unfold zWire catStart
    omega
  · intro q _ hq
    exact hp.low q (by unfold catStart; omega)
  · intro d hd
    exact hp.high _ (Nat.le_add_right _ _) (by omega)

theorem dynamic_ready (hw : R.FixedHardware) (hm : R.MatchWindow i s) (hp : Placement R b) :
    let p := gather heap56 (work R) (dcR R)
    let out := sf_runB p b
    let v := RunLayout.read2 s b
    EncodeY.Runs Model.qs p b out ∧
      Live 77 77 heap56 (padded v.1) (padded v.2) out ∧
      Frame 144 (dst heap56) b out ∧ EncodeY.Runs Model.qs (NProg.adj p) out b := by
  obtain ⟨run, live, frame, inv⟩ := gather_ready heap56 _ _ b (gather_inputs hw hp)
  obtain ⟨w, d⟩ := operand_values hw hm b
  rw [w, d] at live
  exact ⟨run, live, frame, inv⟩

#print axioms source_bits
#print axioms source_separation
#print axioms operand_values
#print axioms gather_inputs
#print axioms dynamic_ready

end Shor.VE2.Native.GeneralLeaf.Rec56.Dynamic
