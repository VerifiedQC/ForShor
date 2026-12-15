import ForShor.Extensions.VE2.IdealBlocks
import ForShor.Extensions.VE2.IdealSlices
import ForShor.ShorVerification.Implementation.Readout.Proofs.ShorSetup

/-! Exact ideal readout and continued-fraction success for the selected31 layout. -/
namespace Shor.VE2.Native.RunLayout
open W1 W1.F0 W1.Chain W1.Run W1.Frame W1.Pieces W1.Step W1.CoherentMSB IdealCF

variable {η : ℝ} {R : RunLayout} {S : ℕ → VE2.Setup η} {inst : ShorOrderFindingInstance}
  {qs : QSemantics} [RegEncoding qs.Basis] {b : qs.Basis}

private theorem subreg_zero {A L : Reg} (hs : A.qubits ⊆ L.qubits) (hz : RegEncoding.toNat L b = 0) :
    RegEncoding.toNat A b = 0 :=
  W1.Setup.toNat_zero_of_bits A fun q hq => W1.Setup.bits_zero_of_toNat_zero L hz q (hs hq)

theorem Prepared.exponent_zero (init : R.Prepared S qs b) :
    RegEncoding.toNat R.exponent.active b = 0 := subreg_zero (List.take_subset _ _) init.hp

theorem Linked.exp_data (h : R.Linked S) : R.exponent.active.qubits.Disjoint R.data.qubits := by
  intro q hx hd
  exact (List.nodup_append.mp h.shape.nodup).2.2 q (by simp [hd]) q (List.mem_of_mem_take hx) rfl

theorem Prepared.ideal_input (init : R.Prepared S qs b) (h : R.Linked S) :
    IdealOrderFindingInput qs R.exponent (ExtReg.ofReg R.data) (RegEncoding.writeNat R.data 0 b) := by
  refine ⟨(Lookup.toNat_writeNat_disjoint h.exp_data _ _).trans init.exponent_zero,
    RegEncoding.toNat_writeNat_of_lt _ _ _ (by unfold ASize; positivity), ?_⟩
  simpa [ExtReg.OwnedDisjoint, ExtReg.ownedQubits, exponent, ExtReg.ofReg, Reg.empty] using h.exp_data

private theorem clean_start (h : R.Linked S) (init : R.Prepared S qs b) : clean (idealBase S) b := by
  have hj : RegEncoding.toNat (S 0).w.Lj b = 0 := (init.valid 0 h.start).1.2.1
  exact ⟨(init.valid 0 h.start).1.1.1.1, subreg_zero (fun _ => (S 0).w.L1_sub) hj,
    subreg_zero (fun _ => (S 0).w.L5_sub) hj⟩

private theorem outside_controls (h : R.Linked S) : ∀ q ∈ R.exponent.active.qubits ++
    ((List.range R.sched.length).flatMap fun i => (Run.addr S i).qubits), away (idealBase S) q := by
  intro q hq
  rw [away, h.base_data]
  rcases List.mem_append.mp hq with hx | hp
  · have hl := h.hp_L (List.mem_of_mem_take hx)
    exact ⟨h.exp_data hx, fun e => hl (List.mem_append_left _ e), fun e => hl (List.mem_append_right _ e)⟩
  · obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp hp
    have hm := h.addr_sub (List.mem_range.mp hi) ha
    have hl := h.pool_L hm
    exact ⟨h.shape.pool_data hm, fun e => hl (List.mem_append_left _ e), fun e => hl (List.mem_append_right _ e)⟩

private def gates {B : ChainBase η} (l : List (Win B)) (i : ℕ) : Gate :=
  if hi : i < l.length then (l.get ⟨i, hi⟩).setup.idealWindow else Gate.id

private theorem gates_map {B : ChainBase η} (l : List (Win B)) :
    (List.range l.length).map (gates l) = l.map fun w => w.setup.idealWindow := by
  apply List.ext_getElem (by simp)
  intro i _ h
  have hi : i < l.length := by simpa using h
  simp [gates, hi]

variable [GateSemanticsFacts qs]

private theorem coherent_eq (f : R.ForInstance S inst) (init : R.Prepared S qs b) :
    qs.eval (coherentWindows R.exponent (gates f.linked.wm) R.sched.length) (qs.ket b) =
      qs.eval (orderFindingIdeal qs inst.a inst.N R.exponent (ExtReg.ofReg R.data))
        (qs.ket (RegEncoding.writeNat R.data 0 b)) := by
  have h := f.linked
  have hx := slice_tiling h.wm R.exponent.active.qubits h.hreg h.hslices
  have hk := consts_reverse inst.a h.wm f.consts
  have hd : ∀ q ∈ R.data.qubits, q ∉ R.exponent.active.qubits := fun _ hd hx => h.exp_data hx hd
  have hinit : qs.eval (initY1 R.data) (qs.ket (RegEncoding.writeNat R.data 0 b)) = qs.ket b := by
    have hp : 0 < regSize R.data := by rw [regSize, h.shape.data]; decide
    have e := Readout.eval_initY1_start (qs := qs) (ExtReg.ofReg R.data) _ hp (init.ideal_input h).2.1
    simp only [Readout.semiclassicalStartKet, ExtReg.ofReg, writeNat_overwrite_same_reg] at e
    rwa [← init.data, RegEncoding.writeNat_toNat] at e
  have hvalid : CleanClosure (fun x : qs.Basis => RegEncoding.toNat (idealBase S).env.data.active x <
      (idealBase S).env.N) (qs.eval (H_reg R.exponent.active) (qs.ket b)) := by
    refine cleanClosure_eval _ (H_reg_noIdeal _) (fun x y he => ?_) (CleanClosure.ket b (clean_start h init).1)
    rw [h.base_data, agree_toNat (notin_H hd) he]
  have chain := ChainSetup.ideal_chain_eq (qs := qs) ⟨idealBase S, h.wm.reverse⟩ inst.a
    R.exponent.active hx hk
  change qs.eval (chainI h.wm.reverse) = qs.eval (modExpIdeal' qs inst.a (idealBase S).env.N
    R.exponent.active (idealBase S).env.data.active) at chain
  rw [h.base_N, f.modulus, h.base_data] at chain
  have hg : (List.range R.sched.length).map (gates h.wm) = h.wm.map fun w => w.setup.idealWindow := by
    exact h.wm_length ▸ gates_map h.wm
  simp only [coherentWindows, orderFindingIdeal, Frame.eval_seq, ExtReg.ofReg]
  rw [hg, initY1_comm_H _ _ hd, hinit, ← chain, chainI_reverse _ hvalid]
  rfl

variable [LowerGateClass qs] [MeasureClass qs]

private theorem deferred (h : R.Linked S) (init : R.Prepared S qs b) (o : ℕ) :
    scLaw qs (Run.addr S) (Run.idealG S) R.sched.length b o = MeasureClass.probMeas (qs := qs)
      R.exponent.active o (qs.eval (coherentWindows R.exponent (gates h.wm) R.sched.length) (qs.ket b)) := by
  have hc (i : ℕ) (hi : i < R.sched.length) (v : ℕ) :
      Nat.Coprime ((S i).w.K v) (idealBase S).env.N := by
    rw [h.base_N, (h.window i hi).modulus]
    exact (S i).w.K_coprime v
  refine scWindowEqIQFTOn_holds qs R.sched.length (Run.addr S) (R.slice S) (Run.idealG S) (gates h.wm)
    (fun i v => block (idealBase S) ((S i).w.K v)) R.exponent b (clean (idealBase S))
    (h.shape.exponent_size.trans h.length_eq.symm) (fun _ hi => h.slice_width hi) h.slice_at ?_ ?_
    (fun i _ v => block_off _ _ _ (outside_controls h))
    (fun i hi v => block_preserves _ (hc i hi v)) (clean_free _ _ (outside_controls h)) (clean_start h init)
    (fun i hi _ ha => h.pool_exponent (h.addr_sub hi ha)) init.exponent_zero
    (fun i hi => subreg_zero (h.addr_sub hi) init.pool) o
  · intro i hi
    exact diagonal _ (S i).w ((h.window i hi).data.symm.trans h.base_data.symm)
      ((h.window i hi).modulus.symm.trans h.base_N.symm)
  · intro i hi
    rw [gates, dite_eq_left (by rwa [h.wm_length]), h.wm_get]
    have he : (h.virtual ⟨i, hi⟩).setup.K = (S i).w.K := by
      funext v
      change (∏ j ∈ (Finset.range (R.slice S i).width).filter (fun j => v.testBit j), (S i).w.k j) %
        (idealBase S).env.N = _
      rw [h.slice_width hi, h.base_N, (h.window i hi).modulus]
      rfl
    rw [← he]
    exact diagonal _ (h.virtual ⟨i, hi⟩).setup rfl rfl

/-- Pointwise, including outcomes outside the 4096-bit range. -/
theorem ForInstance.ideal_law (f : R.ForInstance S inst) (init : R.Prepared S qs b) (o : ℕ) :
    scLaw qs (Run.addr S) (Run.idealG S) 157 b o = MeasureClass.probMeas (qs := qs) R.exponent.active o
      (qs.eval (orderFindingIdeal qs inst.a inst.N R.exponent (ExtReg.ofReg R.data))
        (qs.ket (RegEncoding.writeNat R.data 0 b))) := by
  have hm : R.sched.length = 157 := by simp [f.linked.shape.sched, sched31]
  rw [← hm, deferred f.linked init, coherent_eq f init]

set_option exponentiation.threshold 4096 in
/-- Exact CF lower bound for V9. No approximation or synthesis premise. -/
theorem ForInstance.ideal_cf (f : R.ForInstance S inst) (init : R.Prepared S qs b)
    (T : ℕ → ℕ) (hT : ContinuedFractionSearchComplete T) :
    κ / Real.log ((Nat.log2 inst.N : ℝ) + 1) ≤ weightedSuccess (2 ^ 4096)
      (hitWeight (fun o => OF_post (T := T) (fun d => decide ((inst.a ^ d) % inst.N = 1)) o
        (2 ^ 4096)) (ord inst.a inst.N inst.coprime))
      (scLaw qs (Run.addr S) (Run.idealG S) 157 b) := by
  have h := f.linked.shape
  have hx : inst.N ^ 2 < 2 ^ regSize R.exponent.active := by
    rw [h.exponent_size, ← f.modulus, h.N, show 4096 = 2048 * 2 by decide, pow_mul]
    exact Nat.pow_lt_pow_left ifN_bits.2 (by decide)
  have hy : regSize R.data = Nat.log2 (2 * inst.N) := by
    rw [regSize, h.data, ← f.modulus, h.N, Nat.log2_eq_log_two]
    symm
    rw [Nat.log_eq_iff (Or.inl (by decide))]
    constructor
    · rw [pow_succ' 2 2047]
      exact Nat.mul_le_mul_left _ ifN_bits.1
    · rw [pow_succ' 2 2048]
      exact Nat.mul_lt_mul_of_pos_left ifN_bits.2 (by decide)
  have cf := cfAnyLength_holds qs T hT inst R.exponent (ExtReg.ofReg R.data) _ hx hy (init.ideal_input f.linked)
  have size : ASize R.exponent.active = 2 ^ 4096 := congrArg (2 ^ ·) h.exponent_size
  rw [probability_of_success_eq_weighted, size] at cf
  rw [funext (f.ideal_law init)]
  exact cf

end Shor.VE2.Native.RunLayout

/-- info: 'Shor.VE2.Native.RunLayout.ForInstance.ideal_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.RunLayout.ForInstance.ideal_law

/-- info: 'Shor.VE2.Native.RunLayout.ForInstance.ideal_cf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Native.RunLayout.ForInstance.ideal_cf
