import ForShor.Extensions.VE2.RevGate

/-! # VE-P25(b): exact phase kets in the coherent window

Conjugating by the two reversals in each site changes only the order in which
the last operand is read. The signed extensions see fresh high bits throughout.
-/

open Shor Shor.W1 Shor.VE2.Leaf

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

open Shor.RegEncoding
open Shor.VE2.GradQFT (revReg)

private theorem toNat_rev_lt {B : Type*} [RegEncoding B] (R : Reg) (b : B) :
    toNat (revReg R) b < ASize R := by
  simpa only [ASize, regSize, width_revReg] using RegEncoding.toNat_lt_ASize (revReg R) b

-- Read the reversal as a write to the original register so that W1's workspace lemmas apply.
private theorem rev_conj_ket (R : Reg) (G : Gate) (b : qs.Basis) (c : ℂ)
    (h : let b' := writeNat R (toNat (revReg R) b) b
         qs.eval G (qs.ket b') = c • qs.ket b') :
    qs.eval (revGate R ;; G ;; revGate R) (qs.ket b) = c • qs.ket b := by
  have hlt := toNat_rev_lt R b
  have hlt' : toNat R b < ASize (revReg R) := by
    simpa only [ASize, regSize, width_revReg] using RegEncoding.toNat_lt_ASize R b
  have flip : writeNat (revReg R) (toNat R b) b = writeNat R (toNat (revReg R) b) b := by
    apply RegEncoding.basis_ext
    intro q
    by_cases hq : q ∈ (revReg R).qubits
    · obtain ⟨i, hi, rfl⟩ := (Lookup.mem_iff_qAt _).mp hq
      have hi' : i < R.width := by rwa [width_revReg] at hi
      have hj : R.width - 1 - i < R.width := by omega
      rw [Lookup.bit_qAt _ _ hi, RegEncoding.toNat_writeNat_of_lt _ _ _ hlt',
        qAt_revReg R hi', Lookup.bit_qAt R _ hj, RegEncoding.toNat_writeNat_of_lt _ _ _ hlt,
        ← Lookup.bit_qAt (revReg R) b (show R.width - 1 - i < (revReg R).width by rwa [width_revReg]),
        qAt_revReg R hj, show R.width - 1 - (R.width - 1 - i) = i by omega, Lookup.bit_qAt R b hi']
    · rw [RegEncoding.bit_writeNat_out _ _ _ _ hq,
        RegEncoding.bit_writeNat_out _ _ _ _ (by simpa [revReg] using hq)]
  simp only [qs.eval_seq]
  rw [revGate_ket qs, flip, h, qs.eval_smul, revGate_ket qs,
    RegEncoding.toNat_writeNat_of_lt _ _ _ hlt, writeNat_revReg_over', RegEncoding.writeNat_toNat]

private theorem rev_ptp_ket (a : Angle) (T X Z : Reg) (ws : Gate.PhaseProdWorkspace X Z)
    (hT : Shor.Disjoint T Z) (b : qs.Basis)
    (hx : ∀ q ∈ (ws.xExt.newBits 1).qubits, RegEncoding.bit q b = false)
    (hz : ∀ q ∈ (ws.zExt.newBits 1).qubits, RegEncoding.bit q b = false) :
    qs.eval (revGate Z ;; W1.Setup.ptpGate a T (ws.xExt.grow 1) (ws.zExt.grow 1) ;; revGate Z)
        (qs.ket b) =
      Complex.exp ((Angle.toReal a : ℂ) * Complex.I *
        ((toNat T b : ℂ) * (toNat X b : ℂ) * (toNat (revReg Z) b : ℂ))) • qs.ket b := by
  apply rev_conj_ket
  let b' := writeNat Z (toNat (revReg Z) b) b
  have hx' : extToInt (ws.xExt.grow 1) b' = (toNat X b' : ℤ) := by
    apply W1.Setup.extToInt_grow_one _ ws.xExt_canGrow
    intro q hq
    exact (RegEncoding.bit_writeNat_out _ _ _ _
      (fun h => ws.xReserve_not_z (List.mem_of_mem_take hq) h)).trans (hx q hq)
  have hz' : extToInt (ws.zExt.grow 1) b' = (toNat Z b' : ℤ) := by
    apply W1.Setup.extToInt_grow_one _ ws.zExt_canGrow
    intro q hq
    exact (RegEncoding.bit_writeNat_out _ _ _ _
      (fun h => ws.z_reserve_disjoint h (List.mem_of_mem_take hq))).trans (hz q hq)
  dsimp only
  rw [W1.Setup.ptpGate_ket, hx', hz']
  simp only [b', Lookup.toNat_writeNat_disjoint hT, Lookup.toNat_writeNat_disjoint ws.xz_disjoint,
    RegEncoding.toNat_writeNat_of_lt _ _ _ (toNat_rev_lt Z b), Int.cast_natCast]

/-- U1 reads data without carry and work in reverse order. -/
theorem step3_ket (b : qs.Basis) (hb : s.w.AF b) :
    qs.eval (revGate s.w.env.work.active ;; s.w.U1g ;; revGate s.w.env.work.active) (qs.ket b) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((ptpTurn s.w.L1 s.w.env.data.active s.workR (1 / s.w.env.N) b : ℝ) : ℂ)) • qs.ket b := by
  rw [W1.Setup.U1g, rev_ptp_ket qs _ _ _ _ s.w.ws1 s.w.ops1.2.1 b
    (fun q hq => hb.2 q (Or.inl hq)) (fun q hq => hb.2 q (Or.inr hq))]
  congr 2
  unfold Angle.toReal W1.Setup.φ ptpTurn workR
  push_cast
  ring

/-- U2 reads work in the original order and the entire data-with-carry register reversed. -/
theorem step6_ket (b : qs.Basis) (hb : s.w.env.circuit_workspace.step2Workspace.Clean b) :
    qs.eval (revGate (s.w.env.data.grow 1).active ;;
      Gate.PhaseProdUsing ((2 * (s.w.env.N : ℚ)) /
        (2 : ℚ) ^ (regSize s.w.env.work.active + regSize (s.w.env.data.grow 1).active))
        s.w.env.work.active (s.w.env.data.grow 1).active s.w.env.circuit_workspace.step2Workspace ;;
      revGate (s.w.env.data.grow 1).active) (qs.ket b) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((ppTurn s.w.env.work.active s.dcR
          (s.w.env.N / 2 ^ (regSize s.w.env.work.active + regSize s.w.env.data.active + 1)) b : ℝ) : ℂ)) •
        qs.ket b := by
  apply rev_conj_ket
  let dc := (s.w.env.data.grow 1).active
  have hc : s.w.env.circuit_workspace.step2Workspace.Clean (writeNat dc (toNat (revReg dc) b) b) :=
    ⟨ExtReg.freshFor_write_active_of_ownedDisjoint s.w.env.work (s.w.env.data.grow 1) 1 _ b
      s.w.env.circuit_workspace.work_dataCarry_disjoint hb.1,
      ExtReg.freshFor_write_active (s.w.env.data.grow 1) 1 _ b hb.2⟩
  have hw : regSize (s.w.env.data.grow 1).active = regSize s.w.env.data.active + 1 :=
    ExtReg.width_grow _ _ (s.w.env.circuit_workspace.1.mono (by decide))
  dsimp only
  rw [GateSemanticsFacts.eval_PhaseProdUsing_ket qs _ _ _ _ _ hc,
    Lookup.toNat_writeNat_disjoint s.w.env.circuit_workspace.step2Workspace.xz_disjoint,
    RegEncoding.toNat_writeNat_of_lt _ _ _ (toNat_rev_lt dc b), hw, ← Nat.add_assoc]
  congr 2
  unfold Angle.toReal ppTurn dcR
  push_cast
  ring

/-- U5 reads data with carry, the second table and reversed work, with a negative turn. -/
theorem step11_ket (b : qs.Basis) (hb : s.w.AF b) :
    qs.eval (revGate s.w.env.work.active ;; s.w.U5g ;; revGate s.w.env.work.active) (qs.ket b) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((ptpTurn (s.w.env.data.grow 1).active s.w.L5 s.workR (-1 / s.w.env.N) b : ℝ) : ℂ)) •
        qs.ket b := by
  rw [W1.Setup.U5g, rev_ptp_ket qs _ _ _ _ s.w.ws5 s.w.ops5.2.2 b
    (fun q hq => hb.2 q (Or.inl hq)) (fun q hq => hb.2 q (Or.inr hq))]
  congr 2
  unfold Angle.toReal W1.Setup.φ ptpTurn workR
  push_cast
  ring

end Shor.VE2.Setup

/-- info: 'Shor.VE2.Setup.step3_ket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Setup.step3_ket

/-- info: 'Shor.VE2.Setup.step6_ket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Setup.step6_ket

/-- info: 'Shor.VE2.Setup.step11_ket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.Setup.step11_ket
