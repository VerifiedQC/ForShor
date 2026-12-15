import ForShor.Extensions.VE2.Proofs.EraseStep
import ForShor.Extensions.VE2.Proofs.GradQFT
import ForShor.Extensions.VE2.Proofs.U4Circuit
import ForShor.Extensions.VE2.WinFromParts
import ForShor.Extensions.W1.Proofs.ReadoutNV
import ForShor.Extensions.W1.Proofs.RunENV
import ForShor.Extensions.W1.Proofs.RunSharpE

/- VE2l input witness. Layout only; no window implication assumed or proved.
   Identity phase sites use the universal half-turn bound, not IF's allowances. -/
open Shor Shor.Reference Shor.W1.RunNV Shor.W1.RunENV Shor.W1.RunSharp
open Shor.VE2.Leaf

namespace Shor.VE2.Witness

variable {η : ℝ}

private theorem above (w : W1.Setup η) :
    ∃ f : ℕ, ∀ q, f ≤ q → ¬ w.own q ∧ q ∉ w.A.qubits ∧ q ∉ w.anc.qubits ∧ q ∉ w.Lj.qubits := by
  let l := w.flag :: (w.env.data.ownedQubits ++ w.env.work.ownedQubits ++ w.env.scratch.ownedQubits ++
    w.A.qubits ++ w.anc.qubits ++ w.Lj.qubits)
  refine ⟨l.toFinset.sup id + 1, fun q hq => ?_⟩
  have ho : q ∉ l := fun h => Nat.not_lt_of_ge
    (Finset.le_sup (f := id) (List.mem_toFinset.mpr h)) hq
  simp only [l, List.mem_cons, List.mem_append] at ho
  unfold W1.Setup.own W1.Pieces.Own
  tauto

/-- Use 127 extra joint words above W1, then contiguous accumulator, pad and carries. -/
theorem liftWindow (w : W1.Setup η) (hA : 7 ≤ w.A.width) (hN : w.env.N < 2 ^ w.env.data.active.width) :
    ∃ s : Setup η, s.w = w ∧ s.Alo.width = 7 ∧ s.g = 14 ∧ s.p = 31 ∧
      s.site1 = .id ∧ s.site2 = .id ∧ s.site5 = .id ∧ Nonempty s.U4Inst := by
  obtain ⟨f, hf⟩ := above w
  let J := 127 * w.Lj.width
  let junk := Reg.interval (f + 1) J
  have hj : ∀ q ∈ junk.qubits, f < q ∧ q < f + 1 + J := fun _ h => mem_interval_bounds h
  let bank := w.Lj.append junk (fun q h h' => (hf q (hj q h').1.le).2.2.2 h)
  have hb : ∀ q ∈ bank.qubits, q ∈ w.Lj.qubits ∨ (f < q ∧ q < f + 1 + J) := by
    intro q h
    exact (List.mem_append.mp h).imp_right (hj q)
  let a := f + 1 + J
  let d := w.env.data.active.width + 14 + 3
  let acc := Reg.interval a d
  let pad := Reg.interval (a + d) d
  let car := Reg.interval (a + d + d) (d - 1)
  let r := acc.qubits ++ pad.qubits ++ car.qubits
  have hr : ∀ q ∈ r, a ≤ q := by
    intro q h
    simp only [r, List.mem_append] at h
    rcases h with (h | h) | h <;> have := (mem_interval_bounds h).1 <;> omega
  have hsep : ∀ q ∈ r, ¬ w.own q ∧ q ∉ w.A.qubits ∧ q ∉ w.anc.qubits ∧
      q ∉ bank.qubits ∧ q ≠ f ∧ q ∉ w.Lj.qubits := by
    intro q h
    have hq := hr q h
    have hlt : f < q := lt_of_lt_of_le (by unfold a; omega) hq
    obtain ⟨ho, ha, hc, hl⟩ := hf q hlt.le
    exact ⟨ho, ha, hc, fun h' => (hb q h').elim hl (fun h'' => (not_lt_of_ge hq) h''.2), hlt.ne', hl⟩
  have hlo : (w.A.take 7).width = 7 := List.length_take.trans (min_eq_left hA)
  let s : Setup η := {
    w := w
    Alo := w.A.take 7
    Ahi := w.A.drop 7
    A_split := (List.take_append_drop _ _).symm
    bank := bank
    bank_width := by
      rw [hlo]
      change (w.Lj.qubits ++ junk.qubits).length = _
      rw [List.length_append]
      change w.Lj.width + (Reg.interval _ J).width = _
      rw [interval_width]; unfold J; omega
    word0 := by simp [QROAM.word, Reg.drop, Reg.take, Reg.width, bank, Reg.append]
    fq := f
    sU4 := U4C.u4Gate w.env.N (regSize w.env.work.active) 14 w.env.work.active.qubits
      (w.env.data.grow 1).active.qubits acc.qubits pad.qubits car.qubits w.flag
    sU4_classical := U4C.classical_u4Gate ..
    acc := acc
    pad := pad
    car := car
    g := 14
    p := 31
    p_ge := by decide
    site1 := .id
    site2 := .id
    site5 := .id
    L := PhaseProductLowerer.ofPolicyShaved w.P
    L_adm := w.P_adm
    Alo_Ahi := List.disjoint_take_drop w.A.nodup le_rfl
    bank_A := fun q h => (hb q h).elim (fun hL hA' => w.A_Lj hA' hL) (fun h' => (hf q h'.1.le).2.1)
    bank_anc := fun q h => (hb q h).elim (fun hL => w.Lj_anc hL) (fun h' => (hf q h'.1.le).2.2.1)
    bank_own := fun q h => (hb q h).elim (fun hL => w.L_not_own hL) (fun h' => (hf q h'.1.le).1)
    fq_A := (hf f le_rfl).2.1
    fq_anc := (hf f le_rfl).2.2.1
    fq_bank := fun h => (hb f h).elim (hf f le_rfl).2.2.2 (fun h' => (lt_irrefl f) h'.1)
    fq_own := (hf f le_rfl).1 }
  have hdc : ∀ q ∈ (w.env.data.grow 1).active.qubits, q ∈ w.env.data.ownedQubits := by
    intro q h
    rw [← Gate.ExtReg.ownedQubits_grow w.env.data 1]
    exact List.mem_append_left _ h
  have hleft : (w.env.work.active.qubits ++ (w.env.data.grow 1).active.qubits).Nodup :=
    List.Nodup.append w.env.work.active.nodup (w.env.data.grow 1).active.nodup
      (fun q hw hd => w.data_work_disj (hdc q hd) (List.mem_append_left _ hw))
  have hright : r.Nodup := by
    refine List.Nodup.append (List.Nodup.append acc.nodup pad.nodup
      (interval_disjoint_of_end_le le_rfl)) car.nodup ?_
    intro q h hc
    have := (mem_interval_bounds hc).1
    rcases List.mem_append.mp h with h | h <;> have := (mem_interval_bounds h).2 <;> omega
  refine ⟨s, rfl, hlo, rfl, rfl, rfl, rfl, rfl, ⟨w.env.data.active.width, hN,
    ExtReg.width_grow w.env.data 1 w.env.circuit_workspace.data_canGrow_one,
    (interval_width a d).ge, (interval_width _ d).trans (interval_width a d).symm,
    (interval_width _ (d - 1)).trans (congrArg (· - 1) (interval_width a d).symm), rfl, ?_, ?_, hsep⟩⟩
  · rw [List.append_assoc _ _ s.pad.qubits, List.append_assoc _ _ s.car.qubits]
    refine List.Nodup.append hleft hright ?_
    intro q h hq
    apply (hsep q hq).1
    rcases List.mem_append.mp h with hw | hd
    · exact Or.inr (Or.inl (List.mem_append_left _ hw))
    · exact Or.inl (hdc q hd)
  · rw [List.append_assoc _ _ s.pad.qubits, List.append_assoc _ _ s.car.qubits]
    intro h
    rcases List.mem_append.mp h with h | h
    · exact (List.mem_append.mp h).elim (fun hw => w.flag_not_work (List.mem_append_left _ hw))
        (fun hd => w.flag_not_data (hdc _ hd))
    · exact (hsep _ h).1 (Or.inr (Or.inr (Or.inr rfl)))

#print axioms liftWindow

end Shor.VE2.Witness

open Shor Shor.Reference Shor.W1.RunNV Shor.W1.RunENV Shor.W1.RunSharp Shor.VE2.Leaf

namespace Shor.VE2.Witness

variable {η : ℝ}

def flat (qs : QSemantics) : DiagPhase qs where
  op := id
  op_add := fun _ _ => rfl
  op_smul := fun _ _ => rfl
  turn := fun _ => 0
  op_ket := by intro b; simp

theorem half (qs : QSemantics) (T : qs.Basis → ℚ) : PhaseSiteWithin (flat qs) T (1 / 2) :=
  fun b => abs_sub_round ((flat qs).turn b - T b)

/-- All local premises of both window bounds for the same input, plus P19 and U4StepAll. -/
def Inputs (s : Setup η) (b : Model.qs.Basis) : Prop :=
  let qs := Model.qs
  let ψ := MState.init (qs := Model.qs) (Model.qs.ket b)
  Nonempty s.U4Inst ∧ s.EraseStepClaim Model.qs ∧ s.U4StepAllClaim Model.qs ∧
  W1.Sharp.WinOK εe s.w.env.data.active s.w.env.work.active ∧
  (∀ φ, LowerGateClass.evalL (qs := Model.qs) s.site1 φ = (flat qs).op φ) ∧
  (∀ φ, LowerGateClass.evalL (qs := Model.qs) s.site2 φ = (flat qs).op φ) ∧
  (∀ φ, LowerGateClass.evalL (qs := Model.qs) s.site5 φ = (flat qs).op φ) ∧
  PhaseSiteWithin (flat Model.qs) (ptpTurn s.w.L1 s.w.env.data.active s.workR (1 / s.w.env.N)) (1 / 2) ∧
  PhaseSiteWithin (flat Model.qs) (ppTurn s.w.env.work.active s.dcR
    (s.w.env.N / 2 ^ (regSize s.w.env.work.active + regSize s.w.env.data.active + 1))) (1 / 2) ∧
  PhaseSiteWithin (flat Model.qs) (ptpTurn (s.w.env.data.grow 1).active s.w.L5 s.workR (-1 / s.w.env.N)) (1 / 2) ∧
  U4.SignedU4Spec Model.qs s.sU4 s.w.env.N (regSize s.w.env.work.active) s.g (s.w.env.data.grow 1)
    s.w.env.work s.w.flag (s.U4Clean Model.qs) ∧ s.w.env.N ≤ 2 ^ 2048 ∧ 14 ≤ s.g ∧
  (∀ site ∈ [s.site1, s.site2, s.site5], Compose.SiteOff Model.qs site
    (s.w.flag :: s.fq :: (s.bank.qubits.drop s.Wd ++ s.acc.qubits ++ s.pad.qubits ++ s.car.qubits))) ∧
  s.Valid Model.qs b ∧ s.U4Clean Model.qs b ∧ ‖Model.qs.ket b‖ = 1 ∧
  Model.qs.ket b ∈ s.ValidSpan Model.qs ∧ ψ [] = Model.qs.ket b ∧
  (∀ r : Record, r.length ≠ 0 → ψ r = 0) ∧ (∀ r, ψ r ∈ s.ValidSpan Model.qs) ∧ Compose.Mass Model.qs ψ

theorem inputs (s : Setup η) (u : s.U4Inst) (h1 : s.site1 = .id) (h2 : s.site2 = .id) (h5 : s.site5 = .id)
    (hn : s.w.env.N ≤ 2 ^ 2048) (hg : 14 ≤ s.g)
    (hp : regSize s.w.env.work.active = regSize s.w.env.data.active + 58)
    (b : Model.qs.Basis) (hb : s.Valid Model.qs b) : Inputs s b := by
  have hm : Model.qs.ket b ∈ s.ValidSpan Model.qs := Submodule.subset_span ⟨b, hb, rfl⟩
  refine ⟨⟨u⟩, Shor.VE2.Reference.ve_p19_main s Model.qs, s.u4StepAll Model.qs, winOK_e hp,
    ?_, ?_, ?_, half _ _, half _ _, half _ _, ?_, hn, hg, ?_, hb, hb.2.2.2, ket_norm_one _ _, hm,
    by simp [MState.init], ?_, ?_, (MGate.hasSum_recordProb_init (qs := Model.qs) (Model.qs.ket b)).summable⟩
  · rw [h1]; exact fun φ => LowerGateClass.evalL_id (qs := Model.qs) φ
  · rw [h2]; exact fun φ => LowerGateClass.evalL_id (qs := Model.qs) φ
  · rw [h5]; exact fun φ => LowerGateClass.evalL_id (qs := Model.qs) φ
  · rw [u.sU4_eq]
    exact Shor.VE2.Reference.ve_p13_main Model.qs _ u.n _ _ s.w.env.work.active (s.w.env.data.grow 1).active
      s.acc s.pad s.car _ u.N_lt rfl u.dc_width u.acc_width u.pad_width u.car_width u.nodup u.flag_out
  · intro site h q _ φ
    have : site = LowGate.id := by simpa [h1, h2, h5] using h
    subst site
    simp [LowerGateClass.evalL_id]
  · intro r hr
    have h : r ≠ [] := fun e => hr (by rw [e]; rfl)
    simp [MState.init, h]
  · intro r
    unfold MState.init
    split
    · exact hm
    · exact (s.ValidSpan Model.qs).zero_mem

theorem start (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (s : Setup η) (u : s.U4Inst)
    (hdata : s.w.env.data = referenceData P inst ℓe) (hwork : s.w.env.work = referenceWork P inst ℓe)
    (hscratch : s.w.env.scratch = referenceScratch P inst ℓe) (hflag : s.w.flag = referenceFlag P inst ℓe) :
    s.Valid Model.qs (b1 P inst ℓe) ∧ RegEncoding.toNat s.w.env.data.active (b1 P inst ℓe) = 1 := by
  obtain ⟨_, _, hy1, _, hside, _, _⟩ := Model.model_semiclassical_start P inst ℓe
  obtain ⟨hyF, hw0, hwF, hf0, hs0, hsF⟩ := hside
  have zero (r : Reg) (h : ∀ q ∈ r.qubits, ¬ s.w.own q) : RegEncoding.toNat r (b1 P inst ℓe) = 0 := by
    apply toNat_b1_off
    rw [← hdata]
    exact fun q hq hd => h q hq (Or.inl (List.mem_append_left _ hd))
  have hf := zero (qubitReg s.fq) (by
    intro q h
    have : q = s.fq := List.mem_singleton.mp h
    exact this.symm ▸ s.fq_own)
  refine ⟨⟨⟨?_, zero _ (fun _ h => s.w.L_not_own h), zero _ (fun _ h => s.w.anc_not_own h)⟩,
      zero _ s.bank_own, W1.Setup.bits_zero_of_toNat_zero _ hf _ (List.mem_singleton.mpr rfl),
      zero _ (fun q h => (u.ws_out q (by simp [h])).1), zero _ (fun q h => (u.ws_out q (by simp [h])).1),
      zero _ (fun q h => (u.ws_out q (by simp [h])).1)⟩, by rw [hdata]; exact hy1⟩
  rw [hdata, hwork, hscratch, hflag]
  refine ⟨⟨?_, hyF, hw0, hwF, hf0⟩, hs0, hsF⟩
  have he : RegEncoding.toNat (referenceData P inst ℓe).active (b1 P inst ℓe) = 1 := hy1
  rw [he]; exact s.w.env.modulus_gt_one

#print axioms inputs
#print axioms start
end Shor.VE2.Witness

/- Instantiate only the inputs to Step4SwapClaim, with the actual signed gate. -/
open Shor Shor.W1 Shor.W1.RunSharp Shor.VE2.U4C

namespace Shor.VE2.Witness

variable {η : ℝ} (s : Setup η) (u : s.U4Inst)
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

omit [GateSemanticsFacts qs] in
/-- The agreement test itself has a clean good ket, even before using `swapInputs`. -/
theorem goodZero (R : Reg) : s.w.GoodK εe (RegEncoding.zero : qs.Basis) ∧
    RegEncoding.toNat R (RegEncoding.zero : qs.Basis) = 0 := by
  have z (r : Reg) : RegEncoding.toNat r (RegEncoding.zero : qs.Basis) = 0 := NV.toNat_zero_basis r
  refine ⟨⟨z _, z _, z _, z _, 0, 0, s.w.N_pos, s.w.N_pos, ?_, Or.inr (z _), ?_⟩, z _⟩
  · simp [z]
  · simp [z, εe]

include u in
theorem signed : U4.SignedU4Spec qs s.sU4 s.w.env.N (regSize s.w.env.work.active) s.g
    (s.w.env.data.grow 1) s.w.env.work s.w.flag (s.U4Clean qs) := by
  rw [u.sU4_eq]
  exact Shor.VE2.Reference.ve_p13_main qs _ u.n _ _ s.w.env.work.active (s.w.env.data.grow 1).active
    s.acc s.pad s.car _ u.N_lt rfl u.dc_width u.acc_width u.pad_width u.car_width u.nodup u.flag_out

include u in
theorem keeps : s.w.KeepsBlocks qs s.sU4 := by
  let work := s.w.env.work.active.qubits
  let dc := (s.w.env.data.grow 1).active.qubits
  let ops := computeOps s.w.env.N (regSize s.w.env.work.active) s.g work dc s.acc.qubits s.pad.qubits s.car.qubits
  have ha : u.n + s.g + 3 ≤ s.acc.qubits.length := u.acc_width
  have hp : s.pad.qubits.length = s.acc.qubits.length := u.pad_width
  have hf : s.w.flag ∉ sf_qubits ops := fun h => u.flag_out
    (sf_N5d _ _ _ work dc s.acc.qubits s.pad.qubits s.car.qubits (by omega) u.car_width _ h)
  have hc : s.acc.qubits.getD (s.acc.qubits.length - 1) 0 ≠ s.w.flag := by
    intro h
    have hm : s.acc.qubits.getD (s.acc.qubits.length - 1) 0 ∈ s.acc.qubits := sf_getD_mem _ (by omega)
    rw [h] at hm
    exact u.flag_out (by simp [hm])
  intro b
  obtain ⟨b', he, hv⟩ := sf_N4 qs ops _ _ hf hc b
  have hk (r : Reg) (h : s.w.flag ∉ r.qubits) : RegEncoding.toNat r b' = RegEncoding.toNat r b := by
    rw [sf_N8c, sf_N8c, hv, sf_N8e _ _ h]
  refine ⟨b', by rw [u.sU4_eq]; exact he, hk _ (fun h => s.w.A_not_own h (Or.inr (Or.inr (Or.inr rfl)))),
    hk _ s.w.flag_L, hk _ s.w.flag_anc, ?_⟩
  have eq (q : ℕ) (h : s.w.FreshQ q) : RegEncoding.bit q b' = RegEncoding.bit q b := by
    have hq : q ≠ s.w.flag := fun e => (s.w.freshQ_free h).1 (Or.inr (Or.inr (Or.inr (Or.inr e))))
    change sf_view b' q = sf_view b q
    rw [hv, Function.update_of_ne hq]
  exact ⟨fun h q hq => (eq q hq).symm.trans (h q hq), fun h q hq => (eq q hq).trans (h q hq)⟩

include u in
theorem swapInputs (hn : s.w.env.N ≤ 2 ^ 2048) (hg : 14 ≤ s.g)
    (hpad : regSize s.w.env.work.active = regSize s.w.env.data.active + 58)
    (b : qs.Basis) (hb : s.Valid qs b) :
    Sharp.WinOK εe s.w.env.data.active s.w.env.work.active ∧
    ∃ R : Reg, R.qubits = s.acc.qubits ++ s.pad.qubits ++ s.car.qubits ∧
      (∀ q ∈ R.qubits, ¬ s.w.own q ∧ q ∉ s.w.A.qubits ∧ q ∉ s.w.Lj.qubits ∧ q ∉ s.w.anc.qubits) ∧
      (∀ x : qs.Basis, s.w.GoodK εe x → RegEncoding.toNat R x = 0 →
        qs.eval s.sU4 (qs.ket x) = qs.eval s.w.G4 (qs.ket x)) ∧
      s.w.KeepsBlocks qs s.sU4 ∧ ‖qs.ket b‖ = 1 ∧
      qs.ket b ∈ Submodule.span ℂ {φ | ∃ x, (s.w.Valid qs x ∧ RegEncoding.toNat R x = 0) ∧ φ = qs.ket x} := by
  have hd := u.nodup
  rw [List.append_assoc _ _ s.pad.qubits, List.append_assoc _ _ s.car.qubits] at hd
  let R : Reg := ⟨s.acc.qubits ++ s.pad.qubits ++ s.car.qubits, (List.nodup_append.mp hd).2.1⟩
  have clean (x : qs.Basis) : RegEncoding.toNat R x = 0 ↔ s.U4Clean qs x := by
    have iff0 (r : Reg) : RegEncoding.toNat r x = 0 ↔ ∀ q ∈ r.qubits, RegEncoding.bit q x = false := by
      refine ⟨W1.Setup.bits_zero_of_toNat_zero r, fun h => ?_⟩
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      by_cases hi : i < r.width
      · rw [← Lookup.bit_qAt r x hi]; exact h _ (Lookup.qAt_mem _ hi)
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (RegEncoding.toNat_lt_ASize r x)
          (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)))
    simp only [Setup.U4Clean, iff0, R, List.mem_append]
    grind
  refine ⟨winOK_e hpad, R, rfl, ?_, ?_, keeps s u qs, ket_norm_one qs b,
    Submodule.subset_span ⟨b, ⟨hb.1, (clean b).mpr hb.2.2.2⟩, rfl⟩⟩
  · intro q h
    obtain ⟨ho, ha, hc, _, _, hl⟩ := u.ws_out q h
    exact ⟨ho, ha, hl, hc⟩
  · rintro x ⟨hd, hw, hz, hs, y, β, hy, hβ, hdc, hpos, hgood⟩ hx
    have hu := signed s u qs
    have hcl := (clean x).mp hx
    rcases hpos with hy1 | ht
    · apply U4.signedU4_eq_cmpLtNW qs hu s.w.step4 hn hg x hcl hd hw hz hs hdc hy1 hy hβ
      unfold εe at hgood
      apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      exact hgood
    · change qs.eval s.sU4 (qs.ket x) = qs.eval (cmpLtNW _ _ _ _ _ s.w.step4) (qs.ket x)
      rw [hu x hcl, eval_cmp_lt_nw_ket _ _ _ _ _ s.w.step4 x hd hw hz hs, ht, U4.u4Pred_zero]
      simp

#print axioms swapInputs
#print axioms goodZero
end Shor.VE2.Witness

/- A satisfiability control for the OUTER antecedent of WinStepFromPartsClaim.
   At p=3 the work census alone pays the diameter of the unit ball. -/
open Shor Shor.VE2.GradQFT Shor.VE2.Budget Shor.VE2.Leaf

namespace Shor.VE2.Witness

private theorem large (n : ℕ) (hn : 8 ≤ n) : (1 : ℝ) / 3 ≤ census n 3 := by
  have h : (1 : ℚ) / 3 ≤ qftCensus n 3 := by
    have hterm (f : ℕ) (hf : 4 ≤ f) : (1 : ℚ) / 16 ≤ qftTerm 3 f := by
      rw [qftTerm, ite_eq_left (by omega)]
      have hpow : (2 : ℚ) ^ 4 ≤ 2 ^ f := pow_le_pow_right₀ (by norm_num) hf
      have := one_div_le_one_div_of_le (by norm_num) hpow
      norm_num at this ⊢
      linarith
    have hsum : (∑ _i ∈ Finset.range 6, (1 : ℚ) / 16) ≤
        ∑ i ∈ Finset.range (n - 1), qftTerm 3 (n - i + 1) := by
      refine le_trans (b := ∑ i ∈ Finset.range 6, qftTerm 3 (n - i + 1)) ?_ ?_
      · exact Finset.sum_le_sum fun i hi => hterm _ (by rw [Finset.mem_range] at hi; omega)
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => qftTerm_nonneg _ _)
    unfold qftCensus
    simp at hsum
    linarith [qftTerm_nonneg 3 (n + 1)]
  simpa [census] using (Rat.cast_le (K := ℝ)).mpr h

variable {η : ℝ} (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis]

private theorem allowanceNonneg {D : DiagPhase qs} {T : qs.Basis → ℚ} {a : ℚ}
    (h : PhaseSiteWithin D T a) : 0 ≤ a := le_trans (abs_nonneg _) (h RegEncoding.zero)

variable [LowerGateClass qs]

private theorem adjNorm (l : List ℕ) (p : ℕ) (ψ : qs.State) :
    ‖LowerGateClass.evalL (LowGate.adj (pgQFT l p)) ψ‖ = ‖ψ‖ := by
  obtain ⟨φ, hφ⟩ := sf_Surj_Frag (qs := qs) (sf_Frag_pgQFT l p) ψ
  rw [← hφ, LowerGateClass.evalL_adj_apply, sf_norm_evalL_IsoFrag (sf_Frag_pgQFT l p)]

private theorem forwardNorm (l : List ℕ) (p : ℕ) (ψ : qs.State) :
    ‖LowerGateClass.evalL (pgQFT l p) ψ‖ = ‖ψ‖ := sf_norm_evalL_IsoFrag (sf_Frag_pgQFT l p) ψ

variable [GateSemanticsFacts qs] [MeasureClass qs]

theorem outer (u : s.U4Inst) (hp : s.p = 3) (hw : 8 ≤ s.workQ.length)
    (h1 : s.site1 = .id) (h2 : s.site2 = .id) (h5 : s.site5 = .id) :
    Nonempty s.U4Inst ∧ s.WinCoherentClaim qs ∧ s.EraseStepClaim qs ∧ s.U4StepAllClaim qs := by
  refine ⟨⟨u⟩, ?_, Shor.VE2.Reference.ve_p19_main s qs, s.u4StepAll qs⟩
  intro ε hε a b c D1 D2 D5 _ _ _ ha hb hc _ _ _ ψ _
  have hn : ‖s.winC.eval (MState.init ψ) []‖ = ‖ψ‖ := by
    simp only [Setup.winC, lowX, MGateX.eval, MState.init, ite_true, h1, h2, h5,
      LowerGateClass.evalL_id, eval_norm_preserved, forwardNorm, adjNorm]
  have hphase : 0 ≤ 2 * Real.pi * ((a + b + c : ℚ) : ℝ) := by
    have := allowanceNonneg qs ha
    have := allowanceNonneg qs hb
    have := allowanceNonneg qs hc
    positivity
  have hdc : 0 ≤ census s.dcQ.length s.p := by
    unfold census
    exact_mod_cast qftCensus_nonneg _ _
  have hwork : (1 : ℝ) / 3 ≤ census s.workQ.length s.p := hp ▸ large _ hw
  have hbudget : 2 ≤ s.winBudget ε a b c := by
    have hq := mul_le_mul_of_nonneg_left (add_le_add hwork hdc) (by positivity : 0 ≤ 2 * Real.pi)
    unfold Setup.winBudget
    linarith [Real.pi_gt_three, W1.Sharp.winErr_nonneg hε]
  refine (norm_sub_le _ _).trans ?_
  rw [hn, eval_norm_preserved, ← two_mul]
  exact mul_le_mul_of_nonneg_right hbudget (norm_nonneg _)

#print axioms outer
end Shor.VE2.Witness
/- Same setup and basis element for all witnesses. The single-file checker does
   not install local oleans, so include this after the source modules. -/
open Shor Shor.Reference Shor.W1.RunNV Shor.W1.RunENV Shor.W1.RunSharp

namespace Shor.VE2.Witness

/-- Apply the original binders to the same data. This consumes the claims as
    assumptions solely to typecheck the witness against both original interfaces. -/
theorem checkBinders {η : ℝ} (s : Setup η) (b : Model.qs.Basis) (h : Inputs s b)
    (hc : s.WinCoherentClaim Model.qs) (hm : s.WinStepClaim Model.qs) :
    let ψ := Model.qs.ket b
    let μ := MState.init (qs := Model.qs) ψ
    let B := s.winBudget εe (1 / 2) (1 / 2) (1 / 2)
    ‖s.winC.eval μ [] - Model.qs.eval s.w.idealWindow ψ‖ ≤ B * ‖ψ‖ ∧
    Compose.mnorm Model.qs (s.winX.eval μ - s.idealX.eval μ) ≤ B * Compose.mnorm Model.qs μ := by
  obtain ⟨_, _, _, he, e1, e2, e5, h1, h2, h5, hu, hn, hg, hoff, _, _, _, hv, _, hk, hr, hmass⟩ := h
  exact ⟨hc εe he _ _ _ _ _ _ e1 e2 e5 h1 h2 h5 hu hn hg _ hv,
    hm εe he _ _ _ _ _ _ e1 e2 e5 h1 h2 h5 hu hn hg hoff 0 _ hk hr hmass⟩

theorem firstWindow (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance)
    (h2048 : Nat.log2 inst.N = 2047) :
    ∃ s : Setup (referencePrecision ℓe), s.w = (winS P hP inst h2048 0).setup ∧
      s.Alo.width = 7 ∧ s.p = 31 ∧ s.g = 14 ∧
      RegEncoding.toNat s.w.env.data.active (b1 P inst ℓe) = 1 ∧
      Inputs s (b1 P inst ℓe) ∧ s.w.KeepsBlocks Model.qs s.sU4 ∧
      (∃ t : Setup (referencePrecision ℓe), t = { s with p := 3, p_ge := le_rfl } ∧
        Inputs t (b1 P inst ℓe) ∧ t.WinCoherentClaim Model.qs) ∧
      ∃ R : Reg, R.qubits = s.acc.qubits ++ s.pad.qubits ++ s.car.qubits ∧
        (∀ q ∈ R.qubits, ¬ s.w.own q ∧ q ∉ s.w.A.qubits ∧ q ∉ s.w.Lj.qubits ∧ q ∉ s.w.anc.qubits) ∧
        (∀ x : Model.qs.Basis, s.w.GoodK εe x → RegEncoding.toNat R x = 0 →
          Model.qs.eval s.sU4 (Model.qs.ket x) = Model.qs.eval s.w.G4 (Model.qs.ket x)) ∧
        Model.qs.ket (b1 P inst ℓe) ∈ Submodule.span ℂ {φ | ∃ x, (s.w.Valid Model.qs x ∧
          RegEncoding.toNat R x = 0) ∧ φ = Model.qs.ket x} := by
  let w := (winS P hP inst h2048 0).setup
  have ha : w.A.width = wd 0 := interval_width _ _
  have hd : w.env.data.active.width = Nat.log2 (2 * inst.N) := data_width P inst ℓe
  have hn : w.env.N < 2 ^ w.env.data.active.width := by
    rw [hd]
    change inst.N < _
    have := Nat.lt_log2_self (n := 2 * inst.N)
    rw [pow_succ] at this
    omega
  obtain ⟨s, hw, hk, hg, hp, h1, h2, h5, ⟨u⟩⟩ := liftWindow w (by rw [ha]; decide) hn
  obtain ⟨hb, he⟩ := start P inst s u (by rw [hw]; rfl) (by rw [hw]; rfl)
    (by rw [hw]; rfl) (by rw [hw]; rfl)
  have hN : s.w.env.N ≤ 2 ^ 2048 := by rw [hw]; exact (N_bounds inst h2048).2.le
  have hpad : regSize s.w.env.work.active = regSize s.w.env.data.active + 58 := by
    rw [hw]; exact pad_e P hP inst
  obtain ⟨_, R, hr, ho, heq, hkeep, _, hm⟩ := swapInputs s u Model.qs hN hg.ge hpad _ hb
  let t : Setup (referencePrecision ℓe) := { s with p := 3, p_ge := le_rfl }
  let v : t.U4Inst := ⟨u.n, u.N_lt, u.dc_width, u.acc_width, u.pad_width, u.car_width,
    u.sU4_eq, u.nodup, u.flag_out, u.ws_out⟩
  have hlen : 8 ≤ t.workQ.length := by
    rw [Setup.workQ, List.length_reverse]
    change 8 ≤ regSize s.w.env.work.active
    rw [hpad]; omega
  have hc := (outer t Model.qs v rfl hlen h1 h2 h5).2.1
  exact ⟨s, hw, hk, hp, hg, he, inputs s u h1 h2 h5 hN hg.ge hpad _ hb,
    hkeep, ⟨t, rfl, inputs t v h1 h2 h5 hN hg.ge hpad _ hb, hc⟩, R, hr, ho, heq, hm⟩

example := firstWindow (standardPolicy 2 (by decide)) (standardPolicy_admissible 2 (by decide)) instE instE_log2

#print axioms checkBinders
#print axioms firstWindow
end Shor.VE2.Witness
