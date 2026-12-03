import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMul
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.BlocksL

/-!
# Qubit count: one controlled modular multiplication, through a lowerer

`ModMul.lean` with `Lw : PhaseProductLowerer` in place of the policy (`SFactL`): from a `MulSpace` the five
steps of `CmodMulInPlaceCore` return to their start set and peak `Rec.modMulPeakWithL Lw need pc` above
it, the QFTs charged `Rec.qftPeakOf need`. The register facts (`MulSpace`, the capacities, `core_max`) are
upstream's own.
-/

namespace Shor
namespace QubitCount

open Gate

namespace Rec

/-- `modMulPhasePeaksWith` with the QFTs charged `qftPeakOf need` and the negations built by
`Lw.policy.negation`. -/
def modMulPhasePeaksWithL (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (pp : ℕ → ℕ → ℕ → ℕ → ℕ)
    (dW dC wW wC sW sC : ℕ) : List ℕ :=
  [ 2 + pp (dW + 1) (dC - 2) (wW + 1) (wC - 1)
  , qftPeakOf need wW
  , qftPeakOf need (dW + 1)
  , 2 + pp (wW + 1) (wC - 1) (dW + 2) (dC - 2)
  , step3Peak Lw.policy.negation sW
  , qftPeakOf need sW
  , 2 + pp (wW + 1) (wC - 1) (sW + 1) (sC - 1)
  , 2 + pp (dW + 2) (dC - 2) (wW + 1) (wC - 1) ]

/-- Peak extra qubits of one controlled modular multiplication through `Lw`. -/
def modMulPeakWithL (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (pp : ℕ → ℕ → ℕ → ℕ → ℕ)
    (dW dC wW wC sW sC : ℕ) : ℕ :=
  (modMulPhasePeaksWithL Lw need pp dW dC wW wC sW sC).foldr max 0

end Rec

variable {Lw : PhaseProductLowerer} {need : ℕ → ℕ → ℕ} {pc : ℕ → ℕ → ℕ → ℕ → ℕ}

section Steps

variable {D W S : ExtReg} {flag ctrl : ℕ} {L : Finset ℕ}

lemma step1_factL (c N : ℕ) (hmod : ModMulCircuitWorkspaceOK D W) (h : MulSpace D W S flag ctrl L) :
    SFactL Lw need pc (step1 c N ctrl D W hmod) true L L
      (L.card + max (2 + pc (D.width + 1) (D.capacity - 2) (W.width + 1) (W.capacity - 1))
        (Rec.qftPeakOf need W.width)) := by
  have f1 := SFactL.H_reg (Lw := Lw) (need := need) (pc := pc) h.work_live true
  have f2 := SFactL.cppUsing (Lw := Lw) (need := need) (pc := pc) hmod.step1Workspace ctrl
    ((2 * (((c + N - 1) % N : ℕ) : ℚ)) / (N : ℚ)) h.ctrl_mem h.data_active_live h.work_live
    h.res_dw true
  rw [step1_xcap hmod, step1_zcap hmod] at f2
  have f3 : SFactL Lw need pc (IQFT hmod.step1Workspace.zExt) true L L
      (L.card + Rec.qftPeakOf need W.width) :=
    SFactL.adj (SFactL.qft (Lw := Lw) (need := need) (pc := pc) (r := hmod.step1Workspace.zExt) h.work_live h.work_res false)
  exact (SFactL.seq f1 (SFactL.seq f2 f3)).congr_peak (by simp; rfl)

lemma step2_factL (N : ℕ) (hmod : ModMulCircuitWorkspaceOK D W) (h : MulSpace D W S flag ctrl L) :
    SFactL Lw need pc (step2 N D W hmod) true L L
      (L.card + max (Rec.qftPeakOf need (D.width + 1))
        (2 + pc (W.width + 1) (W.capacity - 1) (D.width + 2) (D.capacity - 2))) := by
  have hcap1 : D.CanGrow 1 := le_trans (by norm_num) hmod.1
  have hw1 : (D.grow 1).width = D.width + 1 := ExtReg.width_grow D 1 hcap1
  have f1 : SFactL Lw need pc (Gate.QFT hmod.step2Workspace.zExt) true L L
      (L.card + Rec.qftPeakOf need (D.width + 1)) := by
    rw [← hw1]; exact SFactL.qft (Lw := Lw) (need := need) (pc := pc) (r := hmod.step2Workspace.zExt) h.data_live h.data_res true
  have f2 := SFactL.ppUsing (Lw := Lw) (need := need) (pc := pc) hmod.step2Workspace
    ((2 * (N : ℚ)) / (2 : ℚ) ^ (regSize W.active + regSize (D.grow 1).active))
    h.work_live h.data_live h.res_wd true
  rw [step2_xcap hmod, step2_zcap hmod] at f2
  have f3 : SFactL Lw need pc (IQFT hmod.step2Workspace.zExt) true L L
      (L.card + Rec.qftPeakOf need (D.width + 1)) := by
    rw [← hw1]
    exact SFactL.adj (SFactL.qft (Lw := Lw) (need := need) (pc := pc) (r := hmod.step2Workspace.zExt) h.data_live h.data_res false)
  have := SFactL.seq f1 (SFactL.seq f2 f3)
  refine this.congr_peak ?_
  have hr : regSize (D.grow 1).active + 1 = D.width + 2 := by
    rw [show regSize (D.grow 1).active = (D.grow 1).width from rfl, hw1]
  rw [hr, show regSize W.active = W.width from rfl]
  congr 1
  apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

lemma step3_factL (N : ℕ) (hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag)
    (h : MulSpace D W S flag ctrl L) :
    SFactL Lw need pc (step3 N (D.grow 1) S flag) true L (L ∪ allocBits S 1)
      (L.card + step3Peak Lw.policy.negation S.width) := by
  have hSc := scratch_canGrow hs4
  have hbS : _root_.Disjoint (allocBits S 1) L :=
    Finset.disjoint_of_subset_left (allocBits_subset_reserve S 1) h.scratch_res.symm
  have hcard1 : (L ∪ allocBits S 1).card = L.card + 1 := by
    rw [Finset.card_union_of_disjoint hbS.symm, card_allocBits S hSc]
  have hbD : _root_.Disjoint (allocBits (D.grow 1) 1) (L ∪ allocBits S 1) := by
    have hsub := allocBits_subset_reserve (D.grow 1) 1
    exact Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_of_subset_left hsub h.data_res.symm,
       Finset.disjoint_of_subset_left hsub
        (Finset.disjoint_of_subset_right (allocBits_subset_reserve S 1) h.data_scratch)⟩
  have hw2 := scratch_wide hs4
  have f1 : SFactL Lw need pc (.CmpGeConst N (D.grow 1) S flag) true L (L ∪ allocBits S 1)
      (L.card + (1 + max 2 (negationScratch Lw.policy.negation S.width))) :=
    ⟨⟨h.data_live, h.scratch_live, h.flag_mem, hbD⟩, rfl,
      by
        show (L ∪ allocBits S 1).card + max 2 (negationScratch Lw.policy.negation S.width) = _
        rw [hcard1]; omega⟩
  have hU : (L ∪ allocBits S 1) ∪ allocBits S 1 = L ∪ allocBits S 1 := by
    rw [Finset.union_assoc, Finset.union_self]
  have f2 : SFactL Lw need pc (.CSubConst N (D.grow 1) S flag) true (L ∪ allocBits S 1) (L ∪ allocBits S 1)
      (L.card + (1 + negationScratch Lw.policy.negation S.width)) :=
    ⟨⟨h.data_live.trans Finset.subset_union_left, h.scratch_live.trans Finset.subset_union_left,
      Finset.mem_union_left _ h.flag_mem⟩, hU, by
        show ((L ∪ allocBits S 1) ∪ allocBits S 1).card + negationScratch Lw.policy.negation S.width = _
        rw [hU, hcard1]; omega⟩
  refine (SFactL.seq f1 f2).congr_peak ?_
  have := one_le_negationScratch Lw.policy.negation S.width
  simp only [step3Peak]
  omega

/-- The Step-4 difference, forwards and backwards. -/
lemma diff_factsL (D' : ExtReg) (hcap : D'.CanGrow 1) (shift : ℕ)
    (hD' : regQubitSet D'.active ⊆ L) (hS : regQubitSet S.active ⊆ L)
    (hres : _root_.Disjoint L (regQubitSet D'.reserve)) :
    SFactL Lw need pc (Gate.zeroExtend D' 1 ;; Gate.Negate S ;; Gate.AddScaled S (D'.grow 1) false shift ;;
        Gate.zeroDealloc D' 1) true L L (L.card + (1 + negationScratch Lw.policy.negation S.width)) ∧
    SFactL Lw need pc (Gate.zeroExtend D' 1 ;; Gate.Negate S ;; Gate.AddScaled S (D'.grow 1) false shift ;;
        Gate.zeroDealloc D' 1) false L L (L.card + (1 + negationScratch Lw.policy.negation S.width)) := by
  have hb : _root_.Disjoint (allocBits D' 1) L :=
    Finset.disjoint_of_subset_left (allocBits_subset_reserve D' 1) hres.symm
  have hcard : (L ∪ allocBits D' 1).card = L.card + 1 := by
    rw [Finset.card_union_of_disjoint hb.symm, card_allocBits D' hcap]
  have hS' : regQubitSet S.active ⊆ L ∪ allocBits D' 1 := hS.trans Finset.subset_union_left
  have hG : regQubitSet (D'.grow 1).active ⊆ L ∪ allocBits D' 1 := by
    rw [grow_active]; exact Finset.union_subset_union hD' le_rfl
  have fN : ∀ d, SFactL Lw need pc (Gate.Negate S) d (L ∪ allocBits D' 1) (L ∪ allocBits D' 1)
      (L.card + (1 + negationScratch Lw.policy.negation S.width)) :=
    fun d => (SFactL.Negate (Lw := Lw) (need := need) (pc := pc) hS' d).congr_peak (by rw [hcard, Nat.add_assoc])
  have fA : ∀ d, SFactL Lw need pc (Gate.AddScaled S (D'.grow 1) false shift) d (L ∪ allocBits D' 1)
      (L ∪ allocBits D' 1) (L.card + (1 + 1)) :=
    fun d => (SFactL.AddScaled (Lw := Lw) (need := need) (pc := pc) hS' hG d).congr_peak (by rw [hcard])
  have hn := one_le_negationScratch Lw.policy.negation S.width
  constructor
  · have := SFactL.seq (SFactL.extend_fwd (Lw := Lw) (need := need) (pc := pc) hb hcap rfl)
      (SFactL.seq (fN true) (SFactL.seq (fA true) (SFactL.dealloc_fwd (Lw := Lw) (need := need) (pc := pc) hb hcap rfl)))
    exact this.congr_peak (by omega)
  · have := SFactL.seqB (SFactL.seqB (SFactL.seqB (SFactL.dealloc_bwd (Lw := Lw) (need := need) (pc := pc) hb hcap rfl) (fA false))
      (fN false)) (SFactL.extend_bwd (Lw := Lw) (need := need) (pc := pc) hb hcap rfl)
    exact this.congr_peak (by omega)

lemma step4_factL (N : ℕ) (hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag)
    (h : MulSpace D W S flag ctrl L) :
    SFactL Lw need pc (step4 N (D.grow 1) W S flag hs4) true (L ∪ allocBits S 1) L
      (L.card + max (Rec.qftPeakOf need S.width)
        (max (2 + pc (W.width + 1) (W.capacity - 1) (S.width + 1) (S.capacity - 1))
          (1 + negationScratch Lw.policy.negation S.width))) := by
  have hz := mulWs_zExt hs4
  have hxr : regQubitSet hs4.mulWorkspace.xReserve = regQubitSet W.reserve := by
    rw [hs4.mul_xReserve_eq]
  have hzr : regQubitSet hs4.mulWorkspace.zReserve = regQubitSet S.reserve := by
    rw [hs4.mul_zReserve_eq]
  have hres : _root_.Disjoint L (regQubitSet hs4.mulWorkspace.xReserve ∪
      regQubitSet hs4.mulWorkspace.zReserve) := by
    rw [hxr, hzr]; exact h.res_ws
  have qPre : SFactL Lw need pc (.QFT hs4.mulWorkspace.zExt) true (L ∪ allocBits S 1) L
      (L.card + Rec.qftPeakOf need S.width) := by
    rw [hz]; exact SFactL.qft_prelive (scratch_wide hs4) h.scratch_live h.scratch_res
  have qF : ∀ d, SFactL Lw need pc (.QFT hs4.mulWorkspace.zExt) d L L (L.card + Rec.qftPeakOf need S.width) := by
    intro d; rw [hz]; exact SFactL.qft h.scratch_live h.scratch_res d
  have pp : ∀ (phi : Angle) d, SFactL Lw need pc (Gate.PhaseProdUsing phi W.active S.active hs4.mulWorkspace) d
      L L (L.card + (2 + pc (W.width + 1) (W.capacity - 1) (S.width + 1) (S.capacity - 1))) :=
    fun phi d => (SFactL.ppUsing hs4.mulWorkspace phi h.work_live h.scratch_live hres d).congr_peak
      (by rw [hs4.mul_xReserve_eq, hs4.mul_zReserve_eq]; rfl)
  have hsign : ∀ hlt, cmpLtNWSignQubit S hlt ∈ L := fun hlt => by
    apply h.scratch_live; rw [mem_regQubitSet]; exact List.get_mem _ _
  obtain ⟨dF, dB⟩ := diff_factsL (Lw := Lw) (need := need) (pc := pc) (L := L) (D.grow 1) hs4.data_can_grow (regSize W.active)
    h.data_live h.scratch_live h.data_res
  unfold step4 cmpLtNW fastConstMulInto cmpLtNWDifference
  dsimp only
  have mulF := SFactL.seq qPre (SFactL.seq (pp ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) true)
    (SFactL.adj (qF false)))
  have mulB := SFactL.seqB (SFactL.seqB (SFactL.adj (Lw := Lw) (need := need) (pc := pc) (d := false) (qF true))
    (pp ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) false)) (qF false)
  have := SFactL.seq mulF (SFactL.seq dF (SFactL.seq (SFactL.CNOT (hsign (lt_of_lt_of_le two_pos (scratch_wide hs4)))
    h.flag_mem true)
    (SFactL.seq (SFactL.adj dB) (SFactL.adj mulB))))
  refine this.congr_peak ?_
  congr 1
  apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

lemma step5_factL (k5 N : ℕ) (hmod : ModMulCircuitWorkspaceOK D W) (h : MulSpace D W S flag ctrl L) :
    SFactL Lw need pc (step5 k5 N ctrl D W hmod) true L L
      (L.card + max (2 + pc (D.width + 2) (D.capacity - 2) (W.width + 1) (W.capacity - 1))
        (Rec.qftPeakOf need W.width)) := by
  have hcap1 : D.CanGrow 1 := le_trans (by norm_num) hmod.1
  have hw1 : regSize (D.grow 1).active + 1 = D.width + 2 := by
    rw [show regSize (D.grow 1).active = (D.grow 1).width from rfl, ExtReg.width_grow D 1 hcap1]
  have fH := SFactL.H_reg (Lw := Lw) (need := need) (pc := pc) h.work_live false
  have fC := SFactL.cppUsing (Lw := Lw) (need := need) (pc := pc) hmod.step5Workspace ctrl
    ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ)) h.ctrl_mem h.data_live h.work_live h.res_dw false
  rw [step5_xcap hmod, step5_zcap hmod] at fC
  have fQ : SFactL Lw need pc (IQFT hmod.step5Workspace.zExt) false L L (L.card + Rec.qftPeakOf need W.width) :=
    SFactL.adj (Lw := Lw) (need := need) (pc := pc) (d := false)
      (SFactL.qft (Lw := Lw) (need := need) (pc := pc) (r := hmod.step5Workspace.zExt) h.work_live h.work_res true)
  unfold step5
  have := SFactL.adj (Lw := Lw) (need := need) (pc := pc) (d := true) (SFactL.seqB (SFactL.seqB fQ fC) fH)
  refine this.congr_peak ?_
  rw [hw1, show regSize W.active = W.width from rfl]
  congr 1
  apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

/-- One controlled modular multiplication returns to its start set, peaking
`modMulPeak` above it. -/
theorem core_factL (c N : ℕ) (hmod : ModMulCircuitWorkspaceOK D W)
    (hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag) (h : MulSpace D W S flag ctrl L) :
    SFactL Lw need pc (CmodMulInPlaceCore c N ctrl D W S flag hmod hs4) true L L
      (L.card + Rec.modMulPeakWithL Lw need pc D.width D.capacity W.width W.capacity S.width
        S.capacity) := by
  unfold CmodMulInPlaceCore
  dsimp only
  have := SFactL.seq (step1_factL (Lw := Lw) (need := need) (pc := pc) c N hmod h)
    (SFactL.seq (step2_factL (Lw := Lw) (need := need) (pc := pc) N hmod h)
      (SFactL.seq (step3_factL (Lw := Lw) (need := need) (pc := pc) N hs4 h)
        (SFactL.seq (step4_factL (Lw := Lw) (need := need) (pc := pc) N hs4 h) (step5_factL (Lw := Lw) (need := need) (pc := pc) (step5Constant c N) N hmod h))))
  refine this.congr_peak ?_
  simp only [Rec.modMulPeakWithL, Rec.modMulPhasePeaksWithL, List.foldr]
  congr 1
  exact core_max _ _ _ _ _ _ _ _ _ (by
    have := one_le_negationScratch Lw.policy.negation S.width
    simp only [step3Peak]
    omega)

end Steps

end QubitCount
end Shor
