import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftRun
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickWalk
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2J5

/-!
# Full J5 driver runs in kick form

The multiplication families are B20's `scCtx` and `coCtx` with `j5AqftCoreRK`.
The measured run has no exponent QFT. The coherent run ends in the kick lowering of
the exponent IQFT, independent of the three arithmetic choices.
-/

set_option autoImplicit false

namespace Hybrid.J5Aqft

open Shor Shor.Readout Shor.QubitCount ArithmeticAQFT PhaseProductLowerer
open Shor.AF.KickBoards Shor.AF.KickForm Shor.AF.KickLower Shor.AF.SF17p
open Shor.AF.KickCert (catW carW)
open Shor.AF.Quotient.PQ5 (sf_rounds sf_roundsAux sf_C2_N12lb)
open KickWalk

/-- Measured readout: initialize the data and run the descending multiplier schedule. -/
def j5AqftSemiclassicalK (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (ch : Role → FourierChoice)
    (inst : ShorOrderFindingInstance) (m : ℕ)
    (hw : ∀ j, (ofPolicyShaved P).GateWorkspaceOK (scCtx P inst m j).coreGate) : MLowGate :=
  let rl := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m
  measuredCircuit rl.data.active
    (fun j => j5AqftCoreRK P (j5Run σ p rl) (j5Classifier rl) ch (scCtx P inst m j) (hw j))
    (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m) (regSize rl.x.active)

/-- Coherent readout: Hadamards, data preparation, ascending chain and kicked exponent IQFT.
Only exponent controls are queried by `lowSteps`. -/
def j5AqftCoherentK (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (ch : Role → FourierChoice)
    (inst : ShorOrderFindingInstance) (m : ℕ)
    (hq : (ofPolicyShaved P).GateWorkspaceOK (IQFT (ReferenceAF.x (ofPolicyShaved P) inst m)))
    (hw : ∀ e q, q ∈ (ReferenceAF.x (ofPolicyShaved P) inst m).active.qubits →
      (ofPolicyShaved P).GateWorkspaceOK (coCtx P inst m e q).coreGate) : LowGate :=
  let rl := ReferenceAF.allocateLayout (ofPolicyShaved P) inst m
  let k := j5Run σ p rl
  coherentCircuit rl.x.active rl.data.active
    (fun e q => if h : q ∈ rl.x.active.qubits then
      j5AqftCoreRK P k (j5Classifier rl) ch (coCtx P inst m e q) (hw e q h) else .id)
    (lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier rl) (IQFT rl.x) hq)

namespace KickWalk

private theorem measured_eq (y : Reg) (U : ℕ → LowGate) (c r : ℕ) :
    measuredCircuit y U c r = sf_rounds (initY1Low y) .id (.H c) U c r := by
  have aux : lowRounds U c r = sf_roundsAux (.H c) U c .id r := by
    induction r with
    | zero => rfl
    | succ j ih => rw [lowRounds_succ, ih]; rfl
  rw [measuredCircuit, aux]; rfl

variable {P : ShorLoweringPolicy} {σ : KScopes} {p : KParams} {f : Form}
  {inst : ShorOrderFindingInstance} {m : ℕ} {L : Finset ℕ}

private theorem init_walk {y : Reg} (hy : regQubitSet y ⊆ L) :
    kW P.negation (initY1Low y) L L L.card := by
  have h := initY1Low_fact (P := P) (y := y) (L := L) (fun _ hq => hy (mem_regQubitSet.mpr hq))
  exact ⟨h.1, h.2.le⟩

/-- Role-sensitive walk for any measured layout satisfying K2's live-set conditions. -/
theorem semiclassical_walk (ch : Role → FourierChoice)
    (hw : ∀ j, (ofPolicyShaved P).GateWorkspaceOK (scCtx P inst m j).coreGate)
    (fits : ∀ j s, (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (scCtx P inst m j) s))
    (C : J5Ctx P σ p (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m) f
      (PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m) L) :
    let rl := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m
    let k := j5Run σ p rl
    let run := j5AqftSemiclassicalK P σ p ch inst m hw
    MLowGate.after run L = L ∧
    run.peakQubitsFor P.negation L ≤ L.card + coreExtra P k.lay.car.width ch (scCtx P inst m 0) ∧
    (ch .dataCarry = .exact → 2 ≤ (rl.data.grow 1).width →
      run.peakQubitsFor P.negation L = L.card + max (step3Peak P.negation rl.scratch.width) (2 + k.lay.car.width)) := by
  let rl := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m
  let k := j5Run σ p rl
  let c := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m
  let U := fun j => j5AqftCoreRK P k (j5Classifier rl) ch (scCtx P inst m j) (hw j)
  let E := coreExtra P k.lay.car.width ch (scCtx P inst m 0)
  have hU : ∀ j, kW P.negation (U j) L L (L.card + E) := fun j =>
    core_walk (x := rl.x) (ctx := scCtx P inst m j) C ch (fits j) (hw j)
  have hi := init_walk (P := P) C.mul.data_active_live
  have up := kW_rounds P.negation (initY1Low rl.data.active) .id (.H c) U c L E (regSize rl.x.active)
    C.mul.ctrl_mem rfl rfl hi hU
  dsimp only [j5AqftSemiclassicalK]
  rw [measured_eq]
  refine ⟨up.1, up.2, fun he hd => le_antisymm (up.2.trans (Nat.add_le_add_left (coreExtra_le _ _ _ _) _)) ?_⟩
  have hr : 0 < regSize rl.x.active := PhaseProductLowerer.Reference.referenceX_pos _ inst m
  have lo := sf_C2_N12lb P.negation (initY1Low rl.data.active) .id (.H c) U c L (regSize rl.x.active)
    C.mul.ctrl_mem rfl rfl hi.1 (fun j => (hU j).1) 0 hr
  exact (core_peak_exact_data (x := rl.x) (ctx := scCtx P inst m 0) C ch (fits 0) (hw 0) he hd).symm.le.trans lo

/-- The last transform is never a driver site. Its inverse attains the kicked QFT window. -/
theorem exponent_walk (rl : Shor.Reference.ReferenceShorLayout) {c : ℕ} (C : J5Ctx P σ p rl f c L)
    (hq : (ofPolicyShaved P).GateWorkspaceOK (IQFT rl.x)) (hx : regQubitSet rl.x.active ⊆ L)
    (hr : _root_.Disjoint L (regQubitSet rl.x.reserve))
    (hcar : _root_.Disjoint (regQubitSet rl.x.reserve) (regQubitSet (j5Run σ p rl).lay.car))
    (hw : 2 ≤ rl.x.width ∧ rl.x.width < bigMstar) :
    let k := j5Run σ p rl
    let Q := lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier rl) (IQFT rl.x) hq
    after Q true L = L ∧ peak (scratchFor P.negation) Q true L = L.card + (2 + k.lay.car.width) := by
  obtain ⟨s, hs⟩ := k2_cls_qft_x rl
  obtain ⟨wf, a, pk⟩ := qft_proof P C.adm (j5Run σ p rl) s f (C.form s) rfl C.nb3 C.fits rl.x hq L hx hr
    C.cat_sub (Finset.disjoint_union_left.mpr ⟨C.carL, hcar⟩) hw.2
  obtain ⟨ab, pb⟩ := backward_of_forward (anc := scratchFor P.negation) wf a
  rw [ite_eq_left hw.1] at pk
  simp only [IQFT, lowerGateK, hs]
  exact ⟨ab, pb.trans pk⟩

/-- The exponent IQFT is a lower bound regardless of the driver's choices. This
walk also works for negation methods whose Step-3 window can exceed that bound. -/
theorem coherent_walk (ch : Role → FourierChoice)
    (hq : (ofPolicyShaved P).GateWorkspaceOK (IQFT (ReferenceAF.x (ofPolicyShaved P) inst m)))
    (hw : ∀ e q, q ∈ (ReferenceAF.x (ofPolicyShaved P) inst m).active.qubits →
      (ofPolicyShaved P).GateWorkspaceOK (coCtx P inst m e q).coreGate)
    (fits : ∀ e q, q ∈ (ReferenceAF.x (ofPolicyShaved P) inst m).active.qubits → ∀ s,
      (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (coCtx P inst m e q) s))
    (C : ∀ q ∈ (ReferenceAF.x (ofPolicyShaved P) inst m).active.qubits,
      J5Ctx P σ p (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m) f q L)
    (hx : regQubitSet (ReferenceAF.x (ofPolicyShaved P) inst m).active ⊆ L)
    (hr : _root_.Disjoint L (regQubitSet (ReferenceAF.x (ofPolicyShaved P) inst m).reserve))
    (hcar : _root_.Disjoint (regQubitSet (ReferenceAF.x (ofPolicyShaved P) inst m).reserve)
      (regQubitSet (j5CoherentRun P σ p inst m).lay.car))
    (hxw : 2 ≤ (ReferenceAF.x (ofPolicyShaved P) inst m).width ∧
      (ReferenceAF.x (ofPolicyShaved P) inst m).width < bigMstar) :
    let rl := ReferenceAF.allocateLayout (ofPolicyShaved P) inst m
    let k := j5Run σ p rl
    let run := j5AqftCoherentK P σ p ch inst m hq hw
    kW P.negation run L L (L.card + max (step3Peak P.negation rl.scratch.width) (2 + k.lay.car.width)) ∧
      L.card + (2 + k.lay.car.width) ≤ run.peakQubitsFor P.negation L := by
  let rl := ReferenceAF.allocateLayout (ofPolicyShaved P) inst m
  let k := j5Run σ p rl
  let Q := lowerGateK P .bands (ofPolicyShaved P) k 1 (j5Classifier rl) (IQFT rl.x) hq
  let A := fun e q => if h : q ∈ rl.x.active.qubits then
    j5AqftCoreRK P k (j5Classifier rl) ch (coCtx P inst m e q) (hw e q h) else LowGate.id
  let E := max (step3Peak P.negation rl.scratch.width) (2 + k.lay.car.width)
  have hA : ∀ e q, kW P.negation (A e q) L L (L.card + E) := by
    intro e q
    unfold A
    split
    · next h => exact core_walk_le (x := rl.x) (ctx := coCtx P inst m e q) (C q h) ch (fits e q h) (hw e q h)
    · exact k2_kW_id _ _ _ (Nat.le_add_right _ _)
  have steps : kW P.negation (lowSteps A 0 rl.x.active.qubits) L L (L.card + E) :=
    lowSteps_fwd (scratchFor P.negation) A L E hA rl.x.active.qubits 0
  obtain ⟨q, hqmem⟩ : ∃ q, q ∈ rl.x.active.qubits := by
    have hlen : 2 ≤ rl.x.active.qubits.length := hxw.1
    cases he : rl.x.active.qubits with
    | nil => rw [he] at hlen; simp at hlen
    | cons q qs => exact ⟨q, List.mem_cons_self⟩
  have hH : WalkFact (scratchFor P.negation) L (hRegLow rl.x.active) 0 :=
    retainedHadamards_fact P.negation (fun _ h => hx (mem_regQubitSet.mpr h))
  have wh : kW P.negation (hRegLow rl.x.active) L L L.card := ⟨(hH true).1, (hH true).2.1.le⟩
  have wi := init_walk (P := P) (C q hqmem).mul.data_active_live
  obtain ⟨aq, pq⟩ := exponent_walk rl (C q hqmem) hq hx hr hcar hxw
  have wq : kW P.negation Q L L (L.card + E) := ⟨aq, pq.le.trans (Nat.add_le_add_left (le_max_right _ _) _)⟩
  have full := kW_seq wh (kW_seq wi (kW_seq steps wq))
  have hbase := Nat.le_add_right L.card E
  refine ⟨kW_mono full (max_le hbase (max_le hbase (max_le le_rfl le_rfl))), ?_⟩
  change L.card + (2 + k.lay.car.width) ≤ peak (scratchFor P.negation)
    (coherentCircuit rl.x.active rl.data.active A Q) true L
  rw [coherentCircuit, peak_seq, wh.1, peak_seq, wi.1, peak_seq, steps.1]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right pq.ge))

end KickWalk

section ReferenceRuns

variable (P : ShorLoweringPolicy) (hP : P.Admissible) (hneg : P.negation = .oneQubit)
  (σ : KScopes) (f : Form) (p : KParams) (hσ : ∀ s, σ s = some f) (hf : f ≠ .b3)
  (hW : 4 ≤ p.W) (hmax : p.W ≤ 64) (ch : Role → FourierChoice)
  (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)

include hP hneg hσ hf hW hmax hN

/-- The measured board. All three approximations remove the kick carries from the QFT
window. With the data transform left exact the general upper bound is attained. -/
theorem j5AqftK_semiclassical_peak2048
    (hw : ∀ j, (ofPolicyShaved P).GateWorkspaceOK (scCtx P inst Shor.Reference.m2048 j).coreGate)
    (fits : ∀ j s, (ch (siteRole s)).Fits (ofPolicyShaved P)
      (siteRegister (scCtx P inst Shor.Reference.m2048 j) s)) :
    let m := Shor.Reference.m2048
    let live := scBase P inst m ∪ regQubitSet (j5SemiclassicalRun P σ p inst m).lay.cat
    let peakQ := (j5AqftSemiclassicalK P σ p ch inst m hw).peakQubitsFor P.negation live
    let base := 8796 + catW f p.W
    peakQ ≤ base + max 3 (2 + carW f p.W) ∧
      ((∀ r, ch r ≠ .exact) → peakQ ≤ base + max 3 (carW f p.W)) ∧
      (ch .dataCarry = .exact → peakQ = base + max 3 (2 + carW f p.W)) := by
  let m := Shor.Reference.m2048
  let rl := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m
  let c := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst m
  let k := j5Run σ p rl
  let L := scBase P inst m ∪ regQubitSet k.lay.cat
  obtain ⟨hm, ht, hc, hd, hwk, hs, hcard, _, _⟩ := setupSC_proof P hP σ p hW hmax inst hN
  have C : J5Ctx P σ p rl f c L := J5Ctx.mk' hP hσ hf hW hm ht Finset.subset_union_right hc hd hwk hs
  obtain ⟨_, _, hcat, hcar⟩ := j5Run_lay σ p rl f hσ hf hW .gadget
  have hb : L.card = 8796 + catW f p.W := hcard.trans (congrArg (8796 + ·) hcat)
  have h3 : step3Peak P.negation rl.scratch.width = 3 := by rw [hneg]; rfl
  have h2 : 2 ≤ (rl.data.grow 1).width := by
    have hcap : rl.data.CanGrow 1 := le_trans (by norm_num) (scCtx P inst m 0).hworkspace.1
    have hdw : rl.data.width = 2048 := (PhaseProductLowerer.Reference.allocateReferenceLayout_data_width
      (ofPolicyShaved P) inst m).trans (reference_widths_2048 hN).1
    rw [ExtReg.width_grow _ _ hcap, hdw]
    decide
  obtain ⟨_, up, eq⟩ := semiclassical_walk ch hw fits C
  dsimp only
  rw [← hb, ← hcar, ← h3]
  refine ⟨up.trans (Nat.add_le_add_left (coreExtra_le _ _ _ _) _), ?_, fun he => eq he h2⟩
  intro ha
  rw [coreExtra_all_approx _ _ _ _ ha] at up
  exact up

/-- The coherent board attains the upper bound at the exponent IQFT even when
all arithmetic transforms are approximated. Keep the instance's actual exponent width. -/
theorem j5AqftK_coherent_peak2048
    (hq : (ofPolicyShaved P).GateWorkspaceOK (IQFT (ReferenceAF.x (ofPolicyShaved P) inst Shor.Reference.m2048)))
    (hw : ∀ e q, q ∈ (ReferenceAF.x (ofPolicyShaved P) inst Shor.Reference.m2048).active.qubits →
      (ofPolicyShaved P).GateWorkspaceOK (coCtx P inst Shor.Reference.m2048 e q).coreGate)
    (fits : ∀ e q, q ∈ (ReferenceAF.x (ofPolicyShaved P) inst Shor.Reference.m2048).active.qubits → ∀ s,
      (ch (siteRole s)).Fits (ofPolicyShaved P) (siteRegister (coCtx P inst Shor.Reference.m2048 e q) s)) :
    let m := Shor.Reference.m2048
    let live := ReferenceAF.baseSet (ofPolicyShaved P) inst m ∪ regQubitSet (j5CoherentRun P σ p inst m).lay.cat
    (j5AqftCoherentK P σ p ch inst m hq hw).peakQubitsFor P.negation live =
      Shor.Reference.referenceXWidth inst + 8795 + catW f p.W + max 3 (2 + carW f p.W) := by
  let m := Shor.Reference.m2048
  let rl := ReferenceAF.allocateLayout (ofPolicyShaved P) inst m
  let k := j5Run σ p rl
  let L := ReferenceAF.baseSet (ofPolicyShaved P) inst m ∪ regQubitSet k.lay.cat
  obtain ⟨hm, ht, _, hcatL, hc, hd, hwork, hscr, hw2, hs2, _, hx, hr, hcr, hx2, hxw, _, hcard⟩ :=
    SF17pJ.sf_setupCoh P hP σ p hW hmax inst hN
  rw [← Finset.union_assoc, ← Finset.union_assoc] at hc
  have C : ∀ q ∈ rl.x.active.qubits, J5Ctx P σ p rl f q L := fun q h =>
    J5Ctx.mk' hP hσ hf hW (hm q (mem_regQubitSet.mpr h)) ht hcatL hc hd ⟨hw2, hwork⟩ ⟨hs2, hscr⟩
  obtain ⟨_, _, hcat, hcar⟩ := j5Run_lay σ p rl f hσ hf hW .gadget
  have hb : L.card = Shor.Reference.referenceXWidth inst + 8795 + catW f p.W :=
    hcard.trans (congrArg (Shor.Reference.referenceXWidth inst + 8795 + ·) hcat)
  have h3 : step3Peak P.negation rl.scratch.width = 3 := by rw [hneg]; rfl
  have hle : 3 ≤ 2 + carW f p.W := by
    cases f with
    | b3 => exact (hf rfl).elim
    | b2u | b2r => simp only [carW]; omega
  obtain ⟨up, lo⟩ := coherent_walk ch hq hw fits C hx hr hcr ⟨hx2, hxw⟩
  dsimp only
  rw [← hb, max_eq_right hle, ← hcar]
  refine le_antisymm (up.2.trans ?_) lo
  change L.card + max (step3Peak P.negation rl.scratch.width) (2 + k.lay.car.width) ≤ L.card + (2 + k.lay.car.width)
  rw [h3, show k.lay.car.width = carW f p.W from hcar, max_eq_right hle]

end ReferenceRuns
end Hybrid.J5Aqft
