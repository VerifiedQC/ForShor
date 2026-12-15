import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftPeak
import ForShor.ShorVerification.Submission.ShaveJ5Printed
import CoherentHybrid
import ForShor.Extensions.HRSHybrid.ShaveJ5AqftDoc
import ForShor.ShorVerification.Submission.OptIn

/-!
# The J5 + approximate-QFT driver runs and their peaks (lane B, build 20; owner ruling m1, 2026-12-13)

The runs are J5's boards with every multiplication's core the repaired driver core `j5AqftCoreR P ch ctx hw`.
They take the shapes the hybrid uses (`Hybrid.measuredCircuit`, `Hybrid.coherentCircuit`).

* `j5AqftSemiclassical P ch inst m hw` is the measured board on the reference layout (`scCtx`: round `j` multiplies
  by `a ^ 2 ^ (xW − 1 − j)` on the recycled control). It is the run whose loop P-AF21's `J5AqftMeasuredStmt`
  certifies.
* `j5AqftCoherent P ch inst m hq hw` is the coherent board on the AF reference layout (`coCtx`: step `e`, control
  `q`, multiplier `a ^ 2 ^ e`). Its chain is P-AF21's `J5AqftCoherentStmt`.

**The peaks, as upper bounds.**
* `j5AqftSemiclassical_peak_le` and `j5AqftCoherent_peak_le`: every core returns to the base set and peaks no
  higher than J5's (`j5AqftR_peakA`). J5's core walk is `sf_pk_j5Core`.
* **`j5AqftR_runPeak2048 : J5AqftRunPeak2048Stmt P`** (the named composition, m1): at every 2048-bit modulus the
  semiclassical run peaks at most at `8796 + step3Peak` (8,799 at the one-qubit negation) and the coherent one at
  most at `xW + 8795 + step3Peak` (12,893 at `xW = 4095`). These are J5's figures (`j5Semiclassical_peak2048`,
  `j5CoherentPeak2048`).
* `j5AqftSemiclassical_peak2048_le_j5` and `j5AqftCoherent_peak2048_le_j5`: the same bounds, read as "at most J5's
  peak".
-/

namespace Hybrid
namespace J5Aqft

open Shor Shor.Readout Shor.QubitCount ArithmeticAQFT

/-- Every walk peaks at least at the size of its start set. -/
theorem card_le_peak (anc : LowGate → ℕ) :
    ∀ (g : LowGate) (d : Bool) (L : Finset ℕ), L.card ≤ peak anc g d L := by
  intro g
  induction g with
  | id => intro d L; exact le_refl _
  | seq U V ihU ihV =>
    intro d L
    cases d
    · exact le_max_of_le_left (ihV false L)
    · exact le_max_of_le_left (ihU true L)
  | adj U ih => intro d L; exact ih (!d) L
  | zeroExtend r n => intro d L; exact le_max_left _ _
  | signExtend r n => intro d L; exact le_max_left _ _
  | zeroDealloc r n => intro d L; exact le_max_left _ _
  | signDealloc r n => intro d L; exact le_max_left _ _
  | _ => intro d L; exact le_add_right (Finset.card_le_card Finset.subset_union_left)

/-- The coherent chain, forwards: if every step returns to `L` and peaks at most `T` above it, so does the chain. -/
theorem lowSteps_fwd (anc : LowGate → ℕ) (A : ℕ → ℕ → LowGate) (L : Finset ℕ) (T : ℕ)
    (h : ∀ e q, after (A e q) true L = L ∧ peak anc (A e q) true L ≤ L.card + T) :
    ∀ (ctrls : List ℕ) (e : ℕ), after (lowSteps A e ctrls) true L = L ∧
      peak anc (lowSteps A e ctrls) true L ≤ L.card + T
  | [], _ => ⟨rfl, Nat.le_add_right _ _⟩
  | q :: qs, e => by
    obtain ⟨ha, hp⟩ := h e q
    obtain ⟨ra, rp⟩ := lowSteps_fwd anc A L T h qs (e + 1)
    refine ⟨?_, ?_⟩
    · change after (lowSteps A (e + 1) qs) true (after (A e q) true L) = L
      rw [ha, ra]
    · change max (peak anc (A e q) true L) (peak anc (lowSteps A (e + 1) qs) true (after (A e q) true L)) ≤ _
      rw [ha]
      exact max_le hp rp

/-- A driver core from a `MulSpace` live set: back to it, at most J5's core term above it. -/
theorem j5AqftCoreR_le (P : ShorLoweringPolicy) (hP : P.Admissible) (ch : Role → FourierChoice)
    (ctx : ArithmeticContext) (hw : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK ctx.coreGate)
    (L : Finset ℕ) (h : MulSpace ctx.data ctx.work ctx.scratch ctx.flag ctx.ctrl L)
    (fits : ∀ s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister ctx s)) :
    after (j5AqftCoreR P ch ctx hw) true L = L ∧
      peak (scratchFor P.negation) (j5AqftCoreR P ch ctx hw) true L ≤
        L.card + Rec.modMulPeakWithLAF (PhaseProductLowerer.ofPolicyShaved P) AF.zeroWalk
          ctx.data.width ctx.work.width ctx.scratch.width := by
  obtain ⟨ha, hp⟩ := j5AqftR_peakA P hP ch ctx hw L h fits
  obtain ⟨-, pc⟩ := sf_pk_j5Core P hP ctx hw L h
  exact ⟨ha, hp.trans_eq pc⟩

/-! ## The semiclassical run -/

/-- Round `j`'s context on the reference layout (J5's `semiclassicalMultipliers`). -/
def scCtx (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m j : ℕ) : ArithmeticContext :=
  let L := PhaseProductLowerer.ofPolicyShaved P
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  { c := (inst.a ^ (2 ^ (regSize RL.x.active - 1 - j))) % inst.N, N := inst.N,
    ctrl := PhaseProductLowerer.Reference.referenceControl L inst m,
    data := RL.data, work := RL.work, scratch := RL.scratch, flag := RL.flag,
    hworkspace := PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m,
    hstep4 := PhaseProductLowerer.Reference.referenceStep4Workspace L inst m }

/-- The semiclassical board's base set (J5's: the recycled control, data, work, scratch, flag). -/
def scBase (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) : Finset ℕ :=
  let L := PhaseProductLowerer.ofPolicyShaved P
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  orderFindingBaseSetSC (PhaseProductLowerer.Reference.referenceControl L inst m) RL.data RL.work RL.scratch RL.flag

/-- **The semiclassical J5 + driver run.** -/
def j5AqftSemiclassical (P : ShorLoweringPolicy) (ch : Role → FourierChoice) (inst : ShorOrderFindingInstance)
    (m : ℕ) (hw : ∀ j, (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (scCtx P inst m j).coreGate) :
    MLowGate :=
  measuredCircuit (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m).data.active
    (fun j => j5AqftCoreR P ch (scCtx P inst m j) (hw j))
    (PhaseProductLowerer.Reference.referenceControl (PhaseProductLowerer.ofPolicyShaved P) inst m)
    (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m).x.active)

theorem grow_active_mem (e : ExtReg) {q : ℕ} (h : q ∈ e.active.qubits) : q ∈ (e.grow 1).active.qubits := by
  simp only [ExtReg.grow, Reg.append, List.mem_append]
  exact Or.inl h

/-- **The semiclassical run's peak**, at every instance: at most J5's (`|B| + modMulPeakWithLAF`). -/
theorem j5AqftSemiclassical_peak_le (P : ShorLoweringPolicy) (hP : P.Admissible) (ch : Role → FourierChoice)
    (inst : ShorOrderFindingInstance) (m : ℕ)
    (hw : ∀ j, (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (scCtx P inst m j).coreGate)
    (fits : ∀ j s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister (scCtx P inst m j) s)) :
    (j5AqftSemiclassical P ch inst m hw).peakQubitsFor P.negation (scBase P inst m) ≤
      (scBase P inst m).card + Rec.modMulPeakWithLAF (PhaseProductLowerer.ofPolicyShaved P) AF.zeroWalk
        (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m).data.width
        (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m).work.width
        (PhaseProductLowerer.Reference.allocateReferenceLayout (PhaseProductLowerer.ofPolicyShaved P) inst m).scratch.width := by
  set L := PhaseProductLowerer.ofPolicyShaved P
  set B := scBase P inst m
  have hlay := PhaseProductLowerer.Reference.referenceSemiclassicalLayout L inst m
  have hms := Readout.mulSpace_baseSC (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) hlay
  have hc : PhaseProductLowerer.Reference.referenceControl L inst m ∈ B := Readout.mem_baseSC_of (Or.inl rfl)
  have hy : ∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.active.qubits, q ∈ B :=
    fun q h => Readout.mem_baseSC_of (Or.inr (Or.inl (mem_regQubitSet.mpr (grow_active_mem _ h))))
  set R := Rec.modMulPeakWithLAF L AF.zeroWalk
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.width
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.width
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch.width
  let U : ℕ → LowGate := fun j => j5AqftCoreR P ch (scCtx P inst m j) (hw j)
  let e : ℕ → ℕ := fun j => peak (scratchFor P.negation) (U j) true B - B.card
  have hcore : ∀ j, after (U j) true B = B ∧ peak (scratchFor P.negation) (U j) true B ≤ B.card + R :=
    fun j => j5AqftCoreR_le P hP ch (scCtx P inst m j) (hw j) B hms (fits j)
  have hU : ∀ j < regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active,
      MFact P (.unitary (U j)) B B (B.card + e j) := by
    intro j _
    have h0 := card_le_peak (scratchFor P.negation) (U j) true B
    refine ⟨(hcore j).1, ?_⟩
    change peak (scratchFor P.negation) (U j) true B =
      B.card + (peak (scratchFor P.negation) (U j) true B - B.card)
    omega
  have hR := MFact.seq (initY1Low_fact (P := P) hy) (lowRounds_fact (P := P) U e hc _ hU)
  have hsup : (Finset.range (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active)).sup e
      ≤ R := Finset.sup_le fun j _ => by
    have := (hcore j).2
    change peak (scratchFor P.negation) (U j) true B - B.card ≤ R
    omega
  rw [show (j5AqftSemiclassical P ch inst m hw).peakQubitsFor P.negation B = B.card + max 0
    ((Finset.range (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active)).sup e)
    from hR.2]
  omega

/-! ## The coherent run -/

/-- Step `e`'s context on the AF reference layout, control `q` (J5's `modExpApproxStepsValid`). -/
def coCtx (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m e q : ℕ) : ArithmeticContext :=
  let L := PhaseProductLowerer.ofPolicyShaved P
  { c := (inst.a ^ (2 ^ e)) % inst.N, N := inst.N, ctrl := q,
    data := PhaseProductLowerer.ReferenceAF.data L inst m, work := PhaseProductLowerer.ReferenceAF.work L inst m,
    scratch := PhaseProductLowerer.ReferenceAF.scratch L inst m, flag := PhaseProductLowerer.ReferenceAF.flag L inst m,
    hworkspace := (PhaseProductLowerer.ReferenceAF.layoutOK L inst m).modMul,
    hstep4 := (PhaseProductLowerer.ReferenceAF.layoutOK L inst m).step4Workspace }

/-- **The coherent J5 + driver run.** -/
def j5AqftCoherent (P : ShorLoweringPolicy) (ch : Role → FourierChoice) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hq : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK
      (IQFT (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst m)))
    (hw : ∀ e q, q ∈ (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst m).active.qubits →
      (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (coCtx P inst m e q).coreGate) : LowGate :=
  coherentCircuit (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst m).active
    (PhaseProductLowerer.ReferenceAF.data (PhaseProductLowerer.ofPolicyShaved P) inst m).active
    (fun e q => if h : q ∈ (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst m).active.qubits then j5AqftCoreR P ch (coCtx P inst m e q) (hw e q h) else .id)
    ((PhaseProductLowerer.ofPolicyShaved P).lowerGate
      (IQFT (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst m)) hq)

/-- **The coherent run's peak**, at every instance: at most J5's (`|B| + max (modMulPeakWithLAF) (qftPeak)`). -/
theorem j5AqftCoherent_peak_le (P : ShorLoweringPolicy) (hP : P.Admissible) (ch : Role → FourierChoice)
    (inst : ShorOrderFindingInstance) (m : ℕ)
    (hq : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK
      (IQFT (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst m)))
    (hw : ∀ e q, q ∈ (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst m).active.qubits →
      (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (coCtx P inst m e q).coreGate)
    (fits : ∀ e q s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister (coCtx P inst m e q) s)) :
    (j5AqftCoherent P ch inst m hq hw).peakQubitsFor P.negation
        (PhaseProductLowerer.ReferenceAF.baseSet (PhaseProductLowerer.ofPolicyShaved P) inst m) ≤
      (PhaseProductLowerer.ReferenceAF.baseSet (PhaseProductLowerer.ofPolicyShaved P) inst m).card +
        max (Rec.modMulPeakWithLAF (PhaseProductLowerer.ofPolicyShaved P) AF.zeroWalk
          (PhaseProductLowerer.ReferenceAF.data (PhaseProductLowerer.ofPolicyShaved P) inst m).width
          (PhaseProductLowerer.ReferenceAF.work (PhaseProductLowerer.ofPolicyShaved P) inst m).width
          (PhaseProductLowerer.ReferenceAF.scratch (PhaseProductLowerer.ofPolicyShaved P) inst m).width)
        (Rec.qftPeakOf AF.zeroWalk (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst m).width) := by
  set L := PhaseProductLowerer.ofPolicyShaved P
  set x := PhaseProductLowerer.ReferenceAF.x L inst m
  set y := PhaseProductLowerer.ReferenceAF.data L inst m
  set B := PhaseProductLowerer.ReferenceAF.baseSet L inst m
  have hmod := (PhaseProductLowerer.ReferenceAF.layoutOK L inst m).modMul
  have hs4 := (PhaseProductLowerer.ReferenceAF.layoutOK L inst m).step4Workspace
  have hlay := PhaseProductLowerer.ReferenceAF.orderFindingSpaceLayout L inst m
  have hxL : regQubitSet x.active ⊆ B := fun q h => mem_base_of (Or.inl h)
  have hres := base_x_reserve hmod hs4 hlay
  set R := Rec.modMulPeakWithLAF L AF.zeroWalk y.width (PhaseProductLowerer.ReferenceAF.work L inst m).width
    (PhaseProductLowerer.ReferenceAF.scratch L inst m).width
  let A : ℕ → ℕ → LowGate := fun e q =>
    if h : q ∈ x.active.qubits then j5AqftCoreR P ch (coCtx P inst m e q) (hw e q h) else .id
  -- the chain: every step from the base set, its control an exponent qubit
  have hsteps : ∀ (qs : List ℕ) (e : ℕ), (∀ q ∈ qs, q ∈ regQubitSet x.active) →
      after (lowSteps A e qs) true B = B ∧ peak (scratchFor P.negation) (lowSteps A e qs) true B ≤ B.card + R := by
    intro qs
    induction qs with
    | nil => intro e _; exact ⟨rfl, Nat.le_add_right _ _⟩
    | cons q qs ih =>
      intro e hq'
      have hqx : q ∈ x.active.qubits := mem_regQubitSet.mp (hq' q List.mem_cons_self)
      have hA : A e q = j5AqftCoreR P ch (coCtx P inst m e q) (hw e q hqx) := dite_eq_left hqx
      obtain ⟨ha, hp⟩ := j5AqftCoreR_le P hP ch (coCtx P inst m e q) (hw e q hqx) B
        (mulSpace_base hmod hs4 hlay (hq' q List.mem_cons_self)) (fits e q)
      rw [← hA] at ha hp
      obtain ⟨ra, rp⟩ := ih (e + 1) (fun q' h => hq' q' (List.mem_cons_of_mem _ h))
      refine ⟨?_, ?_⟩
      · change after (lowSteps A (e + 1) qs) true (after (A e q) true B) = B
        rw [show after (A e q) true B = B from ha, ra]
      · change max (peak (scratchFor P.negation) (A e q) true B)
          (peak (scratchFor P.negation) (lowSteps A (e + 1) qs) true (after (A e q) true B)) ≤ _
        rw [show after (A e q) true B = B from ha]
        exact max_le hp rp
  obtain ⟨sa, sp⟩ := hsteps x.active.qubits 0 (fun q h => mem_regQubitSet.mpr h)
  have fH0 : WalkFact (scratchFor P.negation) B (hRegLow x.active) 0 :=
    retainedHadamards_fact P.negation (L := B) fun q hq => hxL (mem_regQubitSet.mpr hq)
  have fH := fH0 true
  have fI : WalkFact (scratchFor P.negation) B (initY1Low y.active) 0 := by
    have hy : ∀ q ∈ y.active.qubits, q ∈ B := fun q h =>
      mem_base_of (Or.inr (Or.inl (mem_regQubitSet.mpr (grow_active_mem _ h))))
    unfold initY1Low
    split
    · exact WalkFact.id
    · next q rest heq => exact WalkFact.X P.negation (hy q (by rw [heq]; exact List.mem_cons_self))
  have fQ := (lowerIQFT_walk hP (PhaseProductLowerer.ofPolicyShavedFacts P) hq hxL hres) true
  have fI' := fI true
  change max (peak (scratchFor P.negation) (hRegLow x.active) true B)
    (max (peak (scratchFor P.negation) (initY1Low y.active) true (after (hRegLow x.active) true B))
      (max (peak (scratchFor P.negation) (lowSteps A 0 x.active.qubits) true
          (after (initY1Low y.active) true (after (hRegLow x.active) true B)))
        (peak (scratchFor P.negation) (L.lowerGate (IQFT x) hq) true
          (after (lowSteps A 0 x.active.qubits) true
            (after (initY1Low y.active) true (after (hRegLow x.active) true B)))))) ≤ _
  have fQ' : peak (scratchFor P.negation) (L.lowerGate (IQFT x) hq) true B =
      B.card + Rec.qftPeakOf AF.zeroWalk x.width := fQ.2.1
  rw [fH.1, fI'.1, sa, fH.2.1, fI'.2.1, fQ']
  refine max_le (by omega) (max_le (by omega) (max_le (sp.trans ?_) ?_))
  · exact Nat.add_le_add_left (le_max_left _ _) _
  · exact Nat.add_le_add_left (le_max_right _ _) _

/-! ## At 2048 (owner ruling m1: the named composition) -/

/-- **Statement (the J5 + driver runs' peaks at 2048).** At every 2048-bit modulus, for every role choice that fits:
the semiclassical run peaks at most at J5's `8796 + step3Peak` (8,799 at the one-qubit negation), the coherent one at
most at J5's `xW + 8795 + step3Peak` (12,893 at `xW = 4095`, the one-qubit negation). -/
def J5AqftRunPeak2048Stmt (P : ShorLoweringPolicy) : Prop :=
  P.Admissible → ∀ (ch : Role → FourierChoice) (inst : ShorOrderFindingInstance), Is2048Bit inst.N →
    (∀ (hw : ∀ j, (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (scCtx P inst Reference.m2048 j).coreGate),
      (∀ j s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister (scCtx P inst Reference.m2048 j) s)) →
      (j5AqftSemiclassical P ch inst Reference.m2048 hw).peakQubitsFor P.negation (scBase P inst Reference.m2048) ≤
        8796 + step3Peak P.negation 4398) ∧
    (∀ (hq : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK
        (IQFT (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst Reference.m2048)))
      (hw : ∀ e q, q ∈ (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst Reference.m2048).active.qubits →
      (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (coCtx P inst Reference.m2048 e q).coreGate),
      (∀ e q s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P)
        (siteRegister (coCtx P inst Reference.m2048 e q) s)) →
      (j5AqftCoherent P ch inst Reference.m2048 hq hw).peakQubitsFor P.negation
          (PhaseProductLowerer.ReferenceAF.baseSet (PhaseProductLowerer.ofPolicyShaved P) inst Reference.m2048) ≤
        Reference.referenceXWidth inst + 8795 + step3Peak P.negation 4398)

/-- **The J5 + driver runs' peaks at 2048** (owner ruling m1: "Lean-certified upper bound: Q ≤ X"). -/
theorem j5AqftR_runPeak2048 (P : ShorLoweringPolicy) : J5AqftRunPeak2048Stmt P := by
  intro hP ch inst hN
  obtain ⟨hd, hwk, hs, -⟩ := reference_widths_2048 hN
  set L := PhaseProductLowerer.ofPolicyShaved P
  have h3 : ∀ a b, Rec.modMulPeakWithLAF L AF.zeroWalk a b 4398 = step3Peak P.negation 4398 := fun a b =>
    PhaseProductLowerer.ReferenceAF.modMulPeakWithLAF_zeroWalk L a b 4398
  have h33 := PhaseProductLowerer.ReferenceAF.three_le_step3Peak P.negation 4398
  refine ⟨fun hw fits => ?_, fun hq hw fits => ?_⟩
  · have h := j5AqftSemiclassical_peak_le P hP ch inst Reference.m2048 hw fits
    have hcard := Readout.orderFindingBaseSetSC_card
      (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst Reference.m2048)
      (PhaseProductLowerer.Reference.referenceStep4Workspace L inst Reference.m2048)
      (PhaseProductLowerer.Reference.referenceSemiclassicalLayout L inst Reference.m2048)
    have hdw : (PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048).data.width = 2048 :=
      (PhaseProductLowerer.Reference.allocateReferenceLayout_data_width L inst Reference.m2048).trans hd
    have hww : (PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048).work.width = 2347 :=
      (PhaseProductLowerer.Reference.allocateReferenceLayout_work_width L inst Reference.m2048).trans hwk
    have hsw : (PhaseProductLowerer.Reference.allocateReferenceLayout L inst Reference.m2048).scratch.width = 4398 :=
      (PhaseProductLowerer.Reference.allocateReferenceLayout_scratch_width L inst Reference.m2048).trans hs
    rw [hsw, h3] at h
    have hc : (scBase P inst Reference.m2048).card = 1 + (2048 + 1) + 2347 + 4398 + 1 := by
      unfold scBase; rw [hcard, hdw, hww, hsw]
    rw [hc] at h
    omega
  · have h := j5AqftCoherent_peak_le P hP ch inst Reference.m2048 hq hw fits
    have hcard := base_card (PhaseProductLowerer.ReferenceAF.layoutOK L inst Reference.m2048).modMul
      (PhaseProductLowerer.ReferenceAF.layoutOK L inst Reference.m2048).step4Workspace
      (PhaseProductLowerer.ReferenceAF.orderFindingSpaceLayout L inst Reference.m2048)
    have hqft := PhaseProductLowerer.ReferenceAF.qftPeakOf_zeroWalk_le
      (PhaseProductLowerer.ReferenceAF.x L inst Reference.m2048).width
    have hxw := PhaseProductLowerer.ReferenceAF.x_width L inst Reference.m2048
    have hdw := (PhaseProductLowerer.ReferenceAF.data_width L inst Reference.m2048).trans hd
    have hww := (PhaseProductLowerer.ReferenceAF.work_width L inst Reference.m2048).trans hwk
    have hsw := (PhaseProductLowerer.ReferenceAF.scratch_width L inst Reference.m2048).trans hs
    rw [hsw, h3, max_eq_left (hqft.trans (by omega))] at h
    have hc : (PhaseProductLowerer.ReferenceAF.baseSet L inst Reference.m2048).card =
        Reference.referenceXWidth inst + (2048 + 1) + 2347 + 4398 + 1 := by
      unfold PhaseProductLowerer.ReferenceAF.baseSet; rw [hcard, hxw, hdw, hww, hsw]
    rw [hc] at h
    omega

/-- The semiclassical bound read against J5's printed semiclassical circuit: at most its peak. -/
theorem j5AqftSemiclassical_peak2048_le_j5 (P : ShorLoweringPolicy) (hP : P.Admissible) (ch : Role → FourierChoice)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (hw : ∀ j, (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (scCtx P inst Reference.m2048 j).coreGate)
    (fits : ∀ j s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P)
      (siteRegister (scCtx P inst Reference.m2048 j) s)) :
    (j5AqftSemiclassical P ch inst Reference.m2048 hw).peakQubitsFor P.negation (scBase P inst Reference.m2048) ≤
      (PhaseProductLowerer.ReferenceAF.j5Semiclassical P inst Reference.m2048).peakQubitsFor P.negation
        (scBase P inst Reference.m2048) := by
  have h := (j5AqftR_runPeak2048 P hP ch inst hN).1 hw fits
  have e := PhaseProductLowerer.ReferenceAF.j5Semiclassical_peak2048 P hP inst hN
  change _ = 8796 + step3Peak P.negation 4398 at e
  exact h.trans (le_of_eq e.symm)

/-- The coherent bound read against J5's printed coherent circuit: at most its peak. -/
theorem j5AqftCoherent_peak2048_le_j5 (P : ShorLoweringPolicy) (hP : P.Admissible) (ch : Role → FourierChoice)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N)
    (h : PhaseProductLowerer.ReferenceAF.Ready (PhaseProductLowerer.ofPolicyShaved P) 1 inst Reference.m2048)
    (hq : (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK
      (IQFT (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst Reference.m2048)))
    (hw : ∀ e q, q ∈ (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst Reference.m2048).active.qubits →
      (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (coCtx P inst Reference.m2048 e q).coreGate)
    (fits : ∀ e q s, (ch (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P)
      (siteRegister (coCtx P inst Reference.m2048 e q) s)) :
    (j5AqftCoherent P ch inst Reference.m2048 hq hw).peakQubitsFor P.negation
        (PhaseProductLowerer.ReferenceAF.baseSet (PhaseProductLowerer.ofPolicyShaved P) inst Reference.m2048) ≤
      (PhaseProductLowerer.ReferenceAF.circuitOf h).peakQubitsFor P.negation
        (PhaseProductLowerer.ReferenceAF.baseSet (PhaseProductLowerer.ofPolicyShaved P) inst Reference.m2048) := by
  have hb := (j5AqftR_runPeak2048 P hP ch inst hN).2 hq hw fits
  have e := PhaseProductLowerer.ReferenceAF.j5CoherentPeak2048 P hP inst hN h
  change _ = Reference.referenceXWidth inst + 8795 + step3Peak P.negation 4398 at e
  exact hb.trans (le_of_eq e.symm)

/-! ## The premises discharged (build 20, supplemental)

`J5AqftRunPeak2048Stmt` asks for the cores' lowering workspaces and the role choices' `Fits` as hypotheses. Here they
are proved at the board's own contexts:
* the semiclassical cores' workspaces (`scCtx_wsOK`): from the reference order-finding gate's
  (`Reference.reference_gateWorkspaceOK`), as `semiclassical_hyps_of_coherent` does. A core's workspace does not
  depend on its multiplier;
* the coherent cores' and the exponent IQFT's workspaces (`coCtx_wsOK`, `coIqft_wsOK`): from the AF reference gate's
  (`gateWorkspaceOK_orderFindingApprox_of_static`, as `AF7bC.ready`);
* every role choice with a positive parameter fits at every site (`fits_of_param`). `arithmeticCT` needs the site
  register's QFT reserve (`tableReserveOK_shaved`), which the core's workspace gives (`core_qftReserveOK`).
So `j5AqftR_runPeak2048_menu` has no workspace or fit premise: a driver whose roles pass `R:aqft-parameter`
(`params_of_aqftParameter`). `j5AqftR_runPeak2048_oneQubit` is it at the one-qubit negation: semiclassical ≤ 8,799;
coherent ≤ 12,893 when the exponent register is 4,095 wide. -/

/-- A core's workspace gives each of its sites' QFT reserve (the site registers: work, the data carry, the scratch). -/
theorem core_qftReserveOK (L : PhaseProductLowerer) (ctx : ArithmeticContext) (hw : L.GateWorkspaceOK ctx.coreGate)
    (s : Site) : L.QFTReserveOK (siteRegister ctx s) := by
  have hw' : L.GateWorkspaceOK ((corePlan ctx).erase ctx) := hw
  cases s
  all_goals first
    | exact hw'.1.2.2
    | exact hw'.2.1.1
    | exact hw'.2.2.2.1.1.1

/-- forshor_aqft's `ParameterOK` of a driver choice whose parameter is positive. -/
theorem toFourier_parameterOK (c : AqftChoice) (h : c.parameterOK = true) :
    (AFSym.Driver.toFourier c).ParameterOK := by
  cases c <;> simp_all [AqftChoice.parameterOK, AFSym.Driver.toFourier, FourierChoice.ParameterOK, PositiveParameter] <;>
    omega

/-- The driver's three roles have positive parameters. -/
def ParamsOK (a : AqftDriver) : Prop :=
  a.work.parameterOK = true ∧ a.dataCarry.parameterOK = true ∧ a.scratch.parameterOK = true

/-- `R:aqft-parameter` (the menu rule `aqft_parameter`) is `ParamsOK`. -/
theorem params_of_aqftParameter (a : AqftDriver) (h : Shor.OptIn.aqftParameter (some a) = true) : ParamsOK a := by
  -- a driver with a non-exact role is its own canonical form
  have hcanon : (a.work.isExact && a.dataCarry.isExact && a.scratch.isExact) = false →
      Shor.AqftDriver.canon (some a) = some a := by
    intro hne
    obtain ⟨w, d, sc⟩ := a
    show (if (({ work := w, dataCarry := d, scratch := sc } : AqftDriver) == ({} : AqftDriver)) = true then none
      else some ({ work := w, dataCarry := d, scratch := sc } : AqftDriver)) = _
    rw [ite_eq_right]
    intro hc
    cases w <;> cases d <;> cases sc <;> simp_all [AqftChoice.isExact] <;> exact Bool.false_ne_true hc
  have hall : (a.work.isExact && a.dataCarry.isExact && a.scratch.isExact) = false →
      ∀ p ∈ a.roles.filter (fun x => !x.2.isExact), p.2.parameterOK = true := by
    intro hne p hp
    have h' := h
    unfold Shor.OptIn.aqftParameter Shor.OptIn.aqftRoles at h'
    rw [hcanon hne] at h'
    exact List.all_eq_true.mp h' p hp
  have one : ∀ (nm : String) (c : AqftChoice), (nm, c) ∈ a.roles →
      (a.work.isExact && a.dataCarry.isExact && a.scratch.isExact) = false ∨ c.isExact = true →
      c.parameterOK = true := by
    intro nm c hmem hor
    cases hc : c.isExact
    · rcases hor with hne | hx
      · exact hall hne (nm, c) (List.mem_filter.mpr ⟨hmem, by simp [hc]⟩)
      · simp [hc] at hx
    · cases c <;> simp_all [AqftChoice.isExact, AqftChoice.parameterOK]
  have cover : ∀ c : AqftChoice, c = a.work ∨ c = a.dataCarry ∨ c = a.scratch →
      (a.work.isExact && a.dataCarry.isExact && a.scratch.isExact) = false ∨ c.isExact = true := by
    intro c hc
    cases hx : c.isExact
    · left; rcases hc with rfl | rfl | rfl <;> simp [hx]
    · right; rfl
  refine ⟨one "work" _ (by simp [AqftDriver.roles]) (cover _ (Or.inl rfl)),
    one "dataCarry" _ (by simp [AqftDriver.roles]) (cover _ (Or.inr (Or.inl rfl))),
    one "scratch" _ (by simp [AqftDriver.roles]) (cover _ (Or.inr (Or.inr rfl)))⟩

/-- **Every role choice with a positive parameter fits** at every site whose register has its QFT reserve (every
site of a core whose workspace exists: `core_qftReserveOK`). -/
theorem fits_of_param (P : ShorLoweringPolicy) (a : AqftDriver) (ha : ParamsOK a) (ctx : ArithmeticContext)
    (hres : ∀ s, (PhaseProductLowerer.ofPolicyShaved P).QFTReserveOK (siteRegister ctx s)) (s : Site) :
    (AFSym.Driver.roleChoice a (siteRole s)).Fits (PhaseProductLowerer.ofPolicyShaved P) (siteRegister ctx s) := by
  have hp : (AFSym.Driver.roleChoice a (siteRole s)).ParameterOK := by
    cases siteRole s
    · exact toFourier_parameterOK _ ha.1
    · exact toFourier_parameterOK _ ha.2.1
    · exact toFourier_parameterOK _ ha.2.2
  refine ⟨hp, ?_⟩
  cases h : AFSym.Driver.roleChoice a (siteRole s) with
  | arithmeticCT t =>
    exact (tableReserveOK_shaved P t _).mpr (hres s)
  | _ => trivial

/-- The semiclassical cores' workspaces (every round: a core's workspace does not depend on its multiplier). -/
theorem scCtx_wsOK (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) (j : ℕ) :
    (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (scCtx P inst m j).coreGate := by
  have h3 := (PhaseProductLowerer.Reference.reference_gateWorkspaceOK (PhaseProductLowerer.ofPolicyShaved P) inst m).2.2.1
  unfold modExpApproxValid at h3
  rw [PhaseProductLowerer.Reference.referenceX_qubits_eq] at h3
  exact h3.1

/-- The AF reference order-finding gate's workspace (`AF7bC.ready`'s argument). -/
theorem af_orderFinding_wsOK (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) :
    (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK
      (orderFindingApprox inst.a inst.N (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst m)
        (PhaseProductLowerer.ReferenceAF.data (PhaseProductLowerer.ofPolicyShaved P) inst m)
        (PhaseProductLowerer.ReferenceAF.work (PhaseProductLowerer.ofPolicyShaved P) inst m)
        (PhaseProductLowerer.ReferenceAF.scratch (PhaseProductLowerer.ofPolicyShaved P) inst m)
        (PhaseProductLowerer.ReferenceAF.flag (PhaseProductLowerer.ofPolicyShaved P) inst m)
        (PhaseProductLowerer.ReferenceAF.layoutOK (PhaseProductLowerer.ofPolicyShaved P) inst m).modMul
        (PhaseProductLowerer.ReferenceAF.layoutOK (PhaseProductLowerer.ofPolicyShaved P) inst m).step4Workspace) := by
  have hneed : ∀ wx wz, (PhaseProductLowerer.ofPolicyShaved P).need wx wz = (0, 0) := fun _ _ => rfl
  have hlayout :
      ModExpLayout (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst m).active
        (PhaseProductLowerer.ReferenceAF.data (PhaseProductLowerer.ofPolicyShaved P) inst m)
        (PhaseProductLowerer.ReferenceAF.work (PhaseProductLowerer.ofPolicyShaved P) inst m)
        (PhaseProductLowerer.ReferenceAF.flag (PhaseProductLowerer.ofPolicyShaved P) inst m) :=
    modExpLayout_of_disjoint
      (PhaseProductLowerer.ReferenceAF.x_data_disjoint _ inst m)
      (PhaseProductLowerer.ReferenceAF.data_work_disjoint _ inst m)
      (PhaseProductLowerer.ReferenceAF.flag_outside_data _ inst m)
      (PhaseProductLowerer.ReferenceAF.flag_outside_work _ inst m)
      (PhaseProductLowerer.ReferenceAF.controls_outside_work _ inst m)
      (PhaseProductLowerer.ReferenceAF.flag_outside_controls _ inst m)
  exact PhaseProductLowerer.gateWorkspaceOK_orderFindingApprox_of_static _ inst.a inst.N _ _ _ _ _ _ _ hlayout
    (PhaseProductLowerer.ReferenceAF.shorWorkspaceLargeEnough _ inst m hneed)

/-- The coherent exponent IQFT's workspace. -/
theorem coIqft_wsOK (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) :
    (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK
      (IQFT (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst m)) :=
  (af_orderFinding_wsOK P inst m).2.2.2

theorem steps_wsOK (L : PhaseProductLowerer) (a N : ℕ) (data work scratch : ExtReg) (flag : ℕ)
    (hw : ModMulCircuitWorkspaceOK data work) (hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) :
    ∀ (qs : List ℕ) (e : ℕ), L.GateWorkspaceOK (modExpApproxStepsValid a N data work scratch flag hw hs4 e qs) →
      ∀ c q, q ∈ qs → L.GateWorkspaceOK (CmodMulInPlaceCore c N q data work scratch flag hw hs4)
  | [], _, _, _, _, hq => absurd hq (List.not_mem_nil)
  | q0 :: qs, e, h, c, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact h.1
    · exact steps_wsOK L a N data work scratch flag hw hs4 qs (e + 1) h.2 c q hq'

/-- The coherent cores' workspaces (every step, every exponent qubit). -/
theorem coCtx_wsOK (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (m : ℕ) (e q : ℕ)
    (hq : q ∈ (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst m).active.qubits) :
    (PhaseProductLowerer.ofPolicyShaved P).GateWorkspaceOK (coCtx P inst m e q).coreGate :=
  steps_wsOK _ _ _ _ _ _ _ _ _ _ 0 (af_orderFinding_wsOK P inst m).2.2.1 _ q hq

/-- **The J5 + driver runs' peaks at 2048, from the menu's conditions only** (the board's own contexts and
workspaces; a driver whose roles have positive parameters, `R:aqft-parameter`). -/
theorem j5AqftR_runPeak2048_menu (P : ShorLoweringPolicy) (hP : P.Admissible) (a : AqftDriver) (ha : ParamsOK a)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    (j5AqftSemiclassical P (AFSym.Driver.roleChoice a) inst Reference.m2048 (scCtx_wsOK P inst _)).peakQubitsFor
        P.negation (scBase P inst Reference.m2048) ≤ 8796 + step3Peak P.negation 4398 ∧
    (j5AqftCoherent P (AFSym.Driver.roleChoice a) inst Reference.m2048 (coIqft_wsOK P inst _)
        (coCtx_wsOK P inst _)).peakQubitsFor P.negation
        (PhaseProductLowerer.ReferenceAF.baseSet (PhaseProductLowerer.ofPolicyShaved P) inst Reference.m2048) ≤
      Reference.referenceXWidth inst + 8795 + step3Peak P.negation 4398 := by
  obtain ⟨hs, hc⟩ := j5AqftR_runPeak2048 P hP (AFSym.Driver.roleChoice a) inst hN
  -- the site registers (work, data carry, scratch) do not depend on the control: every step's fit is read at the
  -- first exponent qubit's core
  have hx : 0 < (PhaseProductLowerer.ReferenceAF.x (PhaseProductLowerer.ofPolicyShaved P) inst
      Reference.m2048).active.qubits.length := by
    have h1 := PhaseProductLowerer.ReferenceAF.x_width (PhaseProductLowerer.ofPolicyShaved P) inst Reference.m2048
    have h2 := (reference_widths_2048 hN).2.2.2
    change regSize _ = _ at h1
    unfold regSize Reg.width at h1
    omega
  have hq0 := List.getElem_mem hx
  refine ⟨hs _ fun j s => fits_of_param P a ha _ (core_qftReserveOK _ _ (scCtx_wsOK P inst _ j)) s,
    hc _ _ fun e q s => fits_of_param P a ha (coCtx P inst Reference.m2048 e q) (fun s' => ?_) s⟩
  exact core_qftReserveOK _ (coCtx P inst Reference.m2048 e _) (coCtx_wsOK P inst _ e _ hq0) s'

/-- **The certified figures** (the one-qubit negation): the semiclassical run peaks at most at 8,799; the coherent run
at most at 12,893 when the exponent register is 4,095 wide (12,894 at 4,096). -/
theorem j5AqftR_runPeak2048_oneQubit (P : ShorLoweringPolicy) (hP : P.Admissible) (hneg : P.negation = .oneQubit)
    (a : AqftDriver) (ha : ParamsOK a) (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) :
    (j5AqftSemiclassical P (AFSym.Driver.roleChoice a) inst Reference.m2048 (scCtx_wsOK P inst _)).peakQubitsFor
        P.negation (scBase P inst Reference.m2048) ≤ 8799 ∧
    (Reference.referenceXWidth inst = 4095 →
      (j5AqftCoherent P (AFSym.Driver.roleChoice a) inst Reference.m2048 (coIqft_wsOK P inst _)
          (coCtx_wsOK P inst _)).peakQubitsFor P.negation
          (PhaseProductLowerer.ReferenceAF.baseSet (PhaseProductLowerer.ofPolicyShaved P) inst Reference.m2048) ≤
        12893) := by
  obtain ⟨hs, hc⟩ := j5AqftR_runPeak2048_menu P hP a ha inst hN
  have h3 : step3Peak P.negation 4398 = 3 := by rw [hneg]; rfl
  rw [h3] at hs hc
  exact ⟨hs, fun hx => by rw [hx] at hc; exact hc⟩

end J5Aqft
end Hybrid
