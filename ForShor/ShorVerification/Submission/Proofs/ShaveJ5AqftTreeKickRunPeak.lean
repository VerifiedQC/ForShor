import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickWalk
import ForShor.ShorVerification.Submission.ShaveKickTreeCert
import CoherentHybrid

/-!
# Full tree J5 kick + driver walks

Tree port of D4's full-run walk. The base sets include the resident catalyst. The measured circuit reuses one
control, whereas the coherent circuit finishes with the tree's kicked IQFT.
The `J5Ctx` inputs are the interface to layout and scope eligibility.
-/

set_option autoImplicit false

namespace Hybrid.J5Aqft

open Shor Shor.Readout Shor.QubitCount ArithmeticAQFT ArithmeticAQFT.Submission PhaseProductLowerer
open Shor.AF.KickBoards Shor.AF.KickForm Shor.AF.KickLower Shor.AF.SF17p
open Shor.AF.Quotient.PQ5 (sf_roundsAux hmidT)
open TreeKickWalk

variable (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
  (inst : ShorOrderFindingInstance) (m : ℕ)

/-! ## Measured board -/

namespace TreeKickWalk

abbrev scLayout := PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m

abbrev scControl := PhaseProductLowerer.Reference.referenceControl (ofTreeShaved P t) inst m

def scLive : Finset ℕ :=
  let rl := scLayout P t inst m
  orderFindingBaseSetSC (scControl P t inst m) rl.data rl.work rl.scratch rl.flag ∪
    regQubitSet (j5TreeSemiclassicalRun P t σ p inst m).lay.cat

def scContext (j : ℕ) : ArithmeticContext :=
  let rounds := regSize (scLayout P t inst m).x.active
  Shor.IR.HRSHybrid.refContextL (ofTreeShaved P t) inst m
    (inst.a ^ (2 ^ (rounds - 1 - j)) % inst.N) (scControl P t inst m)

abbrev scWorkspace : Prop := ∀ j, (ofTreeShaved P t).GateWorkspaceOK (scContext P t inst m j).coreGate

end TreeKickWalk

/-- Initialize the data and use the recycled control in descending-power order. -/
def j5AqftTreeSemiclassicalK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    (ch : Role → FourierChoice) (inst : ShorOrderFindingInstance) (m : ℕ) (hw : scWorkspace P t inst m) : MLowGate :=
  let rl := scLayout P t inst m
  let k := j5TreeSemiclassicalRun P t σ p inst m
  measuredCircuit rl.data.active
    (fun j => j5AqftTreeCoreRK P t k (j5Classifier rl) ch (scContext P t inst m j) (hw j))
    (scControl P t inst m) (regSize rl.x.active)

namespace TreeKickWalk

private theorem measured_walk {L : Finset ℕ} {c : ℕ} {y : Reg} (U : ℕ → LowGate) (r e : ℕ)
    (hy : ∀ q ∈ y.qubits, q ∈ L) (hc : c ∈ L)
    (hU : ∀ j, kW P.negation (U j) L L (L.card + e)) :
    (measuredCircuit y U c r).after L = L ∧
      (measuredCircuit y U c r).peakQubitsFor P.negation L ≤ L.card + e := by
  have hr : lowRounds U c r = sf_roundsAux (.H c) U c .id r := by
    induction r with
    | zero => rfl
    | succ n ih => rw [lowRounds_succ, sf_roundsAux, ih]; rfl
  have hi := initY1Low_fact (P := P) hy
  unfold measuredCircuit
  rw [hr]
  exact kW_rounds P.negation (initY1Low y) .id (.H c) U c L e r hc rfl rfl ⟨hi.1, hi.2.le⟩ hU

section Measured

variable {P t σ p inst m} {f : Form} {L : Finset ℕ}
  (ch : Role → FourierChoice) (hw : scWorkspace P t inst m)
  (fits : ∀ j s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (scContext P t inst m j) s))
  (C : J5Ctx P σ p (scLayout P t inst m) f (scControl P t inst m) L)

include C fits

set_option maxRecDepth 8192 in
/-- Role-sensitive bound for the actual measured loop, including preparation and resets. -/
theorem semiclassical_walk :
    let k := j5TreeSemiclassicalRun P t σ p inst m
    let g := j5AqftTreeSemiclassicalK P t σ p ch inst m hw
    g.after L = L ∧ g.peakQubitsFor P.negation L ≤
      L.card + coreExtra P t k.lay.car.width ch (scContext P t inst m 0) := by
  unfold j5AqftTreeSemiclassicalK
  apply measured_walk P _ _ _ (fun _ h => C.mul.data_active_live (mem_regQubitSet.mpr h)) C.mul.ctrl_mem
  intro j
  exact core_walk (x := (scLayout P t inst m).x) (ctx := scContext P t inst m j) C ch (fits j) (hw j)

theorem measured_peak_le :
    let k := j5TreeSemiclassicalRun P t σ p inst m
    let g := j5AqftTreeSemiclassicalK P t σ p ch inst m hw
    g.after L = L ∧ g.peakQubitsFor P.negation L ≤ L.card +
      max (step3Peak P.negation (scLayout P t inst m).scratch.width) (2 + k.lay.car.width) := by
  obtain ⟨ha, hp⟩ := semiclassical_walk ch hw fits C
  exact ⟨ha, hp.trans (Nat.add_le_add_left (coreExtra_le _ _ _ _ _) _)⟩

theorem measured_peak_all_approx (hne : ∀ r, ch r ≠ .exact) :
    let k := j5TreeSemiclassicalRun P t σ p inst m
    (j5AqftTreeSemiclassicalK P t σ p ch inst m hw).peakQubitsFor P.negation L ≤
      L.card + max (step3Peak P.negation (scLayout P t inst m).scratch.width) k.lay.car.width := by
  have hp := (semiclassical_walk ch hw fits C).2
  rw [coreExtra_all_approx _ _ _ _ _ hne] at hp
  exact hp

set_option maxRecDepth 8192 in
/-- An exact data-carry role attains the bound in every round. The reference loop is nonempty. -/
theorem measured_peak_exact_data (he : ch .dataCarry = .exact) :
    let k := j5TreeSemiclassicalRun P t σ p inst m
    (j5AqftTreeSemiclassicalK P t σ p ch inst m hw).peakQubitsFor P.negation L = L.card +
      max (step3Peak P.negation (scLayout P t inst m).scratch.width) (2 + k.lay.car.width) := by
  let rl := scLayout P t inst m
  let k := j5TreeSemiclassicalRun P t σ p inst m
  let U := fun j => j5AqftTreeCoreRK P t k (j5Classifier rl) ch (scContext P t inst m j) (hw j)
  let e := max (step3Peak P.negation rl.scratch.width) (2 + k.lay.car.width)
  have hd : 2 ≤ (rl.data.grow 1).width := by
    have hcap : rl.data.CanGrow 1 := le_trans (by decide : 1 ≤ 2) (scContext P t inst m 0).hworkspace.1
    rw [ExtReg.width_grow _ _ hcap]
    have hd0 : 2 ≤ regSize rl.data.active := by
      rw [PhaseProductLowerer.Reference.allocateReferenceLayout_data_width]
      exact Readout.referenceDataWidth_ge_two inst
    exact hd0.trans (Nat.le_add_right _ _)
  have hU : ∀ j < regSize rl.x.active, MFact P (.unitary (U j)) L L (L.card + e) := by
    intro j _
    exact ⟨(core_walk (x := rl.x) (ctx := scContext P t inst m j) C ch (fits j) (hw j)).1,
      core_peak_exact_data (x := rl.x) (ctx := scContext P t inst m j) C ch (fits j) (hw j) he hd⟩
  have h := (measuredCircuit_fact rl.data.active U
    (fun _ h => C.mul.data_active_live (mem_regQubitSet.mpr h)) C.mul.ctrl_mem _ hU).2
  rw [ite_eq_right (PhaseProductLowerer.Reference.referenceX_pos (ofTreeShaved P t) inst m).ne'] at h
  exact h

end Measured

/-! ## Coherent board -/

abbrev coLayout := ReferenceAF.allocateLayout (ofTreeShaved P t) inst m

def coLive : Finset ℕ :=
  ReferenceAF.baseSet (ofTreeShaved P t) inst m ∪ regQubitSet (j5TreeCoherentRun P t σ p inst m).lay.cat

def coContext (e q : ℕ) : ArithmeticContext :=
  let rl := coLayout P t inst m
  let ok := ReferenceAF.layoutOK (ofTreeShaved P t) inst m
  { c := inst.a ^ (2 ^ e) % inst.N, N := inst.N, ctrl := q,
    data := rl.data, work := rl.work, scratch := rl.scratch, flag := rl.flag,
    hworkspace := ok.modMul, hstep4 := ok.step4Workspace }

abbrev coWorkspace : Prop := ∀ e q, q ∈ (coLayout P t inst m).x.active.qubits →
  (ofTreeShaved P t).GateWorkspaceOK (coContext P t inst m e q).coreGate

def coStep (ch : Role → FourierChoice) (hw : coWorkspace P t inst m) (e q : ℕ) : LowGate :=
  let rl := coLayout P t inst m
  if h : q ∈ rl.x.active.qubits then
    j5AqftTreeCoreRK P t (j5TreeCoherentRun P t σ p inst m) (j5Classifier rl) ch
      (coContext P t inst m e q) (hw e q h)
  else .id

abbrev coQftWorkspace : Prop := (ofTreeShaved P t).GateWorkspaceOK (IQFT (coLayout P t inst m).x)

def exponentIQFT (hq : coQftWorkspace P t inst m) : LowGate :=
  let rl := coLayout P t inst m
  lowerGateK P t (ofTreeShaved P t) (j5TreeCoherentRun P t σ p inst m) 1 (j5Classifier rl) (IQFT rl.x) hq

end TreeKickWalk

/-- Hadamards, initialization, ascending tree multipliers, then the kicked exponent IQFT. -/
def j5AqftTreeCoherentK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    (ch : Role → FourierChoice) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hq : coQftWorkspace P t inst m) (hw : coWorkspace P t inst m) : LowGate :=
  let rl := coLayout P t inst m
  coherentCircuit rl.x.active rl.data.active (coStep P t σ p inst m ch hw) (exponentIQFT P t σ p inst m hq)

namespace TreeKickWalk

variable {P t σ p inst m} {f : Form} {L : Finset ℕ}

/-- Exact attainer, separately from the chain. The classifier always recognizes its own
exponent register. Every recognized scope has the same form under `J5Ctx`. -/
theorem exponent_walk (rl : Shor.Reference.ReferenceShorLayout) {c : ℕ} (C : J5Ctx P σ p rl f c L)
    (hq : (ofTreeShaved P t).GateWorkspaceOK (IQFT rl.x)) (hx : regQubitSet rl.x.active ⊆ L)
    (hr : _root_.Disjoint L (regQubitSet rl.x.reserve))
    (hcar : _root_.Disjoint (regQubitSet rl.x.reserve) (regQubitSet (j5Run σ p rl).lay.car))
    (hw : 2 ≤ rl.x.width ∧ rl.x.width < bigMstar) :
    let k := j5Run σ p rl
    let Q := lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier rl) (IQFT rl.x) hq
    after Q true L = L ∧ peak (scratchFor P.negation) Q true L = L.card + (2 + k.lay.car.width) := by
  have hsome : (j5Classifier rl).qft rl.x ≠ none := by
    simp only [j5Classifier]
    split_ifs <;> simp_all
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hsome
  obtain ⟨wf, a, pk⟩ := qft_gen P t (ofTreeShaved P t) (hmidT P t) C.adm rfl C.adm
    (j5Run σ p rl) s f (C.form s) rfl C.nb3 C.fits rl.x hq L hx hr C.cat_sub
    (Finset.disjoint_union_left.mpr ⟨C.carL, hcar⟩) hw.2
  obtain ⟨ab, pb⟩ := backward_of_forward (anc := scratchFor P.negation) wf a
  rw [ite_eq_left hw.1] at pk
  simp only [IQFT, lowerGateK, hs]
  exact ⟨ab, pb.trans pk⟩

private theorem chain_walk {nm : NegationMethod} {B : ℕ} (A : ℕ → ℕ → LowGate)
    (hbase : L.card ≤ B) (hA : ∀ e q, kW nm (A e q) L L B) :
    ∀ qs e, kW nm (lowSteps A e qs) L L B
  | [], _ => ⟨rfl, hbase⟩
  | q :: qs, e => kW_mono (kW_seq (hA e q) (chain_walk A hbase hA qs (e + 1))) (max_le le_rfl le_rfl)

section Coherent

variable (ch : Role → FourierChoice) (hq : coQftWorkspace P t inst m) (hw : coWorkspace P t inst m)
    (fits : ∀ e q, q ∈ (coLayout P t inst m).x.active.qubits → ∀ s,
      (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (coContext P t inst m e q) s))
    (C : ∀ q ∈ (coLayout P t inst m).x.active.qubits, J5Ctx P σ p (coLayout P t inst m) f q L)
    (hx : regQubitSet (coLayout P t inst m).x.active ⊆ L)
    (hr : _root_.Disjoint L (regQubitSet (coLayout P t inst m).x.reserve))
    (hcar : _root_.Disjoint (regQubitSet (coLayout P t inst m).x.reserve)
      (regQubitSet (j5TreeCoherentRun P t σ p inst m).lay.car))
    (hxw : 2 ≤ (coLayout P t inst m).x.width ∧ (coLayout P t inst m).x.width < bigMstar)

include fits C hx hr hcar hxw

set_option maxRecDepth 8192 in
/-- Every step returns to `L`, so the final IQFT starts at `L` and supplies a lower
bound even when no arithmetic role is exact. An exact data role also attains Step 3. -/
theorem coherent_walk :
    let rl := coLayout P t inst m
    let k := j5TreeCoherentRun P t σ p inst m
    let g := j5AqftTreeCoherentK P t σ p ch inst m hq hw
    let B := L.card + max (step3Peak P.negation rl.scratch.width) (2 + k.lay.car.width)
    kW P.negation g L L B ∧ L.card + (2 + k.lay.car.width) ≤ g.peakQubitsFor P.negation L ∧
      (ch .dataCarry = .exact → g.peakQubitsFor P.negation L = B) := by
  let rl := coLayout P t inst m
  let k := j5TreeCoherentRun P t σ p inst m
  let Q := exponentIQFT P t σ p inst m hq
  let A := coStep P t σ p inst m ch hw
  let E := max (step3Peak P.negation rl.scratch.width) (2 + k.lay.car.width)
  have hbase := Nat.le_add_right L.card E
  have hA : ∀ e q, kW P.negation (A e q) L L (L.card + E) := by
    intro e q
    dsimp only [A, coStep]
    split
    · next h => exact core_walk_le (x := rl.x) (ctx := coContext P t inst m e q) (C q h) ch (fits e q h) (hw e q h)
    · exact ⟨rfl, hbase⟩
  have steps := chain_walk A hbase hA rl.x.active.qubits 0
  obtain ⟨q, qs, hqs⟩ := List.exists_cons_of_ne_nil (show rl.x.active.qubits ≠ [] from by
    have hlen : 2 ≤ rl.x.active.qubits.length := hxw.1
    intro h
    rw [h] at hlen
    simp at hlen)
  have hqmem : q ∈ rl.x.active.qubits := by rw [hqs]; exact List.mem_cons_self
  have hH : WalkFact (scratchFor P.negation) L (hRegLow rl.x.active) 0 :=
    retainedHadamards_fact P.negation (fun _ h => hx (mem_regQubitSet.mpr h))
  have wh : kW P.negation (hRegLow rl.x.active) L L L.card := ⟨(hH true).1, (hH true).2.1.le⟩
  have hi := initY1Low_fact (P := P) (y := rl.data.active) (L := L)
    (fun _ h => (C q hqmem).mul.data_active_live (mem_regQubitSet.mpr h))
  have wi : kW P.negation (initY1Low rl.data.active) L L L.card := ⟨hi.1, hi.2.le⟩
  obtain ⟨aq, pq⟩ := exponent_walk rl (C q hqmem) hq hx hr hcar hxw
  have wq : kW P.negation Q L L (L.card + E) := ⟨aq, pq.le.trans (Nat.add_le_add_left (le_max_right _ _) _)⟩
  have full := kW_seq wh (kW_seq wi (kW_seq steps wq))
  have up := kW_mono full (max_le hbase (max_le hbase (max_le le_rfl le_rfl)))
  refine ⟨up, ?_, fun he => le_antisymm up.2 ?_⟩
  · change L.card + (2 + k.lay.car.width) ≤ peak (scratchFor P.negation)
      (coherentCircuit rl.x.active rl.data.active A Q) true L
    rw [coherentCircuit, peak_seq, wh.1, peak_seq, wi.1, peak_seq, steps.1]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right pq.ge))
  · have hd : 2 ≤ (rl.data.grow 1).width := by
      have hcap : rl.data.CanGrow 1 := le_trans (by decide : 1 ≤ 2) (coContext P t inst m 0 q).hworkspace.1
      rw [ExtReg.width_grow _ _ hcap]
      change 2 ≤ (ReferenceAF.data (ofTreeShaved P t) inst m).width + 1
      rw [ReferenceAF.data_width]
      exact (Readout.referenceDataWidth_ge_two inst).trans (Nat.le_add_right _ _)
    have first : peak (scratchFor P.negation) (A 0 q) true L = L.card + E := by
      dsimp only [A, coStep]
      rw [dite_eq_left hqmem]
      exact core_peak_exact_data (x := rl.x) (ctx := coContext P t inst m 0 q) (C q hqmem)
        ch (fits 0 q hqmem) (hw 0 q hqmem) he hd
    change L.card + E ≤ peak (scratchFor P.negation) (coherentCircuit rl.x.active rl.data.active A Q) true L
    rw [coherentCircuit, peak_seq, wh.1, peak_seq, wi.1, peak_seq, hqs, lowSteps, peak_seq]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_max_of_le_left first.ge)))

/-- For one-qubit negation the exponent IQFT alone attains the full peak, for every driver. -/
theorem coherent_peak_oneQubit (hneg : P.negation = .oneQubit) :
    let k := j5TreeCoherentRun P t σ p inst m
    (j5AqftTreeCoherentK P t σ p ch inst m hq hw).peakQubitsFor P.negation L = L.card + (2 + k.lay.car.width) := by
  obtain ⟨up, lo, _⟩ := coherent_walk ch hq hw fits C hx hr hcar hxw
  have hlen : 2 ≤ (coLayout P t inst m).x.active.qubits.length := hxw.1
  obtain ⟨q, hqmem⟩ := List.exists_mem_of_ne_nil (coLayout P t inst m).x.active.qubits (by
    intro h
    rw [h] at hlen
    simp at hlen)
  have hc := C q hqmem
  have hf := hc.nb3
  have hW := hc.fits.1
  have hcarW := (j5Run_lay σ p (coLayout P t inst m) f hc.form hf hW .gadget).2.2.2
  have h3 : step3Peak P.negation (coLayout P t inst m).scratch.width ≤
      2 + (j5TreeCoherentRun P t σ p inst m).lay.car.width := by
    change step3Peak P.negation _ ≤ 2 + (j5Run σ p (coLayout P t inst m)).lay.car.width
    rw [hneg, Shor.AF.SF17p.step3Peak_oneQubit, hcarW]
    cases f with
    | b3 => exact (hf rfl).elim
    | b2u | b2r => simp only [Shor.AF.KickCert.carW]; omega
  exact le_antisymm (up.2.trans (Nat.add_le_add_left (max_le h3 le_rfl) _)) lo

end Coherent
end TreeKickWalk

/-! ## Reference live sets, without fixing the modulus or precision -/

section ReferenceRuns

variable {P t σ p inst m} {f : Form}

/-- Measured reference board. All-approximate roles remove the two-bit QFT overhead
from the upper bound; an exact data role attains the general bound. -/
theorem j5AqftTreeK_semiclassical_peak (ch : Role → FourierChoice) (hw : scWorkspace P t inst m)
    (fits : ∀ j s, (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (scContext P t inst m j) s))
    (C : J5Ctx P σ p (scLayout P t inst m) f (scControl P t inst m) (scLive P t σ p inst m)) :
    let L := scLive P t σ p inst m
    let g := j5AqftTreeSemiclassicalK P t σ p ch inst m hw
    let R := (j5TreeSemiclassicalRun P t σ p inst m).lay.car.width
    let S := step3Peak P.negation (scLayout P t inst m).scratch.width
    g.after L = L ∧ g.peakQubitsFor P.negation L ≤ L.card + max S (2 + R) ∧
      ((∀ r, ch r ≠ .exact) → g.peakQubitsFor P.negation L ≤ L.card + max S R) ∧
      (ch .dataCarry = .exact → g.peakQubitsFor P.negation L = L.card + max S (2 + R)) := by
  obtain ⟨a, b⟩ := measured_peak_le ch hw fits C
  exact ⟨a, b, measured_peak_all_approx ch hw fits C, measured_peak_exact_data ch hw fits C⟩

set_option maxRecDepth 8192 in
/-- Coherent reference board with one-qubit negation. Exponent activity and
reserve separation follow from the AF layout, independently of the role choices. -/
theorem j5AqftTreeK_coherent_peak (ch : Role → FourierChoice) (hq : coQftWorkspace P t inst m)
    (hw : coWorkspace P t inst m)
    (fits : ∀ e q, q ∈ (coLayout P t inst m).x.active.qubits → ∀ s,
      (ch (siteRole s)).Fits (ofTreeShaved P t) (siteRegister (coContext P t inst m e q) s))
    (C : ∀ q ∈ (coLayout P t inst m).x.active.qubits,
      J5Ctx P σ p (coLayout P t inst m) f q (coLive P t σ p inst m))
    (hxmax : (coLayout P t inst m).x.width < bigMstar) (hneg : P.negation = .oneQubit) :
    let L := coLive P t σ p inst m
    let k := j5TreeCoherentRun P t σ p inst m
    let g := j5AqftTreeCoherentK P t σ p ch inst m hq hw
    after g true L = L ∧ g.peakQubitsFor P.negation L = L.card + (2 + k.lay.car.width) := by
  let rl := coLayout P t inst m
  let k := j5TreeCoherentRun P t σ p inst m
  let L := coLive P t σ p inst m
  let ok := ReferenceAF.layoutOK (ofTreeShaved P t) inst m
  have hx : regQubitSet rl.x.active ⊆ L := fun _ h => Finset.mem_union_left _ (mem_base_of (Or.inl h))
  have hx2 : 2 ≤ rl.x.width := by
    change 2 ≤ (ReferenceAF.x (ofTreeShaved P t) inst m).width
    rw [ReferenceAF.x_width, Shor.Reference.referenceXWidth, Nat.log2_eq_log_two]
    have := inst.range
    exact Nat.le_log_of_pow_le (by decide) (by nlinarith)
  have hsep : ∀ q ∈ regQubitSet rl.x.reserve, q ∉ k.lay.cat.qubits ++ k.lay.car.qubits := by
    intro q hq hhigh
    have hlow := AF.SF16.sf_layoutTop_gt rl q
      (Or.inl (List.mem_append_right _ (mem_regQubitSet.mp hq)))
    exact (not_le_of_gt hlow) ((AF.SF16.sf_runLayout_ge σ p (layoutTop rl) (some (scratchHost rl))).1 q hhigh)
  have hr : _root_.Disjoint L (regQubitSet rl.x.reserve) := by
    refine Finset.disjoint_union_left.mpr ⟨base_x_reserve ok.modMul ok.step4Workspace
      (ReferenceAF.orderFindingSpaceLayout (ofTreeShaved P t) inst m), ?_⟩
    exact Finset.disjoint_left.mpr fun q hc hq => hsep q hq (List.mem_append_left _ (mem_regQubitSet.mp hc))
  have hcar : _root_.Disjoint (regQubitSet rl.x.reserve) (regQubitSet k.lay.car) :=
    Finset.disjoint_left.mpr fun q hq hc => hsep q hq (List.mem_append_right _ (mem_regQubitSet.mp hc))
  exact ⟨(coherent_walk ch hq hw fits C hx hr hcar ⟨hx2, hxmax⟩).1.1,
    coherent_peak_oneQubit ch hq hw fits C hx hr hcar ⟨hx2, hxmax⟩ hneg⟩

end ReferenceRuns
end Hybrid.J5Aqft
