import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMulAFL
import ForShor.ShorVerification.Implementation.Lowerer.Reference.AFLayout
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.AFReference2048
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMulL
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.OrderFindingL
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Numerals
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Peak
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Main
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed

/-!
# Skeleton P-AF7b: AF-site qubit counts

Nodes N1..N16 of `sketch/SKETCH.md`, all proofs assembled from the node files.  The claim Props
(`AF.ModMulPeakAFStmt`, `AF.OrderFindingPeakAFStmt`, `ReferenceAF.ReadyStmt`, ...) are the workbench's;
the eight final claims are at the end of the file.
-/

set_option exponentiation.threshold 4200

/-!
# Qubit counts with ancilla-free sites and the AF reference layout: proofs (package P-AF7b, J5)

Promoted 2026-12-10 from `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF7b/run1` (`lean/Final.lean`; CHECK 8/8, FIDELITY
faithful, reference judge 8/8 faithful). Run declarations verbatim, except that the run's top-level helpers
(`unextendBy_*`, `*_fix`, `step*_factLAF`, `core_factLAF`, …) are wrapped in `namespace Shor.AF7bP` and its eight claims
(`modmulPeakAF`, `ready`, `nv`, … declared directly in `Shor`) in `Shor.AF7bC`. The last section adds the reference names
of `build_scope/packages/P-AF7b/_judge/Reference.lean` in `Shor.PhaseProductLowerer.ReferenceAF`.
Note: `CoherentTarget2048` is `xW`-generic: peak = xW + 8795 + 3, i.e. 12,893 at xW = 4095 and 12,894 for
`instance2048` (xW = 4096).
-/

namespace Shor
open Gate QubitCount

/-! ## N1: leaves and the ops fact -/

namespace AF

/-- Every qubit an op names lies in `L` (and the op is a tap or a child). -/
def OpLive (L : Finset ℕ) : Op → Prop
  | .tap _ a b => a ∈ L ∧ b ∈ L
  | .ctap _ c a b => c ∈ L ∧ a ∈ L ∧ b ∈ L
  | .child _ _ R S => regQubitSet R ⊆ L ∧ regQubitSet S ⊆ L
  | .cchild _ c _ R S => c ∈ L ∧ regQubitSet R ⊆ L ∧ regQubitSet S ⊆ L
  | _ => False

end AF

lemma SFactL.sppLeaf {Lw : PhaseProductLowerer} {need : ℕ → ℕ → ℕ} {pc : ℕ → ℕ → ℕ → ℕ → ℕ}
    {x z : ExtReg} {L : Finset ℕ} (phi : Angle) (h : ppLive x z L) (d : Bool) :
    SFactL Lw need pc (.SignedPhaseProd phi x z) d L L
      (L.card + pc x.width x.capacity z.width z.capacity) := by
  exact ⟨h, rfl, rfl⟩

lemma SFactL.csppLeaf {Lw : PhaseProductLowerer} {need : ℕ → ℕ → ℕ} {pc : ℕ → ℕ → ℕ → ℕ → ℕ}
    {x z : ExtReg} {L : Finset ℕ} {c : ℕ} (phi : Angle) (hc : c ∈ L) (h : ppLive x z L) (d : Bool) :
    SFactL Lw need pc (.CSignedPhaseProd c phi x z) d L L
      (L.card + pc x.width x.capacity z.width z.capacity) := by
  exact ⟨⟨hc, h⟩, rfl, rfl⟩

lemma AF.bit_sub {a : ℕ} {L : Finset ℕ} (h : a ∈ L) : regQubitSet (AF.bitReg a).active ⊆ L := by
  intro q hq
  rw [mem_regQubitSet] at hq
  simp [AF.bitReg, ExtReg.ofReg, Reg.singleton] at hq
  subst hq; exact h

theorem AF.opsGate_fact {Lw : PhaseProductLowerer} {need : ℕ → ℕ → ℕ} (L : Finset ℕ)
    (ops : List AF.Op) (h : ∀ o ∈ ops, AF.OpLive L o) (d : Bool) :
    SFactL Lw need (fun _ _ _ _ => 0) (AF.opsGate ops) d L L (L.card + 0) := by
  induction ops with
  | nil => exact SFactL.id d L
  | cons o os ih =>
    have ho := h o (List.mem_cons_self)
    have ih' := ih (fun o' h' => h o' (List.mem_cons_of_mem _ h'))
    have leaf : SFactL Lw need (fun _ _ _ _ => 0) o.gate d L L (L.card + 0) := by
      cases o with
      | cnot _ _ => exact ho.elim
      | tof _ _ _ => exact ho.elim
      | tap θ a b =>
        obtain ⟨ha, hb⟩ := ho
        exact SFactL.sppLeaf θ ⟨AF.bit_sub ha, AF.bit_sub hb, by simp [AF.bitReg, ExtReg.ofReg, Reg.empty, regQubitSet]⟩ d
      | ctap θ c a b =>
        obtain ⟨hc, ha, hb⟩ := ho
        exact SFactL.csppLeaf θ hc ⟨AF.bit_sub ha, AF.bit_sub hb, by simp [AF.bitReg, ExtReg.ofReg, Reg.empty, regQubitSet]⟩ d
      | child l θ R S =>
        exact SFactL.sppLeaf θ ⟨ho.1, ho.2, by simp [ExtReg.ofReg, Reg.empty, regQubitSet]⟩ d
      | cchild l c θ R S =>
        exact SFactL.csppLeaf θ ho.1 ⟨ho.2.1, ho.2.2, by simp [ExtReg.ofReg, Reg.empty, regQubitSet]⟩ d
    cases d
    · have := SFactL.seqB (U := o.gate) (V := AF.opsGate os) ih' leaf
      exact this.congr_peak (by simp)
    · have := SFactL.seq (U := o.gate) (V := AF.opsGate os) leaf ih'
      exact this.congr_peak (by simp)

/-! ## N2: invariant of the call/strip ops -/

namespace AF

/-- The ops pair an `X`-qubit with a `Z`-qubit (either way round); controlled ops carry `ctrl`. -/
def OpOKD (X Z : Reg) (ctrl : Option ℕ) : Op → Prop
  | .tap _ a b => (a ∈ X.qubits ∧ b ∈ Z.qubits) ∨ (a ∈ Z.qubits ∧ b ∈ X.qubits)
  | .ctap _ c a b => ctrl = some c ∧
      ((a ∈ X.qubits ∧ b ∈ Z.qubits) ∨ (a ∈ Z.qubits ∧ b ∈ X.qubits))
  | .child _ _ R S => (regQubitSet R ⊆ regQubitSet X ∧ regQubitSet S ⊆ regQubitSet Z) ∨
      (regQubitSet R ⊆ regQubitSet Z ∧ regQubitSet S ⊆ regQubitSet X)
  | .cchild _ c _ R S => ctrl = some c ∧
      ((regQubitSet R ⊆ regQubitSet X ∧ regQubitSet S ⊆ regQubitSet Z) ∨
        (regQubitSet R ⊆ regQubitSet Z ∧ regQubitSet S ⊆ regQubitSet X))
  | _ => False

theorem okd_qAt_mem (A : List ℕ) (i : ℕ) (hi : i < A.length) : qAt A i ∈ A := by
  unfold qAt; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem OpOKD.symm {X Z : Reg} {ctrl : Option ℕ} {o : Op} (h : OpOKD X Z ctrl o) :
    OpOKD Z X ctrl o := by
  cases o <;> simp only [OpOKD] at h ⊢ <;> tauto

theorem OpOKD.mono {X Z X' Z' : Reg} {ctrl : Option ℕ} {o : Op}
    (hX : ∀ q ∈ X.qubits, q ∈ X'.qubits) (hZ : ∀ q ∈ Z.qubits, q ∈ Z'.qubits)
    (h : OpOKD X Z ctrl o) : OpOKD X' Z' ctrl o := by
  have hX' : regQubitSet X ⊆ regQubitSet X' := fun q hq => by
    rw [mem_regQubitSet] at hq ⊢; exact hX q hq
  have hZ' : regQubitSet Z ⊆ regQubitSet Z' := fun q hq => by
    rw [mem_regQubitSet] at hq ⊢; exact hZ q hq
  cases o <;> simp only [OpOKD] at h ⊢
  · rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨hX _ a, hZ _ b⟩
    · exact Or.inr ⟨hZ _ a, hX _ b⟩
  · refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨hX _ a, hZ _ b⟩
    · exact Or.inr ⟨hZ _ a, hX _ b⟩
  · rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.trans hX', b.trans hZ'⟩
    · exact Or.inr ⟨a.trans hZ', b.trans hX'⟩
  · refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.trans hX', b.trans hZ'⟩
    · exact Or.inr ⟨a.trans hZ', b.trans hX'⟩

theorem tapBlock_okd (X Z : Reg) (ctrl : Option ℕ) (b : ℕ) (lst : List (ℕ × Angle))
    (hb : b ∈ X.qubits) (hl : ∀ p ∈ lst, p.1 ∈ Z.qubits) :
    ∀ o ∈ tapBlock ctrl b lst, OpOKD X Z ctrl o := by
  intro o ho
  cases ctrl <;> simp only [tapBlock, List.mem_map] at ho <;> obtain ⟨p, hp, rfl⟩ := ho <;>
    simp only [OpOKD, true_and] <;> exact Or.inl ⟨hb, hl p hp⟩

theorem compOps_okd (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool)
    (hXw : 0 < X.width) (hZw : 0 < Z.width) :
    ∀ o ∈ compOps ctrl a X Z sx sz, OpOKD X Z ctrl o := by
  have hlx : lastQ X ∈ X.qubits := okd_qAt_mem _ _ (by simp only [Reg.width] at hXw ⊢; omega)
  have hlz : lastQ Z ∈ Z.qubits := okd_qAt_mem _ _ (by simp only [Reg.width] at hZw ⊢; omega)
  have hqz : ∀ j, j < Z.width → qAt Z.qubits j ∈ Z.qubits := fun j hj => okd_qAt_mem _ _ hj
  have hqx : ∀ i, i < X.width → qAt X.qubits i ∈ X.qubits := fun i hi => okd_qAt_mem _ _ hi
  intro o ho
  unfold compOps at ho
  split_ifs at ho
  · rcases List.mem_append.1 ho with ho | ho
    · refine tapBlock_okd X Z ctrl _ _ hlx ?_ o ho
      intro p hp; simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp; exact hqz j (by omega)
    · refine OpOKD.symm (tapBlock_okd Z X ctrl _ _ hlz ?_ o ho)
      intro p hp; simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp; exact hqx j (by omega)
  · refine tapBlock_okd X Z ctrl _ _ hlx ?_ o ho
    intro p hp; simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp; exact hqz j hj
  · refine OpOKD.symm (tapBlock_okd Z X ctrl _ _ hlz ?_ o ho)
    intro p hp; simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp; exact hqx j hj
  · simp at ho

theorem callChild_okd (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    ∀ o ∈ callChild l ctrl a X Z sx sz, OpOKD X Z ctrl o := by
  intro o ho
  unfold callChild at ho
  split_ifs at ho with h
  · simp at ho
  · simp only [not_or] at h
    rcases List.mem_append.1 ho with ho | ho
    · exact compOps_okd ctrl a X Z sx sz (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2) o ho
    · cases ctrl <;> simp only [List.mem_singleton] at ho <;> subst ho <;> simp only [OpOKD, true_and] <;>
        exact Or.inl ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩

theorem stripOpsFuel_okd (rho : ℚ) (ctrl : Option ℕ) (fuel : ℕ) (a : Angle) (X Z : Reg)
    (sx sz : Bool) : ∀ o ∈ stripOpsFuel rho ctrl fuel a X Z sx sz, OpOKD X Z ctrl o := by
  induction fuel generalizing a X Z sx sz with
  | zero => exact callChild_okd 0 ctrl a X Z sx sz
  | succ fuel ih =>
    -- the body after the swap, for operands `X' Z'` that are `X Z` or swapped
    have body : ∀ (a : Angle) (X' Z' : Reg) (sx' sz' : Bool), ∀ o ∈
        (if Z'.width = 0 then []
        else if (X'.width : ℚ) ≤ rho * (Z'.width : ℚ) then callChild 0 ctrl a X' Z' sx' sz'
        else
          let w := Z'.width
          let B := (X'.width + w - 1) / w
          (List.range B).flatMap fun b =>
            let blk := if b + 1 < B then (X'.drop (b * w)).take w else X'.drop ((B - 1) * w)
            stripOpsFuel rho ctrl fuel (a * (2 : ℚ) ^ (b * w)) blk Z' (sx' && decide (b + 1 = B)) sz'),
        OpOKD X' Z' ctrl o := by
      intro a X' Z' sx' sz' o ho
      split_ifs at ho with h1 h2
      · simp at ho
      · exact callChild_okd 0 ctrl a X' Z' sx' sz' o ho
      · simp only [List.mem_flatMap, List.mem_range] at ho
        obtain ⟨b, hb, ho⟩ := ho
        have := ih _ _ _ _ _ o ho
        refine OpOKD.mono ?_ (fun q hq => hq) this
        intro q hq
        split_ifs at hq
        · exact List.mem_of_mem_drop (List.mem_of_mem_take hq)
        · exact List.mem_of_mem_drop hq
    intro o ho
    simp only [stripOpsFuel] at ho
    by_cases hsw : X.width < Z.width
    · simp only [hsw, decide_true, ite_true] at ho
      exact OpOKD.symm (body _ _ _ _ _ o ho)
    · simp only [hsw, decide_false, Bool.false_eq_true, ite_false] at ho
      exact body _ _ _ _ _ o ho

theorem stripOps_okd (rho : ℚ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    ∀ o ∈ stripOps rho ctrl a X Z sx sz, OpOKD X Z ctrl o :=
  stripOpsFuel_okd rho ctrl _ a X Z sx sz

/-- An `OpOKD` op on registers inside `L` (control in `L`) is live. -/
theorem OpOKD.live {X Z : Reg} {ctrl : Option ℕ} {L : Finset ℕ} {o : Op}
    (h : OpOKD X Z ctrl o) (hX : regQubitSet X ⊆ L) (hZ : regQubitSet Z ⊆ L)
    (hc : ∀ c, ctrl = some c → c ∈ L) : OpLive L o := by
  have hm : ∀ {a : ℕ}, a ∈ X.qubits → a ∈ L := fun ha => hX (mem_regQubitSet.2 ha)
  have hm' : ∀ {a : ℕ}, a ∈ Z.qubits → a ∈ L := fun ha => hZ (mem_regQubitSet.2 ha)
  cases o with
  | cnot _ _ => exact h.elim
  | tof _ _ _ => exact h.elim
  | tap θ a b =>
    simp only [OpOKD] at h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨hm ha, hm' hb⟩
    · exact ⟨hm' ha, hm hb⟩
  | ctap θ c a b =>
    simp only [OpOKD] at h
    obtain ⟨hc', h⟩ := h
    refine ⟨hc c hc', ?_⟩
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨hm ha, hm' hb⟩
    · exact ⟨hm' ha, hm hb⟩
  | child l θ R S =>
    simp only [OpOKD] at h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha.trans hX, hb.trans hZ⟩
    · exact ⟨ha.trans hZ, hb.trans hX⟩
  | cchild l c θ R S =>
    simp only [OpOKD] at h
    obtain ⟨hc', h⟩ := h
    refine ⟨hc c hc', ?_⟩
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha.trans hX, hb.trans hZ⟩
    · exact ⟨ha.trans hZ, hb.trans hX⟩

end AF

namespace AF7bP


/-! ## N3: the `unextendBy` calculus -/

theorem unextendBy_macro (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate)
    (phi : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z) :
    AF.unextendBy f cf (Gate.PhaseProdUsing phi x z ws) = f phi x z := by
  unfold AF.unextendBy Gate.PhaseProdUsing
  simp [AF.macroSite?]
  rfl

theorem unextendBy_cmacro (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate)
    (c : ℕ) (phi : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z) :
    AF.unextendBy f cf (Gate.CPhaseProdUsing c phi x z ws) = cf c phi x z := by
  unfold AF.unextendBy Gate.CPhaseProdUsing
  simp [AF.macroSite?]
  rfl

theorem unextendBy_seq (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate)
    {U V : Gate} (hU : ∀ r n, U ≠ Gate.zeroExtend r n) :
    AF.unextendBy f cf (U ;; V) = AF.unextendBy f cf U ;; AF.unextendBy f cf V := by
  cases U <;> first | exact absurd rfl (hU _ _) | simp [AF.unextendBy, AF.macroSite?]

theorem unextendBy_adj (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate)
    (U : Gate) : AF.unextendBy f cf (†U) = †(AF.unextendBy f cf U) := rfl

theorem Hreg_fix (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate) (r : Reg) :
    AF.unextendBy f cf (H_reg r) = H_reg r := by
  unfold H_reg
  have key : ∀ (l : List ℕ) (acc : Gate), AF.unextendBy f cf acc = acc →
      AF.unextendBy f cf (l.foldl (fun acc q => Gate.H q ;; acc) acc) =
        l.foldl (fun acc q => Gate.H q ;; acc) acc := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons q l ih =>
      intro acc h
      apply ih
      simp [AF.unextendBy, AF.macroSite?, h]
  exact key _ _ rfl

theorem step3_fix (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate)
    (N : ℕ) (d s : ExtReg) (fl : ℕ) :
    AF.unextendBy f cf (step3 N d s fl) = step3 N d s fl := by
  simp [step3, AF.unextendBy, AF.macroSite?]

theorem diff_fix (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate)
    (data work scratch : ExtReg) (h : data.CanGrow 1) :
    AF.unextendBy f cf (cmpLtNWDifference data work scratch h) =
      cmpLtNWDifference data work scratch h := by
  simp [cmpLtNWDifference, AF.unextendBy, AF.macroSite?]

theorem initY1_fix (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate) (r : Reg) :
    AF.unextendBy f cf (initY1 r) = initY1 r := by
  unfold initY1
  cases r.qubits <;> rfl

theorem unextendBy_prim (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate)
    (q : ℕ) : AF.unextendBy f cf (Gate.H q) = Gate.H q := rfl

theorem unextendBy_QFT (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate)
    (r : ExtReg) :
    AF.unextendBy f cf (Gate.QFT r) = Gate.QFT r ∧ AF.unextendBy f cf (IQFT r) = IQFT r := by
  exact ⟨rfl, rfl⟩


/-! ## N4: site hypotheses -/

end AF7bP

open AF7bP

namespace AF

/-- The two facts about a site pair `(f, cf)` the walk needs: each site is a sequence of leaves
on registers inside `L`, and costs `0` extra. -/
def SiteFacts (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ)
    (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate) : Prop :=
  (∀ (φ : Angle) (x z : Reg) (d : Bool) (L : Finset ℕ), regQubitSet x ⊆ L → regQubitSet z ⊆ L →
      SFactL Lw need (fun _ _ _ _ => 0) (f φ x z) d L L (L.card + 0)) ∧
  (∀ (c : ℕ) (φ : Angle) (x z : Reg) (d : Bool) (L : Finset ℕ), c ∈ L → regQubitSet x ⊆ L →
      regQubitSet z ⊆ L →
      SFactL Lw need (fun _ _ _ _ => 0) (cf c φ x z) d L L (L.card + 0))

theorem siteFacts_unextend (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) :
    SiteFacts Lw need Gate.PhaseProdUsingAF Gate.CPhaseProdUsingAF := by
  refine ⟨fun φ x z d L hx hz => ?_, fun c φ x z d L hc hx hz => ?_⟩
  · exact opsGate_fact L _ (fun o ho => (callChild_okd 0 none φ x z false false o ho).live hx hz
      (by simp)) d
  · exact opsGate_fact L _ (fun o ho => (callChild_okd 0 (some c) φ x z false false o ho).live hx hz
      (by intro c' h; cases h; exact hc)) d

theorem siteFacts_strip (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (rho : ℚ) :
    SiteFacts Lw need (stripUsingGate rho) (cStripUsingGate rho) := by
  refine ⟨fun φ x z d L hx hz => ?_, fun c φ x z d L hc hx hz => ?_⟩
  · exact opsGate_fact L _ (fun o ho => (stripOps_okd rho none φ x z false false o ho).live hx hz
      (by simp)) d
  · exact opsGate_fact L _ (fun o ho => (stripOps_okd rho (some c) φ x z false false o ho).live hx hz
      (by intro c' h; cases h; exact hc)) d

end AF

namespace AF7bP



/-! ## N5: the five steps, generic in the site pair -/

section steps

variable {Lw : PhaseProductLowerer} {need : ℕ → ℕ → ℕ} {D W S : ExtReg} {flag ctrl : ℕ}
  {L : Finset ℕ} {f : Angle → Reg → Reg → Gate} {cf : ℕ → Angle → Reg → Reg → Gate}

private lemma Hreg_ne_zE (r : Reg) : ∀ r' n, H_reg r ≠ Gate.zeroExtend r' n := by
  unfold H_reg
  have key : ∀ (l : List ℕ) (acc : Gate), (∀ r' n, acc ≠ Gate.zeroExtend r' n) →
      ∀ r' n, l.foldl (fun acc q => Gate.H q ;; acc) acc ≠ Gate.zeroExtend r' n := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons q l ih =>
      intro acc h
      apply ih
      intro r' n h'; cases h'
  exact key _ _ (by intro r' n h'; cases h')

lemma step1_factLAF (hsf : AF.SiteFacts Lw need f cf) (c N : ℕ)
    (hmod : ModMulCircuitWorkspaceOK D W) (h : MulSpace D W S flag ctrl L) :
    SFactL Lw need (fun _ _ _ _ => 0) (AF.unextendBy f cf (step1 c N ctrl D W hmod)) true L L
      (L.card + max 0 (Rec.qftPeakOf need W.width)) := by
  obtain ⟨hf, hcf⟩ := hsf
  have f1 := SFactL.H_reg (Lw := Lw) (need := need) (pc := fun _ _ _ _ => 0) h.work_live true
  have f2 := hcf ctrl ((2 * (((c + N - 1) % N : ℕ) : ℚ)) / (N : ℚ)) D.active W.active true L
    h.ctrl_mem h.data_active_live h.work_live
  have f3 : SFactL Lw need (fun _ _ _ _ => 0) (IQFT hmod.step1Workspace.zExt) true L L
      (L.card + Rec.qftPeakOf need W.width) :=
    SFactL.adj (SFactL.qft (Lw := Lw) (need := need) (pc := fun _ _ _ _ => 0)
      (r := hmod.step1Workspace.zExt) h.work_live h.work_res false)
  have := SFactL.seq f1 (SFactL.seq f2 f3)
  unfold step1
  rw [unextendBy_seq f cf (Hreg_ne_zE _),
    unextendBy_seq f cf (by intro r n h; unfold Gate.CPhaseProdUsing at h; cases h),
    unextendBy_cmacro, Hreg_fix]
  have e2 : AF.unextendBy f cf (IQFT hmod.step1Workspace.zExt) = IQFT hmod.step1Workspace.zExt := rfl
  rw [e2]
  refine this.congr_peak ?_
  simp

lemma step2_factLAF (hsf : AF.SiteFacts Lw need f cf) (N : ℕ)
    (hmod : ModMulCircuitWorkspaceOK D W) (h : MulSpace D W S flag ctrl L) :
    SFactL Lw need (fun _ _ _ _ => 0) (AF.unextendBy f cf (step2 N D W hmod)) true L L
      (L.card + max (Rec.qftPeakOf need (D.width + 1)) 0) := by
  obtain ⟨hf, hcf⟩ := hsf
  have hcap1 : D.CanGrow 1 := le_trans (by norm_num) hmod.1
  have hw1 : (D.grow 1).width = D.width + 1 := ExtReg.width_grow D 1 hcap1
  have f1 : SFactL Lw need (fun _ _ _ _ => 0) (Gate.QFT hmod.step2Workspace.zExt) true L L
      (L.card + Rec.qftPeakOf need (D.width + 1)) := by
    rw [← hw1]; exact SFactL.qft (Lw := Lw) (need := need) (pc := fun _ _ _ _ => 0)
      (r := hmod.step2Workspace.zExt) h.data_live h.data_res true
  have f2 := hf ((2 * (N : ℚ)) / (2 : ℚ) ^ (regSize W.active + regSize (D.grow 1).active))
    W.active (D.grow 1).active true L h.work_live h.data_live
  have f3 : SFactL Lw need (fun _ _ _ _ => 0) (IQFT hmod.step2Workspace.zExt) true L L
      (L.card + Rec.qftPeakOf need (D.width + 1)) := by
    rw [← hw1]
    exact SFactL.adj (SFactL.qft (Lw := Lw) (need := need) (pc := fun _ _ _ _ => 0)
      (r := hmod.step2Workspace.zExt) h.data_live h.data_res false)
  have := SFactL.seq f1 (SFactL.seq f2 f3)
  unfold step2
  rw [unextendBy_seq f cf (by intro r n h; cases h),
    unextendBy_seq f cf (by intro r n h; unfold Gate.PhaseProdUsing at h; cases h),
    unextendBy_macro]
  have e : AF.unextendBy f cf (Gate.QFT hmod.step2Workspace.zExt) = Gate.QFT hmod.step2Workspace.zExt := rfl
  have e2 : AF.unextendBy f cf (IQFT hmod.step2Workspace.zExt) = IQFT hmod.step2Workspace.zExt := rfl
  rw [e, e2]
  refine this.congr_peak ?_
  simp

lemma step4_factLAF (hsf : AF.SiteFacts Lw need f cf) (N : ℕ)
    (hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag) (h : MulSpace D W S flag ctrl L) :
    SFactL Lw need (fun _ _ _ _ => 0) (AF.unextendBy f cf (step4 N (D.grow 1) W S flag hs4)) true
      (L ∪ allocBits S 1) L
      (L.card + max (Rec.qftPeakOf need S.width)
        (max 0 (1 + negationScratch Lw.policy.negation S.width))) := by
  obtain ⟨hf, hcf⟩ := hsf
  have hz := mulWs_zExt hs4
  have qPre : SFactL Lw need (fun _ _ _ _ => 0) (.QFT hs4.mulWorkspace.zExt) true (L ∪ allocBits S 1) L
      (L.card + Rec.qftPeakOf need S.width) := by
    rw [hz]; exact SFactL.qft_prelive (scratch_wide hs4) h.scratch_live h.scratch_res
  have qF : ∀ d, SFactL Lw need (fun _ _ _ _ => 0) (.QFT hs4.mulWorkspace.zExt) d L L
      (L.card + Rec.qftPeakOf need S.width) := by
    intro d; rw [hz]; exact SFactL.qft h.scratch_live h.scratch_res d
  have pp : ∀ (phi : Angle) d, SFactL Lw need (fun _ _ _ _ => 0) (f phi W.active S.active) d
      L L (L.card + 0) :=
    fun phi d => hf phi W.active S.active d L h.work_live h.scratch_live
  have hsign : ∀ hlt, cmpLtNWSignQubit S hlt ∈ L := fun hlt => by
    apply h.scratch_live; rw [mem_regQubitSet]; exact List.get_mem _ _
  obtain ⟨dF, dB⟩ := diff_factsL (Lw := Lw) (need := need) (pc := fun _ _ _ _ => 0) (L := L)
    (D.grow 1) hs4.data_can_grow (regSize W.active) h.data_live h.scratch_live h.data_res
  have mulF := SFactL.seq qPre (SFactL.seq (pp ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) true)
    (SFactL.adj (qF false)))
  have mulB := SFactL.seqB (SFactL.seqB (SFactL.adj (Lw := Lw) (need := need)
    (pc := fun _ _ _ _ => 0) (d := false) (qF true))
    (pp ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) false)) (qF false)
  have := SFactL.seq mulF (SFactL.seq dF (SFactL.seq (SFactL.CNOT (hsign (lt_of_lt_of_le two_pos (scratch_wide hs4)))
    h.flag_mem true)
    (SFactL.seq (SFactL.adj dB) (SFactL.adj mulB))))
  have hshape : AF.unextendBy f cf (step4 N (D.grow 1) W S flag hs4) =
      (Gate.QFT hs4.mulWorkspace.zExt ;; f ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) W.active S.active ;;
          †(Gate.QFT hs4.mulWorkspace.zExt)) ;;
      (cmpLtNWDifference (D.grow 1) W S hs4.data_can_grow ;;
        Gate.CNOT (cmpLtNWSignQubit S (hs4.scratch_width ▸ Nat.lt_of_lt_of_le two_pos (Nat.le_add_right 2 _))) flag ;;
        †(cmpLtNWDifference (D.grow 1) W S hs4.data_can_grow) ;;
        †(Gate.QFT hs4.mulWorkspace.zExt ;; f ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) W.active S.active ;;
          †(Gate.QFT hs4.mulWorkspace.zExt))) := by
    unfold step4 cmpLtNW fastConstMulInto
    dsimp only
    have hA : AF.unextendBy f cf (Gate.QFT hs4.mulWorkspace.zExt ;;
        Gate.PhaseProdUsing ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) W.active S.active
          hs4.mulWorkspace ;; †(Gate.QFT hs4.mulWorkspace.zExt)) =
        Gate.QFT hs4.mulWorkspace.zExt ;;
          f ((2 * (N : ℚ)) / (ASize hs4.mulWorkspace.zExt.active : ℚ)) W.active S.active ;;
          †(Gate.QFT hs4.mulWorkspace.zExt) := by
      rw [unextendBy_seq f cf (by intro r n h; cases h),
        unextendBy_seq f cf (by intro r n h; unfold Gate.PhaseProdUsing at h; cases h),
        unextendBy_macro]
      rfl
    have hdne : ∀ r n, cmpLtNWDifference (D.grow 1) W S hs4.data_can_grow ≠ Gate.zeroExtend r n := by
      intro r n h; unfold cmpLtNWDifference at h; cases h
    rw [unextendBy_seq f cf (by intro r n h; cases h), hA, unextendBy_seq f cf hdne, diff_fix,
      unextendBy_seq f cf (by intro r n h; cases h), unextendBy_seq f cf (by intro r n h; cases h),
      unextendBy_adj, unextendBy_adj, diff_fix, hA]
    rfl
  rw [hshape]
  unfold cmpLtNWDifference
  refine this.congr_peak ?_
  congr 1
  apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega

lemma step5_factLAF (hsf : AF.SiteFacts Lw need f cf) (k5 N : ℕ)
    (hmod : ModMulCircuitWorkspaceOK D W) (h : MulSpace D W S flag ctrl L) :
    SFactL Lw need (fun _ _ _ _ => 0) (AF.unextendBy f cf (step5 k5 N ctrl D W hmod)) true L L
      (L.card + max 0 (Rec.qftPeakOf need W.width)) := by
  obtain ⟨hf, hcf⟩ := hsf
  have fH := SFactL.H_reg (Lw := Lw) (need := need) (pc := fun _ _ _ _ => 0) h.work_live false
  have fC := hcf ctrl ((2 * ((k5 % N : ℕ) : ℚ)) / (N : ℚ)) (D.grow 1).active W.active false L
    h.ctrl_mem h.data_live h.work_live
  have fQ : SFactL Lw need (fun _ _ _ _ => 0) (IQFT hmod.step5Workspace.zExt) false L L
      (L.card + Rec.qftPeakOf need W.width) :=
    SFactL.adj (Lw := Lw) (need := need) (pc := fun _ _ _ _ => 0) (d := false)
      (SFactL.qft (Lw := Lw) (need := need) (pc := fun _ _ _ _ => 0)
        (r := hmod.step5Workspace.zExt) h.work_live h.work_res true)
  have := SFactL.adj (Lw := Lw) (need := need) (pc := fun _ _ _ _ => 0) (d := true)
    (SFactL.seqB (SFactL.seqB fQ fC) fH)
  unfold step5
  rw [unextendBy_adj,
    unextendBy_seq f cf (Hreg_ne_zE _),
    unextendBy_seq f cf (by intro r n h; unfold Gate.CPhaseProdUsing at h; cases h),
    unextendBy_cmacro, Hreg_fix]
  have e2 : AF.unextendBy f cf (IQFT hmod.step5Workspace.zExt) = IQFT hmod.step5Workspace.zExt := rfl
  rw [e2]
  refine this.congr_peak ?_
  simp

/-! ## N6: the multiplier -/

theorem core_maxAF (qW qD qS s3 s4 : ℕ) (h : s4 ≤ s3) :
    max (max 0 qW) (max (max qD 0) (max s3 (max (max qS (max 0 s4)) (max 0 qW)))) =
      max 0 (max qW (max qD (max 0 (max s3 (max qS (max 0 (max 0 0))))))) := by
  apply le_antisymm
  · repeat' apply max_le
    all_goals omega
  · repeat' apply max_le
    all_goals omega

theorem core_factLAF (hsf : AF.SiteFacts Lw need f cf) (c N : ℕ)
    (hmod : ModMulCircuitWorkspaceOK D W) (hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag)
    (h : MulSpace D W S flag ctrl L) :
    SFactL Lw need (fun _ _ _ _ => 0)
      (AF.unextendBy f cf (CmodMulInPlaceCore c N ctrl D W S flag hmod hs4)) true L L
      (L.card + Rec.modMulPeakWithLAF Lw need D.width W.width S.width) := by
  have s1 := step1_factLAF hsf c N hmod h
  have s2 := step2_factLAF hsf N hmod h
  have s4 := step4_factLAF hsf N hs4 h
  have s5 := step5_factLAF hsf (step5Constant c N) N hmod h
  have s3 : SFactL Lw need (fun _ _ _ _ => 0) (AF.unextendBy f cf (step3 N (D.grow 1) S flag)) true L
      (L ∪ allocBits S 1) (L.card + step3Peak Lw.policy.negation S.width) := by
    rw [step3_fix]
    exact step3_factL (Lw := Lw) (need := need) (pc := fun _ _ _ _ => 0) N hs4 h
  unfold CmodMulInPlaceCore
  dsimp only
  rw [unextendBy_seq f cf (by intro r n h; unfold step1 at h; cases h),
    unextendBy_seq f cf (by intro r n h; unfold step2 at h; cases h),
    unextendBy_seq f cf (by intro r n h; unfold step3 at h; cases h),
    unextendBy_seq f cf (by intro r n h; unfold step4 cmpLtNW fastConstMulInto at h; cases h)]
  have := SFactL.seq s1 (SFactL.seq s2 (SFactL.seq s3 (SFactL.seq s4 s5)))
  refine this.congr_peak ?_
  simp only [Rec.modMulPeakWithLAF, Rec.modMulPhasePeaksWithLAF, List.foldr]
  congr 1
  exact core_maxAF _ _ _ _ _ (by
    have := one_le_negationScratch Lw.policy.negation S.width
    simp only [step3Peak]
    omega)

theorem modmulPeakAF_of_site (hsf : AF.SiteFacts Lw AF.zeroWalk f cf) :
    AF.ModMulPeakAFStmt Lw (AF.unextendBy f cf) := by
  intro c N ctrl flag D W S L hmod hs4 h
  exact core_factLAF hsf c N hmod hs4 h

/-! ## N7: order finding -/

lemma modExpSteps_factLAF (hsf : AF.SiteFacts Lw need f cf) {flag a N : ℕ}
    (hmod : ModMulCircuitWorkspaceOK D W) (hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag) :
    ∀ (ctrls : List ℕ) (e : ℕ), (∀ c ∈ ctrls, MulSpace D W S flag c L) →
      SFactL Lw need (fun _ _ _ _ => 0)
        (AF.unextendBy f cf (modExpApproxStepsValid a N D W S flag hmod hs4 e ctrls)) true L L
        (L.card + if ctrls = [] then 0 else Rec.modMulPeakWithLAF Lw need D.width W.width S.width) := by
  intro ctrls
  induction ctrls with
  | nil => intro e _; exact SFactL.id true L
  | cons ctrl rest ih =>
      intro e h
      have f1 := core_factLAF (Lw := Lw) (need := need) (f := f) (cf := cf) hsf
        ((a ^ (2 ^ e)) % N) N hmod hs4 (h ctrl (by simp))
      have f2 := ih (e + 1) (fun c hc => h c (List.mem_cons_of_mem _ hc))
      have hseq : AF.unextendBy f cf (modExpApproxStepsValid a N D W S flag hmod hs4 e (ctrl :: rest))
          = AF.unextendBy f cf (CmodMulInPlaceCore ((a ^ (2 ^ e)) % N) N ctrl D W S flag hmod hs4)
            ;; AF.unextendBy f cf (modExpApproxStepsValid a N D W S flag hmod hs4 (e + 1) rest) := by
        show AF.unextendBy f cf (CmodMulInPlaceCore ((a ^ (2 ^ e)) % N) N ctrl D W S flag hmod hs4
            ;; modExpApproxStepsValid a N D W S flag hmod hs4 (e + 1) rest) = _
        apply unextendBy_seq
        intro r n h
        unfold CmodMulInPlaceCore at h
        cases h
      rw [hseq]
      refine (SFactL.seq f1 f2).congr_peak ?_
      simp only [reduceCtorEq, ite_false]
      congr 1
      split <;> simp

theorem orderFinding_factLAF (hsf : AF.SiteFacts Lw need f cf) {x y work scratch : ExtReg}
    {flag N : ℕ} (a : ℕ) (hmod : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hlay : OrderFindingSpaceLayout x y work scratch flag) :
    SFactL Lw need (fun _ _ _ _ => 0)
      (AF.unextendBy f cf (orderFindingApprox a N x y work scratch flag hmod hs4)) true
      (orderFindingBaseSet x y work scratch flag) (orderFindingBaseSet x y work scratch flag)
      ((orderFindingBaseSet x y work scratch flag).card
        + Rec.orderFindingPeakLAF Lw need x.width y.width work.width scratch.width) := by
  set L0 := orderFindingBaseSet x y work scratch flag with hL0
  have hx : regQubitSet x.active ⊆ L0 := fun q h => mem_base_of (Or.inl h)
  have hy : regQubitSet (y.grow 1).active ⊆ L0 :=
    fun q h => mem_base_of (Or.inr (Or.inl h))
  have fH0 := SFactL.H_reg (Lw := Lw) (need := need) (pc := fun _ _ _ _ => 0) hx true
  have fH : SFactL Lw need (fun _ _ _ _ => 0) (AF.unextendBy f cf (H_reg x.active)) true L0 L0
      (L0.card + 0) := by
    rw [Hreg_fix]; exact fH0
  have fI0 : SFactL Lw need (fun _ _ _ _ => 0) (initY1 y.active) true L0 L0 (L0.card + 0) := by
    unfold initY1
    split
    · exact SFactL.id true L0
    · next q rest heq =>
        apply SFactL.X
        apply hy
        rw [grow_active]
        apply Finset.mem_union_left
        rw [mem_regQubitSet, heq]
        exact List.mem_cons_self
  have fI : SFactL Lw need (fun _ _ _ _ => 0) (AF.unextendBy f cf (initY1 y.active)) true L0 L0
      (L0.card + 0) := by
    rw [initY1_fix]; exact fI0
  have fM := modExpSteps_factLAF (Lw := Lw) (need := need) (f := f) (cf := cf) (a := a) (L := L0)
    hsf hmod hs4 x.active.qubits 0
    (fun c hc => mulSpace_base hmod hs4 hlay ((mem_regQubitSet).mpr hc))
  have fQ0 : SFactL Lw need (fun _ _ _ _ => 0) (IQFT x) true L0 L0
      (L0.card + Rec.qftPeakOf need x.width) :=
    SFactL.adj (SFactL.qft hx (base_x_reserve hmod hs4 hlay) false)
  have fQ : SFactL Lw need (fun _ _ _ _ => 0) (AF.unextendBy f cf (IQFT x)) true L0 L0
      (L0.card + Rec.qftPeakOf need x.width) := by
    rw [(unextendBy_QFT f cf x).2]; exact fQ0
  have hHne : ∀ (r : Reg), ∀ r' n, H_reg r ≠ Gate.zeroExtend r' n := by
    intro r
    unfold H_reg
    have key : ∀ (l : List ℕ) (acc : Gate), (∀ r' n, acc ≠ Gate.zeroExtend r' n) →
        ∀ r' n, l.foldl (fun acc q => Gate.H q ;; acc) acc ≠ Gate.zeroExtend r' n := by
      intro l
      induction l with
      | nil => intro acc h; exact h
      | cons q l ih =>
        intro acc _
        apply ih
        intro r' n h
        cases h
    exact key _ _ (fun r' n h => by cases h)
  have hIne : ∀ (r : Reg), ∀ r' n, initY1 r ≠ Gate.zeroExtend r' n := by
    intro r r' n h
    unfold initY1 at h
    split at h <;> cases h
  have hMne : ∀ (ctrls : List ℕ) (e : ℕ), ∀ r' n,
      modExpApproxStepsValid a N y work scratch flag hmod hs4 e ctrls ≠ Gate.zeroExtend r' n := by
    intro ctrls e r' n h
    cases ctrls with
    | nil => simp [modExpApproxStepsValid] at h
    | cons c cs => simp [modExpApproxStepsValid] at h
  have hseq : AF.unextendBy f cf (orderFindingApprox a N x y work scratch flag hmod hs4)
      = AF.unextendBy f cf (H_reg x.active) ;; (AF.unextendBy f cf (initY1 y.active) ;;
          (AF.unextendBy f cf (modExpApproxStepsValid a N y work scratch flag hmod hs4 0 x.active.qubits)
            ;; AF.unextendBy f cf (IQFT x))) := by
    unfold orderFindingApprox modExpApproxValid
    rw [unextendBy_seq f cf (hHne _), unextendBy_seq f cf (hIne _),
      unextendBy_seq f cf (hMne _ _)]
  rw [hseq]
  have := SFactL.seq fH (SFactL.seq fI (SFactL.seq fM fQ))
  refine this.congr_peak ?_
  congr 1
  simp only [Rec.orderFindingPeakLAF]
  have hw : x.width = x.active.qubits.length := rfl
  by_cases hnil : x.active.qubits = []
  · have : ¬ 0 < x.width := by rw [hw, hnil]; simp
    simp [hnil, this]
  · have : 0 < x.width := by rw [hw]; exact List.length_pos_of_ne_nil hnil
    simp [hnil, this]

/-! ## N8: order finding, lowered -/

theorem orderFindingPeakAF_of_site (hsf : AF.SiteFacts Lw AF.zeroWalk f cf) :
    AF.OrderFindingPeakAFStmt Lw (AF.unextendBy f cf) := by
  intro hW hC hP a N x y work scratch flag hmod hs4 hws hlay
  obtain ⟨g, -, hp⟩ := orderFinding_factLAF (Lw := Lw) (need := AF.zeroWalk) hsf
    a hmod hs4 hlay
  obtain ⟨-, lp⟩ := lower_walkL Lw AF.zeroWalk hW hC hP _ hws true _ g
  have hcard := base_card hmod hs4 hlay
  show peak (QubitCount.scratchFor Lw.policy.negation) (Lw.lowerGate _ hws) true _ = _
  rw [lp, hp, hcard]

end steps

/-! ## N9: the AF layout facts (port of `Reference/Layout.lean`) -/

end AF7bP

open AF7bP

namespace PhaseProductLowerer
namespace ReferenceAF

open _root_.Shor.Reference

section layout

variable (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ)

private theorem x_owned_lt {q : ℕ} (hq : q ∈ (x L inst m).ownedQubits) :
    q < dataStart L inst m := by
  simp only [x, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at hq
  rcases hq with h | h
  · have := (mem_interval_bounds h).2
    unfold dataStart referenceXReserveStart
    omega
  · have := (mem_interval_bounds h).2
    unfold dataStart referenceXReserveStart at *
    omega

private theorem data_owned_ge {q : ℕ} (hq : q ∈ (data L inst m).ownedQubits) :
    dataStart L inst m ≤ q := by
  simp only [data, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at hq
  rcases hq with h | h
  · exact (mem_interval_bounds h).1
  · have := (mem_interval_bounds h).1
    unfold dataReserveStart at this
    omega

private theorem data_owned_lt {q : ℕ} (hq : q ∈ (data L inst m).ownedQubits) :
    q < workStart L inst m := by
  simp only [data, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at hq
  rcases hq with h | h
  · have := (mem_interval_bounds h).2
    unfold workStart dataReserveStart
    omega
  · have := (mem_interval_bounds h).2
    unfold workStart
    omega

private theorem work_owned_ge {q : ℕ} (hq : q ∈ (work L inst m).ownedQubits) :
    workStart L inst m ≤ q := by
  simp only [work, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at hq
  rcases hq with h | h
  · exact (mem_interval_bounds h).1
  · have := (mem_interval_bounds h).1
    unfold workReserveStart at this
    omega

private theorem work_owned_lt {q : ℕ} (hq : q ∈ (work L inst m).ownedQubits) :
    q < scratchStart L inst m := by
  simp only [work, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at hq
  rcases hq with h | h
  · have := (mem_interval_bounds h).2
    unfold scratchStart workReserveStart
    omega
  · have := (mem_interval_bounds h).2
    unfold scratchStart
    omega

private theorem scratch_owned_ge {q : ℕ} (hq : q ∈ (scratch L inst m).ownedQubits) :
    scratchStart L inst m ≤ q := by
  simp only [scratch, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at hq
  rcases hq with h | h
  · exact (mem_interval_bounds h).1
  · have := (mem_interval_bounds h).1
    unfold scratchReserveStart at this
    omega

private theorem scratch_owned_lt {q : ℕ} (hq : q ∈ (scratch L inst m).ownedQubits) :
    q < flag L inst m := by
  simp only [scratch, ExtReg.ownedQubits, ExtReg.withReserve, List.mem_append] at hq
  rcases hq with h | h
  · have := (mem_interval_bounds h).2
    unfold flag scratchReserveStart
    omega
  · have := (mem_interval_bounds h).2
    unfold flag
    omega

private theorem dataStart_le_workStart : dataStart L inst m ≤ workStart L inst m := by
  unfold workStart dataReserveStart; omega

private theorem workStart_le_scratchStart : workStart L inst m ≤ scratchStart L inst m := by
  unfold scratchStart workReserveStart; omega

private theorem scratchStart_le_flag : scratchStart L inst m ≤ flag L inst m := by
  unfold flag scratchReserveStart; omega

theorem x_width : (x L inst m).width = referenceXWidth inst := by
  simp [x, referenceXActive, ExtReg.width, ExtReg.withReserve]

theorem data_width : (data L inst m).width = referenceDataWidth inst := by
  simp [data, ExtReg.width, ExtReg.withReserve]

theorem work_width : (work L inst m).width = referenceWorkWidth inst m := by
  simp [work, ExtReg.width, ExtReg.withReserve]

theorem scratch_width : (scratch L inst m).width = referenceScratchWidth inst m := by
  simp [scratch, ExtReg.width, ExtReg.withReserve]

theorem data_canGrow_two : (data L inst m).CanGrow 2 := by
  simp [ExtReg.CanGrow, data, ExtReg.capacity, ExtReg.withReserve, dataReserveSize]

theorem work_canGrow_one : (work L inst m).CanGrow 1 := by
  simp [ExtReg.CanGrow, work, ExtReg.capacity, ExtReg.withReserve, workReserveSize]

theorem scratch_canGrow_one : (scratch L inst m).CanGrow 1 := by
  simp [ExtReg.CanGrow, scratch, ExtReg.capacity, ExtReg.withReserve, scratchReserveSize]

theorem x_data_disjoint : ExtReg.OwnedDisjoint (x L inst m) (data L inst m) := by
  rw [ExtReg.OwnedDisjoint, List.disjoint_left]
  intro q hx hy
  have := x_owned_lt L inst m hx
  have := data_owned_ge L inst m hy
  omega

theorem x_work_disjoint : ExtReg.OwnedDisjoint (x L inst m) (work L inst m) := by
  rw [ExtReg.OwnedDisjoint, List.disjoint_left]
  intro q hx hy
  have := x_owned_lt L inst m hx
  have := work_owned_ge L inst m hy
  have := dataStart_le_workStart L inst m
  omega

theorem x_scratch_disjoint : ExtReg.OwnedDisjoint (x L inst m) (scratch L inst m) := by
  rw [ExtReg.OwnedDisjoint, List.disjoint_left]
  intro q hx hy
  have := x_owned_lt L inst m hx
  have := scratch_owned_ge L inst m hy
  have := dataStart_le_workStart L inst m
  have := workStart_le_scratchStart L inst m
  omega

theorem data_work_disjoint : ExtReg.OwnedDisjoint (data L inst m) (work L inst m) := by
  rw [ExtReg.OwnedDisjoint, List.disjoint_left]
  intro q hx hy
  have := data_owned_lt L inst m hx
  have := work_owned_ge L inst m hy
  omega

theorem data_scratch_disjoint : ExtReg.OwnedDisjoint (data L inst m) (scratch L inst m) := by
  rw [ExtReg.OwnedDisjoint, List.disjoint_left]
  intro q hx hy
  have := data_owned_lt L inst m hx
  have := scratch_owned_ge L inst m hy
  have := workStart_le_scratchStart L inst m
  omega

theorem work_scratch_disjoint : ExtReg.OwnedDisjoint (work L inst m) (scratch L inst m) := by
  rw [ExtReg.OwnedDisjoint, List.disjoint_left]
  intro q hx hy
  have := work_owned_lt L inst m hx
  have := scratch_owned_ge L inst m hy
  omega

theorem flag_outside_x : flag L inst m ∉ (x L inst m).ownedQubits := by
  intro h
  have := x_owned_lt L inst m h
  have := dataStart_le_workStart L inst m
  have := workStart_le_scratchStart L inst m
  have := scratchStart_le_flag L inst m
  omega

theorem flag_outside_data : flag L inst m ∉ (data L inst m).ownedQubits := by
  intro h
  have := data_owned_lt L inst m h
  have := workStart_le_scratchStart L inst m
  have := scratchStart_le_flag L inst m
  omega

theorem flag_outside_work : flag L inst m ∉ (work L inst m).ownedQubits := by
  intro h
  have := work_owned_lt L inst m h
  have := scratchStart_le_flag L inst m
  omega

theorem flag_outside_scratch : flag L inst m ∉ (scratch L inst m).ownedQubits := by
  intro h
  have := scratch_owned_lt L inst m h
  omega

theorem controls_outside_work :
    ∀ q ∈ (x L inst m).active.qubits, q ∉ (work L inst m).ownedQubits := by
  intro q hq hwork
  have hxOwned : q ∈ (x L inst m).ownedQubits := by
    rw [ExtReg.ownedQubits, List.mem_append]
    exact Or.inl hq
  exact x_work_disjoint L inst m hxOwned hwork

theorem flag_outside_controls : flag L inst m ∉ (x L inst m).active.qubits := by
  intro hctrl
  apply flag_outside_x L inst m
  rw [ExtReg.ownedQubits, List.mem_append]
  exact Or.inl hctrl

theorem layoutOK : LayoutOK L inst m where
  modMul := ⟨data_canGrow_two L inst m, work_canGrow_one L inst m, data_work_disjoint L inst m⟩
  scratch_canGrow := scratch_canGrow_one L inst m
  work_scratch_disjoint := work_scratch_disjoint L inst m
  data_scratch_disjoint := by
    simpa [ExtReg.OwnedDisjoint, Gate.ExtReg.ownedQubits_grow] using
      data_scratch_disjoint L inst m
  flag_not_data := by
    simpa [Gate.ExtReg.ownedQubits_grow] using flag_outside_data L inst m
  flag_not_work := flag_outside_work L inst m
  flag_not_scratch := flag_outside_scratch L inst m
  scratch_width := by
    have hmod : ModMulCircuitWorkspaceOK (data L inst m) (work L inst m) :=
      ⟨data_canGrow_two L inst m, work_canGrow_one L inst m, data_work_disjoint L inst m⟩
    have hdataGrowWidth : ((data L inst m).grow 1).width = referenceDataWidth inst + 1 := by
      rw [ExtReg.width_grow _ 1 (le_trans (by norm_num) hmod.1)]
      rw [data_width]
    have hs : regSize (scratch L inst m).active = referenceScratchWidth inst m := by
      have := scratch_width L inst m
      simpa [ExtReg.width] using this
    rw [hs]
    unfold cmpLtNWWidth
    change referenceScratchWidth inst m =
      2 + max (((data L inst m).grow 1).width + (work L inst m).width)
        (Nat.log2 (inst.N + 1) + 1 + (work L inst m).width)
    rw [hdataGrowWidth, work_width]
    rfl

private theorem shorWorkspaceNeed_ext {a b : ShorWorkspaceNeed}
    (hexponent : a.exponent = b.exponent) (hdata : a.data = b.data)
    (hauxiliary : a.auxiliary = b.auxiliary) (hscratch : a.scratch = b.scratch) : a = b := by
  cases a with
  | mk ae ad aa as =>
      cases b with
      | mk be bd ba bs =>
          simp at hexponent hdata hauxiliary hscratch
          simp [hexponent, hdata, hauxiliary, hscratch]

private theorem x_regSize : regSize (x L inst m).active = referenceXWidth inst := by
  simpa [ExtReg.width] using x_width L inst m
private theorem data_regSize : regSize (data L inst m).active = referenceDataWidth inst := by
  simpa [ExtReg.width] using data_width L inst m
private theorem work_regSize : regSize (work L inst m).active = referenceWorkWidth inst m := by
  simpa [ExtReg.width] using work_width L inst m
private theorem scratch_regSize :
    regSize (scratch L inst m).active = referenceScratchWidth inst m := by
  simpa [ExtReg.width] using scratch_width L inst m

theorem workspaceNeed_eq :
    shorWorkspaceNeedOf (qftWorkspaceNeed L) afSiteReserve (x L inst m) (data L inst m)
      (work L inst m) (scratch L inst m) = workspaceNeed L inst m := by
  apply shorWorkspaceNeed_ext <;>
    simp only [shorWorkspaceNeedOf, qftReserveNeedOf, workspaceNeed, widthShell,
      x_regSize, data_regSize, work_regSize, scratch_regSize, ExtReg.width, ExtReg.ofReg,
      regSize_interval]

theorem shorWorkspaceLargeEnough (hneed : ∀ wx wz, L.need wx wz = (0, 0)) :
    ShorWorkspaceLargeEnough L (x L inst m) (data L inst m) (work L inst m) (scratch L inst m) := by
  have heq : L.need = afSiteReserve := by
    funext wx wz
    simp [afSiteReserve, hneed]
  have hn := workspaceNeed_eq L inst m
  show ShorWorkspaceLargeEnoughOf (shorWorkspaceNeedOf L.qftWorkspaceNeed L.need (x L inst m)
    (data L inst m) (work L inst m) (scratch L inst m)) _ _ _ _
  rw [heq]
  have hn' : shorWorkspaceNeedOf L.qftWorkspaceNeed afSiteReserve (x L inst m) (data L inst m)
      (work L inst m) (scratch L inst m) = workspaceNeed L inst m := hn
  rw [hn']
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [x, ExtReg.capacity, ExtReg.withReserve, xReserveSize]
  · simp [data, ExtReg.capacity, ExtReg.withReserve, dataReserveSize]
  · simp [work, ExtReg.capacity, ExtReg.withReserve, workReserveSize]
  · simp [scratch, ExtReg.capacity, ExtReg.withReserve, scratchReserveSize]

theorem orderFindingSpaceLayout :
    OrderFindingSpaceLayout (x L inst m) (data L inst m) (work L inst m) (scratch L inst m)
      (flag L inst m) :=
  ⟨x_data_disjoint L inst m, x_work_disjoint L inst m, x_scratch_disjoint L inst m,
    flag_outside_x L inst m⟩

end layout

end ReferenceAF
end PhaseProductLowerer

/-! ## N10: workspace transfer through `unextendBy` -/

namespace AF

theorem ofReg_owned' (R : Reg) : (ExtReg.ofReg R).ownedQubits = R.qubits := by
  simp [ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty]

theorem bitReg_owned' (a : ℕ) : (bitReg a).ownedQubits = [a] := by
  simp [bitReg, ofReg_owned', Reg.singleton]

theorem op_wsOK (Lw : PhaseProductLowerer) (hneed : Lw.need = zeroNeed)
    (ctrl : Option ℕ) (X Z : Reg) (hd : Disjoint X Z)
    (hc : ∀ c, ctrl = some c → c ∉ X.qubits ∧ c ∉ Z.qubits) (o : Op)
    (h : OpOKD X Z ctrl o) : Lw.GateWorkspaceOK o.gate := by
  have hd' : ∀ a, a ∈ X.qubits → a ∈ Z.qubits → False := fun a h1 h2 => hd h1 h2
  have mem : ∀ (R : Reg) (S : Reg), regQubitSet R ⊆ regQubitSet S → ∀ q ∈ R.qubits, q ∈ S.qubits := by
    intro R S hR q hq
    have := hR (by simp [regQubitSet, hq] : q ∈ regQubitSet R)
    simpa [regQubitSet] using this
  have hres : ∀ x z : ExtReg, (Lw.need x.width z.width).1 ≤ x.capacity ∧
      (Lw.need x.width z.width).2 ≤ z.capacity := by
    intro x z; rw [hneed]; simp [zeroNeed]
  have mkWS : ∀ x z : ExtReg, ExtReg.OwnedDisjoint x z → Lw.WorkspaceOK x z := by
    intro x z hxz
    exact ⟨hxz, (hres x z).1, (hres x z).2⟩
  cases o with
  | cnot c t => exact h.elim
  | tof a b t => exact h.elim
  | tap θ a b =>
    simp only [Op.gate, PhaseProductLowerer.GateWorkspaceOK]
    apply mkWS
    unfold ExtReg.OwnedDisjoint
    rw [bitReg_owned', bitReg_owned']
    simp only [OpOKD] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [List.disjoint_singleton, List.mem_singleton]
      intro hab; subst hab; exact hd' _ h1 h2
    · simp only [List.disjoint_singleton, List.mem_singleton]
      intro hab; subst hab; exact hd' _ h2 h1
  | ctap θ c a b =>
    simp only [Op.gate, PhaseProductLowerer.GateWorkspaceOK]
    obtain ⟨hco, hab⟩ := h
    obtain ⟨hcX, hcZ⟩ := hc c hco
    have hdis : ExtReg.OwnedDisjoint (bitReg a) (bitReg b) := by
      unfold ExtReg.OwnedDisjoint
      rw [bitReg_owned', bitReg_owned']
      simp only [List.disjoint_singleton, List.mem_singleton]
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · intro hab; subst hab; exact hd' _ h1 h2
      · intro hab; subst hab; exact hd' _ h2 h1
    refine ⟨mkWS _ _ hdis, ?_⟩
    show c ∉ (bitReg a).ownedQubits ∧ c ∉ (bitReg b).ownedQubits
    rw [bitReg_owned', bitReg_owned']
    simp only [List.mem_singleton]
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun e => hcX (e ▸ h1), fun e => hcZ (e ▸ h2)⟩
    · exact ⟨fun e => hcZ (e ▸ h1), fun e => hcX (e ▸ h2)⟩
  | child l θ R S =>
    simp only [Op.gate, PhaseProductLowerer.GateWorkspaceOK]
    apply mkWS
    unfold ExtReg.OwnedDisjoint
    rw [ofReg_owned', ofReg_owned']
    simp only [OpOKD] at h
    intro q hq1 hq2
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hd' q (mem R _ h1 q hq1) (mem S _ h2 q hq2)
    · exact hd' q (mem S _ h2 q hq2) (mem R _ h1 q hq1)
  | cchild l c θ R S =>
    simp only [Op.gate, PhaseProductLowerer.GateWorkspaceOK]
    obtain ⟨hco, h⟩ := h
    obtain ⟨hcX, hcZ⟩ := hc c hco
    have hdis : ExtReg.OwnedDisjoint (ExtReg.ofReg R) (ExtReg.ofReg S) := by
      unfold ExtReg.OwnedDisjoint
      rw [ofReg_owned', ofReg_owned']
      intro q hq1 hq2
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hd' q (mem R _ h1 q hq1) (mem S _ h2 q hq2)
      · exact hd' q (mem S _ h2 q hq2) (mem R _ h1 q hq1)
    refine ⟨mkWS _ _ hdis, ?_⟩
    show c ∉ (ExtReg.ofReg R).ownedQubits ∧ c ∉ (ExtReg.ofReg S).ownedQubits
    rw [ofReg_owned', ofReg_owned']
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun e => hcX (mem R _ h1 c e), fun e => hcZ (mem S _ h2 c e)⟩
    · exact ⟨fun e => hcZ (mem R _ h1 c e), fun e => hcX (mem S _ h2 c e)⟩

theorem opsGate_wsOK_of_okd (Lw : PhaseProductLowerer) (hneed : Lw.need = zeroNeed)
    (ctrl : Option ℕ) (X Z : Reg) (hd : Disjoint X Z)
    (hc : ∀ c, ctrl = some c → c ∉ X.qubits ∧ c ∉ Z.qubits) :
    ∀ ops : List Op, (∀ o ∈ ops, OpOKD X Z ctrl o) → Lw.GateWorkspaceOK (opsGate ops)
  | [], _ => by simp [opsGate, PhaseProductLowerer.GateWorkspaceOK]
  | o :: os, h => by
    simp only [opsGate, PhaseProductLowerer.GateWorkspaceOK]
    exact ⟨op_wsOK Lw hneed ctrl X Z hd hc o (h o (List.mem_cons_self ..)),
      opsGate_wsOK_of_okd Lw hneed ctrl X Z hd hc os
        (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))⟩

theorem opsGate_wsOK_strip (Lw : PhaseProductLowerer) (hneed : Lw.need = zeroNeed) (rho : ℚ)
    (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool)
    (hd : Disjoint X Z)
    (hc : ∀ c, ctrl = some c → c ∉ X.qubits ∧ c ∉ Z.qubits) :
    Lw.GateWorkspaceOK (opsGate (stripOps rho ctrl a X Z sx sz)) :=
  opsGate_wsOK_of_okd Lw hneed ctrl X Z hd hc _ (stripOps_okd rho ctrl a X Z sx sz)

theorem opsGate_wsOK_call (Lw : PhaseProductLowerer) (hneed : Lw.need = zeroNeed)
    (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool)
    (hd : Disjoint X Z)
    (hc : ∀ c, ctrl = some c → c ∉ X.qubits ∧ c ∉ Z.qubits) :
    Lw.GateWorkspaceOK (opsGate (callChild 0 ctrl a X Z sx sz)) :=
  opsGate_wsOK_of_okd Lw hneed ctrl X Z hd hc _ (callChild_okd 0 ctrl a X Z sx sz)

theorem macroSite_wsOK (Lw : PhaseProductLowerer) (f : Angle → Reg → Reg → Gate)
    (cf : ℕ → Angle → Reg → Reg → Gate)
    (hf : ∀ (φ : Angle) (xe ze : ExtReg), ExtReg.OwnedDisjoint xe ze →
      Lw.GateWorkspaceOK (f φ xe.active ze.active))
    (hcf : ∀ (c : ℕ) (φ : Angle) (xe ze : ExtReg), ExtReg.OwnedDisjoint xe ze →
      ExtReg.CtrlDisjoint c xe ze → Lw.GateWorkspaceOK (cf c φ xe.active ze.active))
    (G g : Gate) (hm : macroSite? f cf G = some g) (hG : Lw.GateWorkspaceOK G) :
    Lw.GateWorkspaceOK g := by
  have grow_disj : ∀ xe ze : ExtReg, ExtReg.OwnedDisjoint (xe.grow 1) (ze.grow 1) →
      ExtReg.OwnedDisjoint xe ze := by
    intro xe ze h
    unfold ExtReg.OwnedDisjoint at *
    simpa [Gate.ExtReg.ownedQubits_grow] using h
  have grow_ctrl : ∀ (c : ℕ) (xe ze : ExtReg), ExtReg.CtrlDisjoint c (xe.grow 1) (ze.grow 1) →
      ExtReg.CtrlDisjoint c xe ze := by
    intro c xe ze h
    unfold ExtReg.CtrlDisjoint at *
    simpa [Gate.ExtReg.ownedQubits_grow] using h
  rcases G with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    try (simp [macroSite?] at hm; done)
  rename_i U V
  rcases U with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    try (simp [macroSite?] at hm; done)
  rename_i xe n₁
  rcases V with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    try (simp [macroSite?] at hm; done)
  rename_i V1 V2
  rcases V1 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    try (simp [macroSite?] at hm; done)
  rename_i ze n₂
  rcases V2 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    try (simp [macroSite?] at hm; done)
  rename_i core W
  rcases W with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    try (simp [macroSite?] at hm; done)
  rename_i W1 W2
  rcases W1 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    try (simp [macroSite?] at hm; done)
  rename_i ze' n₃
  rcases W2 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    try (simp [macroSite?] at hm; done)
  rename_i xe' n₄
  have hcore : Lw.GateWorkspaceOK core := hG.2.2.1
  simp only [macroSite?] at hm
  split_ifs at hm with hcond
  obtain ⟨-, -, -, -, -, -⟩ := hcond
  cases core with
  | SignedPhaseProd φ xg zg =>
    simp only at hm
    split_ifs at hm with hg
    obtain ⟨rfl, rfl⟩ := hg
    cases hm
    have hws : Lw.WorkspaceOK (xe.grow 1) (ze.grow 1) := hcore
    exact hf φ xe ze (grow_disj _ _ hws.owned_disjoint)
  | CSignedPhaseProd c φ xg zg =>
    simp only at hm
    split_ifs at hm with hg
    obtain ⟨rfl, rfl⟩ := hg
    cases hm
    have hws : Lw.CWorkspaceOK c (xe.grow 1) (ze.grow 1) := hcore
    exact hcf c φ xe ze (grow_disj _ _ hws.owned_disjoint) (grow_ctrl _ _ _ hws.control_disjoint)
  | _ => simp at hm

theorem unextendBy_wsOK (Lw : PhaseProductLowerer) (f : Angle → Reg → Reg → Gate)
    (cf : ℕ → Angle → Reg → Reg → Gate)
    (hf : ∀ (φ : Angle) (xe ze : ExtReg), ExtReg.OwnedDisjoint xe ze →
      Lw.GateWorkspaceOK (f φ xe.active ze.active))
    (hcf : ∀ (c : ℕ) (φ : Angle) (xe ze : ExtReg), ExtReg.OwnedDisjoint xe ze →
      ExtReg.CtrlDisjoint c xe ze → Lw.GateWorkspaceOK (cf c φ xe.active ze.active))
    (G : Gate) (hG : Lw.GateWorkspaceOK G) : Lw.GateWorkspaceOK (unextendBy f cf G) := by
  induction G with
  | seq U V ihU ihV =>
    unfold unextendBy
    split
    · rename_i g hg
      exact macroSite_wsOK Lw f cf hf hcf _ g hg hG
    · exact ⟨ihU hG.1, ihV hG.2⟩
  | adj U ih => exact ih hG
  | _ => exact hG

theorem fullBoardAF_wsOK (Lw : PhaseProductLowerer) (hneed : Lw.need = zeroNeed) (rho : ℚ)
    (G : Gate) (hG : Lw.GateWorkspaceOK G) : Lw.GateWorkspaceOK (fullBoardAF rho G) := by
  refine unextendBy_wsOK Lw _ _ ?_ ?_ G hG
  · intro φ xe ze hxz
    exact opsGate_wsOK_strip Lw hneed rho none φ xe.active ze.active false false
      (fun a h1 h2 => hxz (List.mem_append_left _ h1) (List.mem_append_left _ h2))
      (by simp)
  · intro c φ xe ze hxz hc
    exact opsGate_wsOK_strip Lw hneed rho (some c) φ xe.active ze.active false false
      (fun a h1 h2 => hxz (List.mem_append_left _ h1) (List.mem_append_left _ h2))
      (by
        intro c' hc'
        cases hc'
        exact ⟨fun h => hc.1 (List.mem_append_left _ h), fun h => hc.2 (List.mem_append_left _ h)⟩)

end AF

/-! ## N13: the semiclassical circuit -/

namespace PhaseProductLowerer
namespace ReferenceAF

theorem mapUnitary_readoutRounds (f : Gate → Gate)
    (hH : ∀ q, f (Gate.H q) = Gate.H q) (hid : f Gate.id = Gate.id) (U : ℕ → Gate) (c : ℕ) :
    ∀ m, mapUnitary f (readoutRounds U c m) = readoutRounds (fun j => f (U j)) c m := by
  intro m
  induction m with
  | zero => simp [readoutRounds, mapUnitary, hid]
  | succ k ih => simp [readoutRounds, mapUnitary, ih, hH]

theorem mapUnitary_orderFindingSemiclassical (f : Gate → Gate)
    (hH : ∀ q, f (Gate.H q) = Gate.H q) (hid : f Gate.id = Gate.id)
    (a N c m : ℕ) (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) (hI : f (initY1 y.active) = initY1 y.active) :
    mapUnitary f (orderFindingSemiclassical a N c m y work scratch flag hw hs4) =
      MGate.seq (MGate.unitary (initY1 y.active))
        (readoutRounds (fun j => f (semiclassicalMultipliers a N c m y work scratch flag hw hs4 j)) c m) := by
  unfold orderFindingSemiclassical
  simp only [mapUnitary, hI, mapUnitary_readoutRounds f hH hid]

theorem circuit_factAF (Lw : PhaseProductLowerer)
    (f : Angle → Reg → Reg → Gate) (cf : ℕ → Angle → Reg → Reg → Gate)
    (hsf : AF.SiteFacts Lw AF.zeroWalk f cf)
    (hW : PlanWalk Lw AF.zeroWalk) (hC : CPlanWalk Lw AF.zeroWalk) (hP : Lw.policy.Admissible)
    (a N c m : ℕ) (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK Lw (mapUnitary (AF.unextendBy f cf)
      (orderFindingSemiclassical a N c m y work scratch flag hw hs4)))
    (hlay : SemiclassicalLayout c y work scratch flag) :
    (Lw.lowerM (mapUnitary (AF.unextendBy f cf)
        (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) hws).peakQubitsFor
        Lw.policy.negation (orderFindingBaseSetSC c y work scratch flag)
      = (orderFindingBaseSetSC c y work scratch flag).card
        + if m = 0 then 0 else Rec.modMulPeakWithLAF Lw AF.zeroWalk y.width work.width scratch.width := by
  have hmap := mapUnitary_orderFindingSemiclassical (AF.unextendBy f cf)
    (unextendBy_prim f cf) rfl a N c m y work scratch flag hw hs4 (initY1_fix f cf _)
  suffices H : ∀ g, g = MGate.seq (MGate.unitary (initY1 y.active))
        (readoutRounds (fun j => AF.unextendBy f cf
          (semiclassicalMultipliers a N c m y work scratch flag hw hs4 j)) c m) →
      ∀ hws : MWorkspaceOK Lw g,
      (Lw.lowerM g hws).peakQubitsFor
        Lw.policy.negation (orderFindingBaseSetSC c y work scratch flag)
      = (orderFindingBaseSetSC c y work scratch flag).card
        + if m = 0 then 0 else Rec.modMulPeakWithLAF Lw AF.zeroWalk y.width work.width scratch.width from
    H _ hmap hws
  intro g hg
  subst hg
  intro hws'
  have hf0 : LowersAs Lw AF.zeroWalk (fun _ _ _ _ => 0) Lw.lowerGate :=
    lowersAs_direct Lw AF.zeroWalk hW hC hP
  have hc : c ∈ orderFindingBaseSetSC c y work scratch flag := Readout.mem_baseSC_of (Or.inl rfl)
  have hms := Readout.mulSpace_baseSC hw hs4 hlay
  have hU : ∀ j, SFactL Lw AF.zeroWalk (fun _ _ _ _ => 0)
      (AF.unextendBy f cf (semiclassicalMultipliers a N c m y work scratch flag hw hs4 j)) true
      (orderFindingBaseSetSC c y work scratch flag) (orderFindingBaseSetSC c y work scratch flag)
      ((orderFindingBaseSetSC c y work scratch flag).card
        + Rec.modMulPeakWithLAF Lw AF.zeroWalk y.width work.width scratch.width) :=
    fun j => (modmulPeakAF_of_site hsf) _ N c flag y work scratch _ hw hs4 hms
  have fI := hf0 _ hws'.1 _ _ _ (initY1_factSCL (c := c) (y := y) (work := work)
    (scratch := scratch) (flag := flag) Lw AF.zeroWalk (fun _ _ _ _ => 0))
  have fR := readoutRounds_fact hf0 _ hc hU m hws'.2
  rw [lowerM_eq_lowerMWith]
  refine (Readout.MFact.congr_peak (Readout.MFact.seq fI fR) ?_).2
  simp

end ReferenceAF
end PhaseProductLowerer

namespace AF7bC


/-! ## The eight claims -/

/-- `thm:modmulPeakAF`. -/
theorem modmulPeakAF : ∀ (Lw : PhaseProductLowerer) (ρ : ℚ),
    AF.ModMulPeakAFStmt Lw AF.unextend ∧ AF.ModMulPeakAFStmt Lw (AF.fullBoardAF ρ) := by
  intro Lw ρ
  exact ⟨modmulPeakAF_of_site (AF.siteFacts_unextend Lw AF.zeroWalk),
    modmulPeakAF_of_site (AF.siteFacts_strip Lw AF.zeroWalk ρ)⟩

/-- `thm:orderFindingPeakAF`. -/
theorem orderFindingPeakAF : ∀ (Lw : PhaseProductLowerer) (ρ : ℚ),
    AF.OrderFindingPeakAFStmt Lw AF.unextend ∧ AF.OrderFindingPeakAFStmt Lw (AF.fullBoardAF ρ) := by
  intro Lw ρ
  exact ⟨orderFindingPeakAF_of_site (AF.siteFacts_unextend Lw AF.zeroWalk),
    orderFindingPeakAF_of_site (AF.siteFacts_strip Lw AF.zeroWalk ρ)⟩

/-- `thm:ready`. -/
theorem ready : ∀ (P : ShorLoweringPolicy) (ρ : ℚ),
    PhaseProductLowerer.ReferenceAF.ReadyStmt (PhaseProductLowerer.ofPolicyShaved P) ρ := by
  intro P ρ inst m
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
  refine ⟨PhaseProductLowerer.ReferenceAF.layoutOK _ inst m, ?_⟩
  exact AF.fullBoardAF_wsOK _ rfl ρ _
    (PhaseProductLowerer.gateWorkspaceOK_orderFindingApprox_of_static _ inst.a inst.N _ _ _ _ _ _ _ hlayout
      (PhaseProductLowerer.ReferenceAF.shorWorkspaceLargeEnough _ inst m hneed))

/-- `thm:referencePeakAF`. -/
theorem referencePeakAF : ∀ (L : PhaseProductLowerer) (ρ : ℚ),
    PhaseProductLowerer.ReferenceAF.ReferencePeakAFStmt L ρ := by
  intro L ρ hW hC hP inst m h
  have key := (orderFindingPeakAF L ρ).2 hW hC hP inst.a inst.N
    (PhaseProductLowerer.ReferenceAF.x L inst m) (PhaseProductLowerer.ReferenceAF.data L inst m)
    (PhaseProductLowerer.ReferenceAF.work L inst m) (PhaseProductLowerer.ReferenceAF.scratch L inst m)
    (PhaseProductLowerer.ReferenceAF.flag L inst m) h.layout.modMul h.layout.step4Workspace
    h.lowering (PhaseProductLowerer.ReferenceAF.orderFindingSpaceLayout L inst m)
  rw [PhaseProductLowerer.ReferenceAF.x_width, PhaseProductLowerer.ReferenceAF.data_width,
    PhaseProductLowerer.ReferenceAF.work_width, PhaseProductLowerer.ReferenceAF.scratch_width] at key
  exact key

/-- `thm:semiclassicalPeakAF`. -/
theorem semiclassicalPeakAF : ∀ (L : PhaseProductLowerer) (ρ : ℚ),
    PhaseProductLowerer.ReferenceAF.SemiclassicalPeakAFStmt L ρ := by
  intro L ρ hW hC hP a N c m y work scratch flag hw hs4 hws hlay
  exact PhaseProductLowerer.ReferenceAF.circuit_factAF L (AF.stripUsingGate ρ)
    (AF.cStripUsingGate ρ) (AF.siteFacts_strip L AF.zeroWalk ρ) hW hC hP a N c m y work scratch
    flag hw hs4 hws hlay

/-- `cor:coherent2048`. -/
theorem coherent2048 : PhaseProductLowerer.ReferenceAF.CoherentTarget2048 := by
  intro inst hN h
  have key := referencePeakAF PhaseProductLowerer.ReferenceAF.afLowerer2048 1
    (AF.ofPolicyShavedOf_walk _ _ _).1
    (AF.ofPolicyShavedOf_walk _ _ _).2
    PolicySubmission.Policies.AfPp2048.admissible inst Reference.m2048 h
  obtain ⟨hd, hw, hs, hx⟩ := reference_widths_2048 hN
  rw [key, hd, hw, hs]
  have hr := PhaseProductLowerer.ReferenceAF.afPeak_recursion_2048
  rcases hx with hx | hx <;> rw [hx]
  · rw [hr.1]
  · rw [hr.2.1]

/-- `cor:semiclassical2048`, written out. -/
theorem semiclassical2048 :
    ∀ (a N c m : ℕ) (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
      (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
      (hws : PhaseProductLowerer.MWorkspaceOK PhaseProductLowerer.ReferenceAF.afLowerer2048
        (PhaseProductLowerer.ReferenceAF.mapUnitary (AF.fullBoardAF 1)
          (orderFindingSemiclassical a N c m y work scratch flag hw hs4))),
      SemiclassicalLayout c y work scratch flag →
      y.width = 2048 → work.width = 2347 → scratch.width = 4398 → 0 < m →
      (PhaseProductLowerer.ReferenceAF.afLowerer2048.lowerM
          (PhaseProductLowerer.ReferenceAF.mapUnitary (AF.fullBoardAF 1)
            (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) hws).peakQubitsFor
          PhaseProductLowerer.ReferenceAF.afLowerer2048.policy.negation
          (orderFindingBaseSetSC c y work scratch flag) = 8799 := by
  intro a N c m y work scratch flag hw hs4 hws hlay hy hwk hsc hm
  have key := semiclassicalPeakAF PhaseProductLowerer.ReferenceAF.afLowerer2048 1
    (AF.ofPolicyShavedOf_walk _ _ _).1
    (AF.ofPolicyShavedOf_walk _ _ _).2
    PolicySubmission.Policies.AfPp2048.admissible a N c m y work scratch flag hw hs4 hws hlay
  rw [key, Readout.orderFindingBaseSetSC_card hw hs4 hlay, ite_eq_right (by omega), hy, hwk, hsc,
    (PhaseProductLowerer.ReferenceAF.afPeak_recursion_2048).2.2]

/-- `lem:nv`. -/
theorem nv : Is2048Bit instance2048.N ∧
    PhaseProductLowerer.ReferenceAF.Ready PhaseProductLowerer.ReferenceAF.afLowerer2048 1
      instance2048 Reference.m2048 := by
  refine ⟨?_, ready _ 1 instance2048 Reference.m2048⟩
  show 2 ^ 2047 ≤ 2 ^ 2048 - 1 ∧ 2 ^ 2048 - 1 < 2 ^ 2048
  constructor <;> norm_num

end AF7bC

end Shor

/-! ## Reference-name aliases (P-AF7b `_judge/Reference.lean`) -/

namespace Shor
namespace PhaseProductLowerer
namespace ReferenceAF

open QubitCount

theorem modMulPeakAF (Lw : PhaseProductLowerer) (rho : ℚ) :
    AF.ModMulPeakAFStmt Lw AF.unextend ∧ AF.ModMulPeakAFStmt Lw (AF.fullBoardAF rho) :=
  AF7bC.modmulPeakAF Lw rho

theorem orderFindingPeakAF (Lw : PhaseProductLowerer) (rho : ℚ) :
    AF.OrderFindingPeakAFStmt Lw AF.unextend ∧ AF.OrderFindingPeakAFStmt Lw (AF.fullBoardAF rho) :=
  AF7bC.orderFindingPeakAF Lw rho

theorem ready_shaved (P : ShorLoweringPolicy) (rho : ℚ) : ReadyStmt (ofPolicyShaved P) rho :=
  AF7bC.ready P rho

theorem referencePeakAF (L : PhaseProductLowerer) (rho : ℚ) : ReferencePeakAFStmt L rho :=
  AF7bC.referencePeakAF L rho

theorem semiclassicalPeakAF (L : PhaseProductLowerer) (rho : ℚ) : SemiclassicalPeakAFStmt L rho :=
  AF7bC.semiclassicalPeakAF L rho

theorem coherentTarget2048 : CoherentTarget2048 := AF7bC.coherent2048

theorem semiclassical2048 (a N c m : ℕ) (y work scratch : ExtReg) (flag : ℕ)
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK afLowerer2048
      (mapUnitary (AF.fullBoardAF 1) (orderFindingSemiclassical a N c m y work scratch flag hw hs4)))
    (hlay : SemiclassicalLayout c y work scratch flag)
    (hy : y.width = 2048) (hwk : work.width = 2347) (hsc : scratch.width = 4398) (hm : 0 < m) :
    (afLowerer2048.lowerM (mapUnitary (AF.fullBoardAF 1)
        (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) hws).peakQubitsFor
        afLowerer2048.policy.negation (orderFindingBaseSetSC c y work scratch flag) = 8799 :=
  AF7bC.semiclassical2048 a N c m y work scratch flag hw hs4 hws hlay hy hwk hsc hm

theorem layout_nonvacuous :
    Is2048Bit instance2048.N ∧ Ready afLowerer2048 1 instance2048 _root_.Shor.Reference.m2048 :=
  AF7bC.nv

end ReferenceAF
end PhaseProductLowerer
end Shor
