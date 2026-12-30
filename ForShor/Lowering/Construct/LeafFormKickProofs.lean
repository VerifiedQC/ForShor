import ForShor.Lowering.Construct.LeafFormStatements
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.PrimOnly
import ForShor.ShorVerification.Implementation.AF.Proofs.Kick

/-!
# Proofs of the kick leaf-form validators and negative controls

Proves:
1. `cmaRows_not_andsStar : CmaRowsNotAndsStarStmt`
2. `ctrl_minus_i_then_sdag : CtrlMinusIThenSdagStmt qs`
3. `node_sound_leafForm_cma : NodeSoundLeafFormCmaStmt`
4. `not_nodeSoundLeafFormUniform_empty_sites : ¬ NodeSoundLeafFormUniformStmt`
   (when `sites = []` and `lay.car.width > 0`, `siteKickLow p lay [] = .id` has
   peak `L.card`, not `L.card + lay.car.width`).
-/

namespace ForShor.Lowering.Construct.LeafForm

open Shor Shor.AF Shor.AF.Kick Shor.AF.KickForm Shor.AF.KickLower
open ForShor.Lowering.Tree ForShor.Lowering.Construct.LoadFree

set_option linter.unusedSimpArgs false

/-! ## Negative controls -/

/-- **Mandatory negative control of `cmaRows`.** At `W = 2, G = 1`, `cmaRows 2 1 = 1`
while `Kick.andsStar 2 1 = 0`. -/
theorem cmaRows_not_andsStar : CmaRowsNotAndsStarStmt := by
  unfold CmaRowsNotAndsStarStmt
  decide

/-- **Mandatory negative control of the controlled form.** `S†` leaves `-z` on the
fired branch instead of `z`. -/
theorem ctrl_minus_i_then_sdag (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    CtrlMinusIThenSdagStmt qs := by
  intro ctrl g b z hb hg
  exact ctrl_minus_i_then_sdag_ne_ctrl (qs := qs) ctrl b z hg hb

/-- **Refutation of `NodeSoundLeafFormUniformStmt` at `sites = []` with non-empty carries.**
When `sites = []`, `siteKickLow p lay [] = .id` never opens `inWindow lay.car`, so its
peak from `L = ∅` is `0`, whereas `NodeSoundLeafFormUniformStmt` claims `0 + lay.car.width`. -/
theorem not_nodeSoundLeafFormUniform_empty_sites (E : CostEnv) :
    ¬ NodeSoundLeafFormUniformStmt := by
  intro h
  let p : KParams := ⟨4, 0⟩
  let lay : KLayout := ⟨Reg.empty, ⟨[0], by simp⟩, 1, false, 1⟩
  let isCarry : ℕ → Bool := fun q => decide (q = 0)
  have hW : 4 ≤ p.W := le_rfl
  have hcar : CarriesAre lay isCarry := by
    intro q
    simp [isCarry, lay]
  have hframe : KickFrame lay (siteKickLow p lay []) ∅ := by
    refine ⟨?_, ?_, by simp [lay]⟩
    · intro q hq
      simp [siteKickLow, LowGate.sequence, LowGate.usedQubits] at hq
    · intro q _; exact Finset.notMem_empty q
  have herr : E.errSound [] (.unitary (siteKickLow p lay [])) := E.errSound_id
  have hres := (h E p lay [] isCarry ∅ [] hW hcar hframe herr).2.2.2.2.2.2.2
  have hpk0 : (uniformContract E p lay [] isCarry ∅ []).peak ∅ = 0 := by
    simp [uniformContract, kickContract, siteKickLow, LowGate.sequence,
      MLowGate.peakQubitsFor, MLowGate.peak, QubitCount.peak]
  have hcarW : lay.car.width = 1 := rfl
  rw [hpk0, Finset.card_empty, hcarW] at hres
  omega

/-! ## Primitive-only and `inWindow` walk lemmas -/

theorem primOnly_kgLow (W : ℕ) (o : KG) : (KG.low W o).primOnly = true := by
  cases o with
  | cz a b =>
    show (LowGate.CPhase a b 1).primOnly = true
    unfold LowGate.CPhase
    split <;> rfl
  | _ => rfl

theorem primOnly_sequence (gs : List LowGate) (h : ∀ g ∈ gs, g.primOnly = true) :
    (LowGate.sequence gs).primOnly = true := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [LowGate.sequence, LowGate.primOnly, Bool.and_eq_true]
    exact ⟨h g List.mem_cons_self, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))⟩

theorem primOnly_kickLower (W : ℕ) (ops : List KG) :
    (Kick.lower W ops).primOnly = true := by
  unfold Kick.lower
  refine primOnly_sequence _ ?_
  intro g hg
  rcases List.mem_map.mp hg with ⟨o, _, rfl⟩
  exact primOnly_kgLow W o

theorem wellFormed_primOnly :
    ∀ (g : LowGate), g.primOnly = true → ∀ (d : Bool) (L : Finset ℕ),
      g.usedQubits ⊆ L → QubitCount.WellFormed g d L
  | .id, _, _, _, _ => trivial
  | .seq U V, h, d, L, hsub => by
      simp only [LowGate.primOnly, Bool.and_eq_true] at h
      simp only [LowGate.usedQubits, Finset.union_subset_iff] at hsub
      cases d
      · simp only [QubitCount.WellFormed]
        have ha : QubitCount.after V false L = L := by
          rw [QubitCount.after_primOnly V h.2 false L, Finset.union_eq_left.mpr hsub.2]
        rw [ha]
        exact ⟨wellFormed_primOnly V h.2 false L hsub.2,
          wellFormed_primOnly U h.1 false L hsub.1⟩
      · simp only [QubitCount.WellFormed]
        have ha : QubitCount.after U true L = L := by
          rw [QubitCount.after_primOnly U h.1 true L, Finset.union_eq_left.mpr hsub.1]
        rw [ha]
        exact ⟨wellFormed_primOnly U h.1 true L hsub.1,
          wellFormed_primOnly V h.2 true L hsub.2⟩
  | .adj U, h, d, L, hsub => by
      simp only [LowGate.primOnly] at h
      simp only [LowGate.usedQubits] at hsub
      exact wellFormed_primOnly U h (!d) L hsub
  | .H _, _, _, _, hsub => hsub
  | .X _, _, _, _, hsub => hsub
  | .Phase _ _, _, _, _, hsub => hsub
  | .CNOT _ _, _, _, _, hsub => hsub
  | .Toffoli _ _ _, _, _, _, hsub => hsub
  | .RadixReverse _ _, _, _, _, hsub => hsub
  | .ShiftL _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .ShiftR _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .Negate _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .AddScaled _ _ _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .zeroExtend _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .signExtend _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .zeroDealloc _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .signDealloc _ _, h, _, _, _ => by simp [LowGate.primOnly] at h

theorem allocBits_windowReg (r : Reg) :
    QubitCount.allocBits (windowReg r) r.width = regQubitSet r := by
  simp [QubitCount.allocBits, windowReg, ExtReg.withReserve, ExtReg.newBits, Reg.take, Reg.width,
    List.take_length, regQubitSet]

theorem usedQubits_subset_inWindow (r : Reg) (g : LowGate) :
    g.usedQubits ⊆ (inWindow r g).usedQubits := by
  unfold inWindow
  split
  · exact Finset.Subset.refl _
  · intro q hq
    simp [LowGate.usedQubits, hq]

theorem inWindow_walk_of_kickFrame (m : NegationMethod) (lay : KLayout) (g : LowGate)
    (L : Finset ℕ) (hprim : g.primOnly = true)
    (hframe : KickFrame lay (inWindow lay.car g) L) :
    QubitCount.WellFormed (inWindow lay.car g) true L ∧
    QubitCount.after (inWindow lay.car g) true L = L ∧
    LowGate.peakQubitsFor m (inWindow lay.car g) L = L.card + lay.car.width := by
  obtain ⟨hused, hdis_car, hnodup⟩ := hframe
  have hsub_union : g.usedQubits ⊆ L ∪ regQubitSet lay.car := by
    intro q hq
    simp only [Finset.mem_union, regQubitSet, List.mem_toFinset]
    exact hused q (usedQubits_subset_inWindow lay.car g hq)
  have hdis : _root_.Disjoint (regQubitSet lay.car) L := by
    rw [Finset.disjoint_left]
    intro q hq
    simp only [regQubitSet, List.mem_toFinset] at hq
    exact hdis_car q hq
  have hcard_car : (regQubitSet lay.car).card = lay.car.width := by
    simp [regQubitSet, List.card_toFinset, List.dedup_eq_self.mpr hnodup, Reg.width]
  unfold inWindow
  by_cases hw0 : lay.car.width = 0
  · rw [ite_eq_left hw0]
    have hcar_empty : regQubitSet lay.car = ∅ :=
      Finset.card_eq_zero.mp (hcard_car.trans hw0)
    rw [hcar_empty, Finset.union_empty] at hsub_union
    refine ⟨wellFormed_primOnly g hprim true L hsub_union, ?_, ?_⟩
    · rw [QubitCount.after_primOnly g hprim true L, Finset.union_eq_left.mpr hsub_union]
    · rw [LowGate.peakQubitsFor_eq_of_support m g hprim L hsub_union, hw0, Nat.add_zero]
  · rw [ite_eq_right hw0]
    let B := regQubitSet lay.car
    have halloc : QubitCount.allocBits (windowReg lay.car) lay.car.width = B :=
      allocBits_windowReg lay.car
    have hmove1 : QubitCount.move true (QubitCount.allocBits (windowReg lay.car) lay.car.width) L
        = L ∪ B := by
      simp [QubitCount.move, halloc]
    have ha2 : QubitCount.after g true (L ∪ B) = L ∪ B := by
      rw [QubitCount.after_primOnly g hprim true (L ∪ B),
        Finset.union_eq_left.mpr hsub_union]
    have hmove3 : QubitCount.move (!true) (QubitCount.allocBits (windowReg lay.car) lay.car.width)
        (L ∪ B) = L := by
      simp only [QubitCount.move, Bool.not_true, Bool.false_eq_true, ↓reduceIte, halloc]
      exact Finset.union_sdiff_cancel_right hdis.symm
    have hcard_union : (L ∪ B).card = L.card + lay.car.width := by
      rw [Finset.card_union_of_disjoint hdis.symm, hcard_car]
    refine ⟨?_, ?_, ?_⟩
    · simp only [QubitCount.WellFormed, QubitCount.after]
      rw [hmove1, ha2]
      refine ⟨?_, wellFormed_primOnly g hprim true (L ∪ B) hsub_union, ?_⟩
      · simp only [QubitCount.MoveOK, ↓reduceIte, halloc]
        exact hdis
      · simp only [QubitCount.MoveOK, Bool.not_true, Bool.false_eq_true, ↓reduceIte, halloc]
        exact Finset.subset_union_right
    · simp only [QubitCount.after]
      rw [hmove1, ha2, hmove3]
    · unfold LowGate.peakQubitsFor
      simp only [QubitCount.peak, QubitCount.after]
      rw [hmove1, ha2, hmove3]
      have hpk_g : QubitCount.peak (QubitCount.scratchFor m) g true (L ∪ B) = (L ∪ B).card := by
        have := LowGate.peakQubitsFor_eq_of_support m g hprim (L ∪ B) hsub_union
        exact this
      rw [hpk_g, hcard_union]
      omega

/-- **`node_sound_leafForm_cma`.** Proof of `NodeSoundLeafFormCmaStmt`. -/
theorem node_sound_leafForm_cma : NodeSoundLeafFormCmaStmt := by
  intro E p lay Q s coef isCarry L e hW _hcar hframe hE
  have hprim : (Kick.lower p.W (cmaOpsOf p lay Q s coef)).primOnly = true :=
    primOnly_kickLower p.W _
  obtain ⟨hwf, hafter, hpeak⟩ :=
    inWindow_walk_of_kickFrame E.negation lay (Kick.lower p.W (cmaOpsOf p lay Q s coef))
      L hprim hframe
  have htof : (cmaContract E p lay Q s coef isCarry L e).toffoli
      = toffoliCount E.negation (.unitary (cmaLow p lay Q s coef)) := by
    show ((cmaOpsOf p lay Q s coef).countP kgTof) = _
    unfold cmaLow lowKreg cmaOpsOf
    rw [toffoli_inWindow, toffoliCount_lower]
  have hands : (cmaContract E p lay Q s coef isCarry L e).andCount ≤ cmaRows p.W (p.G Q.length s) := by
    show Kick.andCount isCarry (cmaOpsOf p lay Q s coef) ≤ cmaRows p.W (p.G Q.length s)
    rw [cmaRows_eq_andsStar p.W (p.G Q.length s) hW]
    exact kick_ands_le.2 Q s (Kick.kConst (coef / 2) p.W (p.G Q.length s)) p.W (p.G Q.length s)
      (qAt lay.cat.qubits) (fun i => qAt lay.car.qubits (i - 1)) isCarry
  refine ⟨?_, htof, hands, rfl, rfl, hpeak⟩
  exact
    { cost_exact :=
        { peak_eq := rfl
          toffoli_eq := htof
          texact_eq := rfl
          err_sound := hE }
      peak_def := fun _ => rfl
      live_out := hafter
      coherent_spec := fun _ => rfl
      adjointable_spec := fun _ => ⟨rfl, rfl⟩
      clean_spec := fun _ => rfl
      wf_den := hwf }

end ForShor.Lowering.Construct.LeafForm
