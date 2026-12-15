/-
Provenance (W1 task T6, lowered pieces). New, by hand, against ForShor's L-generic readiness modules
(`Lowerer/Shor/Readiness/{Primitives,Step1,Step2}.lean`, `Lowerer/Compiler.lean`, 7cbf0752d); no QW
`LoweredAlg1*` / `BalancedCopy` (HG7 R5). The IQFT stage follows the pattern of ForShor's
`lowered_step1_ready_and_full_clean`.
-/
import ForShor.Extensions.W1.Targets
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.ModMul

/-!
# W1: the lowered window equals the window (T6)

`loweredWindowEq_holds : LoweredWindowEq qs s` (`W1/Statement.lean`): on the span of the valid kets whose data, work
and scratch reserves are entirely zero, the lowered W1 window `Wlow` (every non-PTP piece through ForShor's compiler
over the ancilla-free lowerer `ofPolicyShaved s.P`, the PTPs as `PTP.ptpU`) equals the window `W`.

The invariant carried is ForShor's `ShorConcreteCleanState` with an empty exponent register: scratch (active and
reserve), the data reserve after the carry, and the work reserve are zero.
- The lookups and Hadamards are classical (`Classical`, so no workspace obligation) and keep it.
- The PTPs are diagonal.
- Steps 2–4 are ForShor's readiness theorems.
- The two QFT stages are discharged from the invariant (`threeRegsCleanState_to_QFTWorkspaceCleanState`).
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Pieces Shor.W1.Step Shor.W1.Setup

namespace Shor.W1.Lowered

/-! ## Classical gates have no lowering obligation -/

/-- Gates built from `id`, `X`, `H`, `CNOT`, `Toffoli`, `seq` and `adj`. -/
def Classical : Gate → Prop
  | .id => True
  | .X _ => True
  | .H _ => True
  | .CNOT _ _ => True
  | .Toffoli _ _ _ => True
  | .seq a b => Classical a ∧ Classical b
  | .adj a => Classical a
  | _ => False

theorem classical_clean {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) :
    ∀ (G : Gate), Classical G → ∀ (hws : L.GateWorkspaceOK G) (ψ : qs.State),
      L.GateWorkspaceCleanState qs G hws ψ := by
  intro G
  induction G with
  | seq U V ihU ihV =>
    intro hc hws ψ
    exact ⟨ihU hc.1 hws.1 ψ, ihV hc.2 hws.2 _⟩
  | adj U ihU =>
    intro hc hws ψ
    exact ihU hc hws _
  | id => intro _ _ _; trivial
  | X _ => intro _ _ _; trivial
  | H _ => intro _ _ _; trivial
  | CNOT _ _ => intro _ _ _; trivial
  | Toffoli _ _ _ => intro _ _ _; trivial
  | _ => intro hc; exact hc.elim

theorem classical_seqList (l : List Gate) (h : ∀ g ∈ l, Classical g) : Classical (Lookup.seqList l) := by
  induction l with
  | nil => trivial
  | cons g l ih =>
    exact ⟨h g (by simp), ih fun g' hg' => h g' (by simp [hg'])⟩

theorem classical_lookupGate (A L anc : Reg) (T : ℕ → ℕ) : Classical (Lookup.lookupGate A L anc T) := by
  unfold Lookup.lookupGate
  split_ifs
  · refine classical_seqList _ fun g hg => ?_
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hg
    trivial
  · refine classical_seqList _ fun g hg => ?_
    have := Lookup.lookupGates_elem A L anc T g hg
    cases g <;> trivial

theorem classical_H_reg (r : Reg) : Classical (H_reg r) := by
  unfold H_reg
  suffices h : ∀ (l : List ℕ) (acc : Gate), Classical acc →
      Classical (l.foldl (fun acc q => Gate.H q ;; acc) acc) from h _ _ trivial
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons p l ih => intro acc h; exact ih _ ⟨trivial, h⟩

/-! ## The invariant -/

/-- The empty exponent register. -/
def x0 : ExtReg := ExtReg.ofReg Reg.empty

theorem x0_owned : x0.ownedQubits = [] := by
  simp [x0, ExtReg.ofReg, ExtReg.ownedQubits, Reg.empty]

theorem x0_disj (e : ExtReg) : x0.OwnedDisjoint e := by
  unfold ExtReg.OwnedDisjoint
  rw [x0_owned]
  intro q h
  simp at h

end Shor.W1.Lowered

namespace Shor.W1.Setup

open Shor.W1.Lowered

variable {η : ℝ} (s : Setup η)

/-- The carried invariant (ForShor's concrete clean state, empty exponent register). -/
abbrev Cs (qs : QSemantics) [RegEncoding qs.Basis] : qs.State → Prop :=
  ShorConcreteCleanState qs x0 s.env.data s.env.work s.env.scratch (x0_disj _)

theorem mem_esc {q : ℕ} (h : q ∈ (exponentScratchCleanReg x0 s.env.scratch (x0_disj _)).qubits) :
    q ∈ s.env.scratch.ownedQubits := by
  simpa [exponentScratchCleanReg, Reg.append, ExtReg.ownedReg, ExtReg.ownedQubits, x0, ExtReg.ofReg,
    Reg.empty] using h

theorem work_scratch : s.env.work.ownedQubits.Disjoint s.env.scratch.ownedQubits :=
  s.step4.work_scratch_disjoint

/-- Preservation of a three-register clean state by a gate that writes none of the three registers. -/
theorem three_frame {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] (G : Gate)
    (hG : G.noIdeal = true) {r₁ r₂ r₃ : Reg} (h₁ : ∀ q ∈ r₁.qubits, q ∉ G.writes)
    (h₂ : ∀ q ∈ r₂.qubits, q ∉ G.writes) (h₃ : ∀ q ∈ r₃.qubits, q ∉ G.writes) {ψ : qs.State}
    (hc : ThreeRegsCleanState qs r₁ r₂ r₃ ψ) : ThreeRegsCleanState qs r₁ r₂ r₃ (qs.eval G ψ) := by
  refine cleanClosure_eval G hG (fun b b' hb => ?_) hc
  show FreshZero r₁ b ∧ FreshZero r₂ b ∧ FreshZero r₃ b ↔ FreshZero r₁ b' ∧ FreshZero r₂ b' ∧ FreshZero r₃ b'
  unfold FreshZero
  rw [agree_toNat h₁ hb, agree_toNat h₂ hb, agree_toNat h₃ hb]

/-- The three registers of the invariant avoid the work register's active qubits. -/
theorem regs_not_work {q : ℕ} (hq : q ∈ s.env.work.active.qubits) :
    q ∉ (exponentScratchCleanReg x0 s.env.scratch (x0_disj _)).qubits ∧
      q ∉ (s.env.data.reserve.drop 1).qubits ∧ q ∉ s.env.work.reserve.qubits := by
  have hwo : q ∈ s.env.work.ownedQubits := List.mem_append_left _ hq
  refine ⟨fun h => s.work_scratch hwo (s.mem_esc h), fun h => ?_, fun h => ?_⟩
  · exact s.data_work_disj (List.mem_append_right _ (List.mem_of_mem_drop h)) hwo
  · exact s.env.work.active_reserve_disjoint hq h

section Pieces

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- `Lj = 0`-free form of the input predicate: the invariant's basis condition and clean lookup ancillas. -/
def Pin (b : qs.Basis) : Prop :=
  (FreshZero (exponentScratchCleanReg x0 s.env.scratch (x0_disj _)) b ∧
    FreshZero (s.env.data.reserve.drop 1) b ∧ FreshZero s.env.work.reserve b) ∧
  RegEncoding.toNat s.anc b = 0

omit [LowerGateClass qs] in
theorem C_LKJ [LowerGateClass qs] {ψ : qs.State} (h : CleanClosure (s.Pin) ψ) : s.Cs qs (qs.eval s.LKJ ψ) := by
  refine cc_map (evalL s.LKJ) (fun b hb => ?_) h
  rw [evalL_apply, LKJ, Lookup.eval_lookupGate_ket _ _ _ _ s.A_Lj s.A_anc s.Lj_anc s.anc_width
    (fun a _ => s.Tj_ASize a) b hb.2]
  refine CleanClosure.ket _ ⟨?_, ?_, ?_⟩
  · unfold FreshZero
    rw [Lookup.toNat_xorWrite_disjoint (fun q h1 h2 => s.L_scratch h2 (s.mem_esc h1))]
    exact hb.1.1
  · unfold FreshZero
    rw [Lookup.toNat_xorWrite_disjoint
      (fun q h1 h2 => s.L_data h2 (List.mem_append_right _ (List.mem_of_mem_drop h1)))]
    exact hb.1.2.1
  · unfold FreshZero
    rw [Lookup.toNat_xorWrite_disjoint (fun q h1 h2 => s.L_work h2 (List.mem_append_right _ h1))]
    exact hb.1.2.2

omit [LowerGateClass qs] in
theorem C_GH [LowerGateClass qs] {ψ : qs.State} (h : s.Cs qs ψ) : s.Cs qs (qs.eval s.GH ψ) :=
  three_frame s.GH (H_reg_noIdeal _)
    (fun _ hq hw => (s.regs_not_work (H_reg_writes _ hw)).1 hq)
    (fun _ hq hw => (s.regs_not_work (H_reg_writes _ hw)).2.1 hq)
    (fun _ hq hw => (s.regs_not_work (H_reg_writes _ hw)).2.2 hq) h

theorem C_U1 {ψ : qs.State} (h : s.Cs qs ψ) :
    s.Cs qs (LowerGateClass.evalL (qs := qs) (PTP.ptpU s.Pt s.P s.φ s.L1 s.env.data.active s.env.work.active) ψ) :=
  PTP.ptpU_cc qs s.Pt_check s.P_adm _ s.ops1 h

theorem writes_IQFT (r : ExtReg) {q : ℕ} (h : q ∈ (IQFT r).writes) : q ∈ r.active.qubits := by
  simpa [IQFT, Gate.writes] using h

omit [LowerGateClass qs] in
theorem C_GQ1 [LowerGateClass qs] {ψ : qs.State} (h : s.Cs qs ψ) : s.Cs qs (qs.eval s.GQ1 ψ) :=
  three_frame s.GQ1 rfl
    (fun _ hq hw => (s.regs_not_work (writes_IQFT _ hw)).1 hq)
    (fun _ hq hw => (s.regs_not_work (writes_IQFT _ hw)).2.1 hq)
    (fun _ hq hw => (s.regs_not_work (writes_IQFT _ hw)).2.2 hq) h

omit [LowerGateClass qs] in
theorem C_GQ5 [LowerGateClass qs] {ψ : qs.State} (h : s.Cs qs ψ) : s.Cs qs (qs.eval s.GQ5 ψ) :=
  three_frame s.GQ5 rfl
    (fun _ hq hw => (s.regs_not_work (writes_IQFT _ hw)).1 hq)
    (fun _ hq hw => (s.regs_not_work (writes_IQFT _ hw)).2.1 hq)
    (fun _ hq hw => (s.regs_not_work (writes_IQFT _ hw)).2.2 hq) h

/-! ### Lowered pieces -/

abbrev Lw : PhaseProductLowerer := PhaseProductLowerer.ofPolicyShaved s.P

theorem hP : (s.Lw).policy.Admissible := s.P_adm

theorem low_classical (G : Gate) (hc : Classical G) (hws : (s.Lw).GateWorkspaceOK G) (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) ((s.Lw).lowerGate G hws) ψ = qs.eval G ψ :=
  PhaseProductLowerer.lowerGate_correct qs _ s.hP G hws ψ (classical_clean _ G hc hws ψ)

theorem low_GQ1 (hws : (s.Lw).GateWorkspaceOK s.GQ1) {ψ : qs.State} (h : s.Cs qs ψ) :
    LowerGateClass.evalL (qs := qs) ((s.Lw).lowerGate s.GQ1 hws) ψ = qs.eval s.GQ1 ψ := by
  have hHigh : s.Cs qs (qs.eval s.GQ1 ψ) := s.C_GQ1 h
  have hQFT : QFTWorkspaceCleanState qs (PhaseProductLowerer.qftXWork s.Lw s.ws1.zExt)
      (PhaseProductLowerer.qftZWork s.Lw s.ws1.zExt) (qs.eval s.GQ1 ψ) :=
    PhaseProductLowerer.threeRegsCleanState_to_QFTWorkspaceCleanState s.Lw s.ws1.zExt rfl hHigh
  have hclean : (s.Lw).GateWorkspaceCleanState qs s.GQ1 hws ψ := by
    simpa [GQ1, IQFT, PhaseProductLowerer.GateWorkspaceCleanState] using hQFT
  exact PhaseProductLowerer.lowerGate_correct qs _ s.hP _ hws ψ hclean

theorem low_GQ5 (hws : (s.Lw).GateWorkspaceOK s.GQ5) {ψ : qs.State} (h : s.Cs qs ψ) :
    LowerGateClass.evalL (qs := qs) ((s.Lw).lowerGate s.GQ5 hws) ψ = qs.eval s.GQ5 ψ := by
  have hQFT : QFTWorkspaceCleanState qs (PhaseProductLowerer.qftXWork s.Lw s.ws5.zExt)
      (PhaseProductLowerer.qftZWork s.Lw s.ws5.zExt) ψ :=
    PhaseProductLowerer.threeRegsCleanState_to_QFTWorkspaceCleanState s.Lw s.ws5.zExt rfl h
  have hinv : qs.eval (IQFT s.ws5.zExt) (qs.eval (Gate.adj (IQFT s.ws5.zExt)) ψ) = ψ :=
    eval_adj_right_inv _ rfl ψ
  have hinv' : qs.eval (Gate.adj (Gate.QFT s.ws5.zExt)) (qs.eval (Gate.adj (Gate.adj (Gate.QFT s.ws5.zExt))) ψ) = ψ :=
    hinv
  have hclean : (s.Lw).GateWorkspaceCleanState qs s.GQ5 hws ψ := by
    show (s.Lw).GateWorkspaceCleanState qs (Gate.QFT s.ws5.zExt) hws
      (qs.eval (Gate.adj (Gate.QFT s.ws5.zExt)) (qs.eval (Gate.adj (Gate.adj (Gate.QFT s.ws5.zExt))) ψ))
    rw [hinv']
    exact hQFT
  exact PhaseProductLowerer.lowerGate_correct qs _ s.hP _ hws ψ hclean

theorem carrier_data :
    (shorConcreteCarrier x0 s.env.scratch (x0_disj _)).OwnedDisjoint s.env.data :=
  shorConcreteCarrier_ownedDisjoint_right x0 s.env.scratch s.env.data (x0_disj _) (x0_disj _)
    (fun _ h1 h2 => s.data_scratch h2 h1)

theorem low_G2 (hws : (s.Lw).GateWorkspaceOK s.G2) {ψ : qs.State} (h : s.Cs qs ψ) :
    LowerGateClass.evalL (qs := qs) ((s.Lw).lowerGate s.G2 hws) ψ = qs.eval s.G2 ψ ∧
      s.Cs qs (qs.eval s.G2 ψ) := by
  have hr := PhaseProductLowerer.lowered_step2_ready_and_carry_clean qs s.Lw s.hP
    (shorConcreteCarrier x0 s.env.scratch (x0_disj _)) s.env.data s.env.work s.env.N s.carrier_data
    s.env.circuit_workspace hws ψ h
  have he := PhaseProductLowerer.lowerGate_correct qs _ s.hP _ hws ψ hr.1
  refine ⟨he, ?_⟩
  have h2 : s.Cs qs (LowerGateClass.evalL (qs := qs) ((s.Lw).lowerGate s.G2 hws) ψ) := hr.2
  rw [he] at h2
  exact h2

theorem flag_not_x0 : s.flag ∉ x0.ownedQubits := by rw [x0_owned]; simp

theorem low_G3 (hws : (s.Lw).GateWorkspaceOK s.G3) {ψ : qs.State} (h : s.Cs qs ψ) :
    LowerGateClass.evalL (qs := qs) ((s.Lw).lowerGate s.G3 hws) ψ = qs.eval s.G3 ψ ∧
      s.Cs qs (qs.eval s.G3 ψ) := by
  have hr := PhaseProductLowerer.lowered_step3_ready_and_clean s.Lw s.hP x0 s.env.data s.env.work
    s.env.scratch s.env.N s.flag (x0_disj _) (x0_disj _) s.env.circuit_workspace s.flag_not_x0 s.step4 hws ψ h
  have he := PhaseProductLowerer.lowerGate_correct qs _ s.hP _ hws ψ hr.1
  refine ⟨he, ?_⟩
  have h2 : s.Cs qs (LowerGateClass.evalL (qs := qs) ((s.Lw).lowerGate s.G3 hws) ψ) := hr.2
  rw [he] at h2
  exact h2

theorem low_G4 (hws : (s.Lw).GateWorkspaceOK s.G4) {ψ : qs.State} (h : s.Cs qs ψ) :
    LowerGateClass.evalL (qs := qs) ((s.Lw).lowerGate s.G4 hws) ψ = qs.eval s.G4 ψ ∧
      s.Cs qs (qs.eval s.G4 ψ) := by
  have hr := PhaseProductLowerer.lowered_step4_ready_and_clean s.Lw s.hP x0 s.env.data s.env.work
    s.env.scratch s.env.N s.flag (x0_disj _) (x0_disj _) (x0_disj _) s.env.circuit_workspace s.flag_not_x0
    s.step4 hws ψ h
  have he := PhaseProductLowerer.lowerGate_correct qs _ s.hP _ hws ψ hr.1
  refine ⟨he, ?_⟩
  have h2 : s.Cs qs (LowerGateClass.evalL (qs := qs) ((s.Lw).lowerGate s.G4 hws) ψ) := hr.2
  rw [he] at h2
  exact h2

end Pieces

/-! ## The input -/

theorem toNat_zero_of_bits {Basis : Type*} [RegEncoding Basis] (r : Reg) {b : Basis}
    (h : ∀ q ∈ r.qubits, RegEncoding.bit q b = false) : RegEncoding.toNat r b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < r.width
  · rw [← Lookup.bit_qAt r b hi]
    exact h _ (Lookup.qAt_mem r hi)
  · have hlt := RegEncoding.toNat_lt_ASize r b
    have hle : 2 ^ r.width ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [ASize, regSize] at hlt
    exact Nat.testBit_eq_false_of_lt (by omega)

theorem reserve_bits {Basis : Type*} [RegEncoding Basis] (e : ExtReg) {b : Basis}
    (h : e.FreshFor e.capacity b) : ∀ q ∈ e.reserve.qubits, RegEncoding.bit q b = false := by
  intro q hq
  unfold ExtReg.FreshFor FreshZero at h
  refine Setup.bits_zero_of_toNat_zero _ h q ?_
  show q ∈ e.reserve.qubits.take e.reserve.qubits.length
  rw [List.take_length]
  exact hq

theorem pin_of_valid {qs : QSemantics} [RegEncoding qs.Basis] {b : qs.Basis}
    (hb : s.Valid qs b ∧ s.env.data.FreshFor s.env.data.capacity b ∧
      s.env.work.FreshFor s.env.work.capacity b ∧ s.env.scratch.FreshFor s.env.scratch.capacity b) :
    s.Pin b := by
  obtain ⟨⟨⟨⟨-, -, -, -, -⟩, hsa, -⟩, -, hanc⟩, hd, hw, hs⟩ := hb
  refine ⟨⟨?_, ?_, ?_⟩, hanc⟩
  · refine toNat_zero_of_bits _ fun q hq => ?_
    have ho := s.mem_esc hq
    rcases List.mem_append.1 ho with ha | hr
    · exact Setup.bits_zero_of_toNat_zero _ hsa q ha
    · exact reserve_bits _ hs q hr
  · exact toNat_zero_of_bits _ fun q hq => reserve_bits _ hd q (List.mem_of_mem_drop hq)
  · exact toNat_zero_of_bits _ fun q hq => reserve_bits _ hw q hq

/-! ## T6 -/

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem wlow_eq {h : LowWS s} {ψ : qs.State} (hin : CleanClosure s.Pin ψ) :
    LowerGateClass.evalL (qs := qs) (Wlow s h) ψ = s.W qs ψ := by
  have h1 := s.C_LKJ hin
  have h2 := s.C_GH h1
  have h3 := s.C_U1 h2
  have h4 := s.C_GQ1 h3
  have h5 := (s.low_G2 h.hG2 h4).2
  have h6 := (s.low_G3 h.hG3 h5).2
  have h7 := (s.low_G4 h.hG4 h6).2
  have eL := s.low_classical (qs := qs) s.LKJ (classical_lookupGate _ _ _ _) h.hLKJ
  have eH := s.low_classical (qs := qs) s.GH (classical_H_reg _) h.hGH
  have eHa := s.low_classical (qs := qs) (Gate.adj s.GH) (classical_H_reg _) h.hGHa
  rw [W_apply]
  simp only [Wlow, LowerGateClass.evalL_seq, eL, eH, eHa]
  rw [s.low_GQ1 h.hGQ1 h3, (s.low_G2 h.hG2 h4).1, (s.low_G3 h.hG3 h5).1, (s.low_G4 h.hG4 h6).1,
    s.low_GQ5 h.hGQ5 h7]
  all_goals rfl

/-- **T6. The lowered W1 window equals the window** on reserve-clean valid states. -/
theorem loweredWindowEq_holds : LoweredWindowEq qs s := by
  intro h ψ hψ
  exact s.wlow_eq (cc_mono (fun _ hb => s.pin_of_valid hb) (cc_of_mem_span hψ))

end Shor.W1.Setup

/-! ## Axioms (pinned) -/

/-- info: 'Shor.W1.Setup.loweredWindowEq_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.Setup.loweredWindowEq_holds
