/-
Provenance (W1 round 8, by hand). T6 composed into the run: the record law of the LOWERED W1 semiclassical circuit
equals the Gate-level one, hence the sharp run statement for the lowered circuit.
-/
import ForShor.Extensions.W1.Proofs.RunSharpE
import ForShor.Extensions.W1.Lowered
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Lowering

/-!
# The lowered W1 circuit

* `windowReadoutL L A Ul M` (`MLowGate`): ForShor's windowed semiclassical readout with every Gate part lowered by
  `L` (register Hadamards through `L.lowerGate`; the readout `H`, `X` as `LowGate`s) and window `i`'s gate the
  `LowGate` `Ul i`; `scLawL` its record law.
* `readoutL_eq`: if on an invariant `CleanClosure Pr` (a basis predicate independent of the pool qubits) every
  `Ul i` equals `U i` and `U i` keeps the invariant, the lowered and the Gate-level runs agree on every branch.
* `Setup.W_J`, `Setup.low_window`: W1's invariant `Jb = Pin ∧ AF` (scratch, the data reserve after the carry, the
  work reserve, the lookup ancillas and the sign qubits zero) is kept by the window, and on it the lowered window
  `Wlow` (T6) equals the Gate window `WG`.
* `w1Low ws hws`, `w1_lowered_law_eq`: the lowered W1 circuit on the pools has the Gate-level record law.

`cc_inter` (clean closures of two basis predicates intersect to the closure of the conjunction, by orthonormality
of the kets) is the one generic fact added.
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Pieces Shor.W1.Step Shor.W1.Setup Shor.W1.Chain Shor.W1.Lowered

namespace Shor.W1.Low

section CC

variable {qs : QSemantics} [RegEncoding qs.Basis]

theorem cc_rep {P : qs.Basis → Prop} {ψ : qs.State} (h : CleanClosure P ψ) :
    ∃ (S : Finset qs.Basis) (c : qs.Basis → ℂ), (∀ b ∈ S, P b) ∧ ψ = ∑ b ∈ S, c b • qs.ket b := by
  classical
  induction h with
  | zero => exact ⟨∅, fun _ => 0, by simp, by simp⟩
  | ket b hb => exact ⟨{b}, fun _ => 1, by simpa using hb, by simp⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨S1, c1, h1, e1⟩ := ih1
    obtain ⟨S2, c2, h2, e2⟩ := ih2
    refine ⟨S1 ∪ S2, fun b => (if b ∈ S1 then c1 b else 0) + (if b ∈ S2 then c2 b else 0), ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_union.1 hb with h | h
      · exact h1 b h
      · exact h2 b h
    · rw [e1, e2]
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
        Finset.union_inter_cancel_right]
  | smul a _ ih =>
    obtain ⟨S, c, hS, e⟩ := ih
    exact ⟨S, fun b => a * c b, hS, by rw [e, Finset.smul_sum]; simp [mul_smul]⟩

open Classical in
omit [RegEncoding qs.Basis] in
theorem inner_ket_sum [RegEncoding qs.Basis] (S : Finset qs.Basis) (c : qs.Basis → ℂ) (b : qs.Basis) :
    inner ℂ (qs.ket b) (∑ b' ∈ S, c b' • qs.ket b') = if b ∈ S then c b else 0 := by
  classical
  have hk : ∀ b', inner ℂ (qs.ket b) (qs.ket b') = if b = b' then 1 else 0 := fun b' => by
    split_ifs with h
    · exact qs.ket_inner_eq_of_eq h
    · exact qs.ket_inner_eq_zero_of_ne h
  rw [inner_sum]
  simp only [inner_smul_right, hk, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

theorem cc_inner_zero {Q : qs.Basis → Prop} {ψ : qs.State} (h : CleanClosure Q ψ) {b : qs.Basis}
    (hb : ¬ Q b) : inner ℂ (qs.ket b) ψ = 0 := by
  induction h with
  | zero => exact inner_zero_right _
  | ket b' hb' => exact qs.ket_inner_eq_zero_of_ne (fun e => hb (e ▸ hb'))
  | add _ _ ih1 ih2 => rw [inner_add_right, ih1, ih2, add_zero]
  | smul a _ ih => rw [inner_smul_right, ih, mul_zero]

/-- **Clean closures intersect** to the closure of the conjunction. -/
theorem cc_inter {P Q : qs.Basis → Prop} {ψ : qs.State} (hP : CleanClosure P ψ) (hQ : CleanClosure Q ψ) :
    CleanClosure (fun b => P b ∧ Q b) ψ := by
  classical
  obtain ⟨S, c, hS, rfl⟩ := cc_rep hP
  refine Finset.sum_induction _ (CleanClosure (fun b => P b ∧ Q b)) (fun _ _ h1 h2 => CleanClosure.add h1 h2)
    CleanClosure.zero (fun b hb => ?_)
  by_cases hc : c b = 0
  · rw [hc, zero_smul]; exact CleanClosure.zero
  · have hq : Q b := by
      by_contra hn
      have := cc_inner_zero hQ hn
      rw [inner_ket_sum] at this
      simp only [hb, ite_true] at this
      exact hc this
    exact CleanClosure.smul _ (CleanClosure.ket b ⟨hS b hb, hq⟩)

variable [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
theorem cc_measProj [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    {P : qs.Basis → Prop} (r : Reg) (o : ℕ) {ψ : qs.State} (h : CleanClosure P ψ) :
    CleanClosure P (MeasureClass.measProj (qs := qs) r o ψ) := by
  induction h with
  | zero => rw [map_zero]; exact CleanClosure.zero
  | ket b hb =>
    rw [MeasureClass.measProj_ket]
    split_ifs
    · exact CleanClosure.ket b hb
    · exact CleanClosure.zero
  | add _ _ ih1 ih2 => rw [map_add]; exact CleanClosure.add ih1 ih2
  | smul a _ ih => rw [map_smul]; exact CleanClosure.smul a ih

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
theorem cc_phase [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    {P : qs.Basis → Prop} (q : ℕ) (θ : Angle) {ψ : qs.State} (h : CleanClosure P ψ) :
    CleanClosure P (LowerGateClass.evalL (qs := qs) (LowGate.Phase q θ) ψ) := by
  induction h with
  | zero =>
    have := LowerGateClass.evalL_smul (qs := qs) (LowGate.Phase q θ) 0 (0 : qs.State)
    rw [zero_smul, zero_smul] at this
    rw [this]; exact CleanClosure.zero
  | ket b hb =>
    rw [LowerGateClass.evalL_Phase_ket]
    split_ifs
    · exact CleanClosure.smul _ (CleanClosure.ket b hb)
    · exact CleanClosure.ket b hb
  | add _ _ ih1 ih2 => rw [LowerGateClass.evalL_add]; exact CleanClosure.add ih1 ih2
  | smul a _ ih => rw [LowerGateClass.evalL_smul]; exact CleanClosure.smul a ih

omit [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
theorem agree_mono [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    {S T : List ℕ} (h : ∀ q ∈ S, q ∈ T) {b b' : qs.Basis} (hb : Agree S b b') : Agree T b b' :=
  fun q hq => hb q (fun hs => hq (h q hs))

theorem cc_gate {P : qs.Basis → Prop} {T : List ℕ} (hP : ∀ b b', Agree T b b' → (P b ↔ P b')) (G : Gate)
    (hG : G.noIdeal = true) (hw : ∀ q ∈ G.writes, q ∈ T) {ψ : qs.State} (h : CleanClosure P ψ) :
    CleanClosure P (qs.eval G ψ) :=
  cleanClosure_eval G hG (fun b b' hb => hP b b' (agree_mono hw hb)) h

theorem cc_measureResetBranch {P : qs.Basis → Prop} {T : List ℕ} (hP : ∀ b b', Agree T b b' → (P b ↔ P b'))
    {q : ℕ} (hq : q ∈ T) (bo : Bool) {ψ : qs.State} (h : CleanClosure P ψ) :
    CleanClosure P (measureResetBranch q bo ψ) := by
  unfold measureResetBranch
  split_ifs
  · exact cc_gate hP (Gate.X q) rfl (fun q' h' => by simp [Gate.writes] at h'; exact h' ▸ hq) (cc_measProj _ _ h)
  · exact cc_measProj _ _ h

end CC

/-! ## The lowered readout -/

section Readout

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

theorem classical_ws (L : PhaseProductLowerer) : ∀ (G : Gate), Classical G → L.GateWorkspaceOK G := by
  intro G
  induction G with
  | seq U V ihU ihV => intro hc; exact ⟨ihU hc.1, ihV hc.2⟩
  | adj U ihU => intro hc; exact ihU hc
  | id => intro _; trivial
  | X _ => intro _; trivial
  | H _ => intro _; trivial
  | CNOT _ _ => intro _; trivial
  | Toffoli _ _ _ => intro _; trivial
  | _ => intro hc; exact hc.elim

/-- The register Hadamards, lowered. -/
def HregL (L : PhaseProductLowerer) (r : Reg) : LowGate :=
  L.lowerGate (H_reg r) (classical_ws L _ (classical_H_reg r))

/-- The bit-sequential readout of one window, lowered. -/
def windowBitsL (A : Reg) (P : ℕ) : ℕ → MLowGate
  | 0 => .unitary LowGate.id
  | j + 1 =>
      let q := Lookup.qAt A (A.width - 1 - j)
      .seq (windowBitsL A P j) (.seq (.ffPhase q (P + j)) (.seq (.unitary (LowGate.H q)) (.measureReset q)))

/-- One window round, lowered, with window gate `U`. -/
def windowRoundL (L : PhaseProductLowerer) (A : Reg) (U : LowGate) (P : ℕ) : MLowGate :=
  .seq (.unitary (HregL L A)) (.seq (.unitary U) (windowBitsL A P A.width))

/-- **The lowered windowed semiclassical readout.** -/
def windowReadoutL (L : PhaseProductLowerer) (A : ℕ → Reg) (U : ℕ → LowGate) : ℕ → MLowGate
  | 0 => .unitary LowGate.id
  | i + 1 => .seq (windowReadoutL L A U i) (windowRoundL L (A i) (U i) (windowOffset A i))

variable (qs) in
/-- The record law of the lowered readout. -/
noncomputable def scLawL (L : PhaseProductLowerer) (A : ℕ → Reg) (U : ℕ → LowGate) (M : ℕ) (b₀ : qs.Basis)
    (o : ℕ) : ℝ :=
  ∑' r : Record, if r.length = windowOffset A M ∧ readoutOfRecord r = o then
    recordProb ((windowReadoutL L A U M).eval (MState.init (qs.ket b₀))) r else 0

theorem qAt_mem (A : Reg) {t : ℕ} (ht : t < A.width) : Lookup.qAt A t ∈ A.qubits := by
  unfold Lookup.qAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  exact List.getElem_mem ht

omit [MeasureClass qs] in
theorem evalL_H [MeasureClass qs] {L : PhaseProductLowerer} (hL : L.policy.Admissible) (q : ℕ) (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) (LowGate.H q) ψ = qs.eval (Gate.H q) ψ :=
  PhaseProductLowerer.lowerGate_correct qs L hL (Gate.H q) trivial ψ trivial

omit [MeasureClass qs] in
theorem evalL_HregL [MeasureClass qs] {L : PhaseProductLowerer} (hL : L.policy.Admissible) (r : Reg) (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) (HregL L r) ψ = qs.eval (H_reg r) ψ :=
  PhaseProductLowerer.lowerGate_correct qs L hL _ _ ψ (classical_clean L _ (classical_H_reg r) _ ψ)

variable {L : PhaseProductLowerer} (hL : L.policy.Admissible)
include hL

theorem bits_eq (A : Reg) (P : ℕ) {Pr : qs.Basis → Prop}
    (hfr : ∀ b b', Agree A.qubits b b' → (Pr b ↔ Pr b')) :
    ∀ j, j ≤ A.width → ∀ ψ : MState qs, (∀ r, CleanClosure Pr (ψ r)) →
      (windowBitsL A P j).eval ψ = (windowBits A P j).eval ψ ∧
        ∀ r, CleanClosure Pr ((windowBits A P j).eval ψ r) := by
  intro j
  induction j with
  | zero =>
    intro _ ψ hψ
    refine ⟨funext fun r => ?_, fun r => ?_⟩
    · show LowerGateClass.evalL (qs := qs) LowGate.id (ψ r) = qs.eval Gate.id (ψ r)
      rw [LowerGateClass.evalL_id, eval_id]
    · show CleanClosure Pr (qs.eval Gate.id (ψ r))
      rw [eval_id]; exact hψ r
  | succ j ih =>
    intro hj ψ hψ
    obtain ⟨e1, i1⟩ := ih (by omega) ψ hψ
    have hq : Lookup.qAt A (A.width - 1 - j) ∈ A.qubits := qAt_mem A (by omega)
    set q := Lookup.qAt A (A.width - 1 - j)
    set φ := (windowBits A P j).eval ψ
    have hHw : ∀ q' ∈ (Gate.H q).writes, q' ∈ A.qubits := fun q' h' => by
      simp [Gate.writes] at h'; exact h' ▸ hq
    refine ⟨?_, fun r => ?_⟩
    · show (MLowGate.measureReset q).eval ((MLowGate.unitary (LowGate.H q)).eval
          ((MLowGate.ffPhase q (P + j)).eval ((windowBitsL A P j).eval ψ))) =
        (MGate.measureReset q).eval ((MGate.unitary (Gate.H q)).eval
          ((MGate.ffPhase q (P + j)).eval φ))
      rw [e1]
      funext r
      simp only [MLowGate.eval, MGate.eval]
      split_ifs with hr
      · rfl
      · rw [measureResetBranchL_eq hL, evalL_H hL]
    · show CleanClosure Pr ((MGate.measureReset q).eval ((MGate.unitary (Gate.H q)).eval
          ((MGate.ffPhase q (P + j)).eval φ)) r)
      simp only [MGate.eval]
      split_ifs with hr
      · exact CleanClosure.zero
      · exact cc_measureResetBranch hfr hq _
          (cc_gate hfr (Gate.H q) rfl hHw (cc_phase q _ (i1 _)))

theorem round_eq (A : Reg) (U : Gate) (Ul : LowGate) (P : ℕ) {Pr : qs.Basis → Prop}
    (hfr : ∀ b b', Agree A.qubits b b' → (Pr b ↔ Pr b'))
    (hU : ∀ φ, CleanClosure Pr φ → LowerGateClass.evalL (qs := qs) Ul φ = qs.eval U φ ∧
      CleanClosure Pr (qs.eval U φ))
    (ψ : MState qs) (hψ : ∀ r, CleanClosure Pr (ψ r)) :
    (windowRoundL L A Ul P).eval ψ = (windowRound A U P).eval ψ ∧
      ∀ r, CleanClosure Pr ((windowRound A U P).eval ψ r) := by
  have h1 : ∀ r, CleanClosure Pr (qs.eval (H_reg A) (ψ r)) := fun r =>
    cc_gate hfr (H_reg A) (H_reg_noIdeal A) (fun q h => H_reg_writes A h) (hψ r)
  have e1 : (MLowGate.unitary (HregL L A)).eval ψ = (MGate.unitary (H_reg A)).eval ψ := by
    funext r; exact evalL_HregL hL A (ψ r)
  have e2 : (MLowGate.unitary Ul).eval ((MGate.unitary (H_reg A)).eval ψ) =
      (MGate.unitary U).eval ((MGate.unitary (H_reg A)).eval ψ) := by
    funext r; exact (hU _ (h1 r)).1
  have h2 : ∀ r, CleanClosure Pr ((MGate.unitary U).eval ((MGate.unitary (H_reg A)).eval ψ) r) :=
    fun r => (hU _ (h1 r)).2
  obtain ⟨e3, h3⟩ := bits_eq hL A P hfr A.width le_rfl _ h2
  refine ⟨?_, h3⟩
  show (windowBitsL A P A.width).eval ((MLowGate.unitary Ul).eval ((MLowGate.unitary (HregL L A)).eval ψ)) =
    (windowBits A P A.width).eval ((MGate.unitary U).eval ((MGate.unitary (H_reg A)).eval ψ))
  rw [e1, e2, e3]

/-- **The lowered readout agrees with the Gate-level one** on an invariant the windows keep. -/
theorem readoutL_eq (A : ℕ → Reg) (U : ℕ → Gate) (Ul : ℕ → LowGate) {Pr : qs.Basis → Prop} (M : ℕ)
    (hfr : ∀ i < M, ∀ b b', Agree (A i).qubits b b' → (Pr b ↔ Pr b'))
    (hU : ∀ i < M, ∀ φ, CleanClosure Pr φ → LowerGateClass.evalL (qs := qs) (Ul i) φ = qs.eval (U i) φ ∧
      CleanClosure Pr (qs.eval (U i) φ))
    (ψ : MState qs) (hψ : ∀ r, CleanClosure Pr (ψ r)) :
    (windowReadoutL L A Ul M).eval ψ = (windowReadout A U M).eval ψ ∧
      ∀ r, CleanClosure Pr ((windowReadout A U M).eval ψ r) := by
  induction M with
  | zero =>
    refine ⟨funext fun r => ?_, fun r => ?_⟩
    · show LowerGateClass.evalL (qs := qs) LowGate.id (ψ r) = qs.eval Gate.id (ψ r)
      rw [LowerGateClass.evalL_id, eval_id]
    · show CleanClosure Pr (qs.eval Gate.id (ψ r))
      rw [eval_id]; exact hψ r
  | succ M ih =>
    obtain ⟨e1, h1⟩ := ih (fun i hi => hfr i (by omega)) (fun i hi => hU i (by omega))
    obtain ⟨e2, h2⟩ := round_eq hL (A M) (U M) (Ul M) (windowOffset A M) (hfr M (by omega)) (hU M (by omega))
      _ h1
    refine ⟨?_, h2⟩
    show (windowRoundL L (A M) (Ul M) (windowOffset A M)).eval ((windowReadoutL L A Ul M).eval ψ) =
      (windowRound (A M) (U M) (windowOffset A M)).eval ((windowReadout A U M).eval ψ)
    rw [e1, e2]

/-- The lowered record law is the Gate-level one. -/
theorem scLawL_eq (A : ℕ → Reg) (U : ℕ → Gate) (Ul : ℕ → LowGate) {Pr : qs.Basis → Prop} (M : ℕ)
    (hfr : ∀ i < M, ∀ b b', Agree (A i).qubits b b' → (Pr b ↔ Pr b'))
    (hU : ∀ i < M, ∀ φ, CleanClosure Pr φ → LowerGateClass.evalL (qs := qs) (Ul i) φ = qs.eval (U i) φ ∧
      CleanClosure Pr (qs.eval (U i) φ))
    (b₀ : qs.Basis) (hb : Pr b₀) (o : ℕ) :
    scLawL qs L A Ul M b₀ o = scLaw qs A U M b₀ o := by
  have hψ : ∀ r, CleanClosure Pr (MState.init (qs.ket b₀) r) := fun r => by
    unfold MState.init
    split_ifs
    · exact CleanClosure.ket b₀ hb
    · exact CleanClosure.zero
  unfold scLawL scLaw
  rw [(readoutL_eq hL A U Ul M hfr hU _ hψ).1]

end Readout

end Shor.W1.Low

/-! ## W1's invariant and the lowered window -/

namespace Shor.W1.Setup

open Shor.W1.Low

variable {η : ℝ} (s : Setup η)
variable {qs : QSemantics} [RegEncoding qs.Basis]

/-- W1's lowering invariant: `Pin` (scratch, data reserve after the carry, work reserve, lookup ancillas zero) and
`AF` (lookup ancillas and sign qubits zero). -/
def Jb (b : qs.Basis) : Prop := s.Pin b ∧ s.AF b

variable [GateSemanticsFacts qs] [LowerGateClass qs]

theorem W_J (h : LowWS s) {ψ : qs.State} (hJ : CleanClosure (s.Jb (qs := qs)) ψ) :
    CleanClosure (s.Jb (qs := qs)) (s.W qs ψ) := by
  have hP : CleanClosure s.Pin ψ := cc_mono (fun _ hb => hb.1) hJ
  have hA : CleanClosure s.AF ψ := cc_mono (fun _ hb => hb.2) hJ
  -- the scratch/reserve invariant through the window, up to the final lookup
  have c1 := s.C_LKJ hP
  have c2 := s.C_GH c1
  have c3 := s.C_U1 c2
  have c4 := s.C_GQ1 c3
  have c5 := (s.low_G2 h.hG2 c4).2
  have c6 := (s.low_G3 h.hG3 c5).2
  have c7 := (s.low_G4 h.hG4 c6).2
  have c8 := s.C_GQ5 c7
  have c9 : s.Cs qs (s.U5 qs (qs.eval s.GQ5 (qs.eval s.G4 (qs.eval s.G3 (qs.eval s.G2 (qs.eval s.GQ1
      (s.U1 qs (qs.eval s.GH (qs.eval s.LKJ ψ))))))))) :=
    PTP.ptpU_cc qs s.Pt_check s.P_adm _ s.ops5 c8
  have c10 : s.Cs qs (qs.eval (Gate.adj s.GH) (s.U5 qs (qs.eval s.GQ5 (qs.eval s.G4 (qs.eval s.G3
      (qs.eval s.G2 (qs.eval s.GQ1 (s.U1 qs (qs.eval s.GH (qs.eval s.LKJ ψ)))))))))) :=
    three_frame (Gate.adj s.GH) (H_reg_noIdeal _)
      (fun q hq hw => (s.regs_not_work (H_reg_writes _ hw)).1 hq)
      (fun q hq hw => (s.regs_not_work (H_reg_writes _ hw)).2.1 hq)
      (fun q hq hw => (s.regs_not_work (H_reg_writes _ hw)).2.2 hq) c9
  -- the ancilla/sign invariant, as in `W_AF`
  have a1 := s.LKJ_AF hA
  have a2 := s.piece_AF (s.piece_GH 0) a1
  have a3 := s.U1_AF a2
  have a4 := s.piece_AF (s.piece_GQ1 0) a3
  have a5 := s.piece_AF (s.piece_G2 0) a4
  have a6 := s.piece_AF (s.piece_G3 0) a5
  have a7 := s.piece_AF (s.piece_G4 0) a6
  have a8 := s.piece_AF (s.piece_GQ5 0) a7
  have a9 : CleanClosure s.AF (s.U5 qs _) := PTP.ptpU_cc qs s.Pt_check s.P_adm _ s.ops5 a8
  have a10 := s.piece_AF (Piece.adj (s.piece_GH 0)) a9
  have hPin := cc_mono (fun b hb => (⟨hb.1, hb.2.1⟩ : s.Pin b)) (cc_inter c10 a10)
  have c11 := s.C_LKJ hPin
  have a11 := s.LKJ_AF a10
  rw [W_apply]
  exact cc_mono (fun b hb => (⟨⟨hb.1, hb.2.1⟩, hb.2⟩ : s.Jb b)) (cc_inter c11 a11)

/-- On the invariant, the lowered window (T6) is the Gate window, and the Gate window keeps the invariant. -/
theorem low_window (h : LowWS s) {ψ : qs.State} (hJ : CleanClosure (s.Jb (qs := qs)) ψ) :
    LowerGateClass.evalL (qs := qs) (Wlow s h) ψ = qs.eval s.WG ψ ∧
      CleanClosure (s.Jb (qs := qs)) (qs.eval s.WG ψ) := by
  have hW := s.WG_eq_W (cc_mono (fun _ hb => hb.2) hJ)
  refine ⟨?_, ?_⟩
  · rw [s.wlow_eq (cc_mono (fun _ hb => hb.1) hJ), hW]
  · rw [hW]; exact s.W_J h hJ

omit [GateSemanticsFacts qs] [LowerGateClass qs] in
/-- `Jb` does not depend on qubits outside Algorithm 1's registers and the lookup ancillas. -/
theorem Jb_frame [GateSemanticsFacts qs] [LowerGateClass qs] {S : List ℕ}
    (hS : ∀ q ∈ S, q ∉ s.env.data.ownedQubits ∧ q ∉ s.env.work.ownedQubits ∧ q ∉ s.env.scratch.ownedQubits ∧
      q ∉ s.anc.qubits) (b b' : qs.Basis) (hb : Agree S b b') :
    s.Jb b ↔ s.Jb b' := by
  have tn : ∀ r : Reg, (∀ q ∈ r.qubits, q ∉ S) → (RegEncoding.toNat r b = RegEncoding.toNat r b') :=
    fun r hr => Frame.toNat_congr r fun q hq => (hb q (hr q hq)).symm
  have hesc : ∀ q ∈ (exponentScratchCleanReg x0 s.env.scratch (x0_disj _)).qubits, q ∉ S :=
    fun q hq hs => (hS q hs).2.2.1 (s.mem_esc hq)
  have hdr : ∀ q ∈ (s.env.data.reserve.drop 1).qubits, q ∉ S :=
    fun q hq hs => (hS q hs).1 (List.mem_append_right _ (List.mem_of_mem_drop hq))
  have hwr : ∀ q ∈ s.env.work.reserve.qubits, q ∉ S :=
    fun q hq hs => (hS q hs).2.1 (List.mem_append_right _ hq)
  have hanc : ∀ q ∈ s.anc.qubits, q ∉ S := fun q hq hs => (hS q hs).2.2.2 hq
  have hfq : ∀ q, s.FreshQ q → q ∉ S := by
    intro q hq hs
    rcases hq with h | h
    · exact (hS q hs).1 (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    · exact (hS q hs).2.1 (List.mem_append_right _ (List.mem_of_mem_take h))
  unfold Jb Pin AF Fresh FreshZero
  rw [tn _ hesc, tn _ hdr, tn _ hwr, tn _ hanc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun q hq => by rw [hb q (hfq q hq)]; exact h3 q hq⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun q hq => by rw [← hb q (hfq q hq)]; exact h3 q hq⟩

end Shor.W1.Setup
