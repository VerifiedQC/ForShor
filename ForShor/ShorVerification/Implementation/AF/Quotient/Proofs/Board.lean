import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.Steps34
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.CensusSupport
import ForShor.ShorVerification.Implementation.AF.Quotient.Circuit
import ForShor.ShorVerification.Implementation.AF.Quotient.Statement
import ForShor.ShorVerification.Implementation.AF.Proofs.KickDiag
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5Tree
import ForShor.ShorVerification.Submission.ShaveJ5Printed

/-!
# P-Q4: the plain quotient-stream board, success bound and 2048 peak (lane Q; promoted from `sf_runs/P-Q4/run1`, 5/5)

The run proved, on wb-frozen-DL14, the board's order-finding success bound (policy and tree) and its 4,412 peak at
n = 2048 (policy and tree), with W1's Props as hypotheses (`LowStmt`, `Step3Stmt`, `Step4Stmt`, `SupportStmt`). Its route:
the quotient circuit's state equals J5's (W1 acts as J5's Steps 3-4 on every reachable state, the scratch held at zero),
then J5's certified `j5_semiclassical_correct` / `j5Tree_semiclassical_correct`; the peak walks the rounds with W1's
windows. All three judges rated it faithful ($21.63). Its declarations are here verbatim, in namespace
`Shor.AF.Quotient.PQ4` (helpers `sf_*`).

**The chain is closed**: P-Q1a (`lowStmt`), P-Q2 (`step3Stmt`, `step4Stmt`) and P-Q3 (`supportStmt`) discharge the
hypotheses, so the board statements below are unconditional.
-/

namespace Shor
namespace AF
namespace Quotient
namespace PQ4

set_option maxHeartbeats 400000

open PhaseProductLowerer

/-! ## Helper definitions (sf_) -/

/-- The lowerers J5 and its tree twin use: `ofPolicyShaved P` / `ofTreeShaved P t` for an admissible `P`. -/
def sf_J5Lowerer (L : PhaseProductLowerer) : Prop :=
  ∃ P : ShorLoweringPolicy, P.Admissible ∧
    (L = ofPolicyShaved P ∨ ∃ t : ShorLoweringTree, L = ofTreeShaved P t)

/-- Every qubit of J5's layout lies below `F` (the hypothesis `hF` of the statements). -/
def sf_Below (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m F : ℕ) : Prop :=
  ∀ q ∈ layoutQubits L inst m, q < F

/-- The bits of a basis state, as a `ModelBasis`. -/
def sf_bitsOf {qs : QSemantics.{0}} [RegEncoding qs.Basis] (b : qs.Basis) : Model.ModelBasis :=
  fun q => RegEncoding.bit q b

/-- W1's Step-4 index qubits `F+2, F+3, …`. -/
def sf_idx (work : List ℕ) (F : ℕ) : List ℕ :=
  (List.range (indexWidth work.length)).map (· + (F + 2))

/-- The invariant of the surgery induction: J5's clean-state class (scratch and spare qubits zero), and every
qubit `>= F` zero (W1's persistent `valid`, `greater`, index). -/
def sf_Inv (qs : QSemantics.{0}) [RegEncoding qs.Basis] (L : PhaseProductLowerer)
    (inst : ShorOrderFindingInstance) (m F : ℕ) : qs.State → Prop :=
  fun ψ =>
    Readout.SemiclassicalCleanState qs
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch ψ ∧
    AFP12.sf_Cl qs {q | F ≤ q} ψ

/-- `u1..u5` are the five lowered steps (`fullBoardAF 1` then `L.lowerGate`) of the J5 round with multiplier
constant `c'`, on the reference layout. -/
def sf_IsRound (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m c' : ℕ)
    (u1 u2 u3 u4 u5 : LowGate) : Prop :=
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  let ctrl := PhaseProductLowerer.Reference.referenceControl L inst m
  let hw := PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m
  let hs4 := PhaseProductLowerer.Reference.referenceStep4Workspace L inst m
  ∃ (h1 : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step1 c' inst.N ctrl RL.data RL.work hw)))
    (h2 : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step2 inst.N RL.data RL.work hw)))
    (h3 : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step3 inst.N (RL.data.grow 1) RL.scratch RL.flag)))
    (h4 : L.GateWorkspaceOK (AF.fullBoardAF 1
      (_root_.Shor.step4 inst.N (RL.data.grow 1) RL.work RL.scratch RL.flag hs4)))
    (h5 : L.GateWorkspaceOK (AF.fullBoardAF 1
      (_root_.Shor.step5 (_root_.Shor.step5Constant c' inst.N) inst.N ctrl RL.data RL.work hw))),
    u1 = L.lowerGate _ h1 ∧ u2 = L.lowerGate _ h2 ∧ u3 = L.lowerGate _ h3 ∧ u4 = L.lowerGate _ h4 ∧
      u5 = L.lowerGate _ h5

/-- The classical action of W1's Steps 3-4 on the reference layout (`step4Spec ∘ step3Spec`). -/
def sf_spec (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) (b : Model.ModelBasis) :
    Model.ModelBasis :=
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  step4Spec inst.N (RL.data.grow 1).active.qubits RL.work.active.qubits RL.flag
    (step3Spec inst.N (RL.data.grow 1).active.qubits RL.flag b)

/-! ## Nodes -/

section Nodes

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis]

/-- (helper) the data (grown), work and flag qubits of the reference layout lie below `F`. -/
theorem sf_below_dwf (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (hF : sf_Below L inst m F) :
    (∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.grow 1 |>.active.qubits, q < F) ∧
    (∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.active.qubits, q < F) ∧
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag < F := by
  have hmem : ∀ q, (q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.ownedQubits ∨
      q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.ownedQubits ∨
      q = (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag) → q < F := by
    intro q hq
    refine hF q ?_
    change q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.ownedQubits ++
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.ownedQubits ++
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.ownedQubits ++
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch.ownedQubits ++
      [(PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag]
    simp only [List.mem_append, List.mem_singleton]
    rcases hq with h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inr h
  refine ⟨?_, ?_, hmem _ (Or.inr (Or.inr rfl))⟩
  · intro q hq
    simp only [ExtReg.grow, ExtReg.newBits, Reg.append, Reg.take, List.mem_append] at hq
    refine hmem q (Or.inl ?_)
    simp only [ExtReg.ownedQubits, List.mem_append]
    rcases hq with hq | hq
    · exact Or.inl hq
    · exact Or.inr (List.mem_of_mem_take hq)
  · intro q hq
    exact hmem q (Or.inr (Or.inl (by simp only [ExtReg.ownedQubits, List.mem_append]; exact Or.inl hq)))

/-- (helper) `writeList` leaves qubits outside the list alone. -/
theorem sf_writeList_out (ws : List ℕ) (v : ℕ) (b : Model.ModelBasis) (q : ℕ) (hq : q ∉ ws) :
    writeList ws v b q = b q := by
  induction ws generalizing v with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mem_cons, not_or] at hq
    simp only [writeList]
    rw [Function.update_of_ne hq.1]
    exact ih _ hq.2

/-- (helper) `step3Spec` leaves qubits outside `data` and `flag` alone. -/
theorem sf_step3Spec_out (N : ℕ) (data : List ℕ) (flag : ℕ) (b : Model.ModelBasis) (q : ℕ)
    (hq : q ∉ data) (hqf : q ≠ flag) : step3Spec N data flag b q = b q := by
  unfold step3Spec
  split_ifs
  · rw [sf_writeList_out _ _ _ _ hq, Function.update_of_ne hqf]
  · rw [Function.update_of_ne hqf]

/-- (helper) `step4Spec` leaves qubits other than `flag` alone. -/
theorem sf_step4Spec_out (N : ℕ) (data work : List ℕ) (flag : ℕ) (b : Model.ModelBasis) (q : ℕ)
    (hqf : q ≠ flag) : step4Spec N data work flag b q = b q := by
  unfold step4Spec
  rw [Function.update_of_ne hqf]

/-- **N1 (arith/layout side facts).** From `N` odd and `hF`: `3 <= N`, and W1's Step-3 / Step-4 hypotheses hold
on `dataCarry`, `work`, `flag`, `F`, `F+1`, the index. -/
theorem sf_N1_layout (L : PhaseProductLowerer) (_hL : sf_J5Lowerer L) (inst : ShorOrderFindingInstance)
    (m F : ℕ) (hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F) :
    3 ≤ inst.N ∧
    (let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
     let data := (RL.data.grow 1).active.qubits
     let work := RL.work.active.qubits
     (data ++ work ++ [RL.flag]).Nodup ∧ 2 ≤ work.length ∧ data.length ≤ work.length + 2 ∧
       Step4Layout inst.N data work RL.flag F (F + 1) (sf_idx work F)) := by
  have hr := inst.range
  have hN3 : 3 ≤ inst.N := by omega
  refine ⟨hN3, ?_⟩
  intro RL data work
  have hs4 := PhaseProductLowerer.Reference.referenceStep4Workspace L inst m
  have hD2 := Readout.referenceDataWidth_ge_two inst
  have hn : _root_.Shor.Reference.referenceDataWidth inst = Nat.log2 (2 * inst.N) := rfl
  have hcap : 2 ≤ regSize RL.data.reserve := by
    have := PhaseProductLowerer.Reference.allocateReferenceLayout_data_capacity L inst m
    have h2 : 2 ≤ PhaseProductLowerer.Reference.referenceDataReserveSize L inst m := le_max_left _ _
    show 2 ≤ ExtReg.capacity RL.data
    rw [this]; exact h2
  have hdlen : data.length = _root_.Shor.Reference.referenceDataWidth inst + 1 := by
    have h1 : regSize RL.data.active = Nat.log2 (2 * inst.N) :=
      PhaseProductLowerer.Reference.allocateReferenceLayout_data_width L inst m
    have : data.length = regSize RL.data.active + min 1 (regSize RL.data.reserve) := by
      simp [data, ExtReg.grow, ExtReg.newBits, Reg.append, Reg.take, regSize, Reg.width]
    omega
  have hwlen : work.length = _root_.Shor.Reference.referenceDataWidth inst +
      _root_.Shor.Reference.algorithm1ExtraBitsNat m :=
    PhaseProductLowerer.Reference.allocateReferenceLayout_work_width L inst m
  have hmem : ∀ q, (q ∈ RL.data.ownedQubits ∨ q ∈ RL.work.ownedQubits ∨ q = RL.flag) → q < F := by
    intro q hq
    refine hF q ?_
    change q ∈ RL.data.ownedQubits ++ RL.work.ownedQubits ++ RL.x.ownedQubits ++ RL.scratch.ownedQubits ++ [RL.flag]
    simp only [List.mem_append, List.mem_singleton]
    rcases hq with h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inr h
  have hdsub : ∀ q ∈ data, q ∈ (RL.data.grow 1).active.qubits ∧ q ∈ RL.data.ownedQubits := by
    intro q hq
    refine ⟨hq, ?_⟩
    simp only [data, ExtReg.grow, ExtReg.newBits, Reg.append, Reg.take, List.mem_append] at hq
    simp only [ExtReg.ownedQubits, List.mem_append]
    rcases hq with hq | hq
    · exact Or.inl hq
    · exact Or.inr (List.mem_of_mem_take hq)
  have hdlt : ∀ q ∈ data, q < F := fun q hq => hmem q (Or.inl (hdsub q hq).2)
  have hwlt : ∀ q ∈ work, q < F := by
    intro q hq
    exact hmem q (Or.inr (Or.inl (by simp [ExtReg.ownedQubits, work] at hq ⊢; exact Or.inl hq)))
  have hflt : RL.flag < F := hmem _ (Or.inr (Or.inr rfl))
  have hnd : (data ++ work ++ [RL.flag]).Nodup := by
    have hdw := hs4.data_work_disjoint
    have hfd := hs4.flag_not_data
    have hfw := hs4.flag_not_work
    have hdn : data.Nodup := (RL.data.grow 1).active.nodup
    have hwn : work.Nodup := RL.work.active.nodup
    have hdwd : ∀ q ∈ data, q ∉ work := fun q hq hw =>
      hdw (List.mem_append.2 (Or.inl hq)) (List.mem_append.2 (Or.inl hw))
    have hfdn : ∀ q ∈ data, q ≠ RL.flag := fun q hq h => hfd (h ▸ List.mem_append.2 (Or.inl hq))
    have hfwn : ∀ q ∈ work, q ≠ RL.flag := fun q hq h => hfw (h ▸ List.mem_append.2 (Or.inl hq))
    rw [List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hdn, hwn, fun a ha b hb h => hdwd a ha (h ▸ hb)⟩
    · intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      rw [List.mem_append] at ha
      rcases ha with ha | ha
      · exact hfdn a ha
      · exact hfwn a ha
  have hext : 3 ≤ _root_.Shor.Reference.algorithm1ExtraBitsNat m := by
    have h : 4 < Nat.clog 2 ((m + 7) ^ 2) :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).2
        (lt_of_lt_of_le (by norm_num : 2 ^ 4 < 7 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    unfold _root_.Shor.Reference.algorithm1ExtraBitsNat
    omega
  have hfit : inst.N < 2 ^ _root_.Shor.Reference.referenceDataWidth inst := by
    have h := @Nat.lt_log2_self (2 * inst.N)
    rw [hn]
    rw [pow_succ] at h
    omega
  have hidxlen : (sf_idx work F).length = indexWidth work.length := by
    simp [sf_idx]
  have hidxnd : (sf_idx work F).Nodup := by
    unfold sf_idx
    exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
  have hidxge : ∀ q ∈ sf_idx work F, F + 2 ≤ q := by
    intro q hq
    simp only [sf_idx, List.mem_map] at hq
    obtain ⟨i, _, rfl⟩ := hq
    omega
  refine ⟨hnd, by omega, by omega, ?_⟩
  refine ⟨?_, hidxlen, by omega, by omega, by omega, hodd, by omega, ?_⟩
  · have e : data ++ work ++ [RL.flag, F, F + 1] ++ sf_idx work F =
        (data ++ work ++ [RL.flag]) ++ (F :: (F + 1) :: sf_idx work F) := by simp
    rw [e, List.nodup_append]
    refine ⟨hnd, ?_, ?_⟩
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, hidxnd⟩
      · simp only [List.mem_cons, not_or]
        refine ⟨by omega, fun h => ?_⟩
        have := hidxge _ h
        omega
      · intro h
        have := hidxge _ h
        omega
    · intro a ha b hb
      have : a < F := by
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with (ha | ha) | ha
        · exact hdlt a ha
        · exact hwlt a ha
        · subst ha; exact hflt
      simp only [List.mem_cons] at hb
      rcases hb with hb | hb | hb
      · omega
      · omega
      · have := hidxge _ hb
        omega
  · rw [hdlen]; simpa using hfit

/-- **N2a (generic bridge, hom).** `toNat` of a register is `toNatList` of its qubits on the bits. -/
theorem sf_N2a_toNat (r : Reg) (b : qs.Basis) :
    RegEncoding.toNat r b = Model.toNatList r.qubits (sf_bitsOf b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < regSize r
  · rw [← RegEncoding.bit_eq_testBit_toNat r b ⟨i, hi⟩,
      Model.testBit_toNatList r.qubits (sf_bitsOf b) i hi]
    rfl
  · replace hi := not_lt.mp hi
    have hl : ∀ k : ℕ, k < ASize r → ∀ i, regSize r ≤ i → k.testBit i = false := by
      intro k hk i hi
      apply Nat.testBit_lt_two_pow
      calc k < 2 ^ regSize r := hk
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    rw [hl _ (RegEncoding.toNat_lt_ASize r b) i hi,
      hl _ (lt_of_lt_of_le (Model.toNatList_lt r.qubits _) (le_refl _)) i hi]

/-- **N2b (generic LowStmt, replaces `hLow`).** `toLow ops` acts on every ket as `run ops` on the bits. -/
theorem sf_N2b_toLow [GateSemanticsFacts qs] [LowerGateClass qs] (ops : List QOp) (b : qs.Basis) :
    ∃ b' : qs.Basis, LowerGateClass.evalL (qs := qs) (toLow ops) (qs.ket b) = qs.ket b' ∧
      sf_bitsOf b' = run ops (sf_bitsOf b) := by
  induction ops generalizing b with
  | nil =>
    exact ⟨b, by simp [toLow, LowerGateClass.evalL_id], rfl⟩
  | cons o os ih =>
    have h1 : ∃ b1 : qs.Basis, LowerGateClass.evalL (qs := qs) o.low (qs.ket b) = qs.ket b1 ∧
        sf_bitsOf b1 = o.apply (sf_bitsOf b) := by
      cases o with
      | x q =>
        refine ⟨_, LowerGateClass.evalL_X_ket q b, ?_⟩
        funext p
        simp only [sf_bitsOf, QOp.apply]
        by_cases hp : p = q
        · subst hp
          rw [Readout.bit_writeNat_qubitReg_self _ _ _ (by split_ifs <;> norm_num)]
          cases RegEncoding.bit p b <;> simp
        · rw [RegEncoding.bit_writeNat_out _ _ _ _ (by simpa [qubitReg, Reg.singleton] using hp)]
          simp [Function.update_of_ne hp]; rfl
      | cnot c t =>
        refine ⟨_, LowerGateClass.evalL_CNOT_ket c t b, ?_⟩
        funext p
        simp only [sf_bitsOf, QOp.apply]
        by_cases hct : c = t
        · simp [cnotBasis, hct]; rfl
        · simp only [hct, ite_false]
          by_cases hp : p = t
          · subst hp
            rw [LowerGateClass.bit_cnotBasis_target_of_ne _ _ _ hct]
            simp only [Function.update_self]
            cases RegEncoding.bit c b <;> cases RegEncoding.bit p b <;> simp
          · rw [LowerGateClass.bit_cnotBasis_of_ne_target _ _ _ _ hp, Function.update_of_ne hp]; rfl
      | tof a c t =>
        refine ⟨_, LowerGateClass.evalL_Toffoli_ket a c t b, ?_⟩
        funext p
        simp only [sf_bitsOf, QOp.apply]
        by_cases hbad : a = c ∨ a = t ∨ c = t
        · simp [toffoliBasis, hbad]; rfl
        · simp only [hbad, ite_false]
          by_cases hp : p = t
          · subst hp
            rw [LowerGateClass.bit_toffoliBasis_target_of_distinct _ _ _ _
              (fun h => hbad (Or.inl h)) (fun h => hbad (Or.inr (Or.inl h)))
              (fun h => hbad (Or.inr (Or.inr h)))]
            simp only [Function.update_self]
            cases RegEncoding.bit a b <;> cases RegEncoding.bit c b <;> cases RegEncoding.bit p b <;> simp
          · rw [LowerGateClass.bit_toffoliBasis_of_ne_target _ _ _ _ _ hp, Function.update_of_ne hp]; rfl
    obtain ⟨b1, hb1, hb1'⟩ := h1
    obtain ⟨b', hb', hb''⟩ := ih b1
    refine ⟨b', ?_, ?_⟩
    · show LowerGateClass.evalL (qs := qs) (LowGate.seq o.low (toLow os)) (qs.ket b) = _
      rw [LowerGateClass.evalL_seq, hb1, hb']
    · rw [hb'', hb1']
      rfl

/-- **N2c.** A window is invisible to `evalL`. -/
theorem sf_N2c_inWindow [GateSemanticsFacts qs] [LowerGateClass qs] (r : Reg) (g : LowGate) (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) (KickLower.inWindow r g) ψ = LowerGateClass.evalL (qs := qs) g ψ := by
  unfold KickLower.inWindow
  split_ifs with h
  · rfl
  · rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_seq, LowerGateClass.evalL_zeroExtend_id,
      LowerGateClass.evalL_zeroDealloc_id]

/-- **N3 (W1 on kets).** On a ket whose `valid`, `greater` and index bits are zero, W1 is `step4Spec ∘ step3Spec`. -/
theorem sf_N3_w1_ket [GateSemanticsFacts qs] [LowerGateClass qs]
    (h3 : Step3Stmt) (h4 : Step4Stmt)
    (L : PhaseProductLowerer) (hL : sf_J5Lowerer L) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F) (b : qs.Basis)
    (hv : RegEncoding.bit F b = false) (hg : RegEncoding.bit (F + 1) b = false)
    (hi : ∀ q ∈ sf_idx (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.active.qubits F,
      RegEncoding.bit q b = false) :
    ∃ b' : qs.Basis, LowerGateClass.evalL (qs := qs) (w1Ref L inst m F) (qs.ket b) = qs.ket b' ∧
      sf_bitsOf b' = sf_spec L inst m (sf_bitsOf b) := by
  obtain ⟨hdl, hwl, hfl⟩ := sf_below_dwf L inst m F hF
  have h1 := (sf_N1_layout L hL inst m F hodd hF).2
  simp only at h1
  obtain ⟨hnd, hw2, hdw, hlay⟩ := h1
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m with hRL
  set data := (RL.data.grow 1).active.qubits with hdata
  set work := RL.work.active.qubits with hwork
  obtain ⟨b1, hb1, hb1'⟩ := sf_N2b_toLow (qs := qs) (step3 inst.N data work RL.flag) b
  rw [h3 inst.N data work RL.flag (sf_bitsOf b) hnd hw2 hdw] at hb1'
  have hb1F : sf_bitsOf b1 F = false := by
    rw [hb1', sf_step3Spec_out _ _ _ _ _ (fun h => absurd (hdl _ h) (lt_irrefl _)) (by omega)]
    exact hv
  have hb1G : sf_bitsOf b1 (F + 1) = false := by
    rw [hb1', sf_step3Spec_out _ _ _ _ _ (fun h => by have := hdl _ h; omega) (by omega)]
    exact hg
  have hb1I : ∀ q ∈ sf_idx work F, sf_bitsOf b1 q = false := by
    intro q hq
    have hq2 : F + 2 ≤ q := by
      simp only [sf_idx, List.mem_map] at hq
      obtain ⟨i, _, rfl⟩ := hq
      omega
    rw [hb1', sf_step3Spec_out _ _ _ _ _ (fun h => by have := hdl _ h; omega) (by omega)]
    exact hi q hq
  obtain ⟨b', hb', hb''⟩ := sf_N2b_toLow (qs := qs)
    (step4 inst.N data work RL.flag F (F + 1) (sf_idx work F)) b1
  rw [h4 inst.N data work RL.flag F (F + 1) (sf_idx work F) (sf_bitsOf b1) hlay hb1F hb1G hb1I] at hb''
  refine ⟨b', ?_, ?_⟩
  · show LowerGateClass.evalL (qs := qs) (w1Low inst.N data work RL.flag F) (qs.ket b) = _
    unfold w1Low
    rw [LowerGateClass.evalL_seq, hb1, sf_N2c_inWindow, sf_N2c_inWindow, sf_N2c_inWindow]
    exact hb'
  · rw [hb'', hb1']
    rfl

/-! ### Helpers for N4 / N5 (prover C) -/
theorem sf_C_ket_inv {P : qs.Basis → Prop} {b : qs.Basis} (h : CleanClosure P (qs.ket b)) : P b := by
  by_contra hn
  have := AFP12.sf_cl_orth P h (CleanClosure.ket b hn)
  rw [ket_inner_self] at this
  exact one_ne_zero this

theorem sf_C_bit_of_fresh {r : Reg} {b : qs.Basis} (h : FreshZero r b) {q : ℕ} (hq : q ∈ r.qubits) :
    RegEncoding.bit q b = false := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hq
  have := RegEncoding.bit_eq_testBit_toNat (r := r) (b := b) i
  unfold FreshZero at h
  exact this.trans (by rw [h]; simp)

theorem sf_C_ws4 (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    L.GateWorkspaceOK (_root_.Shor.step4 inst.N
      ((PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.grow 1)
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
      (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)) := by
  have hws := PhaseProductLowerer.Reference.reference_gateWorkspaceOK L inst m
  have h3 := hws.2.2.1
  unfold modExpApproxValid at h3
  rw [PhaseProductLowerer.Reference.referenceX_qubits_eq] at h3
  exact h3.1.2.2.2.1

theorem sf_C_writeList_get (l : List ℕ) (hl : l.Nodup) (v : ℕ) (b : Model.ModelBasis) :
    ∀ (i : ℕ) (h : i < l.length), writeList l v b (l[i]'h) = v.testBit i := by
  induction l generalizing v with
  | nil => intro i h; simp at h
  | cons q qs ih =>
    intro i h
    rw [List.nodup_cons] at hl
    cases i with
    | zero => simp [writeList, Nat.testBit_zero]
    | succ j =>
      have hj : j < qs.length := by simpa using h
      simp only [writeList, List.getElem_cons_succ]
      rw [Function.update_of_ne (fun e => hl.1 (by rw [← e]; exact List.getElem_mem hj)), ih hl.2 (v / 2) j hj]
      simp [Nat.testBit_succ]

theorem sf_C_writeNat_bits (r : Reg) (v : ℕ) (hv : v < ASize r) (b : qs.Basis) :
    sf_bitsOf (RegEncoding.writeNat r v b) = writeList r.qubits v (sf_bitsOf b) := by
  funext q
  by_cases hq : q ∈ r.qubits
  · obtain ⟨i, rfl⟩ := List.get_of_mem hq
    have e := RegEncoding.bit_eq_testBit_toNat (r := r) (b := RegEncoding.writeNat r v b) i
    rw [RegEncoding.toNat_writeNat_of_lt r v b hv] at e
    exact e.trans (sf_C_writeList_get r.qubits r.nodup v _ i.1 i.2).symm
  · simp only [sf_bitsOf]
    rw [RegEncoding.bit_writeNat_out _ _ _ _ hq, sf_writeList_out _ _ _ _ hq]
    rfl

theorem sf_C_writeFlag (flag v : ℕ) (hv : v < 2) (b : qs.Basis) :
    sf_bitsOf (RegEncoding.writeNat (qubitReg flag) v b) = Function.update (sf_bitsOf b) flag (decide (v = 1)) := by
  funext q
  by_cases hq : q = flag
  · subst hq
    simp only [sf_bitsOf, Function.update_self]
    exact Readout.bit_writeNat_qubitReg_self _ _ _ hv
  · simp only [sf_bitsOf]
    rw [RegEncoding.bit_writeNat_out _ _ _ _ (by simpa [qubitReg, Reg.singleton] using hq),
      Function.update_of_ne hq]
    rfl

theorem sf_C_step3_bits (N : ℕ) (D : Reg) (flag : ℕ) (b : qs.Basis) (hf : flag ∉ D.qubits) :
    sf_bitsOf (csubConstBasis N D flag (cmpGeConstBasis N D flag b)) =
      step3Spec N D.qubits flag (sf_bitsOf b) := by
  have hd : Model.toNatList D.qubits (sf_bitsOf b) = RegEncoding.toNat D b := (sf_N2a_toNat D b).symm
  have hb1 : cmpGeConstBasis N D flag b = RegEncoding.writeNat (qubitReg flag)
      (if RegEncoding.bit flag b then (if N ≤ RegEncoding.toNat D b then 0 else 1)
        else (if N ≤ RegEncoding.toNat D b then 1 else 0)) b := by
    simp [cmpGeConstBasis, hf]
  have hb1bits : sf_bitsOf (cmpGeConstBasis N D flag b) = Function.update (sf_bitsOf b) flag
      (xor (RegEncoding.bit flag b) (decide (N ≤ RegEncoding.toNat D b))) := by
    rw [hb1, sf_C_writeFlag _ _ (by split_ifs <;> norm_num)]
    congr 1
    cases RegEncoding.bit flag b <;> by_cases h : N ≤ RegEncoding.toNat D b <;> simp [h]
  have ht1 : RegEncoding.toNat D (cmpGeConstBasis N D flag b) = RegEncoding.toNat D b := by
    rw [hb1]
    exact Readout.toNat_writeNat_disjoint (fun p hp hp' => hf (by
      simp [qubitReg, Reg.singleton] at hp'; exact hp' ▸ hp)) _ _
  have hbit1 : RegEncoding.bit flag (cmpGeConstBasis N D flag b) =
      xor (RegEncoding.bit flag b) (decide (N ≤ RegEncoding.toNat D b)) := by
    have := congrFun hb1bits flag
    simpa [sf_bitsOf] using this
  unfold csubConstBasis step3Spec
  have hbf : sf_bitsOf b flag = RegEncoding.bit flag b := rfl
  simp only [hf, ite_false, hbit1, ht1, hd, hbf]
  by_cases hfl : xor (RegEncoding.bit flag b) (decide (N ≤ RegEncoding.toNat D b)) = true
  · simp only [hfl, ite_true]
    rw [sf_C_writeNat_bits _ _ (Nat.mod_lt _ (by simp [ASize])), hb1bits]
    have hN : N % ASize D ≤ ASize D := (Nat.mod_lt _ (by simp [ASize])).le
    congr 2
    simp [ASize, regSize, Reg.width] at hN ⊢
    omega
  · simp only [hfl, ite_false, Bool.false_eq_true]
    have : RegEncoding.writeNat D (RegEncoding.toNat D (cmpGeConstBasis N D flag b)) (cmpGeConstBasis N D flag b)
        = cmpGeConstBasis N D flag b := by
      apply RegEncoding.basis_ext
      intro q
      by_cases hq : q ∈ D.qubits
      · obtain ⟨i, rfl⟩ := List.get_of_mem hq
        have e := RegEncoding.bit_eq_testBit_toNat (r := D) (b := RegEncoding.writeNat D
          (RegEncoding.toNat D (cmpGeConstBasis N D flag b)) (cmpGeConstBasis N D flag b)) i
        rw [RegEncoding.toNat_writeNat_of_lt _ _ _ (RegEncoding.toNat_lt_ASize _ _)] at e
        exact e.trans (RegEncoding.bit_eq_testBit_toNat (r := D) (b := cmpGeConstBasis N D flag b) i).symm
      · exact RegEncoding.bit_writeNat_out _ _ _ _ hq
    rw [ht1] at this
    rw [this, hb1bits]
    have hf0 : (xor (RegEncoding.bit flag b) (decide (N ≤ RegEncoding.toNat D b))) = false := by
      simpa using hfl
    rw [hf0]

theorem sf_C_step4_bits (N : ℕ) (D W : Reg) (flag : ℕ) (b : qs.Basis) :
    sf_bitsOf (RegEncoding.writeNat (qubitReg flag)
      (if RegEncoding.bit flag b then
        if RegEncoding.toNat D b * ASize W < N * RegEncoding.toNat W b then 0 else 1
      else
        if RegEncoding.toNat D b * ASize W < N * RegEncoding.toNat W b then 1 else 0) b) =
      step4Spec N D.qubits W.qubits flag (sf_bitsOf b) := by
  rw [sf_C_writeFlag _ _ (by split_ifs <;> norm_num)]
  unfold step4Spec
  rw [← sf_N2a_toNat D b, ← sf_N2a_toNat W b]
  have hA : ASize W = 2 ^ W.qubits.length := rfl
  have hbf : sf_bitsOf b flag = RegEncoding.bit flag b := rfl
  rw [hbf, hA]
  congr 1
  cases RegEncoding.bit flag b <;> by_cases h : RegEncoding.toNat D b * 2 ^ W.qubits.length < N * RegEncoding.toNat W b <;>
    simp [h]

theorem sf_C_bits_of_clean (y work scratch : ExtReg) {b : qs.Basis}
    (h : Readout.SemiclassicalCleanState qs y work scratch (qs.ket b)) :
    (∀ q ∈ (y.reserve.drop 1).qubits, RegEncoding.bit q b = false) ∧
    (∀ q ∈ work.reserve.qubits, RegEncoding.bit q b = false) ∧
    (∀ q ∈ scratch.active.qubits, RegEncoding.bit q b = false) ∧
    (∀ q ∈ scratch.reserve.qubits, RegEncoding.bit q b = false) := by
  obtain ⟨h1, h2, h3⟩ := sf_C_ket_inv h
  refine ⟨fun q hq => sf_C_bit_of_fresh h2 hq, fun q hq => sf_C_bit_of_fresh h3 hq,
    fun q hq => sf_C_bit_of_fresh h1 ?_, fun q hq => sf_C_bit_of_fresh h1 ?_⟩
  · simp [Shor.exponentScratchCleanReg, Reg.append, ExtReg.ownedReg, Readout.emptyExtReg,
      ExtReg.ofReg, Reg.empty, hq]
  · simp [Shor.exponentScratchCleanReg, Reg.append, ExtReg.ownedReg, Readout.emptyExtReg,
      ExtReg.ofReg, Reg.empty, hq]

theorem sf_C_S_of_clean (y work scratch : ExtReg) {b : qs.Basis}
    (h : Readout.SemiclassicalCleanState qs y work scratch (qs.ket b)) :
    AFP12.sf_Cl qs (AFP12.sf_S y work scratch) (qs.ket b) := by
  obtain ⟨h1, h2, h3, h4⟩ := sf_C_bits_of_clean y work scratch h
  refine CleanClosure.ket b ?_
  intro q hq
  rcases hq with hq | hq | hq
  · exact h1 q hq
  · exact h2 q hq
  · exact h4 q hq

theorem sf_C_Tr34 [GateSemanticsFacts qs] [LowerGateClass qs] (L : PhaseProductLowerer) (hL : sf_J5Lowerer L)
    (N : ℕ) (y work scratch : ExtReg) (flag : ℕ) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    (∀ (hws : L.GateWorkspaceOK (_root_.Shor.step3 N (y.grow 1) scratch flag))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step3 N (y.grow 1) scratch flag))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch) (_root_.Shor.step3 N (y.grow 1) scratch flag)
        (AF.fullBoardAF 1 (_root_.Shor.step3 N (y.grow 1) scratch flag)) hws hws') ∧
    (∀ (hws : L.GateWorkspaceOK (_root_.Shor.step4 N (y.grow 1) work scratch flag hs4))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step4 N (y.grow 1) work scratch flag hs4))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch) (_root_.Shor.step4 N (y.grow 1) work scratch flag hs4)
        (AF.fullBoardAF 1 (_root_.Shor.step4 N (y.grow 1) work scratch flag hs4)) hws hws') := by
  obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL
  · exact ⟨fun hws hws' => AFP12.sf_Tr_step3 P hws, fun hws hws' => AFP12.sf_Tr_step4 P hP hs4 hws⟩
  · exact ⟨fun hws hws' => AFP12T.sf_Tr_step3 P t hws, fun hws hws' => AFP12T.sf_Tr_step4 P t hP hs4 hws⟩

/-- **N4 (J5's Steps 3-4 on kets).** -/
theorem sf_N4_j5_steps34_ket [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) (hL : sf_J5Lowerer L) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F) (b : qs.Basis)
    (hb : sf_Inv qs L inst m F (qs.ket b)) (c' : ℕ) (u1 u2 u3 u4 u5 : LowGate)
    (hu : sf_IsRound L inst m c' u1 u2 u3 u4 u5) :
    ∃ b' : qs.Basis, LowerGateClass.evalL (qs := qs) (LowGate.seq u3 u4) (qs.ket b) = qs.ket b' ∧
      sf_bitsOf b' = sf_spec L inst m (sf_bitsOf b) ∧ sf_Inv qs L inst m F (qs.ket b') := by
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m with hRL
  have hP : L.policy.Admissible := by
    rcases hL with ⟨P, hP, rfl | ⟨t, rfl⟩⟩ <;> exact hP
  obtain ⟨hdl, hwl, hfl⟩ := sf_below_dwf L inst m F hF
  have hlay := (sf_N1_layout L hL inst m F hodd hF).2
  simp only at hlay
  obtain ⟨hnd, hw2, hdw, hlay⟩ := hlay
  obtain ⟨h1, h2, h3, h4, h5, -, -, e3, e4, -⟩ := hu
  subst e3 e4
  obtain ⟨hc, hW⟩ := hb
  have hW0 := sf_C_ket_inv hW
  have hw := PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m
  have hstep3fix : AF.fullBoardAF 1 (_root_.Shor.step3 inst.N
      (RL.data.grow 1)
      RL.scratch
      RL.flag) =
      _root_.Shor.step3 inst.N
      (RL.data.grow 1)
      RL.scratch
      RL.flag :=
    AF7bP.step3_fix _ _ _ _ _ _
  have h3' := Eq.mp (congrArg L.GateWorkspaceOK hstep3fix) h3
  have h4' := sf_C_ws4 L inst m
  obtain ⟨hT3, hT4⟩ := sf_C_Tr34 (qs := qs) L hL inst.N
    RL.data
    RL.work
    RL.scratch
    RL.flag (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)
  -- step 3
  obtain ⟨hw3, hP3⟩ := PhaseProductLowerer.lowered_step3_ready_and_clean (qs := qs) L hP Readout.emptyExtReg
    _ _ _ inst.N _ (Readout.emptyExtReg_ownedDisjoint _) (Readout.emptyExtReg_ownedDisjoint _) hw
    (by simp) (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) h3' (qs.ket b) hc
  obtain ⟨hw3', he3⟩ := hT3 h3' h3 (qs.ket b) (sf_C_S_of_clean _ _ _ hc) hw3
  have hk3 : qs.eval (_root_.Shor.step3 inst.N (RL.data.grow 1) RL.scratch RL.flag) (qs.ket b) =
      qs.ket (csubConstBasis inst.N (RL.data.grow 1).active RL.flag
        (cmpGeConstBasis inst.N (RL.data.grow 1).active RL.flag b)) := by
    simp [_root_.Shor.step3, ModularArithmeticSemantics.eval_CmpGeConst_ket,
      ModularArithmeticSemantics.eval_CSubConst_ket]
  set b3 := csubConstBasis inst.N (RL.data.grow 1).active RL.flag
        (cmpGeConstBasis inst.N (RL.data.grow 1).active RL.flag b) with hb3
  have hf3 : LowerGateClass.evalL (qs := qs) (L.lowerGate _ h3) (qs.ket b) = qs.ket b3 := by
    rw [PhaseProductLowerer.lowerGate_correctness qs L hP _ h3 _ hw3', he3, hk3]
  have hP3' : Readout.SemiclassicalCleanState qs RL.data RL.work RL.scratch (qs.ket b3) := by
    have := hP3
    rwa [PhaseProductLowerer.lowerGate_correctness qs L hP _ h3' _ hw3, hk3] at this
  -- step 4
  obtain ⟨hw4, hP4⟩ := PhaseProductLowerer.lowered_step4_ready_and_clean (qs := qs) L hP Readout.emptyExtReg
    _ _ _ inst.N _ (Readout.emptyExtReg_ownedDisjoint _) (Readout.emptyExtReg_ownedDisjoint _)
    (Readout.emptyExtReg_ownedDisjoint _) hw (by simp) (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) h4' (qs.ket b3) hP3'
  obtain ⟨hw4', he4⟩ := hT4 h4' h4 (qs.ket b3) (sf_C_S_of_clean _ _ _ hP3') hw4
  obtain ⟨hz1, hz2, hz3, hz4⟩ := sf_C_bits_of_clean _ _ _ hP3'
  have hk4 := eval_cmp_lt_nw_ket (qs := qs) inst.N (RL.data.grow 1) RL.work RL.scratch RL.flag (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) b3
    (AFP12.sf_freshZero_of_bits _ _ (fun q hq => hz1 q (List.mem_of_mem_take hq)))
    (AFP12.sf_freshZero_of_bits _ _ (fun q hq => hz2 q (List.mem_of_mem_take hq)))
    (AFP12.sf_freshZero_of_bits _ _ hz3)
    (AFP12.sf_freshZero_of_bits _ _ (fun q hq => hz4 q (List.mem_of_mem_take hq)))
  set b4 := RegEncoding.writeNat (qubitReg RL.flag)
          (if RegEncoding.bit RL.flag b3 then
            if RegEncoding.toNat (RL.data.grow 1).active b3 * ASize RL.work.active <
                inst.N * RegEncoding.toNat RL.work.active b3 then 0 else 1
          else
            if RegEncoding.toNat (RL.data.grow 1).active b3 * ASize RL.work.active <
                inst.N * RegEncoding.toNat RL.work.active b3 then 1 else 0) b3 with hb4
  have hk4' : qs.eval (_root_.Shor.step4 inst.N (RL.data.grow 1) RL.work RL.scratch RL.flag
      (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)) (qs.ket b3) = qs.ket b4 := hk4
  have hf4 : LowerGateClass.evalL (qs := qs) (L.lowerGate _ h4) (qs.ket b3) = qs.ket b4 := by
    rw [PhaseProductLowerer.lowerGate_correctness qs L hP _ h4 _ hw4', he4]
    exact hk4'
  have hP4' : Readout.SemiclassicalCleanState qs RL.data RL.work RL.scratch (qs.ket b4) := by
    have := hP4
    rwa [PhaseProductLowerer.lowerGate_correctness qs L hP _ h4' _ hw4, hk4'] at this
  have hbits : sf_bitsOf b4 = sf_spec L inst m (sf_bitsOf b) := by
    have hfn : RL.flag ∉ (RL.data.grow 1).active.qubits := by
      intro h
      exact (List.nodup_append.1 hnd).2.2 _ (List.mem_append_left _ h) _ (List.mem_singleton_self _) rfl
    rw [hb4, sf_C_step4_bits, hb3, sf_C_step3_bits _ _ _ _ hfn]
    rfl
  refine ⟨b4, ?_, hbits, hP4', ?_⟩
  · rw [LowerGateClass.evalL_seq, hf3, hf4]
  · refine CleanClosure.ket b4 (fun q hq => ?_)
    have hq' : F ≤ q := hq
    have : sf_bitsOf b4 q = sf_bitsOf b q := by
      rw [hbits]
      simp only [sf_spec]
      rw [sf_step4Spec_out _ _ _ _ _ _ (by have := hfl; omega),
        sf_step3Spec_out _ _ _ _ _ (fun h => by have := hdl _ h; omega) (by omega)]
    exact this.trans (hW0 q hq)


/-- **N_inter.** Two clean closures intersect to the closure of the conjunction. -/
theorem sf_Ninter_closure (P Q : qs.Basis → Prop) (ψ : qs.State) (hP : CleanClosure P ψ) (hQ : CleanClosure Q ψ) :
    CleanClosure (fun b => P b ∧ Q b) ψ := by
  obtain ⟨s, d, hs, hd, hdec⟩ := AFP12.sf_cl_decomp (fun b => P b ∧ Q b) ψ
  have hsP : CleanClosure P s := AFP12.sf_cl_mono (fun b h => h.1) hs
  have hsQ : CleanClosure Q s := AFP12.sf_cl_mono (fun b h => h.2) hs
  have hd' : d = ψ + (-1 : ℂ) • s := by rw [hdec]; module
  have hdP : CleanClosure P d := by rw [hd']; exact hP.add (hsP.smul _)
  have hdQ : CleanClosure Q d := by rw [hd']; exact hQ.add (hsQ.smul _)
  have key : ∀ w : qs.State, CleanClosure (fun b => ¬ (P b ∧ Q b)) w → inner ℂ d w = 0 := by
    intro w hw
    induction hw with
    | zero => simp
    | ket b hb =>
      by_cases hpb : P b
      · have hqb : ¬ Q b := fun h => hb ⟨hpb, h⟩
        exact AFP12.sf_cl_orth Q hdQ (CleanClosure.ket b hqb)
      · exact AFP12.sf_cl_orth P hdP (CleanClosure.ket b hpb)
    | add h1 h2 i1 i2 => simp [inner_add_right, i1, i2]
    | smul a h i => simp [inner_smul_right, i]
  have hd0 : d = 0 := inner_self_eq_zero.mp (key d hd)
  rw [hdec, hd0, add_zero]
  exact hs


/-- **N5 (linear extension).** -/
theorem sf_N5_w1_eq_steps34 [GateSemanticsFacts qs] [LowerGateClass qs]
    (h3 : Step3Stmt) (h4 : Step4Stmt)
    (L : PhaseProductLowerer) (hL : sf_J5Lowerer L) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F) (c' : ℕ) (u1 u2 u3 u4 u5 : LowGate)
    (hu : sf_IsRound L inst m c' u1 u2 u3 u4 u5) (ψ : qs.State) (hψ : sf_Inv qs L inst m F ψ) :
    LowerGateClass.evalL (qs := qs) (w1Ref L inst m F) ψ = LowerGateClass.evalL (qs := qs) (LowGate.seq u3 u4) ψ ∧
      sf_Inv qs L inst m F (LowerGateClass.evalL (qs := qs) (w1Ref L inst m F) ψ) := by
  obtain ⟨hc, hW⟩ := hψ
  have hI := sf_Ninter_closure _ _ ψ hc hW
  clear hc hW
  have e0 : ∀ g : LowGate, LowerGateClass.evalL (qs := qs) g (0 : qs.State) = 0 := fun g => by
    simp
  induction hI with
  | zero =>
    rw [e0, e0]
    exact ⟨rfl, CleanClosure.zero, CleanClosure.zero⟩
  | ket b hb =>
    have hbI : sf_Inv qs L inst m F (qs.ket b) := ⟨CleanClosure.ket b hb.1, CleanClosure.ket b hb.2⟩
    obtain ⟨b'', hb'', hbits, hI''⟩ := sf_N4_j5_steps34_ket L hL inst m F hodd hF b hbI c' u1 u2 u3 u4 u5 hu
    obtain ⟨b', hb', hbits'⟩ := sf_N3_w1_ket h3 h4 L hL inst m F hodd hF b (hb.2 F (show F ≤ F from le_refl _))
      (hb.2 (F + 1) (by show F ≤ F + 1; omega))
      (fun q hq => hb.2 q (by
        simp only [sf_idx, List.mem_map] at hq
        obtain ⟨i, _, rfl⟩ := hq
        show F ≤ i + (F + 2); omega))
    have hbb : b' = b'' := RegEncoding.basis_ext _ _ (fun q => by
      have := congrFun (hbits'.trans hbits.symm) q
      exact this)
    subst hbb
    rw [hb', hb'']
    exact ⟨rfl, hI''⟩
  | add h1 h2 i1 i2 =>
    rw [LowerGateClass.evalL_add, LowerGateClass.evalL_add]
    exact ⟨by rw [i1.1, i2.1], i1.2.1.add i2.2.1, i1.2.2.add i2.2.2⟩
  | smul a h i =>
    rw [LowerGateClass.evalL_smul, LowerGateClass.evalL_smul]
    exact ⟨by rw [i.1], i.2.1.smul a, i.2.2.smul a⟩


/-- **N_shape.** The lowered J5 round has the five-step shape, with the lowered `fullBoardAF` steps as components. -/
theorem sf_fba_core (c N ctrl : ℕ) (y work scratch : ExtReg) (flag : ℕ)
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag) :
    AF.fullBoardAF 1 (CmodMulInPlaceCore c N ctrl y work scratch flag hw hs4) =
      Gate.seq (AF.fullBoardAF 1 (_root_.Shor.step1 c N ctrl y work hw))
        (Gate.seq (AF.fullBoardAF 1 (_root_.Shor.step2 N y work hw))
          (Gate.seq (AF.fullBoardAF 1 (_root_.Shor.step3 N (y.grow 1) scratch flag))
            (Gate.seq (AF.fullBoardAF 1 (_root_.Shor.step4 N (y.grow 1) work scratch flag hs4))
              (AF.fullBoardAF 1 (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw))))) := by
  unfold CmodMulInPlaceCore AF.fullBoardAF
  dsimp only
  rw [AF7bP.unextendBy_seq _ _ (by intro r n h; unfold step1 at h; cases h),
    AF7bP.unextendBy_seq _ _ (by intro r n h; unfold step2 at h; cases h),
    AF7bP.unextendBy_seq _ _ (by intro r n h; unfold _root_.Shor.step3 at h; cases h),
    AF7bP.unextendBy_seq _ _ (by intro r n h; unfold _root_.Shor.step4 cmpLtNW at h; cases h)]

theorem sf_core_shape (L : PhaseProductLowerer) (c N ctrl : ℕ) (y work scratch : ExtReg) (flag : ℕ)
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : L.GateWorkspaceOK (AF.fullBoardAF 1 (CmodMulInPlaceCore c N ctrl y work scratch flag hw hs4))) :
    ∃ (h1 : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step1 c N ctrl y work hw)))
      (h2 : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step2 N y work hw)))
      (h3 : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step3 N (y.grow 1) scratch flag)))
      (h4 : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step4 N (y.grow 1) work scratch flag hs4)))
      (h5 : L.GateWorkspaceOK (AF.fullBoardAF 1
        (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw))),
      roundSplit (L.lowerGate (AF.fullBoardAF 1 (CmodMulInPlaceCore c N ctrl y work scratch flag hw hs4)) hws) =
        some (L.lowerGate _ h1, L.lowerGate _ h2, L.lowerGate _ h3, L.lowerGate _ h4, L.lowerGate _ h5) := by
  have e := sf_fba_core c N ctrl y work scratch flag hw hs4
  have hws' := hws
  rw [e] at hws'
  refine ⟨hws'.1, hws'.2.1, hws'.2.2.1, hws'.2.2.2.1, hws'.2.2.2.2, ?_⟩
  rw [PhaseProductLowerer.lowerGate_congr L e hws hws']
  rfl

theorem sf_Nshape_round (L : PhaseProductLowerer) (_hL : sf_J5Lowerer L) (inst : ShorOrderFindingInstance)
    (m c' : ℕ)
    (hws : L.GateWorkspaceOK (AF.fullBoardAF 1
      (CmodMulInPlaceCore c' inst.N (PhaseProductLowerer.Reference.referenceControl L inst m)
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
        (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
        (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)))) :
    ∃ u1 u2 u3 u4 u5 : LowGate, sf_IsRound L inst m c' u1 u2 u3 u4 u5 ∧
      roundSplit (L.lowerGate (AF.fullBoardAF 1
        (CmodMulInPlaceCore c' inst.N (PhaseProductLowerer.Reference.referenceControl L inst m)
          (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
          (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
          (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
          (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
          (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
          (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m))) hws) =
        some (u1, u2, u3, u4, u5) := by
  obtain ⟨h1, h2, h3, h4, h5, hs⟩ := sf_core_shape L c' inst.N
    (PhaseProductLowerer.Reference.referenceControl L inst m)
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) hws
  refine ⟨_, _, _, _, _, ?_, hs⟩
  unfold sf_IsRound
  dsimp only
  exact ⟨h1, h2, h3, h4, h5, rfl, rfl, rfl, rfl, rfl⟩

/-- **N6 (the `F`-bits stay zero under J5's Steps 1, 2, 5).** -/
theorem sf_E_bit_of_fresh {Basis : Type*} [RegEncoding Basis] (r : Reg) (b : Basis)
    (h : FreshZero r b) : ∀ q ∈ r.qubits, RegEncoding.bit q b = false := by
  intro q hq
  obtain ⟨i, rfl⟩ := List.get_of_mem hq
  have := RegEncoding.bit_eq_testBit_toNat (r := r) (b := b) i
  unfold FreshZero at h
  rw [h] at this
  exact this.trans (Nat.zero_testBit _)

theorem sf_E_cl_S (y work scratch : ExtReg) (ψ : qs.State)
    (h : Readout.SemiclassicalCleanState qs y work scratch ψ) :
    AFP12.sf_Cl qs (AFP12.sf_S y work scratch) ψ := by
  refine AFP12.sf_cl_mono (fun b hb q hq => ?_) h
  obtain ⟨h1, h2, h3⟩ := hb
  rcases hq with hq | hq | hq
  · exact sf_E_bit_of_fresh _ _ h2 q hq
  · exact sf_E_bit_of_fresh _ _ h3 q hq
  · refine sf_E_bit_of_fresh _ _ h1 q ?_
    simp [Shor.exponentScratchCleanReg, Reg.append, ExtReg.ownedReg, Readout.emptyExtReg, ExtReg.ofReg, Reg.empty, hq]


open AFP12 in
theorem sf_E_disjoint_core {c N ctrl : ℕ} {y work scratch : ExtReg} {flag : ℕ}
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (W : Set ℕ)
    (hW : ∀ q ∈ W, q ∉ y.active.qubits ∧ q ∉ (y.reserve.take 1).qubits ∧ q ∉ work.active.qubits ∧
      q ∉ scratch.active.qubits ∧ q ≠ flag) :
    _root_.Disjoint W (CmodMulInPlaceCore c N ctrl y work scratch flag hw hs4).sf_writeSupport := by
  rw [Set.disjoint_left]
  intro q hS hq
  obtain ⟨n1, n2, n3, n4, n5⟩ := hW q hS
  have nH : q ∉ (H_reg work.active).sf_writeSupport := fun h => n3 (sf_H_reg_writeSupport _ h)
  have hSign : ∀ h, cmpLtNWSignQubit scratch h ∈ scratch.active.qubits := fun h =>
    List.get_mem _ _
  have nSg : ∀ h, q ≠ cmpLtNWSignQubit scratch h := fun h e => n4 (e ▸ hSign h)
  simp only [CmodMulInPlaceCore, _root_.Shor.step1, _root_.Shor.step2, _root_.Shor.step3, _root_.Shor.step4, _root_.Shor.step5, cmpLtNW, fastConstMulInto,
    cmpLtNWDifference, IQFT, Gate.PhaseProdUsing, Gate.CPhaseProdUsing, Gate.sf_writeSupport,
    Set.mem_union, Set.mem_empty_iff_false, Set.mem_singleton_iff, sf_regSet,
    Set.mem_ofPred_eq] at hq
  simp only [ModMulCircuitWorkspaceOK.step1Workspace, ModMulCircuitWorkspaceOK.step2Workspace,
    ModMulCircuitWorkspaceOK.step5Workspace,
    Gate.PhaseProdWorkspace.zExt, Gate.PhaseProdWorkspace.ofExtRegs,
    ExtReg.withReserve_active, Gate.ExtReg.active_grow_qubits, List.mem_append] at hq
  simp [nH, n1, n2, n3, n4, n5, ExtReg.newBits] at hq

theorem sf_E_one [GateSemanticsFacts qs] [LowerGateClass qs] {L : PhaseProductLowerer}
    (hP : L.policy.Admissible) {W S : Set ℕ} {G G' : Gate}
    {hws : L.GateWorkspaceOK G} {hws' : L.GateWorkspaceOK G'}
    (T : AFP12.sf_Tr qs L S G G' hws hws') {ψ : qs.State}
    (hS : AFP12.sf_Cl qs S ψ) (hcl : L.GateWorkspaceCleanState qs G hws ψ)
    (hpres : AFP12.sf_Pres qs W G) (hW : AFP12.sf_Cl qs W ψ) :
    AFP12.sf_Cl qs W (LowerGateClass.evalL (qs := qs) (L.lowerGate G' hws') ψ) := by
  obtain ⟨hc', he⟩ := T ψ hS hcl
  rw [PhaseProductLowerer.lowerGate_correctness qs L hP G' hws' ψ hc', he]
  exact AFP12.sf_pres_cl hpres hW

theorem sf_E_gen [GateSemanticsFacts qs] [LowerGateClass qs] (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (y work scratch : ExtReg) (N c' ctrl flag F : ℕ)
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hW : ∀ q, F ≤ q → q ∉ y.active.qubits ∧ q ∉ (y.reserve.take 1).qubits ∧ q ∉ work.active.qubits ∧
      q ∉ scratch.active.qubits ∧ q ≠ flag)
    (wsC : L.GateWorkspaceOK (CmodMulInPlaceCore c' N ctrl y work scratch flag hw hs4))
    (T1 : ∀ (hws : L.GateWorkspaceOK (_root_.Shor.step1 c' N ctrl y work hw))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step1 c' N ctrl y work hw))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch) (_root_.Shor.step1 c' N ctrl y work hw)
        (AF.fullBoardAF 1 (_root_.Shor.step1 c' N ctrl y work hw)) hws hws')
    (T2 : ∀ (hws : L.GateWorkspaceOK (_root_.Shor.step2 N y work hw))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step2 N y work hw))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch) (_root_.Shor.step2 N y work hw)
        (AF.fullBoardAF 1 (_root_.Shor.step2 N y work hw)) hws hws')
    (T5 : ∀ (hws : L.GateWorkspaceOK (_root_.Shor.step5 (_root_.Shor.step5Constant c' N) N ctrl y work hw))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1
        (_root_.Shor.step5 (_root_.Shor.step5Constant c' N) N ctrl y work hw))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch)
        (_root_.Shor.step5 (_root_.Shor.step5Constant c' N) N ctrl y work hw)
        (AF.fullBoardAF 1 (_root_.Shor.step5 (_root_.Shor.step5Constant c' N) N ctrl y work hw)) hws hws')
    (ψ : qs.State) (hC : Readout.SemiclassicalCleanState qs y work scratch ψ)
    (hZ : AFP12.sf_Cl qs {q | F ≤ q} ψ)
    (h1 : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step1 c' N ctrl y work hw)))
    (h2 : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step2 N y work hw)))
    (h5 : L.GateWorkspaceOK (AF.fullBoardAF 1
        (_root_.Shor.step5 (_root_.Shor.step5Constant c' N) N ctrl y work hw))) :
    AFP12.sf_Cl qs {q | F ≤ q} (LowerGateClass.evalL (qs := qs) (L.lowerGate _ h1) ψ) ∧
    AFP12.sf_Cl qs {q | F ≤ q} (LowerGateClass.evalL (qs := qs) (L.lowerGate _ h2) ψ) ∧
    AFP12.sf_Cl qs {q | F ≤ q} (LowerGateClass.evalL (qs := qs) (L.lowerGate _ h5) ψ) := by
  have hd := sf_E_disjoint_core (c := c') (ctrl := ctrl) hw hs4 {q | F ≤ q} (fun q hq => hW q hq)
  have hn := Readout.cmodMul_noIdeal (cm := c') (N := N) (c := ctrl) (flag := flag) hw hs4
  unfold CmodMulInPlaceCore at hd hn
  simp only [Gate.sf_writeSupport, Set.disjoint_union_right] at hd
  obtain ⟨d1, d2, d3, d4, d5⟩ := hd
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  have P1 := AFP12.sf_pres_of_write (qs := qs) n1 d1
  have P2 := AFP12.sf_pres_of_write (qs := qs) n2 d2
  have P5 := AFP12.sf_pres_of_write (qs := qs) n5 d5
  have hws : L.GateWorkspaceOK (_root_.Shor.step1 c' N ctrl y work hw) ∧
      L.GateWorkspaceOK (_root_.Shor.step2 N y work hw) ∧
      L.GateWorkspaceOK (_root_.Shor.step3 N (y.grow 1) scratch flag) ∧
      L.GateWorkspaceOK (_root_.Shor.step4 N (y.grow 1) work scratch flag hs4) ∧
      L.GateWorkspaceOK (_root_.Shor.step5 (_root_.Shor.step5Constant c' N) N ctrl y work hw) := wsC
  let carrier := shorConcreteCarrier Readout.emptyExtReg scratch (Readout.emptyExtReg_ownedDisjoint scratch)
  have hdataScratch : y.OwnedDisjoint scratch := by
    simpa [ExtReg.OwnedDisjoint, Gate.ExtReg.ownedQubits_grow] using hs4.data_scratch_disjoint
  have hcarrierData : carrier.OwnedDisjoint y :=
    shorConcreteCarrier_ownedDisjoint_right _ scratch y _ (Readout.emptyExtReg_ownedDisjoint _)
      (ownedDisjoint_symm hdataScratch)
  have hcarrierWork : carrier.OwnedDisjoint work :=
    shorConcreteCarrier_ownedDisjoint_right _ scratch work _ (Readout.emptyExtReg_ownedDisjoint _)
      (ownedDisjoint_symm hs4.work_scratch_disjoint)
  have hcleanCarrier : ShorLoweringCleanState qs carrier y work ψ := by
    simpa [carrier, shorConcreteCarrier] using! hC
  have hS := sf_E_cl_S y work scratch ψ hC
  refine ⟨sf_E_one hP (T1 hws.1 h1) hS ?_ P1 hZ, sf_E_one hP (T2 hws.2.1 h2) hS ?_ P2 hZ,
    sf_E_one hP (T5 hws.2.2.2.2 h5) hS ?_ P5 hZ⟩
  · exact (_root_.Shor.PhaseProductLowerer.lowered_step1_ready_and_full_clean qs L hP carrier y work c' N ctrl hcarrierWork hw
      hws.1 ψ hcleanCarrier).1
  · exact (_root_.Shor.PhaseProductLowerer.lowered_step2_ready_and_carry_clean qs L hP carrier y work N hcarrierData hw
      hws.2.1 ψ hcleanCarrier).1
  · exact (_root_.Shor.PhaseProductLowerer.lowered_step5_ready_and_full_clean qs L hP carrier y work (_root_.Shor.step5Constant c' N) N ctrl
      hcarrierData hcarrierWork hw hws.2.2.2.2 ψ hcleanCarrier).1

set_option maxHeartbeats 1600000 in
theorem sf_E_N6_core [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) (hP : L.policy.Admissible) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (hF : sf_Below L inst m F) (c' : ℕ) (u1 u2 u3 u4 u5 : LowGate)
    (hu : sf_IsRound L inst m c' u1 u2 u3 u4 u5) (ψ : qs.State) (hψ : sf_Inv qs L inst m F ψ)
    (T1 : ∀ {N c ctrl : ℕ} {y work scratch : ExtReg} (hw : ModMulCircuitWorkspaceOK y work)
      (_hcy : ctrl ∉ y.active.qubits) (_hcw : ctrl ∉ work.active.qubits)
      (hws : L.GateWorkspaceOK (_root_.Shor.step1 c N ctrl y work hw))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step1 c N ctrl y work hw))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch) (_root_.Shor.step1 c N ctrl y work hw)
        (AF.fullBoardAF 1 (_root_.Shor.step1 c N ctrl y work hw)) hws hws')
    (T2 : ∀ {N : ℕ} {y work scratch : ExtReg} (hw : ModMulCircuitWorkspaceOK y work)
      (hws : L.GateWorkspaceOK (_root_.Shor.step2 N y work hw))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step2 N y work hw))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch) (_root_.Shor.step2 N y work hw)
        (AF.fullBoardAF 1 (_root_.Shor.step2 N y work hw)) hws hws')
    (T5 : ∀ {N ctrl : ℕ} {y work scratch : ExtReg} (hw : ModMulCircuitWorkspaceOK y work) (k5 : ℕ)
      (_hcw : ctrl ∉ work.active.qubits) (_hcg : ctrl ∉ (y.grow 1).active.qubits)
      (hws : L.GateWorkspaceOK (_root_.Shor.step5 k5 N ctrl y work hw))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step5 k5 N ctrl y work hw))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch) (_root_.Shor.step5 k5 N ctrl y work hw)
        (AF.fullBoardAF 1 (_root_.Shor.step5 k5 N ctrl y work hw)) hws hws') :
    AFP12.sf_Cl qs {q | F ≤ q} (LowerGateClass.evalL (qs := qs) u1 ψ) ∧
    AFP12.sf_Cl qs {q | F ≤ q} (LowerGateClass.evalL (qs := qs) u2 ψ) ∧
    AFP12.sf_Cl qs {q | F ≤ q} (LowerGateClass.evalL (qs := qs) u5 ψ) := by
  have hl := PhaseProductLowerer.Reference.referenceSemiclassicalLayout L inst m
  have wsC := PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK L inst m 1
  unfold sf_IsRound at hu
  dsimp only at hu
  obtain ⟨h1, h2, h3, h4, h5, e1, e2, e3, e4, e5⟩ := hu
  subst e1 e2 e5
  have wsC' := wsC.2.2.2.1
  have hbd := sf_below_dwf L inst m F hF
  have hscr : ∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch.active.qubits,
      q < F := by
    intro q hq
    refine hF q ?_
    change q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.ownedQubits ++
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.ownedQubits ++
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.ownedQubits ++
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch.ownedQubits ++
      [(PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag]
    simp only [List.mem_append, List.mem_singleton]
    exact Or.inl (Or.inr (List.mem_append_left _ hq))
  have hcy : PhaseProductLowerer.Reference.referenceControl L inst m ∉
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.active.qubits :=
    fun h => hl.c_not_mem_data (List.mem_append_left _ h)
  have hcw : PhaseProductLowerer.Reference.referenceControl L inst m ∉
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.active.qubits :=
    fun h => hl.c_not_mem_work (List.mem_append_left _ h)
  have hcg : PhaseProductLowerer.Reference.referenceControl L inst m ∉
      ((PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.grow 1).active.qubits := by
    intro hq
    have hqa : PhaseProductLowerer.Reference.referenceControl L inst m ∈
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.active.qubits ∨
        PhaseProductLowerer.Reference.referenceControl L inst m ∈ ((PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.reserve.take 1).qubits := by
      simpa [ExtReg.grow, Reg.append, ExtReg.newBits] using hq
    rcases hqa with h' | h'
    · exact hcy h'
    · exact hl.c_not_mem_data (List.mem_append_right _ (List.mem_of_mem_take h'))
  refine sf_E_gen L hP (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch inst.N c' (PhaseProductLowerer.Reference.referenceControl L inst m) (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag F
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) ?_ wsC' ?_ ?_ ?_ ψ hψ.1 hψ.2 h1 h2 h5
  · intro q hq
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hbd.1 q (by simp [ExtReg.grow, Reg.append, ExtReg.newBits, h]); omega
    · have := hbd.1 q (by simp [ExtReg.grow, Reg.append, ExtReg.newBits, h]); omega
    · have := hbd.2.1 q h; omega
    · have := hscr q h; omega
    · have := hbd.2.2; omega
  · exact fun hws hws' => T1 (N := inst.N) (c := c') (ctrl := (PhaseProductLowerer.Reference.referenceControl L inst m)) (y := (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data)
      (work := (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work) (scratch := (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch) (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m) hcy hcw hws hws'
  · exact fun hws hws' => T2 (N := inst.N) (y := (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data)
      (work := (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work) (scratch := (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch) (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m) hws hws'
  · exact fun hws hws' => T5 (N := inst.N) (ctrl := (PhaseProductLowerer.Reference.referenceControl L inst m)) (y := (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data)
      (work := (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work) (scratch := (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch) (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m) _ hcw hcg hws hws'


theorem sf_N6_zero_preserved [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) (hL : sf_J5Lowerer L) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (_hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F) (c' : ℕ) (u1 u2 u3 u4 u5 : LowGate)
    (hu : sf_IsRound L inst m c' u1 u2 u3 u4 u5) (ψ : qs.State) (hψ : sf_Inv qs L inst m F ψ) :
    AFP12.sf_Cl qs {q | F ≤ q} (LowerGateClass.evalL (qs := qs) u1 ψ) ∧
    AFP12.sf_Cl qs {q | F ≤ q} (LowerGateClass.evalL (qs := qs) u2 ψ) ∧
    AFP12.sf_Cl qs {q | F ≤ q} (LowerGateClass.evalL (qs := qs) u5 ψ) := by
  obtain ⟨P, hP, hcase⟩ := hL
  rcases hcase with rfl | ⟨t, rfl⟩
  · exact sf_E_N6_core _ hP inst m F hF c' u1 u2 u3 u4 u5 hu ψ hψ
      (fun hw hcy hcw hws _ => AFP12.sf_Tr_step1 P hP hw hcy hcw hws)
      (fun hw hws _ => AFP12.sf_Tr_step2 P hP hw hws)
      (fun hw k5 hcw hcg hws _ => AFP12.sf_Tr_step5 P hP hw k5 hcw hcg hws)
  · exact sf_E_N6_core _ hP inst m F hF c' u1 u2 u3 u4 u5 hu ψ hψ
      (fun hw hcy hcw hws _ => AFP12T.sf_Tr_step1 P t hP hw hcy hcw hws)
      (fun hw hws _ => AFP12T.sf_Tr_step2 P t hP hw hws)
      (fun hw k5 hcw hcg hws _ => AFP12T.sf_Tr_step5 P t hP hw k5 hcw hcg hws)


/-! ### Helpers for N7 (prover C) -/

theorem sf_C_lr125 [GateSemanticsFacts qs] [LowerGateClass qs] (L : PhaseProductLowerer)
    (hP : L.policy.Admissible) (data work scratch : ExtReg) (c N ctrl flag : ℕ)
    (hmod : ModMulCircuitWorkspaceOK data work)
    (hs4 : CmpLtNWWorkspace N (data.grow 1) work scratch flag) :
    (∀ (hws : L.GateWorkspaceOK (_root_.Shor.step1 c N ctrl data work hmod)) (ψ : qs.State),
      Readout.SemiclassicalCleanState qs data work scratch ψ →
      PhaseProductLowerer.LoweredCleanResult qs L (Readout.SemiclassicalCleanState qs data work scratch)
        (_root_.Shor.step1 c N ctrl data work hmod) hws ψ) ∧
    (∀ (hws : L.GateWorkspaceOK (_root_.Shor.step2 N data work hmod)) (ψ : qs.State),
      Readout.SemiclassicalCleanState qs data work scratch ψ →
      PhaseProductLowerer.LoweredCleanResult qs L (Readout.SemiclassicalCleanState qs data work scratch)
        (_root_.Shor.step2 N data work hmod) hws ψ) ∧
    (∀ (hws : L.GateWorkspaceOK (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl data work hmod))
      (ψ : qs.State),
      Readout.SemiclassicalCleanState qs data work scratch ψ →
      PhaseProductLowerer.LoweredCleanResult qs L (Readout.SemiclassicalCleanState qs data work scratch)
        (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl data work hmod) hws ψ) := by
  let x := Readout.emptyExtReg
  have hxScratch : x.OwnedDisjoint scratch := Readout.emptyExtReg_ownedDisjoint _
  let carrier := shorConcreteCarrier x scratch hxScratch
  have hdataScratch : data.OwnedDisjoint scratch := by
    simpa [ExtReg.OwnedDisjoint, Gate.ExtReg.ownedQubits_grow] using hs4.data_scratch_disjoint
  have hcarrierData : carrier.OwnedDisjoint data :=
    shorConcreteCarrier_ownedDisjoint_right x scratch data hxScratch (Readout.emptyExtReg_ownedDisjoint _)
      (ownedDisjoint_symm hdataScratch)
  have hcarrierWork : carrier.OwnedDisjoint work :=
    shorConcreteCarrier_ownedDisjoint_right x scratch work hxScratch (Readout.emptyExtReg_ownedDisjoint _)
      (ownedDisjoint_symm hs4.work_scratch_disjoint)
  refine ⟨fun hws ψ hclean => ?_, fun hws ψ hclean => ?_, fun hws ψ hclean => ?_⟩
  · simpa [carrier, shorConcreteCarrier] using!
      (PhaseProductLowerer.lowered_step1_ready_and_full_clean qs L hP carrier data work c N ctrl hcarrierWork hmod hws ψ
        (by simpa [carrier, shorConcreteCarrier] using! hclean))
  · simpa [carrier, shorConcreteCarrier] using!
      (PhaseProductLowerer.lowered_step2_ready_and_carry_clean qs L hP carrier data work N hcarrierData hmod hws ψ
        (by simpa [carrier, shorConcreteCarrier] using! hclean))
  · simpa [carrier, shorConcreteCarrier] using!
      (PhaseProductLowerer.lowered_step5_ready_and_full_clean qs L hP carrier data work
        (_root_.Shor.step5Constant c N) N ctrl hcarrierData hcarrierWork hmod hws ψ
        (by simpa [carrier, shorConcreteCarrier] using! hclean))

theorem sf_C_S_of_clean_gen (y work scratch : ExtReg) {ψ : qs.State}
    (h : Readout.SemiclassicalCleanState qs y work scratch ψ) :
    AFP12.sf_Cl qs (AFP12.sf_S y work scratch) ψ := by
  refine AFP12.sf_cl_mono (fun b hb => ?_) h
  obtain ⟨h1, h2, h3⟩ := hb
  intro q hq
  rcases hq with hq | hq | hq
  · exact sf_C_bit_of_fresh h2 hq
  · exact sf_C_bit_of_fresh h3 hq
  · refine sf_C_bit_of_fresh h1 ?_
    simp [Shor.exponentScratchCleanReg, Reg.append, ExtReg.ownedReg, Readout.emptyExtReg,
      ExtReg.ofReg, Reg.empty, hq]

theorem sf_C_core (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m c' : ℕ) :
    L.GateWorkspaceOK (CmodMulInPlaceCore c' inst.N (PhaseProductLowerer.Reference.referenceControl L inst m)
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
      (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
      (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)) := by
  have hws := PhaseProductLowerer.Reference.reference_gateWorkspaceOK L inst m
  have h3 := hws.2.2.1
  unfold modExpApproxValid at h3
  rw [PhaseProductLowerer.Reference.referenceX_qubits_eq] at h3
  exact h3.1

theorem sf_C_Tr125 [GateSemanticsFacts qs] [LowerGateClass qs] (L : PhaseProductLowerer) (hL : sf_J5Lowerer L)
    (N c ctrl : ℕ) (y work scratch : ExtReg) (_flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hcy : ctrl ∉ y.active.qubits) (hcw : ctrl ∉ work.active.qubits) (hcg : ctrl ∉ (y.grow 1).active.qubits) :
    (∀ (hws : L.GateWorkspaceOK (_root_.Shor.step1 c N ctrl y work hw))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step1 c N ctrl y work hw))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch) (_root_.Shor.step1 c N ctrl y work hw)
        (AF.fullBoardAF 1 (_root_.Shor.step1 c N ctrl y work hw)) hws hws') ∧
    (∀ (hws : L.GateWorkspaceOK (_root_.Shor.step2 N y work hw))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1 (_root_.Shor.step2 N y work hw))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch) (_root_.Shor.step2 N y work hw)
        (AF.fullBoardAF 1 (_root_.Shor.step2 N y work hw)) hws hws') ∧
    (∀ (hws : L.GateWorkspaceOK (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw))
      (hws' : L.GateWorkspaceOK (AF.fullBoardAF 1
        (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw))),
      AFP12.sf_Tr qs L (AFP12.sf_S y work scratch)
        (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw)
        (AF.fullBoardAF 1 (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl y work hw)) hws hws') := by
  obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL
  · exact ⟨fun hws hws' => AFP12.sf_Tr_step1 P hP hw hcy hcw hws, fun hws hws' => AFP12.sf_Tr_step2 P hP hw hws,
      fun hws hws' => AFP12.sf_Tr_step5 P hP hw _ hcw hcg hws⟩
  · exact ⟨fun hws hws' => AFP12T.sf_Tr_step1 P t hP hw hcy hcw hws,
      fun hws hws' => AFP12T.sf_Tr_step2 P t hP hw hws,
      fun hws hws' => AFP12T.sf_Tr_step5 P t hP hw _ hcw hcg hws⟩

-- **N7 (one round).**
set_option maxHeartbeats 1600000 in
theorem sf_N7_round [GateSemanticsFacts qs] [LowerGateClass qs]
    (h3 : Step3Stmt) (h4 : Step4Stmt)
    (L : PhaseProductLowerer) (hL : sf_J5Lowerer L) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F) (c' : ℕ) (u1 u2 u3 u4 u5 : LowGate)
    (hu : sf_IsRound L inst m c' u1 u2 u3 u4 u5) (ψ : qs.State) (hψ : sf_Inv qs L inst m F ψ) :
    LowerGateClass.evalL (qs := qs)
        (replace34 (w1Ref L inst m F) (LowGate.seq u1 (LowGate.seq u2 (LowGate.seq u3 (LowGate.seq u4 u5))))) ψ =
      LowerGateClass.evalL (qs := qs) (LowGate.seq u1 (LowGate.seq u2 (LowGate.seq u3 (LowGate.seq u4 u5)))) ψ ∧
    sf_Inv qs L inst m F
      (LowerGateClass.evalL (qs := qs) (LowGate.seq u1 (LowGate.seq u2 (LowGate.seq u3 (LowGate.seq u4 u5)))) ψ) := by
  have hP : L.policy.Admissible := by
    rcases hL with ⟨P, hP, rfl | ⟨t, rfl⟩⟩ <;> exact hP
  have hN5 := fun ψ' hψ' => sf_N5_w1_eq_steps34 h3 h4 L hL inst m F hodd hF c' u1 u2 u3 u4 u5 hu ψ' hψ'
  have hN6 := fun ψ' hψ' => sf_N6_zero_preserved L hL inst m F hodd hF c' u1 u2 u3 u4 u5 hu ψ' hψ'
  have hl := PhaseProductLowerer.Reference.referenceSemiclassicalLayout L inst m
  have hw := PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m
  have hcore := sf_C_core L inst m c'
  have hcy : PhaseProductLowerer.Reference.referenceControl L inst m ∉ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.active.qubits :=
    fun h => hl.c_not_mem_data (by simp only [ExtReg.ownedQubits, List.mem_append]; exact Or.inl h)
  have hcw : PhaseProductLowerer.Reference.referenceControl L inst m ∉ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work.active.qubits :=
    fun h => hl.c_not_mem_work (by simp only [ExtReg.ownedQubits, List.mem_append]; exact Or.inl h)
  have hcg : PhaseProductLowerer.Reference.referenceControl L inst m ∉ ((PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.grow 1).active.qubits := fun h =>
    hl.c_not_mem_data (by
      simp only [ExtReg.grow, ExtReg.newBits, Reg.append, Reg.take, List.mem_append] at h
      simp only [ExtReg.ownedQubits, List.mem_append]
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_take h))
  obtain ⟨hT1, hT2, hT5⟩ := sf_C_Tr125 (qs := qs) L hL inst.N c' _ (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag hw hcy hcw hcg
  obtain ⟨hr1, hr2, hr5⟩ := sf_C_lr125 (qs := qs) L hP (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch c' inst.N
    (PhaseProductLowerer.Reference.referenceControl L inst m) (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag hw
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)
  obtain ⟨h1, h2, h3', h4', h5, e1, e2, e3, e4, e5⟩ := hu
  subst e1 e2 e3 e4 e5
  have h1' := hcore.1
  have h2' := hcore.2.1
  have h5' := hcore.2.2.2.2
  have key : ∀ (G G' : Gate) (hws : L.GateWorkspaceOK G) (hws' : L.GateWorkspaceOK G') (φ : qs.State),
      AFP12.sf_Tr qs L (AFP12.sf_S (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch) G G' hws hws' →
      Readout.SemiclassicalCleanState qs (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch φ →
      PhaseProductLowerer.LoweredCleanResult qs L
        (Readout.SemiclassicalCleanState qs (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch) G hws φ →
      Readout.SemiclassicalCleanState qs (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
        (LowerGateClass.evalL (qs := qs) (L.lowerGate G' hws') φ) := by
    intro G G' hws hws' φ hT hφ hr
    obtain ⟨hw1, hP1⟩ := hr
    obtain ⟨hw1', he1⟩ := hT φ (sf_C_S_of_clean_gen _ _ _ hφ) hw1
    rw [PhaseProductLowerer.lowerGate_correctness qs L hP _ hws' φ hw1', he1,
      ← PhaseProductLowerer.lowerGate_correctness qs L hP _ hws φ hw1]
    exact hP1
  have hrep : ∀ w : LowGate, replace34 w (LowGate.seq (L.lowerGate _ h1) (LowGate.seq (L.lowerGate _ h2)
      (LowGate.seq (L.lowerGate _ h3') (LowGate.seq (L.lowerGate _ h4') (L.lowerGate _ h5))))) =
      LowGate.seq (L.lowerGate _ h1) (LowGate.seq (L.lowerGate _ h2) (LowGate.seq w (L.lowerGate _ h5))) :=
    fun w => rfl
  rw [hrep]
  simp only [LowerGateClass.evalL_seq]
  have hψ1 := key _ _ h1' h1 ψ (hT1 h1' h1) hψ.1 (hr1 h1' ψ hψ.1)
  have hI1 : sf_Inv qs L inst m F (LowerGateClass.evalL (qs := qs) (L.lowerGate _ h1) ψ) := ⟨hψ1, (hN6 ψ hψ).1⟩
  generalize LowerGateClass.evalL (qs := qs) (L.lowerGate _ h1) ψ = ψ1 at hI1 hψ1 ⊢
  have hψ2 := key _ _ h2' h2 ψ1 (hT2 h2' h2) hψ1 (hr2 h2' ψ1 hψ1)
  have hI2 : sf_Inv qs L inst m F (LowerGateClass.evalL (qs := qs) (L.lowerGate _ h2) ψ1) :=
    ⟨hψ2, (hN6 ψ1 hI1).2.1⟩
  generalize LowerGateClass.evalL (qs := qs) (L.lowerGate _ h2) ψ1 = ψ2 at hI2 hψ2 ⊢
  obtain ⟨hE5, hI5⟩ := hN5 ψ2 hI2
  simp only [LowerGateClass.evalL_seq] at hE5
  have hI4 : sf_Inv qs L inst m F (LowerGateClass.evalL (qs := qs) (L.lowerGate _ h4')
      (LowerGateClass.evalL (qs := qs) (L.lowerGate _ h3') ψ2)) := by
    rw [← hE5]; exact hI5
  have hψ5 := key _ _ h5' h5 _ (hT5 h5' h5) hI4.1 (hr5 h5' _ hI4.1)
  exact ⟨by rw [hE5], hψ5, (hN6 _ hI4).2.2⟩

/-- **N8a (surgery recursion on one more round).** `qSurgery` on the lowered `readoutRounds U c (k+1)`. -/
theorem sf_N8a_surgery_succ (L : PhaseProductLowerer) (w : LowGate) (U : ℕ → Gate) (c k : ℕ)
    (h : MWorkspaceOK L (_root_.Shor.readoutRounds U c (k + 1))) :
    qSurgery w (lowerM L (_root_.Shor.readoutRounds U c (k + 1)) h) =
      MLowGate.seq (qSurgery w (lowerM L (_root_.Shor.readoutRounds U c k) h.1))
        (MLowGate.seq (lowerM L (MGate.unitary (Gate.H c)) h.2.1)
          (MLowGate.seq (MLowGate.unitary (replace34 w (L.lowerGate (U k) h.2.2.1)))
            (lowerM L (MGate.seq (MGate.ffPhase c k) (MGate.seq (MGate.unitary (Gate.H c)) (MGate.measureReset c)))
              h.2.2.2))) := by
  simp only [readoutRounds, lowerM, qSurgery]

/-- **N8b (top of the surgery).** J5's lowered circuit is `init` then the lowered rounds, and `qSurgery` skips the
`init` gate. -/
theorem sf_L_lowerGate_congr (L : PhaseProductLowerer) {G G' : Gate} (e : G = G')
    (h : L.GateWorkspaceOK G) (h' : L.GateWorkspaceOK G') : L.lowerGate G h = L.lowerGate G' h' := by
  subst e; rfl

theorem sf_N8b_surgery_top (L : PhaseProductLowerer) (w : LowGate) (a N c m : ℕ) (y work scratch : ExtReg)
    (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK L (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (orderFindingSemiclassical a N c m y work scratch flag hw hs4))) :
    ∃ (hI : L.GateWorkspaceOK (AF.fullBoardAF 1 (initY1 y.active)))
      (hR : MWorkspaceOK L (_root_.Shor.readoutRounds
        (fun j => AF.fullBoardAF 1 (semiclassicalMultipliers a N c m y work scratch flag hw hs4 j)) c m)),
      lowerM L (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) hws =
        MLowGate.seq (MLowGate.unitary (L.lowerGate (AF.fullBoardAF 1 (initY1 y.active)) hI))
          (lowerM L (_root_.Shor.readoutRounds
            (fun j => AF.fullBoardAF 1 (semiclassicalMultipliers a N c m y work scratch flag hw hs4 j)) c m) hR) ∧
      qSurgery w (lowerM L (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
          (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) hws) =
        MLowGate.seq (MLowGate.unitary (L.lowerGate (AF.fullBoardAF 1 (initY1 y.active)) hI))
          (qSurgery w (lowerM L (_root_.Shor.readoutRounds
            (fun j => AF.fullBoardAF 1 (semiclassicalMultipliers a N c m y work scratch flag hw hs4 j)) c m) hR)) := by
  have hmap := ReferenceAF.mapUnitary_orderFindingSemiclassical (AF.fullBoardAF 1) (fun q => rfl) rfl
    a N c m y work scratch flag hw hs4 (AFP12.sf_fullBoardAF_initY1 _)
  revert hws
  rw [hmap]
  intro hws
  have hI : L.GateWorkspaceOK (AF.fullBoardAF 1 (initY1 y.active)) := by
    rw [AFP12.sf_fullBoardAF_initY1]; exact hws.1
  refine ⟨hI, hws.2, ?_, ?_⟩
  · show MLowGate.seq (MLowGate.unitary (L.lowerGate (initY1 y.active) hws.1)) _ = _
    rw [sf_L_lowerGate_congr L (AFP12.sf_fullBoardAF_initY1 y.active).symm hws.1 hI]
  · show qSurgery w (MLowGate.seq (MLowGate.unitary (L.lowerGate (initY1 y.active) hws.1)) _) = _
    rw [sf_L_lowerGate_congr L (AFP12.sf_fullBoardAF_initY1 y.active).symm hws.1 hI]
    generalize L.lowerGate (AF.fullBoardAF 1 (initY1 y.active)) hI = I
    cases m with
    | zero => simp [readoutRounds, lowerM, qSurgery]
    | succ k => simp [readoutRounds, lowerM, qSurgery]

/-- **N9 (induction over the rounds, generic).** If the round surgery is harmless on a class `I` that every
other lowered gate keeps, the surgered and the unsurgered lowered `readoutRounds` agree on `I`-branching states. -/
theorem sf_N9_surgery_induction [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (L : PhaseProductLowerer) (w : LowGate) (U : ℕ → Gate) (c m : ℕ) (I : qs.State → Prop)
    (hround : ∀ k < m, ∀ (hk : L.GateWorkspaceOK (U k)) (ψ : qs.State), I ψ →
      LowerGateClass.evalL (qs := qs) (replace34 w (L.lowerGate (U k) hk)) ψ =
        LowerGateClass.evalL (qs := qs) (L.lowerGate (U k) hk) ψ ∧
      I (LowerGateClass.evalL (qs := qs) (L.lowerGate (U k) hk) ψ))
    (hH : ∀ (hc : L.GateWorkspaceOK (Gate.H c)) (ψ : qs.State), I ψ →
      I (LowerGateClass.evalL (qs := qs) (L.lowerGate (Gate.H c) hc) ψ))
    (hid : ∀ (hc : L.GateWorkspaceOK Gate.id) (ψ : qs.State), I ψ →
      I (LowerGateClass.evalL (qs := qs) (L.lowerGate Gate.id hc) ψ))
    (hff : ∀ (j : ℕ) (ψ : MState qs), (∀ r, I (ψ r)) → ∀ r, I ((MLowGate.ffPhase c j).eval ψ r))
    (hmr : ∀ ψ : MState qs, (∀ r, I (ψ r)) → ∀ r, I ((MLowGate.measureReset c).eval ψ r))
    (hws : MWorkspaceOK L (_root_.Shor.readoutRounds U c m)) (ψ : MState qs) (hψ : ∀ r, I (ψ r)) :
    (qSurgery w (lowerM L (_root_.Shor.readoutRounds U c m) hws)).eval ψ =
        (lowerM L (_root_.Shor.readoutRounds U c m) hws).eval ψ ∧
      ∀ r, I ((lowerM L (_root_.Shor.readoutRounds U c m) hws).eval ψ r) := by
  have key : ∀ n, n ≤ m → ∀ (hws : MWorkspaceOK L (_root_.Shor.readoutRounds U c n)) (ψ : MState qs),
      (∀ r, I (ψ r)) →
      (qSurgery w (lowerM L (_root_.Shor.readoutRounds U c n) hws)).eval ψ =
          (lowerM L (_root_.Shor.readoutRounds U c n) hws).eval ψ ∧
        ∀ r, I ((lowerM L (_root_.Shor.readoutRounds U c n) hws).eval ψ r) := by
    intro n
    induction n with
    | zero =>
      intro _ hws ψ hψ
      exact ⟨rfl, fun r => hid hws _ (hψ r)⟩
    | succ k ih =>
      intro hk hws ψ hψ
      obtain ⟨hE, hI⟩ := ih (by omega) hws.1 ψ hψ
      have hk' : k < m := by omega
      rw [sf_N8a_surgery_succ]
      set ψ1 := (lowerM L (_root_.Shor.readoutRounds U c k) hws.1).eval ψ with hψ1
      have hX : ∀ r, I (((MLowGate.unitary (L.lowerGate (Gate.H c) hws.2.1)).eval ψ1) r) :=
        fun r => hH hws.2.1 _ (hI r)
      set X := (MLowGate.unitary (L.lowerGate (Gate.H c) hws.2.1)).eval ψ1 with hXdef
      have heq : (MLowGate.unitary (replace34 w (L.lowerGate (U k) hws.2.2.1))).eval X =
          (MLowGate.unitary (L.lowerGate (U k) hws.2.2.1)).eval X :=
        funext fun r => (hround k hk' hws.2.2.1 (X r) (hX r)).1
      have hY : ∀ r, I (((MLowGate.unitary (L.lowerGate (U k) hws.2.2.1)).eval X) r) :=
        fun r => (hround k hk' hws.2.2.1 (X r) (hX r)).2
      have hT : ∀ φ : MState qs, (∀ r, I (φ r)) →
          ∀ r, I ((lowerM L (MGate.seq (MGate.ffPhase c k) (MGate.seq (MGate.unitary (Gate.H c))
            (MGate.measureReset c))) hws.2.2.2).eval φ r) := by
        intro φ hφ
        exact hmr _ (fun r => hH _ _ (hff k φ hφ r))
      refine ⟨?_, ?_⟩
      · show (lowerM L (MGate.seq (MGate.ffPhase c k) (MGate.seq (MGate.unitary (Gate.H c))
            (MGate.measureReset c))) hws.2.2.2).eval
          ((MLowGate.unitary (replace34 w (L.lowerGate (U k) hws.2.2.1))).eval
            ((MLowGate.unitary (L.lowerGate (Gate.H c) hws.2.1)).eval
              ((qSurgery w (lowerM L (_root_.Shor.readoutRounds U c k) hws.1)).eval ψ))) =
          (lowerM L (MGate.seq (MGate.ffPhase c k) (MGate.seq (MGate.unitary (Gate.H c))
            (MGate.measureReset c))) hws.2.2.2).eval
          ((MLowGate.unitary (L.lowerGate (U k) hws.2.2.1)).eval X)
        rw [hE, ← hXdef, heq]
      · exact hT _ hY
  exact key m le_rfl hws ψ hψ

/-- **N10 (start).** The all-zero ket is in the invariant, and so is it after J5's `init` gate. -/
theorem sf_N10_start [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (L : PhaseProductLowerer) (hL : sf_J5Lowerer L) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (_hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F)
    (hI : L.GateWorkspaceOK (AF.fullBoardAF 1
      (initY1 (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.active))) :
    (∀ r, sf_Inv qs L inst m F (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r)) ∧
    (∀ r, sf_Inv qs L inst m F
      (LowerGateClass.evalL (qs := qs)
        (L.lowerGate (AF.fullBoardAF 1
          (initY1 (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.active)) hI)
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r))) := by
  have hP : L.policy.Admissible := by
    obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL <;> exact hP
  have hz := Readout.SemiclassicalWorkspaceCleanInput.of_shor
    (PhaseProductLowerer.Reference.allocatedReferenceWorkspaceCleanInput (qs := qs) L inst m)
  have hempty : FreshZero Readout.emptyExtReg.reserve (RegEncoding.zero (Basis := qs.Basis)) := by
    have := RegEncoding.toNat_lt_ASize Reg.empty (RegEncoding.zero (Basis := qs.Basis))
    simp only [ASize, regSize, Reg.width, Reg.empty, List.length_nil, pow_zero,
      Nat.lt_one_iff] at this
    exact this
  have hscratch : RegEncoding.toNat
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch.active
      (RegEncoding.zero (Basis := qs.Basis)) = 0 :=
    AFP12.sf_freshZero_of_bits _ _ (fun q _ => RegEncoding.bit_zero q)
  have hk : sf_Inv qs L inst m F (qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
    ⟨shorConcreteCleanState_ket ⟨hempty, hz.1, hz.2.1, hz.2.2⟩ hscratch,
      CleanClosure.ket _ (fun q _ => RegEncoding.bit_zero q)⟩
  have h0 : ∀ r, sf_Inv qs L inst m F (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))) r) := by
    intro r
    unfold MState.init
    split
    · exact hk
    · exact ⟨ThreeRegsCleanState.zero, CleanClosure.zero⟩
  refine ⟨h0, fun r => ?_⟩
  have hI' : L.GateWorkspaceOK
      (initY1 (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data.active) := by
    rw [AFP12.sf_fullBoardAF_initY1] at hI; exact hI
  rw [PhaseProductLowerer.lowerGate_congr L (AFP12.sf_fullBoardAF_initY1 _) hI hI',
    PhaseProductLowerer.lowerGate_correctness qs L hP _ hI' _
      (PhaseProductLowerer.WorkspaceFree.clean (workspaceFree_initY1 _) hI' _)]
  obtain ⟨h1, h2⟩ := h0 r
  refine ⟨Readout.cleanState_initY1 (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) h1, ?_⟩
  refine AFP12.sf_pres_cl (AFP12.sf_pres_of_write (S := {q | F ≤ q}) ?_ ?_) h2
  · simp only [initY1]
    split <;> trivial
  · rw [Set.disjoint_left]
    intro q hS hq
    have hq' := AFP12.sf_initY1_writeSupport _ hq
    have hlt := hF q (by
      simp only [layoutQubits]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ hq')))))
    exact absurd hS (not_le.mpr hlt)

/-- **N11 (EQ, policy).** The quotient board and J5 reach the same final state from the all-zero ket. -/
theorem sf_roundSplit_eq {g u1 u2 u3 u4 u5 : LowGate} (h : roundSplit g = some (u1, u2, u3, u4, u5)) :
    g = LowGate.seq u1 (LowGate.seq u2 (LowGate.seq u3 (LowGate.seq u4 u5))) := by
  unfold roundSplit at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl
  · cases h

/-- The upstream semiclassical gate on the reference layout of `L`. -/
noncomputable def sf_scGate (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : MGate :=
  orderFindingSemiclassical inst.a inst.N (PhaseProductLowerer.Reference.referenceControl L inst m)
    (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active)
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m)

theorem sf_N11_core [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (h3 : Step3Stmt) (h4 : Step4Stmt)
    (L : PhaseProductLowerer) (hL : sf_J5Lowerer L) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (hodd : inst.N % 2 = 1) (hF : sf_Below L inst m F)
    (hws : MWorkspaceOK L (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (sf_scGate L inst m))) :
    (qSurgery (w1Ref L inst m F) (lowerM L (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (sf_scGate L inst m)) hws)).eval
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) =
      (lowerM L (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (sf_scGate L inst m)) hws).eval
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) := by
  have hP : L.policy.Admissible := by
    obtain ⟨P, hP, rfl | ⟨t, rfl⟩⟩ := hL <;> exact hP
  have hl := PhaseProductLowerer.Reference.referenceSemiclassicalLayout L inst m
  have hoff := Readout.offClean_of_layout hl
  have hcF : PhaseProductLowerer.Reference.referenceControl L inst m ∉ {q | F ≤ q} := by
    intro hc
    have hx := PhaseProductLowerer.Reference.referenceX_qubits_eq L inst m
    have hmem : PhaseProductLowerer.Reference.referenceControl L inst m ∈
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.ownedQubits :=
      List.mem_append_left _ (by rw [hx]; exact List.mem_cons_self)
    have := hF _ (by
      simp only [layoutQubits]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmem)))
    exact absurd hc (not_le.mpr this)
  obtain ⟨hI, hR, e1, e2⟩ := sf_N8b_surgery_top L (w1Ref L inst m F) inst.a inst.N
    (PhaseProductLowerer.Reference.referenceControl L inst m)
    (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active)
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
    (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
    (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
    (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) hws
  rw [show qSurgery (w1Ref L inst m F) (lowerM L (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (sf_scGate L inst m)) hws) = _
      from e2,
    show lowerM L (ReferenceAF.mapUnitary (AF.fullBoardAF 1) (sf_scGate L inst m)) hws = _ from e1]
  obtain ⟨_, h10⟩ := sf_N10_start (qs := qs) L hL inst m F hodd hF hI
  have hfree : ∀ (G : Gate) (hg : L.GateWorkspaceOK G), WorkspaceFree G → ∀ φ : qs.State,
      LowerGateClass.evalL (qs := qs) (L.lowerGate G hg) φ = qs.eval G φ := fun G hg hf φ =>
    PhaseProductLowerer.lowerGate_correctness qs L hP G hg φ (PhaseProductLowerer.WorkspaceFree.clean hf hg φ)
  have hround : ∀ k < regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active,
      ∀ (hk : L.GateWorkspaceOK (AF.fullBoardAF 1 (semiclassicalMultipliers inst.a inst.N
        (PhaseProductLowerer.Reference.referenceControl L inst m)
        (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active)
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
        (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
        (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) k))) (ψ : qs.State),
      sf_Inv qs L inst m F ψ →
      LowerGateClass.evalL (qs := qs) (replace34 (w1Ref L inst m F) (L.lowerGate _ hk)) ψ =
        LowerGateClass.evalL (qs := qs) (L.lowerGate _ hk) ψ ∧
      sf_Inv qs L inst m F (LowerGateClass.evalL (qs := qs) (L.lowerGate _ hk) ψ) := by
    intro k _ hk ψ hψ
    obtain ⟨u1, u2, u3, u4, u5, hu, hsplit⟩ := sf_Nshape_round L hL inst m
      ((inst.a ^ (2 ^ (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active - 1 - k)))
        % inst.N) hk
    rw [show L.lowerGate _ hk = _ from sf_roundSplit_eq hsplit]
    exact sf_N7_round h3 h4 L hL inst m F hodd hF _ u1 u2 u3 u4 u5 hu ψ hψ
  have hH : ∀ (hc : L.GateWorkspaceOK (Gate.H (PhaseProductLowerer.Reference.referenceControl L inst m)))
      (φ : qs.State), sf_Inv qs L inst m F φ →
      sf_Inv qs L inst m F (LowerGateClass.evalL (qs := qs)
        (L.lowerGate (Gate.H (PhaseProductLowerer.Reference.referenceControl L inst m)) hc) φ) := by
    intro hc φ hφ
    rw [hfree _ hc (WorkspaceFree.H _) φ]
    refine ⟨Readout.cleanState_H hoff hφ.1, AFP12.sf_pres_cl (AFP12.sf_pres_of_write (S := {q | F ≤ q}) (U := Gate.H (PhaseProductLowerer.Reference.referenceControl L inst m)) trivial ?_) hφ.2⟩
    rw [Set.disjoint_left]
    intro q hq hq'
    simp only [Gate.sf_writeSupport, Set.mem_singleton_iff] at hq'
    exact hcF (hq' ▸ hq)
  have hid : ∀ (hc : L.GateWorkspaceOK Gate.id) (φ : qs.State), sf_Inv qs L inst m F φ →
      sf_Inv qs L inst m F (LowerGateClass.evalL (qs := qs) (L.lowerGate Gate.id hc) φ) := by
    intro hc φ hφ
    rw [hfree _ hc WorkspaceFree.id φ, qs.eval_id]
    exact hφ
  have hff : ∀ (j : ℕ) (φ : MState qs), (∀ r, sf_Inv qs L inst m F (φ r)) →
      ∀ r, sf_Inv qs L inst m F
        ((MLowGate.ffPhase (PhaseProductLowerer.Reference.referenceControl L inst m) j).eval φ r) := by
    intro j φ hφ r
    exact ⟨Readout.cleanState_Phase _ (hφ r).1, AFP12.sf_cl_evalL_phase _ _ (hφ r).2⟩
  have hmr : ∀ φ : MState qs, (∀ r, sf_Inv qs L inst m F (φ r)) →
      ∀ r, sf_Inv qs L inst m F
        ((MLowGate.measureReset (PhaseProductLowerer.Reference.referenceControl L inst m)).eval φ r) := by
    intro φ hφ r
    show sf_Inv qs L inst m F (if h : r = [] then 0 else measureResetBranchL _ (r.getLast h) (φ r.dropLast))
    split
    · exact ⟨ThreeRegsCleanState.zero, CleanClosure.zero⟩
    · rw [measureResetBranchL_eq hP]
      exact ⟨Readout.cleanState_measureResetBranch hoff _ (hφ _).1,
        AFP12.sf_cl_measureResetBranch hcF _ (hφ _).2⟩
  exact (sf_N9_surgery_induction (qs := qs) L (w1Ref L inst m F)
    (fun j => AF.fullBoardAF 1 (semiclassicalMultipliers inst.a inst.N
      (PhaseProductLowerer.Reference.referenceControl L inst m)
      (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active)
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).scratch
      (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag
      (PhaseProductLowerer.Reference.referenceCircuitWorkspace L inst m)
      (PhaseProductLowerer.Reference.referenceStep4Workspace L inst m) j))
    (PhaseProductLowerer.Reference.referenceControl L inst m)
    (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).x.active)
    (sf_Inv qs L inst m F) hround hH hid hff hmr hR _ h10).1

theorem sf_N11_eq_policy [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (h3 : Step3Stmt) (h4 : Step4Stmt)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (inst : ShorOrderFindingInstance) (m F : ℕ)
    (hodd : inst.N % 2 = 1) (hF : sf_Below (ofPolicyShaved P) inst m F) :
    (quotientSemiclassical P inst m F).eval (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) =
      (ReferenceAF.j5Semiclassical P inst m).eval (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) :=
  sf_N11_core h3 h4 (ofPolicyShaved P) ⟨P, hP, Or.inl rfl⟩ inst m F hodd hF
  (ReferenceAF.mapUnitary_wsOK (ofPolicyShaved P) _ (fun g hg => AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 g hg) _
    (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofPolicyShaved P) inst m _))

/-- **N11T (EQ, tree).** -/
theorem sf_N11_eq_tree [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (h3 : Step3Stmt) (h4 : Step4Stmt)
    (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance)
    (m F : ℕ) (hodd : inst.N % 2 = 1) (hF : sf_Below (ofTreeShaved P t) inst m F) :
    (quotientTreeSemiclassical P t inst m F).eval (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) =
      (ReferenceAF.j5TreeSemiclassical P t inst m).eval
        (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis)))) :=
  sf_N11_core h3 h4 (ofTreeShaved P t) ⟨P, hP, Or.inr ⟨t, rfl⟩⟩ inst m F hodd hF
  (ReferenceAF.mapUnitary_wsOK (ofTreeShaved P t) _ (fun g hg => AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 g hg) _
    (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofTreeShaved P t) inst m _))

end Nodes

/-! ## The claims -/

/-- **thm:correct (N12).** -/
theorem quotientSemiclassicalCorrect_of (P : ShorLoweringPolicy) (_hLow : LowStmt) (h3 : Step3Stmt)
    (h4 : Step4Stmt) (_hS : SupportStmt) : QuotientSemiclassicalCorrectStmt P := by
  intro hP qs _ _ _ _ m T hT inst F hodd hF
  rw [sf_N11_eq_policy h3 h4 P hP inst m F hodd hF]
  exact ReferenceAF.j5_semiclassical_correct P hP qs m T hT inst

/-- **thm:correctT (N13).** `QuotientSemiclassicalCorrectStmt` with `ofTreeShaved P t` and
`quotientTreeSemiclassical P t`; the final evaluation is of `j5TreeSemiclassical` exactly as in
`J5TreeSemiclassicalCorrectStmt`. -/
theorem quotientTreeSemiclassicalCorrect_of (P : ShorLoweringPolicy) (t : ShorLoweringTree) (_hLow : LowStmt)
    (h3 : Step3Stmt) (h4 : Step4Stmt) (_hS : SupportStmt) :
    P.Admissible →
      ∀ (qs : QSemantics.{0}) [RegEncoding qs.Basis] [MeasureClass qs] [GateSemanticsFacts qs]
        [LowerGateClass qs] (m : ℕ) (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
        ∀ (inst : ShorOrderFindingInstance) (F : ℕ), inst.N % 2 = 1 →
          (∀ q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).data.ownedQubits ++
              (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).work.ownedQubits ++
              (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.ownedQubits ++
              (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).scratch.ownedQubits ++
              [(PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).flag], q < F) →
          _root_.Shor.Reference.referenceSuccessProbabilityAt m inst.N ≤
            probability_of_success_M T (fun d => decide ((inst.a ^ d) % inst.N = 1))
              (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
              (ord inst.a inst.N inst.coprime)
              (2 ^ regSize (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst m).x.active)
              ((quotientTreeSemiclassical P t inst m F).eval
                (MState.init (qs.ket (RegEncoding.zero (Basis := qs.Basis))))) := by
  intro hP qs _ _ _ _ m T hT inst F hodd hF
  rw [sf_N11_eq_tree h3 h4 P hP t inst m F hodd hF]
  exact ReferenceAF.j5Tree_semiclassical_correct P t hP qs m T hT inst

end PQ4
end Quotient
end AF
end Shor


namespace Shor.AF.Quotient.PQ4

set_option maxHeartbeats 400000

open Shor PhaseProductLowerer

/-! ## N1 (lem:nv) -/

theorem quotient_nv : 4398 + max (2 + indexWidth 2347) 2 = 4412 := by decide

/-! ## N2: `toLow` ops on wires already live add nothing -/

theorem sf_toLow_walk (m : NegationMethod) (L : Finset ℕ) (ops : List QOp)
    (h : ∀ o ∈ ops, ∀ q ∈ o.wires, q ∈ L) :
    QubitCount.after (toLow ops) true L = L ∧
      QubitCount.peak (QubitCount.scratchFor m) (toLow ops) true L = L.card := by
  induction ops with
  | nil => simp [toLow, QubitCount.after, QubitCount.peak]
  | cons o os ih =>
    have ho := h o (by simp)
    have ih' := ih (fun o' h' => h o' (List.mem_cons_of_mem _ h'))
    have key : L ∪ LowGate.usedQubits o.low = L := by
      apply Finset.union_eq_left.mpr
      cases o <;> simp [QOp.low, QOp.wires, LowGate.usedQubits, Finset.insert_subset_iff] at ho ⊢ <;>
        tauto
    have e1 : QubitCount.after o.low true L = L := by
      cases o <;> simp only [QOp.low, QubitCount.after] at key ⊢ <;> exact key
    have e2 : QubitCount.peak (QubitCount.scratchFor m) o.low true L = L.card := by
      cases o <;> simp only [QOp.low, QubitCount.peak, QubitCount.scratchFor_X,
        QubitCount.scratchFor_CNOT, QubitCount.scratchFor_Toffoli, add_zero] at key ⊢ <;> rw [key]
    simp only [toLow, QubitCount.after, QubitCount.peak, e1, e2, ih'.1, ih'.2, max_self]
    simp

/-! ## N3: a window of fresh qubits -/

theorem sf_allocBits_window (r : Reg) :
    QubitCount.allocBits (KickLower.windowReg r) r.width = regQubitSet r := by
  unfold QubitCount.allocBits regQubitSet ExtReg.newBits KickLower.windowReg Reg.take Reg.width
  simp [ExtReg.withReserve]

theorem sf_inWindow_walk (anc : LowGate → ℕ) (r : Reg) (g : LowGate) (L : Finset ℕ) (p : ℕ)
    (hr : r.width ≠ 0) (hd : _root_.Disjoint (regQubitSet r) L)
    (hg1 : QubitCount.after g true (L ∪ regQubitSet r) = L ∪ regQubitSet r)
    (hg2 : QubitCount.peak anc g true (L ∪ regQubitSet r) = p) :
    QubitCount.after (KickLower.inWindow r g) true L = L ∧
      QubitCount.peak anc (KickLower.inWindow r g) true L = max (L ∪ regQubitSet r).card p := by
  have hk := sf_allocBits_window r
  have hmv : QubitCount.move false (regQubitSet r) (L ∪ regQubitSet r) = L := by
    simp only [QubitCount.move, Bool.false_eq_true, ite_false]
    exact Finset.union_sdiff_cancel_right hd.symm
  unfold KickLower.inWindow
  simp only [hr, ite_false]
  have hm1 : QubitCount.move true (regQubitSet r) L = L ∪ regQubitSet r := by
    simp [QubitCount.move]
  have hm2 : QubitCount.move (!true) (regQubitSet r) (L ∪ regQubitSet r) = L := hmv
  simp only [QubitCount.after, QubitCount.peak, hk, hm1, hm2, hg1, hg2]
  refine ⟨trivial, ?_⟩
  have hc : L.card ≤ (L ∪ regQubitSet r).card := Finset.card_le_card Finset.subset_union_left
  omega

/-! ## N4: W1 walks from the base set to itself, peaking `2 + indexWidth` above it -/

theorem sf_mem_interval (lo n q : ℕ) : q ∈ regQubitSet (Reg.interval lo n) ↔ lo ≤ q ∧ q < lo + n := by
  simp only [regQubitSet, Reg.interval, List.mem_toFinset, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨q - lo, by omega, by omega⟩

theorem sf_card_interval (lo n : ℕ) : (regQubitSet (Reg.interval lo n)).card = n := by
  unfold regQubitSet
  rw [List.toFinset_card_of_nodup (Reg.interval lo n).nodup]
  simp [Reg.interval]

theorem sf_w1Low_mfact (P : ShorLoweringPolicy) (hS : SupportStmt) (N : ℕ) (d w : List ℕ)
    (flag F : ℕ) (L0 : Finset ℕ)
    (hlive : ∀ q ∈ d ++ w ++ [flag], q ∈ L0) (hF : ∀ q ∈ L0, q < F)
    (hlay : Step4Layout N d w flag F (F + 1)
      ((List.range (indexWidth w.length)).map (· + (F + 2)))) :
    Readout.MFact P (.unitary (w1Low N d w flag F)) L0 L0 (L0.card + (2 + indexWidth w.length)) := by
  have hnd := hlay.nodup
  have hib1 : 1 ≤ indexWidth w.length := by simp [indexWidth]
  have hnd3 : (d ++ w ++ [flag]).Nodup :=
    hnd.sublist (((List.Sublist.refl (d ++ w)).append (by simp : [flag] <+ [flag, F, F + 1])).trans
      (List.sublist_append_left _ _))
  have hs3 := hS.1 N d w flag hnd3 (by have := hlay.workWide; omega) hlay.pools
  have w3 := sf_toLow_walk P.negation L0 (step3 N d w flag) (fun o ho q hq => hlive q (hs3 o ho q hq))
  set ib := indexWidth w.length with hib
  set idx := (List.range ib).map (· + (F + 2)) with hidx
  set B0 := regQubitSet (Reg.interval F 1) with hB0
  set B1 := regQubitSet (Reg.interval (F + 1) 1) with hB1
  set B2 := regQubitSet (Reg.interval (F + 2) ib) with hB2
  have d0 : _root_.Disjoint B0 L0 := by
    rw [Finset.disjoint_left]; intro q hq hq'
    have := hF q hq'; rw [hB0, sf_mem_interval] at hq; omega
  have d1 : _root_.Disjoint B1 (L0 ∪ B0) := by
    rw [Finset.disjoint_left]; intro q hq hq'
    rw [hB1, sf_mem_interval] at hq
    rcases Finset.mem_union.mp hq' with h | h
    · have := hF q h; omega
    · rw [hB0, sf_mem_interval] at h; omega
  have d2 : _root_.Disjoint B2 (L0 ∪ B0 ∪ B1) := by
    rw [Finset.disjoint_left]; intro q hq hq'
    rw [hB2, sf_mem_interval] at hq
    rcases Finset.mem_union.mp hq' with h | h
    · rcases Finset.mem_union.mp h with h | h
      · have := hF q h; omega
      · rw [hB0, sf_mem_interval] at h; omega
    · rw [hB1, sf_mem_interval] at h; omega
  have c0 : B0.card = 1 := sf_card_interval _ _
  have c1 : B1.card = 1 := sf_card_interval _ _
  have c2 : B2.card = ib := sf_card_interval _ _
  have e1 : (L0 ∪ B0).card = L0.card + 1 := by
    rw [Finset.card_union_of_disjoint d0.symm, c0]
  have e2 : (L0 ∪ B0 ∪ B1).card = L0.card + 1 + 1 := by
    rw [Finset.card_union_of_disjoint d1.symm, c1, e1]
  have e3 : (L0 ∪ B0 ∪ B1 ∪ B2).card = L0.card + 1 + 1 + ib := by
    rw [Finset.card_union_of_disjoint d2.symm, c2, e2]
  have hs4 := hS.2 N d w flag F (F + 1) idx hlay
  have w4 := sf_toLow_walk P.negation (L0 ∪ B0 ∪ B1 ∪ B2) (step4 N d w flag F (F + 1) idx) (by
    intro o ho q hq
    have := hs4 o ho q hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this
    simp only [Finset.mem_union]
    rcases this with ((h | h) | (h | h | h)) | h
    · exact Or.inl (Or.inl (Or.inl (hlive q (by simp [h]))))
    · exact Or.inl (Or.inl (Or.inl (hlive q (by simp [h]))))
    · exact Or.inl (Or.inl (Or.inl (hlive q (by simp [h]))))
    · subst h; refine Or.inl (Or.inl (Or.inr ?_)); rw [hB0, sf_mem_interval]; omega
    · subst h; refine Or.inl (Or.inr ?_); rw [hB1, sf_mem_interval]; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      rw [List.mem_range] at hi
      refine Or.inr ?_; rw [hB2, sf_mem_interval]; omega)
  have w2 := sf_inWindow_walk (QubitCount.scratchFor P.negation) (Reg.interval (F + 2) ib)
    (toLow (step4 N d w flag F (F + 1) idx)) (L0 ∪ B0 ∪ B1) _ (by simp [Reg.width, Reg.interval]; omega) d2
    w4.1 w4.2
  have w1 := sf_inWindow_walk (QubitCount.scratchFor P.negation) (Reg.interval (F + 1) 1) _
    (L0 ∪ B0) _ (by simp [Reg.width, Reg.interval]) d1 w2.1 w2.2
  have w0 := sf_inWindow_walk (QubitCount.scratchFor P.negation) (Reg.interval F 1) _
    L0 _ (by simp [Reg.width, Reg.interval]) d0 w1.1 w1.2
  have hc : L0.card ≤ (L0 ∪ B0).card := Finset.card_le_card Finset.subset_union_left
  have hc1 : (L0 ∪ B0).card ≤ (L0 ∪ B0 ∪ B1).card := Finset.card_le_card Finset.subset_union_left
  have hc2 : (L0 ∪ B0 ∪ B1).card ≤ (L0 ∪ B0 ∪ B1 ∪ B2).card := Finset.card_le_card Finset.subset_union_left
  refine ⟨?_, ?_⟩
  · show QubitCount.after (w1Low N d w flag F) true L0 = L0
    unfold w1Low
    simp only [QubitCount.after, w3.1]
    exact w0.1
  · show QubitCount.peak (QubitCount.scratchFor P.negation) (w1Low N d w flag F) true L0 = _
    unfold w1Low
    simp only [QubitCount.peak, w3.1, w3.2]
    rw [w0.2]
    simp only [← hB0, ← hB1, ← hB2]
    omega

/-! ## N5: the quotient base set (no scratch) -/

theorem sf_baseSet_card {y work scratch : ExtReg} {flag N c : ℕ}
    (hmod : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hlay : SemiclassicalLayout c y work scratch flag) :
    (quotientBaseSet c y work flag).card = 1 + (y.width + 1) + work.width + 1 := by
  open QubitCount in
  have hyw := ownSet_disjoint hmod.2.2
  have hfy := not_mem_ownSet hs4.flag_not_data
  rw [ownSet_grow] at hfy
  have hfw := not_mem_ownSet hs4.flag_not_work
  have hcy := not_mem_ownSet hlay.c_not_mem_data
  have hcw := not_mem_ownSet hlay.c_not_mem_work
  have hcf := hlay.c_ne_flag
  have hyA := yGrow_active_sub y
  have hcap1 : y.CanGrow 1 := le_trans (by norm_num) hmod.1
  have d1 : _root_.Disjoint ({c} : Finset ℕ) (regQubitSet (y.grow 1).active) :=
    Finset.disjoint_singleton_left.mpr (fun h => hcy (hyA h))
  have d2 : _root_.Disjoint ({c} ∪ regQubitSet (y.grow 1).active) (regQubitSet work.active) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_singleton_left.mpr (fun h => hcw (active_sub_own work h)),
       Finset.disjoint_of_subset_left hyA
        (Finset.disjoint_of_subset_right (active_sub_own work) hyw)⟩
  have d4 : flag ∉ {c} ∪ regQubitSet (y.grow 1).active ∪ regQubitSet work.active := by
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨⟨fun h => hcf h.symm, fun h => hfy (hyA h)⟩, fun h => hfw (active_sub_own work h)⟩
  have hgw : (y.grow 1).width = y.width + 1 := ExtReg.width_grow y 1 hcap1
  simp only [quotientBaseSet]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr d4),
    Finset.card_union_of_disjoint d2,
    Finset.card_union_of_disjoint d1, card_regQubitSet, card_regQubitSet,
    Finset.card_singleton, Finset.card_singleton]
  rw [show regSize (y.grow 1).active = (y.grow 1).width from rfl, hgw]
  rfl

theorem sf_baseSet_mem {y work : ExtReg} {c flag : ℕ} :
    c ∈ quotientBaseSet c y work flag ∧
    (∀ q ∈ (y.grow 1).active.qubits ++ work.active.qubits ++ [flag], q ∈ quotientBaseSet c y work flag) := by
  refine ⟨by simp [quotientBaseSet], ?_⟩
  intro q hq
  simp only [quotientBaseSet, regQubitSet, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset]
  simp only [List.mem_append, List.mem_singleton] at hq
  tauto

theorem sf_mulSpace_baseSet {y work scratch : ExtReg} {flag N c : ℕ}
    (hmod : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hlay : SemiclassicalLayout c y work scratch flag) :
    QubitCount.MulSpace y work (ExtReg.ofReg Reg.empty) flag c (quotientBaseSet c y work flag) := by
  open QubitCount in
  have hyw := ownSet_disjoint hmod.2.2
  have hfy := not_mem_ownSet hs4.flag_not_data
  rw [ownSet_grow] at hfy
  have hfw := not_mem_ownSet hs4.flag_not_work
  have hcy := not_mem_ownSet hlay.c_not_mem_data
  have hcw := not_mem_ownSet hlay.c_not_mem_work
  have hyA := yGrow_active_sub y
  have hyR := yGrow_reserve_sub y
  have hS : regQubitSet (ExtReg.ofReg Reg.empty).active = ∅ ∧ regQubitSet (ExtReg.ofReg Reg.empty).reserve = ∅ := by
    simp [ExtReg.ofReg, regQubitSet, Reg.empty]
  have hmem : ∀ q, q ∈ quotientBaseSet c y work flag ↔ q = c ∨ q ∈ regQubitSet (y.grow 1).active ∨
      q ∈ regQubitSet work.active ∨ q = flag := by
    intro q; simp only [quotientBaseSet, Finset.mem_union, Finset.mem_singleton]; tauto
  have bd : ∀ {R : Finset ℕ}, c ∉ R → _root_.Disjoint (regQubitSet (y.grow 1).active) R →
      _root_.Disjoint (regQubitSet work.active) R → flag ∉ R →
      _root_.Disjoint (quotientBaseSet c y work flag) R := by
    intro R hc hy hw hf
    rw [Finset.disjoint_left]; intro q hq hR
    rcases (hmem q).mp hq with h | h | h | h
    · subst h; exact hc hR
    · exact Finset.disjoint_left.mp hy h hR
    · exact Finset.disjoint_left.mp hw h hR
    · subst h; exact hf hR
  exact
    { ctrl_mem := (hmem c).mpr (Or.inl rfl)
      flag_mem := (hmem flag).mpr (Or.inr (Or.inr (Or.inr rfl)))
      data_live := fun q h => (hmem q).mpr (Or.inr (Or.inl h))
      work_live := fun q h => (hmem q).mpr (Or.inr (Or.inr (Or.inl h)))
      scratch_live := fun q h => by rw [hS.1] at h; simp at h
      data_res := bd (fun h => hcy (hyR h))
        (active_reserve_disjoint (y.grow 1))
        (Finset.disjoint_of_subset_left (active_sub_own work)
          (Finset.disjoint_of_subset_right hyR hyw.symm))
        (fun h => hfy (hyR h))
      work_res := bd (fun h => hcw (reserve_sub_own work h))
        (Finset.disjoint_of_subset_left hyA
          (Finset.disjoint_of_subset_right (reserve_sub_own work) hyw))
        (active_reserve_disjoint work)
        (fun h => hfw (reserve_sub_own work h))
      scratch_res := by rw [hS.2]; exact Finset.disjoint_empty_right _
      data_work := Finset.disjoint_of_subset_left hyR
        (Finset.disjoint_of_subset_right (reserve_sub_own work) hyw)
      data_scratch := by rw [hS.2]; exact Finset.disjoint_empty_right _
      work_scratch := by rw [hS.2]; exact Finset.disjoint_empty_right _ }

theorem sf_baseSet_sub_layout (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ∀ q ∈ quotientBaseSet (PhaseProductLowerer.Reference.referenceControl L inst m)
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).data
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).work
        (PhaseProductLowerer.Reference.allocateReferenceLayout L inst m).flag,
      q ∈ layoutQubits L inst m := by
  intro q hq
  have hx := PhaseProductLowerer.Reference.referenceX_qubits_eq L inst m
  simp only [layoutQubits]
  generalize PhaseProductLowerer.Reference.allocateReferenceLayout L inst m = RL at hx hq ⊢
  generalize PhaseProductLowerer.Reference.referenceControl L inst m = c at hx hq ⊢
  simp only [quotientBaseSet, Finset.mem_union, Finset.mem_singleton] at hq
  simp only [ExtReg.ownedQubits, List.mem_append, List.mem_singleton]
  rcases hq with ((hq | hq) | hq) | hq
  · subst hq
    have : q ∈ RL.x.active.qubits := by rw [hx]; exact List.mem_cons_self
    tauto
  · have h1 := QubitCount.yGrow_active_sub RL.data hq
    simp only [QubitCount.ownSet, Finset.mem_union, regQubitSet, List.mem_toFinset] at h1
    tauto
  · have : q ∈ RL.work.active.qubits := by simpa [regQubitSet] using hq
    tauto
  · subst hq; tauto


/-! ## N6: Steps 1, 2, 5 of a lowered round walk at base + QFT (<= 2), on a scratch-free live set -/

section Steps

variable (Lw : PhaseProductLowerer) {f : Angle → Reg → Reg → Gate} {cf : ℕ → Angle → Reg → Reg → Gate}
  {D W S : ExtReg} {flag ctrl : ℕ} {L : Finset ℕ}

theorem sf_step1_mfact
    (hf0 : PhaseProductLowerer.LowersAs Lw AF.zeroWalk (fun _ _ _ _ => 0) Lw.lowerGate)
    (hsf : AF.SiteFacts Lw AF.zeroWalk f cf) (c N : ℕ) (hmod : ModMulCircuitWorkspaceOK D W)
    (h : QubitCount.MulSpace D W S flag ctrl L)
    (hws : Lw.GateWorkspaceOK (AF.unextendBy f cf (_root_.Shor.step1 c N ctrl D W hmod))) :
    Readout.MFact Lw.policy (.unitary (Lw.lowerGate (AF.unextendBy f cf (_root_.Shor.step1 c N ctrl D W hmod)) hws))
      L L (L.card + max 0 (QubitCount.Rec.qftPeakOf AF.zeroWalk W.width)) := by
  exact hf0 _ hws _ _ _ (AF7bP.step1_factLAF hsf c N hmod h)

theorem sf_step2_mfact
    (hf0 : PhaseProductLowerer.LowersAs Lw AF.zeroWalk (fun _ _ _ _ => 0) Lw.lowerGate)
    (hsf : AF.SiteFacts Lw AF.zeroWalk f cf) (N : ℕ) (hmod : ModMulCircuitWorkspaceOK D W)
    (h : QubitCount.MulSpace D W S flag ctrl L)
    (hws : Lw.GateWorkspaceOK (AF.unextendBy f cf (_root_.Shor.step2 N D W hmod))) :
    Readout.MFact Lw.policy (.unitary (Lw.lowerGate (AF.unextendBy f cf (_root_.Shor.step2 N D W hmod)) hws))
      L L (L.card + max (QubitCount.Rec.qftPeakOf AF.zeroWalk (D.width + 1)) 0) := by
  exact hf0 _ hws _ _ _ (AF7bP.step2_factLAF hsf N hmod h)

theorem sf_step5_mfact
    (hf0 : PhaseProductLowerer.LowersAs Lw AF.zeroWalk (fun _ _ _ _ => 0) Lw.lowerGate)
    (hsf : AF.SiteFacts Lw AF.zeroWalk f cf) (k5 N : ℕ) (hmod : ModMulCircuitWorkspaceOK D W)
    (h : QubitCount.MulSpace D W S flag ctrl L)
    (hws : Lw.GateWorkspaceOK (AF.unextendBy f cf (_root_.Shor.step5 k5 N ctrl D W hmod))) :
    Readout.MFact Lw.policy (.unitary (Lw.lowerGate (AF.unextendBy f cf (_root_.Shor.step5 k5 N ctrl D W hmod)) hws))
      L L (L.card + max 0 (QubitCount.Rec.qftPeakOf AF.zeroWalk W.width)) := by
  exact hf0 _ hws _ _ _ (AF7bP.step5_factLAF hsf k5 N hmod h)

end Steps

/-! ## N7: a lowered round has the five-step shape; `replace34` swaps Steps 3-4 -/

theorem sf_round_shape (Lw : PhaseProductLowerer) (f : Angle → Reg → Reg → Gate)
    (cf : ℕ → Angle → Reg → Reg → Gate) (c N ctrl : ℕ) (D W S : ExtReg) (flag : ℕ)
    (hmod : ModMulCircuitWorkspaceOK D W) (hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag)
    (hws : Lw.GateWorkspaceOK (AF.unextendBy f cf (CmodMulInPlaceCore c N ctrl D W S flag hmod hs4))) :
    ∃ (h1 : Lw.GateWorkspaceOK (AF.unextendBy f cf (_root_.Shor.step1 c N ctrl D W hmod)))
      (h2 : Lw.GateWorkspaceOK (AF.unextendBy f cf (_root_.Shor.step2 N D W hmod)))
      (h3 : Lw.GateWorkspaceOK (AF.unextendBy f cf (_root_.Shor.step3 N (D.grow 1) S flag)))
      (h4 : Lw.GateWorkspaceOK (AF.unextendBy f cf (_root_.Shor.step4 N (D.grow 1) W S flag hs4)))
      (h5 : Lw.GateWorkspaceOK (AF.unextendBy f cf (_root_.Shor.step5 (step5Constant c N) N ctrl D W hmod))),
      Lw.lowerGate (AF.unextendBy f cf (CmodMulInPlaceCore c N ctrl D W S flag hmod hs4)) hws =
        .seq (Lw.lowerGate (AF.unextendBy f cf (_root_.Shor.step1 c N ctrl D W hmod)) h1)
          (.seq (Lw.lowerGate (AF.unextendBy f cf (_root_.Shor.step2 N D W hmod)) h2)
            (.seq (Lw.lowerGate (AF.unextendBy f cf (_root_.Shor.step3 N (D.grow 1) S flag)) h3)
              (.seq (Lw.lowerGate (AF.unextendBy f cf (_root_.Shor.step4 N (D.grow 1) W S flag hs4)) h4)
                (Lw.lowerGate (AF.unextendBy f cf (_root_.Shor.step5 (step5Constant c N) N ctrl D W hmod)) h5)))) := by
  have e : AF.unextendBy f cf (CmodMulInPlaceCore c N ctrl D W S flag hmod hs4) =
      Gate.seq (AF.unextendBy f cf (_root_.Shor.step1 c N ctrl D W hmod))
        (Gate.seq (AF.unextendBy f cf (_root_.Shor.step2 N D W hmod))
          (Gate.seq (AF.unextendBy f cf (_root_.Shor.step3 N (D.grow 1) S flag))
            (Gate.seq (AF.unextendBy f cf (_root_.Shor.step4 N (D.grow 1) W S flag hs4))
              (AF.unextendBy f cf (_root_.Shor.step5 (_root_.Shor.step5Constant c N) N ctrl D W hmod))))) := by
    unfold CmodMulInPlaceCore
    dsimp only
    rw [AF7bP.unextendBy_seq _ _ (by intro r n h; unfold _root_.Shor.step1 at h; cases h),
      AF7bP.unextendBy_seq _ _ (by intro r n h; unfold _root_.Shor.step2 at h; cases h),
      AF7bP.unextendBy_seq _ _ (by intro r n h; unfold _root_.Shor.step3 at h; cases h),
      AF7bP.unextendBy_seq _ _ (by intro r n h; unfold _root_.Shor.step4 cmpLtNW at h; cases h)]
  have hws' := hws
  rw [e] at hws'
  exact ⟨hws'.1, hws'.2.1, hws'.2.2.1, hws'.2.2.2.1, hws'.2.2.2.2,
    by rw [PhaseProductLowerer.lowerGate_congr Lw e hws hws']; rfl⟩

theorem sf_replace34_round (Lw : PhaseProductLowerer) (f : Angle → Reg → Reg → Gate)
    (cf : ℕ → Angle → Reg → Reg → Gate) (c N ctrl : ℕ) (D W S : ExtReg) (flag : ℕ)
    (hmod : ModMulCircuitWorkspaceOK D W) (hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag)
    (hws : Lw.GateWorkspaceOK (AF.unextendBy f cf (CmodMulInPlaceCore c N ctrl D W S flag hmod hs4)))
    (w : LowGate) :
    ∃ (h1 : Lw.GateWorkspaceOK (AF.unextendBy f cf (_root_.Shor.step1 c N ctrl D W hmod)))
      (h2 : Lw.GateWorkspaceOK (AF.unextendBy f cf (_root_.Shor.step2 N D W hmod)))
      (h5 : Lw.GateWorkspaceOK (AF.unextendBy f cf (_root_.Shor.step5 (step5Constant c N) N ctrl D W hmod))),
      replace34 w (Lw.lowerGate (AF.unextendBy f cf (CmodMulInPlaceCore c N ctrl D W S flag hmod hs4)) hws) =
        .seq (Lw.lowerGate (AF.unextendBy f cf (_root_.Shor.step1 c N ctrl D W hmod)) h1)
          (.seq (Lw.lowerGate (AF.unextendBy f cf (_root_.Shor.step2 N D W hmod)) h2)
            (.seq w (Lw.lowerGate (AF.unextendBy f cf (_root_.Shor.step5 (step5Constant c N) N ctrl D W hmod)) h5))) := by
  obtain ⟨h1, h2, h3, h4, h5, e⟩ := sf_round_shape Lw f cf c N ctrl D W S flag hmod hs4 hws
  exact ⟨h1, h2, h5, by rw [e]; rfl⟩

/-- The whole round multiplier with Steps 3-4 replaced by a walk-`(2 + b)` gate `w` walks base to base
at `+ (2 + b)` (Steps 1, 2, 5 are each at most `+ 2`). -/
theorem sf_mfact_useq {P : ShorLoweringPolicy} {a b : LowGate} {L M K : Finset ℕ} {c x y : ℕ}
    (ha : Readout.MFact P (.unitary a) L M (c + x)) (hb : Readout.MFact P (.unitary b) M K (c + y)) :
    Readout.MFact P (.unitary (.seq a b)) L K (c + max x y) :=
  Readout.MFact.seq ha hb

-- STATEMENT CHANGE (skeleton unsatisfiable at use): `hL` is `MulSpace D W S0 ..` for an arbitrary dummy scratch `S0`
-- (the base set has no scratch, so `MulSpace D W S ..` for the real scratch `S` is false); steps 1,2,5 never read `S`.
theorem sf_round_mfact (Lw : PhaseProductLowerer) {f : Angle → Reg → Reg → Gate}
    {cf : ℕ → Angle → Reg → Reg → Gate}
    (hf0 : PhaseProductLowerer.LowersAs Lw AF.zeroWalk (fun _ _ _ _ => 0) Lw.lowerGate)
    (hsf : AF.SiteFacts Lw AF.zeroWalk f cf) (c N ctrl : ℕ) (D W S : ExtReg) (flag : ℕ)
    (hmod : ModMulCircuitWorkspaceOK D W) (hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag)
    (L : Finset ℕ) {S0 : ExtReg} (hL : QubitCount.MulSpace D W S0 flag ctrl L)
    (hws : Lw.GateWorkspaceOK (AF.unextendBy f cf (CmodMulInPlaceCore c N ctrl D W S flag hmod hs4)))
    (w : LowGate) (b : ℕ) (hw : Readout.MFact Lw.policy (.unitary w) L L (L.card + (2 + b))) :
    Readout.MFact Lw.policy
      (.unitary (replace34 w (Lw.lowerGate (AF.unextendBy f cf
        (CmodMulInPlaceCore c N ctrl D W S flag hmod hs4)) hws))) L L (L.card + (2 + b)) := by
  obtain ⟨h1, h2, h5, e⟩ := sf_replace34_round Lw f cf c N ctrl D W S flag hmod hs4 hws w
  rw [e]
  have m1 := sf_step1_mfact Lw hf0 hsf c N hmod hL h1
  have m2 := sf_step2_mfact Lw hf0 hsf N hmod hL h2
  have m5 := sf_step5_mfact Lw hf0 hsf (_root_.Shor.step5Constant c N) N hmod hL h5
  have q1 := PhaseProductLowerer.ReferenceAF.qftPeakOf_zeroWalk_le W.width
  have q2 := PhaseProductLowerer.ReferenceAF.qftPeakOf_zeroWalk_le (D.width + 1)
  refine (sf_mfact_useq m1 (sf_mfact_useq m2 (sf_mfact_useq hw m5))).congr_peak ?_
  omega

/-! ## N8: `qSurgery` on lowered readout rounds -/

theorem sf_qSurgery_succ (Lw : PhaseProductLowerer)
    (f : (u : Gate) → Lw.GateWorkspaceOK u → LowGate) (w : LowGate) (U : ℕ → Gate) (c k : ℕ)
    (hws : MWorkspaceOK Lw (readoutRounds U c (k + 1))) :
    qSurgery w (lowerMWith Lw f (readoutRounds U c (k + 1)) hws) =
      .seq (qSurgery w (lowerMWith Lw f (readoutRounds U c k) hws.1))
        (.seq (.unitary (f (Gate.H c) hws.2.1))
          (.seq (.unitary (replace34 w (f (U k) hws.2.2.1)))
            (.seq (.ffPhase c k)
              (.seq (.unitary (f (Gate.H c) hws.2.2.2.1)) (.measureReset c))))) := by
  simp only [readoutRounds, lowerMWith, qSurgery]

theorem sf_qSurgery_zero (Lw : PhaseProductLowerer)
    (f : (u : Gate) → Lw.GateWorkspaceOK u → LowGate) (w : LowGate) (U : ℕ → Gate) (c : ℕ)
    (hws : MWorkspaceOK Lw (readoutRounds U c 0)) :
    qSurgery w (lowerMWith Lw f (readoutRounds U c 0) hws) = lowerMWith Lw f (readoutRounds U c 0) hws := by
  simp only [readoutRounds, lowerMWith, qSurgery]

/-- The init gate in front of the rounds is not mistaken for a round by `qSurgery`. -/
theorem sf_qSurgery_init (Lw : PhaseProductLowerer)
    (f : (u : Gate) → Lw.GateWorkspaceOK u → LowGate) (w i : LowGate) (U : ℕ → Gate) (c m : ℕ)
    (hws : MWorkspaceOK Lw (readoutRounds U c m)) :
    qSurgery w (.seq (.unitary i) (lowerMWith Lw f (readoutRounds U c m) hws)) =
      .seq (.unitary i) (qSurgery w (lowerMWith Lw f (readoutRounds U c m) hws)) := by
  rcases m with _ | _ | k
  · simp [readoutRounds, lowerMWith, qSurgery]
  · simp [readoutRounds, lowerMWith, qSurgery]
  · simp [readoutRounds, lowerMWith, qSurgery]

/-! ## N9: the peak of the surgered rounds, and of the whole quotient circuit -/

/-- One surgered round: `H ;; u ;; ffPhase ;; H ;; measureReset`, with `u` walking `+ e` over a live `c`. -/
theorem sf_qround_fact (P : ShorLoweringPolicy) {c j : ℕ} {L : Finset ℕ} {e : ℕ} {h h' u : LowGate}
    (hc : c ∈ L) (hh : Readout.MFact P (.unitary h) L L (L.card + 0))
    (hh' : Readout.MFact P (.unitary h') L L (L.card + 0))
    (hu : Readout.MFact P (.unitary u) L L (L.card + e)) :
    Readout.MFact P (.seq (.unitary h) (.seq (.unitary u) (.seq (.ffPhase c j)
      (.seq (.unitary h') (.measureReset c))))) L L (L.card + e) := by
  have := Readout.MFact.seq hh (Readout.MFact.seq hu (Readout.MFact.seq
    (Readout.MFact.ffPhase (P := P) (j := j) hc)
    (Readout.MFact.seq hh' (Readout.MFact.measureReset (P := P) hc))))
  refine this.congr_peak ?_
  simp

/-- The surgered rounds, generic in the lowerer: when every round multiplier (after Steps 3-4 are replaced
by `w`) walks `L -> L` at `+ e`, the `m` surgered rounds walk `L -> L` at `+ (if m = 0 then 0 else e)`. -/
theorem sf_qrounds_fact (Lw : PhaseProductLowerer)
    (hf0 : PhaseProductLowerer.LowersAs Lw AF.zeroWalk (fun _ _ _ _ => 0) Lw.lowerGate)
    (w : LowGate) (U : ℕ → Gate) {c : ℕ} {L : Finset ℕ} {e : ℕ} (hc : c ∈ L)
    (hU : ∀ j (h : Lw.GateWorkspaceOK (U j)),
      Readout.MFact Lw.policy (.unitary (replace34 w (Lw.lowerGate (U j) h))) L L (L.card + e)) :
    ∀ (m : ℕ) (hws : MWorkspaceOK Lw (readoutRounds U c m)),
      Readout.MFact Lw.policy (qSurgery w (lowerMWith Lw Lw.lowerGate (readoutRounds U c m) hws)) L L
        (L.card + if m = 0 then 0 else e) := by
  intro m
  induction m with
  | zero =>
      intro hws
      rw [sf_qSurgery_zero]
      exact (hf0 _ hws _ _ _ (QubitCount.SFactL.id (Lw := Lw) (need := AF.zeroWalk)
        (pc := fun _ _ _ _ => 0) true L)).congr_peak (by simp)
  | succ k ih =>
      intro hws
      rw [sf_qSurgery_succ]
      have fH := hf0 (Gate.H c) hws.2.1 _ _ _ (QubitCount.SFactL.H (Lw := Lw) (need := AF.zeroWalk)
        (pc := fun _ _ _ _ => 0) hc true)
      have fH' := hf0 (Gate.H c) hws.2.2.2.1 _ _ _ (QubitCount.SFactL.H (Lw := Lw) (need := AF.zeroWalk)
        (pc := fun _ _ _ _ => 0) hc true)
      have := Readout.MFact.seq (ih hws.1) (sf_qround_fact Lw.policy (j := k) hc fH fH' (hU k hws.2.2.1))
      refine this.congr_peak ?_
      simp only [Nat.succ_ne_zero, ite_false]
      split <;> simp

/-- The init `X` on the data register's lowest qubit, lowered, is live in the quotient base set. -/
theorem sf_initY1_mfact (Lw : PhaseProductLowerer)
    (hf0 : PhaseProductLowerer.LowersAs Lw AF.zeroWalk (fun _ _ _ _ => 0) Lw.lowerGate)
    (c : ℕ) (y work : ExtReg) (flag : ℕ) (hws : Lw.GateWorkspaceOK (initY1 y.active)) :
    Readout.MFact Lw.policy (.unitary (Lw.lowerGate (initY1 y.active) hws)) (quotientBaseSet c y work flag)
      (quotientBaseSet c y work flag) ((quotientBaseSet c y work flag).card + 0) := by
  refine hf0 _ hws _ _ _ ?_
  have hy : regQubitSet (y.grow 1).active ⊆ quotientBaseSet c y work flag := fun q h => by
    simp only [quotientBaseSet, Finset.mem_union, Finset.mem_singleton]; tauto
  unfold initY1
  split
  · exact QubitCount.SFactL.id true _
  · next q rest heq =>
      apply QubitCount.SFactL.X
      apply hy
      rw [QubitCount.grow_active]
      apply Finset.mem_union_left
      rw [QubitCount.mem_regQubitSet, heq]
      exact List.mem_cons_self

/-- **The generic quotient peak** (any lowerer whose sites walk at 0): the quotient board's walk from its
base set peaks at the base plus `2 + indexWidth` (Step 4's window), for every `m > 0`. -/
theorem sf_quotient_peak_generic (Lw : PhaseProductLowerer)
    (hW : PlanWalk Lw AF.zeroWalk) (hC : CPlanWalk Lw AF.zeroWalk) (hP : Lw.policy.Admissible)
    (hS : SupportStmt) (a N c m F : ℕ) (y work scratch : ExtReg) (flag : ℕ)
    (hw : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK Lw (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
      (orderFindingSemiclassical a N c m y work scratch flag hw hs4)))
    (hlay : SemiclassicalLayout c y work scratch flag)
    (hF : ∀ q ∈ quotientBaseSet c y work flag, q < F)
    (hlay4 : Step4Layout N (y.grow 1).active.qubits work.active.qubits flag F (F + 1)
      ((List.range (indexWidth work.active.qubits.length)).map (· + (F + 2))))
    (hm : 0 < m) :
    (qSurgery (w1Low N (y.grow 1).active.qubits work.active.qubits flag F)
      (Lw.lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) hws)).peakQubitsFor
      Lw.policy.negation (quotientBaseSet c y work flag) =
    (quotientBaseSet c y work flag).card + (2 + indexWidth work.active.qubits.length) := by
  have hf0 : PhaseProductLowerer.LowersAs Lw AF.zeroWalk (fun _ _ _ _ => 0) Lw.lowerGate :=
    PhaseProductLowerer.lowersAs_direct Lw AF.zeroWalk hW hC hP
  have hsf : AF.SiteFacts Lw AF.zeroWalk (AF.stripUsingGate 1) (AF.cStripUsingGate 1) :=
    AF.siteFacts_strip Lw AF.zeroWalk 1
  have hmap := ReferenceAF.mapUnitary_orderFindingSemiclassical (AF.fullBoardAF 1) (fun q => rfl) rfl
    a N c m y work scratch flag hw hs4 (AF7bP.initY1_fix _ _ _)
  suffices H : ∀ g, g = MGate.seq (MGate.unitary (initY1 y.active))
        (readoutRounds (fun j => AF.fullBoardAF 1
          (semiclassicalMultipliers a N c m y work scratch flag hw hs4 j)) c m) →
      ∀ hws' : MWorkspaceOK Lw g,
      (qSurgery (w1Low N (y.grow 1).active.qubits work.active.qubits flag F)
        (Lw.lowerM g hws')).peakQubitsFor Lw.policy.negation (quotientBaseSet c y work flag) =
      (quotientBaseSet c y work flag).card + (2 + indexWidth work.active.qubits.length) from
    H _ hmap hws
  intro g hg
  subst hg
  intro hws'
  have hmem := sf_baseSet_mem (y := y) (work := work) (c := c) (flag := flag)
  have hms := sf_mulSpace_baseSet hw hs4 hlay
  have w1 := sf_w1Low_mfact Lw.policy hS N (y.grow 1).active.qubits work.active.qubits flag F _ hmem.2 hF hlay4
  have fI := sf_initY1_mfact Lw hf0 c y work flag hws'.1
  have fR := sf_qrounds_fact Lw hf0 (w1Low N (y.grow 1).active.qubits work.active.qubits flag F)
    (fun j => AF.fullBoardAF 1 (semiclassicalMultipliers a N c m y work scratch flag hw hs4 j))
    (e := 2 + indexWidth work.active.qubits.length) hmem.1
    (fun j h => sf_round_mfact Lw hf0 hsf _ N c y work scratch flag hw hs4 _ hms h _ _ w1) m hws'.2
  rw [PhaseProductLowerer.lowerM_eq_lowerMWith]
  have key : qSurgery (w1Low N (y.grow 1).active.qubits work.active.qubits flag F)
      (PhaseProductLowerer.lowerMWith Lw Lw.lowerGate (MGate.seq (MGate.unitary (initY1 y.active))
        (readoutRounds (fun j => AF.fullBoardAF 1
          (semiclassicalMultipliers a N c m y work scratch flag hw hs4 j)) c m)) hws') =
      MLowGate.seq (MLowGate.unitary (Lw.lowerGate (initY1 y.active) hws'.1))
        (qSurgery (w1Low N (y.grow 1).active.qubits work.active.qubits flag F)
          (PhaseProductLowerer.lowerMWith Lw Lw.lowerGate (readoutRounds (fun j => AF.fullBoardAF 1
            (semiclassicalMultipliers a N c m y work scratch flag hw hs4 j)) c m) hws'.2)) :=
    sf_qSurgery_init Lw _ _ _ _ _ _ hws'.2
  rw [key]
  exact ((Readout.MFact.seq fI fR).congr_peak (by simp [hm.ne'])).2

/-! ## N10: instantiation at the 2048-bit reference layout -/

/-- Step 4's layout at the reference layout, `n = 2048`, with `F` above the layout. -/
theorem sf_nodup4 (d w : List ℕ) (flag F ib : ℕ) (hd : d.Nodup) (hw : w.Nodup)
    (hdw : ∀ q ∈ d, q ∉ w) (hfd : flag ∉ d) (hfw : flag ∉ w) (hlt : ∀ q ∈ d ++ w ++ [flag], q < F) :
    (d ++ w ++ [flag, F, F + 1] ++ (List.range ib).map (· + (F + 2))).Nodup := by
  have hidx : ((List.range ib).map (· + (F + 2))).Nodup :=
    (List.nodup_range).map (fun a b h => by simpa using h)
  have hlt' : ∀ q, (q ∈ d ∨ q ∈ w ∨ q = flag) → q < F := fun q h =>
    hlt q (by simp only [List.mem_append, List.mem_singleton]; tauto)
  have hf : flag < F := hlt' flag (Or.inr (Or.inr rfl))
  have hmid : (d ++ w ++ [flag, F, F + 1]).Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, by simp; omega, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hd, hw, fun a ha b hb hab => hdw a ha (hab ▸ hb)⟩
    · intro a ha b hb hab
      subst hab
      simp only [List.mem_append] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · rcases ha with ha | ha
        · exact hfd ha
        · exact hfw ha
      · have := hlt' _ (by tauto); omega
      · have := hlt' _ (by tauto); omega
  rw [List.nodup_append]
  refine ⟨hmid, hidx, ?_⟩
  intro a ha b hb hab
  subst hab
  simp only [List.mem_map, List.mem_range] at hb
  obtain ⟨i, -, rfl⟩ := hb
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with (ha | ha) | (ha | ha | ha)
  · have := hlt' _ (Or.inl ha); omega
  · have := hlt' _ (Or.inr (Or.inl ha)); omega
  · have := hlt' _ (Or.inr (Or.inr ha)); omega
  · omega
  · omega

theorem sf_step4Layout_ref (Lw : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (F : ℕ)
    (hN : _root_.Shor.Is2048Bit inst.N) (hodd : inst.N % 2 = 1)
    (hF : ∀ q ∈ layoutQubits Lw inst _root_.Shor.Reference.m2048, q < F) :
    let RL := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048
    Step4Layout inst.N (RL.data.grow 1).active.qubits RL.work.active.qubits RL.flag F (F + 1)
      ((List.range (indexWidth RL.work.active.qubits.length)).map (· + (F + 2))) := by
  intro RL
  obtain ⟨hdw, -, -, -⟩ := QubitCount.reference_widths_2048 hN
  have hmod := PhaseProductLowerer.Reference.referenceCircuitWorkspace Lw inst _root_.Shor.Reference.m2048
  have hs4 := PhaseProductLowerer.Reference.referenceStep4Workspace Lw inst _root_.Shor.Reference.m2048
  have hdata : regSize RL.data.active = 2048 := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_data_width]; exact hdw
  have hwork : regSize RL.work.active = 2347 := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_work_width, hdw,
      QubitCount.algorithm1ExtraBitsNat_m2048]
  have hcap1 : RL.data.CanGrow 1 := le_trans (by norm_num) hmod.1
  have hgw : (RL.data.grow 1).width = 2049 := by
    rw [ExtReg.width_grow RL.data 1 hcap1]; show regSize RL.data.active + 1 = _; omega
  have hlen : (RL.data.grow 1).active.qubits.length = 2049 := hgw
  have hwlen : RL.work.active.qubits.length = 2347 := hwork
  have hyw := QubitCount.ownSet_disjoint hmod.2.2
  have hfy := QubitCount.not_mem_ownSet hs4.flag_not_data
  rw [QubitCount.ownSet_grow] at hfy
  have hfw := QubitCount.not_mem_ownSet hs4.flag_not_work
  have hmem := sf_baseSet_mem (y := RL.data) (work := RL.work)
    (c := PhaseProductLowerer.Reference.referenceControl Lw inst _root_.Shor.Reference.m2048) (flag := RL.flag)
  have hlt : ∀ q ∈ (RL.data.grow 1).active.qubits ++ RL.work.active.qubits ++ [RL.flag], q < F :=
    fun q hq => hF q (sf_baseSet_sub_layout Lw inst _root_.Shor.Reference.m2048 q (hmem.2 q hq))
  have hib : indexWidth RL.work.active.qubits.length = indexWidth 2347 := by rw [hwlen]
  refine ⟨sf_nodup4 _ _ _ _ _ (RL.data.grow 1).active.nodup RL.work.active.nodup ?_ ?_ ?_ hlt,
    by simp, by omega, by omega, by omega, hodd, ?_, ?_⟩
  · intro q hq hqw
    have h1 : q ∈ QubitCount.ownSet RL.data := QubitCount.yGrow_active_sub RL.data
      (by simpa [regQubitSet] using hq)
    have h2 : q ∈ QubitCount.ownSet RL.work := QubitCount.active_sub_own RL.work
      (by simpa [regQubitSet] using hqw)
    exact Finset.disjoint_left.mp hyw h1 h2
  · intro h
    exact hfy (QubitCount.yGrow_active_sub RL.data (List.mem_toFinset.mpr h))
  · intro h
    exact hfw (QubitCount.active_sub_own RL.work (List.mem_toFinset.mpr h))
  · exact lt_of_lt_of_le (Nat.one_lt_two_pow (by norm_num)) hN.1
  · rw [hlen, show (2049 : ℕ) - 1 = 2048 from rfl]; exact hN.2

/-- The 2048 peak, generic in the lowerer (policy and tree share it). -/
theorem sf_peak2048_generic (Lw : PhaseProductLowerer)
    (hW : PlanWalk Lw AF.zeroWalk) (hC : CPlanWalk Lw AF.zeroWalk) (hP : Lw.policy.Admissible)
    (hS : SupportStmt) (inst : ShorOrderFindingInstance) (F : ℕ)
    (hN : _root_.Shor.Is2048Bit inst.N) (hodd : inst.N % 2 = 1)
    (hF : ∀ q ∈ layoutQubits Lw inst _root_.Shor.Reference.m2048, q < F)
    (hws : MWorkspaceOK Lw (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
      (orderFindingSemiclassical inst.a inst.N
        (PhaseProductLowerer.Reference.referenceControl Lw inst _root_.Shor.Reference.m2048)
        (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).x.active)
        (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).data
        (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).work
        (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).scratch
        (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).flag
        (PhaseProductLowerer.Reference.referenceCircuitWorkspace Lw inst _root_.Shor.Reference.m2048)
        (PhaseProductLowerer.Reference.referenceStep4Workspace Lw inst _root_.Shor.Reference.m2048)))) :
    (qSurgery (w1Ref Lw inst _root_.Shor.Reference.m2048 F)
      (Lw.lowerM (ReferenceAF.mapUnitary (AF.fullBoardAF 1)
        (orderFindingSemiclassical inst.a inst.N
          (PhaseProductLowerer.Reference.referenceControl Lw inst _root_.Shor.Reference.m2048)
          (regSize (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).x.active)
          (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).data
          (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).work
          (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).scratch
          (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).flag
          (PhaseProductLowerer.Reference.referenceCircuitWorkspace Lw inst _root_.Shor.Reference.m2048)
          (PhaseProductLowerer.Reference.referenceStep4Workspace Lw inst _root_.Shor.Reference.m2048)) ) hws)).peakQubitsFor
      Lw.policy.negation
      (quotientBaseSet (PhaseProductLowerer.Reference.referenceControl Lw inst _root_.Shor.Reference.m2048)
        (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).data
        (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).work
        (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).flag) = 4412 := by
  have hmod := PhaseProductLowerer.Reference.referenceCircuitWorkspace Lw inst _root_.Shor.Reference.m2048
  have hlay := PhaseProductLowerer.Reference.referenceSemiclassicalLayout Lw inst _root_.Shor.Reference.m2048
  have hpos := PhaseProductLowerer.Reference.referenceX_pos Lw inst _root_.Shor.Reference.m2048
  have hlay4 := sf_step4Layout_ref Lw inst F hN hodd hF
  have hF' : ∀ q ∈ quotientBaseSet
      (PhaseProductLowerer.Reference.referenceControl Lw inst _root_.Shor.Reference.m2048)
      (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).data
      (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).work
      (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).flag, q < F :=
    fun q hq => hF q (sf_baseSet_sub_layout Lw inst _root_.Shor.Reference.m2048 q hq)
  have key := sf_quotient_peak_generic Lw hW hC hP hS inst.a inst.N _ _ F _ _ _ _ hmod (PhaseProductLowerer.Reference.referenceStep4Workspace Lw inst _root_.Shor.Reference.m2048) hws hlay hF' hlay4 hpos
  obtain ⟨hdw, -, -, -⟩ := QubitCount.reference_widths_2048 hN
  have hdata : (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).data.width = 2048 := by
    show regSize _ = _
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_data_width]; exact hdw
  have hwork : regSize (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).work.active = 2347 := by
    rw [PhaseProductLowerer.Reference.allocateReferenceLayout_work_width, hdw,
      QubitCount.algorithm1ExtraBitsNat_m2048]
  have hwlen : (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).work.active.qubits.length = 2347 := hwork
  refine key.trans ?_
  rw [sf_baseSet_card hmod (PhaseProductLowerer.Reference.referenceStep4Workspace Lw inst _root_.Shor.Reference.m2048) hlay, hwlen, hdata]
  have hib : indexWidth 2347 = 12 := by decide
  rw [hib]
  show 1 + (2048 + 1) + (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).work.width + 1 + (2 + 12) = 4412
  have : (PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst _root_.Shor.Reference.m2048).work.width = 2347 := hwork
  omega

/-! ## The claims -/

theorem quotientPeak2048_of (P : ShorLoweringPolicy) (_hLow : LowStmt) (hS : SupportStmt) :
    QuotientPeak2048Stmt P := by
  intro hP inst F hN hodd hF
  exact sf_peak2048_generic (ofPolicyShaved P) (AF.ofPolicyShavedOf_walk _ _ _).1 (AF.ofPolicyShavedOf_walk _ _ _).2 hP hS inst F hN hodd hF
    (ReferenceAF.mapUnitary_wsOK (ofPolicyShaved P) _ (fun g hg => AF.fullBoardAF_wsOK (ofPolicyShaved P) rfl 1 g hg) _
      (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofPolicyShaved P) inst _root_.Shor.Reference.m2048 _))

theorem quotientTreePeak2048_of (P : ShorLoweringPolicy) (t : ShorLoweringTree) (_hLow : LowStmt)
    (hS : SupportStmt) : QuotientTreePeak2048Stmt P t := by
  intro hP inst F hN hodd hF
  exact sf_peak2048_generic (ofTreeShaved P t) (ofTreeShavedFacts P t).peak.walk (ofTreeShavedFacts P t).peak.cwalk hP hS inst F hN hodd hF
    (ReferenceAF.mapUnitary_wsOK (ofTreeShaved P t) _ (fun g hg => AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 g hg) _
      (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK (ofTreeShaved P t) inst _root_.Shor.Reference.m2048 _))

end Shor.AF.Quotient.PQ4

namespace Shor.AF.Quotient

open PhaseProductLowerer

/-- `thm:correct` (P-Q4), conditional form as the run proved it. -/
theorem quotientSemiclassicalCorrect_of (P : ShorLoweringPolicy) (hLow : LowStmt) (h3 : Step3Stmt) (h4 : Step4Stmt)
    (hS : SupportStmt) : QuotientSemiclassicalCorrectStmt P :=
  PQ4.quotientSemiclassicalCorrect_of P hLow h3 h4 hS

/-- **The plain quotient board's success bound** (P-Q4, closed with P-Q1a/P-Q2/P-Q3). -/
theorem quotientSemiclassicalCorrect (P : ShorLoweringPolicy) : QuotientSemiclassicalCorrectStmt P :=
  PQ4.quotientSemiclassicalCorrect_of P lowStmt step3Stmt step4Stmt supportStmt

/-- **The tree board's success bound** (P-Q4, closed). -/
theorem quotientTreeSemiclassicalCorrect (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    QuotientTreeSemiclassicalCorrectStmt P t :=
  PQ4.quotientTreeSemiclassicalCorrect_of P t lowStmt step3Stmt step4Stmt supportStmt

/-- **The plain quotient board's peak at n = 2048: 4,412** (P-Q4, closed). -/
theorem quotientPeak2048 (P : ShorLoweringPolicy) : QuotientPeak2048Stmt P :=
  PQ4.quotientPeak2048_of P lowStmt supportStmt

/-- **The tree board's peak at n = 2048: 4,412** (P-Q4, closed). -/
theorem quotientTreePeak2048 (P : ShorLoweringPolicy) (t : ShorLoweringTree) : QuotientTreePeak2048Stmt P t :=
  PQ4.quotientTreePeak2048_of P t lowStmt supportStmt

/-- `lem:nv` (P-Q4). -/
theorem pQ4_nonvacuous : 4398 + max (2 + indexWidth 2347) 2 = 4412 := PQ4.quotient_nv

end Shor.AF.Quotient
