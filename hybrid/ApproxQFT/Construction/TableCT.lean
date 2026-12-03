import ApproxQFT.Proofs.TableFootprint
import ApproxQFT.Model.Certificates

namespace ArithmeticAQFT

open Shor

private instance listDisjointDecidable (a b : List ℕ) : Decidable (a.Disjoint b) :=
  decidable_of_iff (_root_.Disjoint a.toFinset b.toFinset) List.disjoint_toFinset_iff_disjoint

private instance workspaceDecidable (L : PhaseProductLowerer) (t : ℕ) (r X Z : Reg) :
    Decidable (TableWorkspaceOK L t r X Z) :=
  decidable_of_iff (r.qubits.Disjoint X.qubits ∧ r.qubits.Disjoint Z.qubits ∧
    X.qubits.Disjoint Z.qubits ∧ (tableWorkspaceNeed L t (regSize r)).1 ≤ regSize X ∧
    (tableWorkspaceNeed L t (regSize r)).2 ≤ regSize Z)
    ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩, fun h =>
      ⟨h.data_x_disjoint,h.data_z_disjoint,h.work_disjoint,h.x_large_enough,h.z_large_enough⟩⟩

/-- A total fold emitter. Every split of an admitted leading-bit tree selects its arithmetic
branch, as stated by `tableCT_split`. -/
def tableEmitter (L : PhaseProductLowerer) (t : ℕ) (X Z : Reg) : MiddleEmitter := fun r pairs =>
  if h : 2 ≤ regSize r ∧ TableWorkspaceOK L t r X Z ∧ pairs = leadingPairs r t then
    tableMiddle h.2.1 h.1
  else phaseProgram pairs

def tableCT (L : PhaseProductLowerer) (t : ℕ) (r X Z : Reg) : LowGate :=
  (leadingPlan r t).lowerWith (tableEmitter L t X Z) .RadixReverse

variable {L : PhaseProductLowerer} {t : ℕ} {r X Z : Reg}

theorem tableCT_split (h : TableWorkspaceOK L t r X Z) (hn : 2 ≤ regSize r) :
    tableCT L t r X Z = .seq (tableCT L t (rightReg r) X Z) (.seq (tableMiddle h hn)
      (.seq (tableCT L t (leftReg r) X Z) (.RadixReverse r (regSize r/2)))) := by
  unfold tableCT
  rw [leadingPlan]
  simp only [show regSize r ≠ 0 by omega, show regSize r ≠ 1 by omega, dite_false,
    QFTPlan.lowerWith]
  unfold tableEmitter
  rw [dite_eq_left ⟨hn, h, rfl⟩]

private def Frames (S : Submodule ℂ Model.State) (g : LowGate) : Prop :=
  (∀ ψ ∈ S, evalLowCLM g ψ ∈ S) ∧ (∀ ψ ∈ S, evalLowCLM g.adj ψ ∈ S)

private theorem frames_seq {S : Submodule ℂ Model.State} {a b : LowGate}
    (ha : Frames S a) (hb : Frames S b) : Frames S (.seq a b) :=
  ⟨fun ψ h => hb.1 _ (ha.1 ψ h), fun ψ h => ha.2 _ (hb.2 ψ h)⟩

private lemma from_clean_kets (R : List ℕ) (g : LowGate)
    (h : ∀ b : Model.qs.Basis, (∀ q ∈ R, RegEncoding.bit q b = false) →
      evalLowCLM g (Model.ket b) ∈ cleanReserveCode Model.qs R) :
    ∀ ψ ∈ cleanReserveCode Model.qs R, evalLowCLM g ψ ∈ cleanReserveCode Model.qs R := by
  suffices hs : cleanReserveCode Model.qs R ≤ (cleanReserveCode Model.qs R).comap
      (evalLowCLM g).toLinearMap from fun _ hψ => hs hψ
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  exact h b hb

private theorem phase_frames {r : Reg} (pairs : List (CrossPair r)) (R : List ℕ) :
    Frames (cleanReserveCode Model.qs R) (phaseProgram pairs) := by
  let g := phaseProgram pairs
  have act (b : Model.qs.Basis) : evalLowCLM g (Model.ket b) =
      Complex.exp ((pairs.map (CrossPair.exponent b)).sum) • Model.ket b :=
    eval_phaseProgram_ket pairs b
  constructor
  · apply from_clean_kets
    intro b hb
    rw [act]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b,hb,rfl⟩)
  · apply from_clean_kets
    intro b hb
    let c := Complex.exp ((pairs.map (CrossPair.exponent b)).sum)
    have inv : evalLowCLM g (c⁻¹ • Model.ket b) = Model.ket b := by
      rw [map_smul, act, smul_smul]
      simp [c]
    change evalLowCLM g.adj (Model.ket b) ∈ _
    rw [← inv, evalLow_adj_left]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b,hb,rfl⟩)

private theorem radix_frames (r : Reg) (m : ℕ) (hm : m ≤ regSize r) (R : List ℕ)
    (hd : r.qubits.Disjoint R) : Frames (cleanReserveCode Model.qs R) (.RadixReverse r m) := by
  have clean (k : ℕ) (hk : k ≤ regSize r) (b : Model.qs.Basis)
      (hb : ∀ q ∈ R, RegEncoding.bit q b = false) :
      Model.ket (radixReverseBasis r k b) ∈ cleanReserveCode Model.qs R := by
    apply Submodule.subset_span
    refine ⟨_, ?_, rfl⟩
    intro q hq
    change (radixReverseBasis r k b) q = false
    rw [Model.radixReverseBasis_of_le hk]
    simpa [Model.mWriteNat, show q ∉ r.qubits from fun h => hd h hq] using hb q hq
  constructor
  · apply from_clean_kets
    intro b hb
    change Model.permLift (Model.radixReversePerm r m) (Model.ket b) ∈ _
    rw [Model.permLift_ket, Model.radixReversePerm_apply]
    exact clean m hm b hb
  · apply from_clean_kets
    intro b hb
    let k := regSize r-m
    have hk : k ≤ regSize r := Nat.sub_le ..
    have inv : evalLowCLM (.RadixReverse r m) (Model.ket (radixReverseBasis r k b)) = Model.ket b := by
      change Model.permLift (Model.radixReversePerm r m) (Model.ket (radixReverseBasis r k b)) = _
      rw [Model.permLift_ket, Model.radixReversePerm_apply]
      have e := Model.radixReverseBasis_inv hk b
      rw [show regSize r-k = m by dsimp [k]; omega] at e
      exact congrArg Model.ket e
    rw [← inv, evalLow_adj_left]
    exact clean k hk b hb

/-- The direct plan preserves a disjoint reserve in either direction, including throughout
recursive prefixes. This supplies the inverse-domain condition for substituting an equal gate. -/
theorem lowerPlan_frames {r : Reg} (p : QFTPlan r) (R : List ℕ) (hd : r.qubits.Disjoint R) :
    (∀ ψ ∈ cleanReserveCode Model.qs R, evalLowCLM (lowerPlan p) ψ ∈ cleanReserveCode Model.qs R) ∧
    (∀ ψ ∈ cleanReserveCode Model.qs R, evalLowCLM (lowerPlan p).adj ψ ∈ cleanReserveCode Model.qs R) := by
  change Frames _ _
  induction p with
  | empty => exact ⟨fun _ h => h, fun _ h => h⟩
  | singleton r h =>
    let q := r.lowQubit (by omega)
    have hq : q ∈ r.qubits := List.getElem_mem ..
    have hdis : (qubitReg q).qubits.Disjoint R := by
      simpa [qubitReg, Reg.singleton] using (show q ∉ R from hd hq)
    exact ⟨fun _ hψ => blockMap_preserves_reserve _ R hdis Model.hadamardMatrix hψ,
      fun _ hψ => blockMap_preserves_reserve _ R hdis (star Model.hadamardMatrix) hψ⟩
  | split r h right pairs left ihr ihl =>
    exact frames_seq (ihr (List.disjoint_of_subset_left (fun _ hq => List.mem_of_mem_drop hq) hd))
      (frames_seq (phase_frames pairs R) (frames_seq
        (ihl (List.disjoint_of_subset_left (fun _ hq => List.mem_of_mem_take hq) hd))
        (radix_frames r _ (Nat.div_le_self ..) R hd)))

private noncomputable abbrev code (X Z : Reg) := cleanReserveCode Model.qs (X.qubits ++ Z.qubits)

private theorem pool_disjoint (h : TableWorkspaceOK L t r X Z) : r.qubits.Disjoint (X.qubits ++ Z.qubits) :=
  List.disjoint_append_right.mpr ⟨h.data_x_disjoint, h.data_z_disjoint⟩

private def Agree (S : Submodule ℂ Model.State) (a b : LowGate) : Prop :=
  ∀ ψ ∈ S, evalLowCLM a ψ = evalLowCLM b ψ

private theorem agree_seq {S : Submodule ℂ Model.State} {a b c d : LowGate}
    (hab : Agree S a b) (hf : Frames S b) (hcd : Agree S c d) :
    Agree S (.seq a c) (.seq b d) := by
  intro ψ hψ
  change evalLowCLM c (evalLowCLM a ψ) = evalLowCLM d (evalLowCLM b ψ)
  rw [hab ψ hψ, hcd _ (hf.1 ψ hψ)]

private theorem fold_agrees (hP : L.policy.Admissible) {r : Reg} (p : QFTPlan r) (h : TableWorkspaceOK L t r X Z) :
    Agree (code X Z) (p.lowerWith (tableEmitter L t X Z) .RadixReverse) (lowerPlan p) := by
  induction p with
  | empty | singleton => exact fun _ _ => rfl
  | split r hn right pairs left ihr ihl =>
    have mid : Agree (code X Z) (tableEmitter L t X Z r pairs) (phaseProgram pairs) := by
      unfold tableEmitter
      split
      · rename_i guard
        obtain ⟨_, _, rfl⟩ := guard
        exact fun _ hψ => tableMiddle_agrees hP h hn hψ
      · exact fun _ _ => rfl
    exact agree_seq (ihr (h.right hn)) (lowerPlan_frames right _ (pool_disjoint (h.right hn)))
      (agree_seq mid (phase_frames pairs _) (agree_seq (ihl (h.left hn))
        (lowerPlan_frames left _ (pool_disjoint (h.left hn))) (fun _ _ => rfl)))

theorem tableCT_agrees (hP : L.policy.Admissible) (h : TableWorkspaceOK L t r X Z) (ψ : Model.State)
    (hψ : ψ ∈ cleanReserveCode Model.qs (X.qubits ++ Z.qubits)) :
    evalLowCLM (tableCT L t r X Z) ψ = evalLowCLM (lowerPlan (leadingPlan r t)) ψ :=
  fold_agrees hP (leadingPlan r t) h ψ hψ

theorem tableCT_adj_agrees (hP : L.policy.Admissible) (h : TableWorkspaceOK L t r X Z) (ψ : Model.State)
    (hψ : ψ ∈ cleanReserveCode Model.qs (X.qubits ++ Z.qubits)) :
    evalLowCLM (tableCT L t r X Z).adj ψ = evalLowCLM (lowerPlan (leadingPlan r t)).adj ψ := by
  let d := lowerPlan (leadingPlan r t)
  have hx := (lowerPlan_frames (leadingPlan r t) _ (pool_disjoint h)).2 ψ hψ
  have he := (tableCT_agrees hP h _ hx).trans (evalLow_adj_right d ψ)
  exact (congrArg (evalLowCLM (tableCT L t r X Z).adj) he).symm.trans (evalLow_adj_left _ _)

theorem tableCT_owned (F : PhaseProductLowerer.Facts L) {r : Reg} (h : TableWorkspaceOK L t r X Z) :
    (tableCT L t r X Z).usedQubits ⊆ r.qubits.toFinset ∪ (X.qubits ++ Z.qubits).toFinset := by
  by_cases h₀ : regSize r = 0
  · simp [tableCT, leadingPlan, h₀, QFTPlan.lowerWith, LowGate.usedQubits]
  by_cases h₁ : regSize r = 1
  · simp [tableCT, leadingPlan, h₁, QFTPlan.lowerWith, LowGate.usedQubits, Reg.lowQubit]
  have hn : 2 ≤ regSize r := by omega
  rw [tableCT_split h hn]
  have liftSub {s : Reg} (hs : s.qubits ⊆ r.qubits)
      (ih : (tableCT L t s X Z).usedQubits ⊆ s.qubits.toFinset ∪ (X.qubits ++ Z.qubits).toFinset) :
      (tableCT L t s X Z).usedQubits ⊆ r.qubits.toFinset ∪ (X.qubits ++ Z.qubits).toFinset :=
    ih.trans (Finset.union_subset_union (fun _ hq => List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hq))) le_rfl)
  exact Finset.union_subset (liftSub (fun _ hq => List.mem_of_mem_drop hq) (tableCT_owned F (h.right hn)))
    (Finset.union_subset (tableMiddle_owned F h hn) (Finset.union_subset
      (liftSub (fun _ hq => List.mem_of_mem_take hq) (tableCT_owned F (h.left hn))) Finset.subset_union_left))
termination_by regSize r
decreasing_by all_goals first | exact (child_widths_lt r hn).1 | exact (child_widths_lt r hn).2

noncomputable def tableCTProvider (L : PhaseProductLowerer) (hP : L.policy.Admissible) (t : ℕ) (e : ExtReg)
    (hs : TableReserveOK L t e) : DeclaredQFT Model.qs e (cleanReserveCode Model.qs (tableReserve L t e)) := by
  let h := hs.explicitWorkspace
  let U := tableCT L t e.active (qftXWorkOf (tableWorkspaceNeed L t) e) (qftZWorkOf (tableWorkspaceNeed L t) e)
  have frame := lowerPlan_frames (leadingPlan e.active t) _ (tableReserve_disjoint L t e)
  let cert := certifiedOnCode e U _ (ctBound (regSize e.active) t) (ctBound_nonneg ..)
    (fun ψ hψ => by
      rw [show evalLowCLM U ψ = _ from tableCT_agrees hP h ψ hψ]
      have he := ct_error e.active t ψ
      rw [evalHighCLM_apply, eval_QFT_eq_of_active_eq Model.qs (.ofReg e.active) e rfl ψ] at he
      exact he)
    (fun _ hψ => inverseQFT_preserves_reserve e _ (tableReserve_disjoint L t e) hψ)
    (fun ψ hψ => by rw [show evalLowCLM U ψ = _ from tableCT_agrees hP h ψ hψ]; exact frame.1 ψ hψ)
    (fun ψ hψ => by rw [show evalLowCLM U.adj ψ = _ from tableCT_adj_agrees hP h ψ hψ]; exact frame.2 ψ hψ)
  exact cert.forReserve _ rfl (RegEncoding.zero (Basis := Model.qs.Basis)) (fun q _ => RegEncoding.bit_zero q)

@[simp] theorem tableCTProvider_bound (hP : L.policy.Admissible) {e : ExtReg} (hs : TableReserveOK L t e) :
    (tableCTProvider L hP t e hs).provider.bound = ctBound (regSize e.active) t := rfl

@[simp] theorem tableCTProvider_circuit (hP : L.policy.Admissible) {e : ExtReg} (hs : TableReserveOK L t e) :
    (tableCTProvider L hP t e hs).provider.circuit = tableCT L t e.active
      (qftXWorkOf (tableWorkspaceNeed L t) e) (qftZWorkOf (tableWorkspaceNeed L t) e) := rfl

theorem tableCTProvider_owned (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) {e : ExtReg} (hs : TableReserveOK L t e) :
    (tableCTProvider L hP t e hs).provider.circuit.usedQubits ⊆
      e.active.qubits.toFinset ∪ (tableReserve L t e).toFinset := tableCT_owned F hs.explicitWorkspace

end ArithmeticAQFT
