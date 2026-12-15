import ForShor.Extensions.W1.Proofs.Success
import ForShor.Extensions.VE2.Compose
import ForShor.Extensions.VE2.LeafAllowance
import ForShor.Extensions.VE2.Proofs.Grad
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.EvalL

/-! Catalyst frames for the exact reference preparation. Keep the preimage explicit:
the next `qft_agree` needs its clean ket predicate, not cleanliness after preparation. -/
namespace Shor.VE2.Native.GradFrame

open W1.Frame Grad Leaf
open LowerGateClass (evalL_add evalL_smul evalL_seq evalL_H evalL_id)

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
  {cat : Reg} {Q : qs.Basis → Prop} {χ : qs.State}

def Prepared (cat : Reg) (Q : qs.Basis → Prop) (ψ : qs.State) : Prop :=
  ∃ χ : qs.State, CleanClosure (fun b => RegEncoding.toNat cat b = 0 ∧ Q b) χ ∧
    ψ = LowerGateClass.evalL (prepGrad cat) χ

section Gates
variable [GateSemanticsFacts qs] [MeasureClass qs] {G : Gate}

/-- Commute through each H and Phase of the actual preparation, on all states. -/
theorem gate_comm_of_actsOff (off : W1.ActsOff qs G cat.qubits) (χ : qs.State) :
    qs.eval G (LowerGateClass.evalL (prepGrad cat) χ) =
      LowerGateClass.evalL (prepGrad cat) (qs.eval G χ) := by
  let comm (L : LowGate) := qs.eval G (LowerGateClass.evalL L χ) =
    LowerGateClass.evalL L (qs.eval G χ)
  have step (i : ℕ) (hi : i < cat.width) (acc : LowGate) (ha : comm acc) :
      comm (acc ;; Grad.sf_step cat i) := by
    have hq := W1.Lookup.qAt_mem cat hi
    unfold comm Grad.sf_step
    simp only [evalL_seq, evalL_H]
    rw [W1.WindowEq.eval_comm_phase off hq, ← (off _ hq _).2.2, ha]
  have fold (l : List ℕ) (hl : ∀ i ∈ l, i < cat.width) (acc : LowGate) (ha : comm acc) :
      comm (l.foldl (fun a i => a ;; Grad.sf_step cat i) acc) := by
    induction l generalizing acc with
    | nil => exact ha
    | cons i l ih =>
      exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _ (step i (hl i (by simp)) acc ha)
  exact fold (List.range cat.width) (fun _ h => List.mem_range.mp h) LowGate.id
    (by simp only [comm, evalL_id])

theorem gate_comm (hg : G.noIdeal = true) (hd : cat.qubits.Disjoint G.support) (χ : qs.State) :
    qs.eval G (LowerGateClass.evalL (prepGrad cat) χ) =
      LowerGateClass.evalL (prepGrad cat) (qs.eval G χ) :=
  gate_comm_of_actsOff (W1.sf_N3_actsOff_of_frame qs G cat.qubits hg (fun _ h => hd h)) χ

/-- Only the predicate on the preimage needs a writes frame; commutation needs reads too. -/
theorem Prepared.gate (hg : G.noIdeal = true) (hd : cat.qubits.Disjoint G.support)
    (hq : ∀ b b', Agree G.writes b b' → (Q b ↔ Q b')) (h : Prepared cat Q χ) :
    Prepared cat Q (qs.eval G χ) := by
  obtain ⟨φ, hφ, rfl⟩ := h
  refine ⟨qs.eval G φ, cleanClosure_eval G hg ?_ hφ, gate_comm hg hd φ⟩
  intro b b' a
  have eq := toNat_congr cat (b := b') (b' := b) fun q hq' =>
    a q (fun hw => hd hq' (List.mem_append.mpr (.inl hw)))
  exact and_congr (by rw [eq]) (hq b b' a)
end Gates

/-- D4 concerns the complex phase: whole turns may depend on the catalyst. -/
noncomputable def phase (D : DiagPhase qs) (b : qs.Basis) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((D.turn b : ℝ) : ℂ))

def Independent (cat : Reg) (D : DiagPhase qs) : Prop :=
  ∀ b b', Agree cat.qubits b b' → phase D b' = phase D b

variable {g : LowGate} {D : DiagPhase qs}

omit [LowerGateClass qs] in
private theorem phase_congr {S : List ℕ}
    (flip : ∀ q ∈ S, ∀ b, phase D (W1.Frame.flipB q b) = phase D b)
    (b b' : qs.Basis) (a : Agree S b b') : phase D b' = phase D b := by
  induction S generalizing b with
  | nil =>
    have e : b' = b := RegEncoding.basis_ext b' b (fun q => a q (by simp))
    rw [e]
  | cons q S ih =>
    have tail := ih (fun p hp => flip p (List.mem_cons_of_mem _ hp))
    by_cases eq : RegEncoding.bit q b' = RegEncoding.bit q b
    · apply tail
      intro p hp
      by_cases h : p = q
      · exact h.symm ▸ eq
      · exact a p (by simp [h, hp])
    · refine (tail (W1.Frame.flipB q b) ?_).trans (flip q (by simp) b)
      intro p hp
      by_cases h : p = q
      · subst p
        rw [W1.Frame.bit_flipB_self]
        cases e : RegEncoding.bit q b <;> simp [e] at eq ⊢ <;> exact eq
      · rw [W1.Frame.bit_flipB_ne h]
        exact a p (by simp [h, hp])

/-- `SiteOff` is a semantic obligation. Its X clause alone forces independence. -/
theorem independent_of_siteOff [GateSemanticsFacts qs] [MeasureClass qs]
    (e : ∀ ψ, LowerGateClass.evalL g ψ = D.op ψ) (off : Compose.SiteOff qs g cat.qubits) :
    Independent cat D := by
  apply phase_congr
  intro q hq b
  have hx := (off q hq (qs.ket b)).2.1
  rw [e, D.op_ket, eval_smul, eval_X_ket', e, D.op_ket] at hx
  exact smul_left_injective ℂ (qs.ket_ne_zero _) hx.symm

/-- Preimage witness for the next QFT. No restriction on Q is needed for a diagonal. -/
theorem site_step (e : ∀ ψ, LowerGateClass.evalL g ψ = D.op ψ) (hi : Independent cat D)
    (h : CleanClosure (fun b => RegEncoding.toNat cat b = 0 ∧ Q b) χ) :
    CleanClosure (fun b => RegEncoding.toNat cat b = 0 ∧ Q b) (LowerGateClass.evalL g χ) ∧
    LowerGateClass.evalL g (LowerGateClass.evalL (prepGrad cat) χ) =
      LowerGateClass.evalL (prepGrad cat) (LowerGateClass.evalL g χ) := by
  have ket (b : qs.Basis) : LowerGateClass.evalL g (qs.ket b) = phase D b • qs.ket b :=
    (e _).trans (D.op_ket b)
  induction h with
  | zero =>
    simp only [MGate.lowGate_evalL_zero_state, and_true]
    exact .zero
  | add _ _ a b =>
    simp only [evalL_add, a.2, b.2, and_true]
    exact .add a.1 b.1
  | smul z _ a =>
    simp only [evalL_smul, a.2, and_true]
    exact .smul z a.1
  | ket b hb =>
    rw [ket]
    refine ⟨.smul _ (.ket b hb), ?_⟩
    rw [evalL_smul, Reference.ve_p8_prep qs cat b hb.1]
    unfold gradState
    rw [sf_evalL_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [evalL_smul, ket, hi _ _ (agree_writeNat cat k b), smul_comm]

theorem Prepared.site (e : ∀ ψ, LowerGateClass.evalL g ψ = D.op ψ) (hi : Independent cat D)
    (h : Prepared cat Q χ) : Prepared cat Q (LowerGateClass.evalL g χ) := by
  obtain ⟨φ, hφ, rfl⟩ := h
  exact ⟨LowerGateClass.evalL g φ, site_step e hi hφ⟩

end Shor.VE2.Native.GradFrame
