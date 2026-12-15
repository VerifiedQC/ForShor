import ForShor.Extensions.VE2.LoweredGradFrame
import ForShor.Extensions.VE2.LowFrameProof

/-! Exact low-gate frames on the compact branches, including the reverse QFT.
No norm or approximation premise. -/
namespace Shor.VE2.Native.GradFrame
open Grad GradQFT W1.Step
open LowerGateClass (evalL evalL_add evalL_smul evalL_seq evalL_H)

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs] {cat : Reg} {g : LowGate} {T ws : List ℕ}
  {Q : qs.Basis → Prop} {ψ : qs.State}

/-- The forward support is used for both directions: `fragWires (.adj g)`
is not the operand list of the inverse. -/
theorem pg_off (hd : T.Disjoint ws) (p : ℕ) :
    Compose.SiteOff qs (pgQFT ws p) T ∧ Compose.SiteOff qs (.adj (pgQFT ws p)) T := by
  have miss : ∀ q ∈ T, q ∉ fragWires (pgQFT ws p) :=
    fun q hq hm => hd hq (pgWires ws p q hm)
  exact ⟨fun q hq => fragOff _ (sf_Frag_pgQFT ws p) q (miss q hq),
    fun q hq => fragAdjOff _ (sf_Frag_pgQFT ws p) q (miss q hq)⟩

/-- A low gate acting off the catalyst commutes with exact preparation on
every state, even if the input was not clean. -/
theorem low_comm (off : Compose.SiteOff qs g cat.qubits) (χ : qs.State) :
    evalL g (evalL (prepGrad cat) χ) = evalL (prepGrad cat) (evalL g χ) := by
  have phaseComm (q : ℕ) (hq : q ∈ cat.qubits) (θ : Angle) (φ : qs.State) :
      evalL g (evalL (.Phase q θ) φ) = evalL (.Phase q θ) (evalL g φ) := by
    rw [W1.WindowEq.evalL_Phase_split, W1.WindowEq.evalL_Phase_split (φ := evalL g φ),
      evalL_add, evalL_smul, (off q hq φ).1 0, (off q hq φ).1 1]
  have pre (j : ℕ) (hj : j ≤ cat.width) :
      evalL g (evalL (Grad.sf_pre cat j) χ) = evalL (Grad.sf_pre cat j) (evalL g χ) := by
    induction j with
    | zero => simp only [Grad.sf_pre, List.range_zero, List.foldl_nil, LowerGateClass.evalL_id]
    | succ j ih =>
      have hq := W1.Lookup.qAt_mem cat (show j < cat.width from hj)
      simp only [Grad.sf_pre_succ, Grad.sf_step, evalL_seq, evalL_H]
      rw [phaseComm _ hq, ← (off _ hq _).2.2, ih (by omega)]
  exact pre cat.width le_rfl

/-- Only the bits in T need to be protected, including for correlated
predicates. The direction is from the old label b to the new label c. -/
def Reads {B : Type} [RegEncoding B] (T : List ℕ) (Q : B → Prop) : Prop :=
  ∀ b c, (∀ q ∈ T, RegEncoding.bit q c = RegEncoding.bit q b) → Q b → Q c

private theorem fixed (b : qs.Basis) (φ : qs.State) (T : List ℕ)
    (h : ∀ q ∈ T, MeasureClass.measProj (qubitReg q) (if RegEncoding.bit q b then 1 else 0) φ = φ) :
    CleanClosure (fun c => ∀ q ∈ T, RegEncoding.bit q c = RegEncoding.bit q b) φ := by
  -- Project the finite set T at once, using W1's projector ket law.
  let outcome (q : ℕ) : ℕ × ℕ := (q, if RegEncoding.bit q b then 1 else 0)
  let ps (l : List ℕ) := l.map outcome
  have fix : W1.WindowEq.projL (ps T) φ = φ := by
    induction T with
    | nil => rfl
    | cons q l ih =>
      change MeasureClass.measProj (qubitReg q) _ (W1.WindowEq.projL (ps l) φ) = φ
      rw [ih (fun p hp => h p (List.mem_cons_of_mem _ hp)), h q List.mem_cons_self]
  rw [← fix]
  refine cc_map (W1.WindowEq.projL (ps T)) (fun c _ => ?_) (W1.cc_true qs φ)
  rw [W1.WindowEq.projL_ket]
  split
  · rename_i eq
    refine .ket c fun q hq => ?_
    have he := eq _ (List.mem_map_of_mem (f := outcome) hq)
    cases eb : RegEncoding.bit q b <;> cases ec : RegEncoding.bit q c <;> simp [outcome, eb, ec] at he ⊢
  · exact .zero

theorem low_keep (off : Compose.SiteOff qs g T) (reads : Reads T Q) (h : CleanClosure Q ψ) :
    CleanClosure Q (evalL g ψ) := by
  refine cc_map (Shor.Readout.lowL g) (fun b hb => ?_) h
  refine W1.Step.cc_mono (fun c hc => reads b c hc hb) (fixed b (evalL g (qs.ket b)) T ?_)
  intro q hq
  rw [(off q hq _).1, Shor.Readout.measProj_qubitReg_ket, ite_eq_left rfl]

theorem low_step (off : Compose.SiteOff qs g (cat.qubits ++ T)) (reads : Reads T Q)
    (hc : CleanClosure (fun b => RegEncoding.toNat cat b = 0 ∧ Q b) ψ) :
    CleanClosure (fun b => RegEncoding.toNat cat b = 0 ∧ Q b) (evalL g ψ) ∧
    evalL g (evalL (prepGrad cat) ψ) = evalL (prepGrad cat) (evalL g ψ) := by
  refine ⟨low_keep off ?_ hc, low_comm (fun q hq => off q (List.mem_append_left _ hq)) ψ⟩
  intro b c eq hb
  exact ⟨(W1.Frame.toNat_congr cat (fun q hq => eq q (List.mem_append_left _ hq))).trans hb.1,
    reads b c (fun q hq => eq q (List.mem_append_right _ hq)) hb.2⟩

theorem Prepared.low (off : Compose.SiteOff qs g (cat.qubits ++ T)) (reads : Reads T Q)
    (h : Prepared cat Q ψ) : Prepared cat Q (evalL g ψ) := by
  obtain ⟨χ, hc, rfl⟩ := h
  exact ⟨evalL g χ, low_step off reads hc⟩

end Shor.VE2.Native.GradFrame
