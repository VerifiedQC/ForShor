import ForShor.ShorVerification.Submission.ShaveJ5AqftKickCert
import CoherentHybrid

/-!
# The catalyst attachment past exact gates (lane B, build 20)

Shared by the policy and tree whole-run coherent bounds (`ShaveJ5AqftKickFull`, `ShaveJ5AqftTreeKickFull`): a
high-level gate that names no catalyst qubit commutes with `att` (D4's `evalG_att`, restated publicly), and the
qubits named by the exponent Hadamards, the data initialization and the ideal multiplier chain.
-/

namespace Hybrid.J5Aqft.KickCert

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount
open Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.KickCert Shor.AF.SF16
open PhaseProductLowerer

private theorem evalG_xStr' (g : Gate) (reg : Reg) (n : ℕ)
    (hg : ∀ q ∈ reg.qubits, q ∉ Frame.gfoot g) (ψ : Model.State) :
    Model.evalG g (sf_evalLin (qs := Model.qs) (sf16r2_xStr reg n) ψ) =
      sf_evalLin (qs := Model.qs) (sf16r2_xStr reg n) (Model.evalG g ψ) := by
  let xs (l : List ℕ) := l.foldr (fun i acc => LowGate.seq (.X (reg.qubits.getD i 0)) acc) .id
  have aux (l : List ℕ) (hl : ∀ i ∈ l, i < reg.width) (φ : Model.State) :
      Model.evalG g (Model.evalLG (xs l) φ) = Model.evalLG (xs l) (Model.evalG g φ) := by
    induction l generalizing φ with
    | nil => rfl
    | cons i l ih =>
      have hi : reg.qubits.getD i 0 ∈ reg.qubits := by
        rw [List.getD_eq_getElem _ _ (hl i List.mem_cons_self)]
        exact List.getElem_mem _
      change Model.evalG g (Model.evalLG (xs l) (Frame.Xq (reg.qubits.getD i 0) φ)) =
        Model.evalLG (xs l) (Frame.Xq (reg.qubits.getD i 0) (Model.evalG g φ))
      rw [ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)), Frame.evalG_comm g (hg _ hi)]
  exact aux ((List.range reg.width).filter (fun i => n.testBit i))
    (fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1) ψ

/-- A high-level gate naming no catalyst qubit commutes with the catalyst attachment (D4's `evalG_att`). -/
theorem evalG_att' (k : KRun) (g : Gate) (hg : ∀ q ∈ k.lay.cat.qubits, q ∉ Frame.gfoot g)
    (ψ : Model.State) : Model.evalG g (att k ψ) = att k (Model.evalG g ψ) := by
  unfold att sf16r2_AttK
  cases sf_catForm k.σ <;>
    simp only [sf16r2_Att, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, evalG_xStr' g k.lay.cat _ hg]

theorem gfoot_foldH (l : List ℕ) (g : Gate) (q : ℕ)
    (h : q ∈ Frame.gfoot (l.foldl (fun acc q => Gate.H q ;; acc) g)) : q ∈ l ∨ q ∈ Frame.gfoot g := by
  induction l generalizing g with
  | nil => exact Or.inr h
  | cons a l ih =>
    rw [List.foldl_cons] at h
    rcases ih _ h with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · simp only [Frame.gfoot, Finset.mem_union, Finset.mem_singleton] at h
      rcases h with rfl | h
      · exact Or.inl List.mem_cons_self
      · exact Or.inr h

theorem gfoot_Hreg (r : Reg) (q : ℕ) (h : q ∈ Frame.gfoot (H_reg r)) : q ∈ r.qubits := by
  rcases gfoot_foldH r.qubits Gate.id q h with h | h
  · exact h
  · simp [Frame.gfoot] at h

theorem gfoot_initY1 (y : Reg) (q : ℕ) (h : q ∈ Frame.gfoot (initY1 y)) : q ∈ y.qubits := by
  unfold initY1 at h
  revert h
  cases hy : y.qubits with
  | nil => intro h; simp [Frame.gfoot] at h
  | cons a l =>
    intro h
    simp only [Frame.gfoot, Finset.mem_singleton] at h
    rw [h]
    exact List.mem_cons_self

theorem gfoot_highSteps (data : Reg) (a N : ℕ) (l : List ℕ) (e q : ℕ)
    (h : q ∈ Frame.gfoot (highSteps (fun e c => Gate.idealCtrlModMul ((a ^ (2 ^ e)) % N) N data c) e l)) :
    q ∈ l ∨ q ∈ data.qubits := by
  induction l generalizing e with
  | nil => simp [highSteps, Frame.gfoot] at h
  | cons c l ih =>
    simp only [highSteps, Frame.gfoot, Finset.mem_union, Finset.mem_insert, List.mem_toFinset] at h
    rcases h with (rfl | h) | h
    · exact Or.inl List.mem_cons_self
    · exact Or.inr h
    · rcases ih (e + 1) h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h

end Hybrid.J5Aqft.KickCert
