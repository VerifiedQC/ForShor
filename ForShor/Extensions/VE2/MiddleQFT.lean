import ForShor.Extensions.VE2.RevGate
import ForShor.Extensions.VE2.WinAssembly

/-! # VE-P25(c): the four exact Fourier substitutions in `Setup.middleG`

The P18 operators are determined on all states by their ket laws. We compare them
with the witnesses of P23 `qftRevBuild`, retaining the workspace reserves in W1.
-/

open Shor Shor.W1 Shor.VE2.GradQFT

namespace Shor.VE2

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- Reversing the register description swaps the ends of every SWAP, but
implements the same permutation, including at an odd width's middle bit. -/
theorem eval_revGate_revReg (r : Reg) (ψ : qs.State) :
    qs.eval (revGate (revReg r)) ψ = qs.eval (revGate r) ψ := by
  refine GateSemanticsCore.eval_eq_of_ket_eq qs _ _ (fun b => ?_) ψ
  rw [revGate_ket qs, revGate_ket qs, ← revB_eq, ← revB_eq]
  apply congrArg qs.ket
  apply RegEncoding.basis_ext
  intro q
  by_cases hq : q ∈ r.qubits
  · obtain ⟨i, hi, rfl⟩ := (Lookup.mem_iff_qAt r).1 hq
    have hj : r.width - 1 - i < r.width := by omega
    have hj' : r.width - 1 - i < (revReg r).width := by rwa [width_revReg]
    have mirror := bit_revB_in (revReg r) b _ le_rfl _ hj'
    rw [width_revReg, show r.width - 1 - (r.width - 1 - i) = i by omega,
      qAt_revReg r hj, show r.width - 1 - (r.width - 1 - i) = i by omega, qAt_revReg r hi] at mirror
    rw [width_revReg, mirror, bit_revB_in r b _ le_rfl _ hi]
    simp only [or_comm]
  · have hq' : q ∉ (revReg r).qubits := by simpa [revReg] using hq
    rw [bit_revB_out _ b hq' _ le_rfl, bit_revB_out _ b hq _ le_rfl]

/-- Padding changes neither the forward transform nor its inverse. -/
private theorem eval_IQFT_ofReg (x : ExtReg) (ψ : qs.State) :
    qs.eval (IQFT (ExtReg.ofReg x.active)) ψ = qs.eval (IQFT x) ψ := by
  unfold IQFT
  apply (Frame.eval_adj_eq_inv (qs := qs) (Gate.QFT x) rfl).1.injective
  rw [Frame.eval_adj_right_inv _ rfl, ← eval_QFT_eq_of_active_eq qs (ExtReg.ofReg x.active) x rfl,
    Frame.eval_adj_right_inv _ rfl]

/-- On the reversed wire list, the forward transform reverses **after** QFT. -/
theorem qftRev_zExt (x : ExtReg) (U : QFTRevOp qs (revReg x.active)) (ψ : qs.State) :
    U.op ψ = qs.eval (Gate.QFT x ;; revGate x.active) ψ := by
  obtain ⟨U₀, hU₀⟩ := (qftRevBuild qs (revReg x.active)).1
  let lin (T : QFTRevOp qs (revReg x.active)) : qs.State →ₗ[ℂ] qs.State :=
    { toFun := T.op, map_add' := T.op_add, map_smul' := T.op_smul }
  have h := Frame.linearMap_ext_ket (qs := qs) (f := lin U) (g := lin U₀)
    (fun b => (U.op_ket b).trans (U₀.op_ket b).symm)
  have he : U.op ψ = U₀.op ψ := DFunLike.congr_fun h ψ
  rw [he, hU₀, revReg_revReg, eval_QFT_eq_of_active_eq qs (ExtReg.ofReg x.active) x rfl,
    Frame.eval_seq]

/-- On the reversed wire list, the inverse reverses **before** IQFT. -/
theorem iqftRev_zExt (x : ExtReg) (V : QFTRevInvOp qs (revReg x.active)) (ψ : qs.State) :
    V.op ψ = qs.eval (revGate x.active ;; IQFT x) ψ := by
  obtain ⟨V₀, hV₀⟩ := (qftRevBuild qs (revReg x.active)).2
  let lin (T : QFTRevInvOp qs (revReg x.active)) : qs.State →ₗ[ℂ] qs.State :=
    { toFun := T.op, map_add' := T.op_add, map_smul' := T.op_smul }
  have h := Frame.linearMap_ext_ket (qs := qs) (f := lin V) (g := lin V₀)
    (fun b => (V.op_ket b).trans (V₀.op_ket b).symm)
  have he : V.op ψ = V₀.op ψ := DFunLike.congr_fun h ψ
  rw [he, hV₀, revReg_revReg, eval_revGate_revReg, eval_IQFT_ofReg, Frame.eval_seq]

namespace Setup

variable {η : ℝ} (s : Setup η)

theorem workQR_qubits : s.workQR.qubits = s.workQ := rfl
theorem dcQR_qubits : s.dcQR.qubits = s.dcQ := rfl
theorem work_zExt_active : s.w.ws1.zExt.active = s.w.env.work.active := rfl
theorem dc_zExt_active :
    s.w.env.circuit_workspace.step2Workspace.zExt.active = (s.w.env.data.grow 1).active := rfl

/-- Step 4. `GQ1` is `IQFT s.w.ws1.zExt`. -/
theorem middleQFT4 (V : QFTRevInvOp qs s.workQR) (ψ : qs.State) :
    V.op ψ = qs.eval (revGate s.w.env.work.active ;; s.w.GQ1) ψ :=
  iqftRev_zExt qs s.w.ws1.zExt V ψ

/-- Step 5. -/
theorem middleQFT5 (U : QFTRevOp qs s.dcQR) (ψ : qs.State) :
    U.op ψ = qs.eval (Gate.QFT s.w.env.circuit_workspace.step2Workspace.zExt ;;
      revGate (s.w.env.data.grow 1).active) ψ :=
  qftRev_zExt qs s.w.env.circuit_workspace.step2Workspace.zExt U ψ

/-- Step 7. -/
theorem middleQFT7 (V : QFTRevInvOp qs s.dcQR) (ψ : qs.State) :
    V.op ψ = qs.eval (revGate (s.w.env.data.grow 1).active ;;
      IQFT s.w.env.circuit_workspace.step2Workspace.zExt) ψ :=
  iqftRev_zExt qs s.w.env.circuit_workspace.step2Workspace.zExt V ψ

/-- Step 10. The literal gate in `middleG` is the adjoint of W1's inverse. -/
theorem middleQFT10 (U : QFTRevOp qs s.workQR) (ψ : qs.State) :
    U.op ψ = qs.eval (Gate.adj s.w.GQ1 ;; revGate s.w.env.work.active) ψ := by
  rw [qftRev_zExt qs s.w.ws1.zExt U, Frame.eval_seq, Frame.eval_seq, W1.Setup.GQ1, IQFT,
    Frame.eval_adj_adj]
  rfl

end Setup
end Shor.VE2
