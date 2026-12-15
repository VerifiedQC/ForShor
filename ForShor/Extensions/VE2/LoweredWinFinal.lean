import ForShor.Extensions.VE2.LoweredWinStatic
import ForShor.Extensions.VE2.LoweredWinBank
import ForShor.Extensions.VE2.LoweredWinFrames
import ForShor.Extensions.VE2.LoweredRunSelected

/-! Q1: pair the compact propagation and native agreement proofs at the same
window index, including the guarded flag branches and the actual slot offsets. -/
namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {i : ℕ}
  {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]
  [LowerGateClass qs] [MeasureClass qs]

theorem Linked.winHyp_of_fields (h : R.Linked S) (hi : i < R.sched.length)
    (d : R.PhaseInputs S qs i)
    (p7 : ∀ φ, R.winInv qs S i 7 φ → R.winInv qs S i 8 (qs.eval (S i).w.G3 φ))
    (p8 : ∀ φ, R.winInv qs S i 8 φ → R.winIa qs S i (qs.eval (Gate.H (S i).w.flag) φ))
    (p8m : ∀ φ b, R.winIa qs S i φ → R.winIb qs S i b (measureResetBranch (S i).w.flag b φ))
    (p8z : ∀ b, R.winIb qs S i b 0)
    (p8t : ∀ φ, R.winIb qs S i true φ → R.winInv qs S i 9 (LowerGateClass.evalL (u4G (S i)) φ))
    (p8f : ∀ φ, R.winIb qs S i false φ → R.winInv qs S i 9 φ)
    (aLk : ∀ φ, R.winInv qs S i 1 φ → LowerGateClass.evalL (NProg.coh (R.lookupP i (R.sched.getD i 0))) φ =
      qs.eval (S i).qroamG φ ∧ AndOK (R.lookupP i (R.sched.getD i 0)) φ)
    (aQ1 : ∀ φ, R.winInv qs S i 3 φ → LowerGateClass.evalL (NProg.coh (NProg.adj (R.qftP R.workQ))) φ =
      LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT (S i).workQ (S i).p)) φ ∧ AndOK (NProg.adj (R.qftP R.workQ)) φ)
    (aQ2 : ∀ φ, R.winInv qs S i 4 φ → LowerGateClass.evalL (NProg.coh (R.qftP R.dcQ)) φ =
      LowerGateClass.evalL (GradQFT.pgQFT (S i).dcQ (S i).p) φ ∧ AndOK (R.qftP R.dcQ) φ)
    (aQ3 : ∀ φ, R.winInv qs S i 6 φ → LowerGateClass.evalL (NProg.coh (NProg.adj (R.qftP R.dcQ))) φ =
      LowerGateClass.evalL (LowGate.adj (GradQFT.pgQFT (S i).dcQ (S i).p)) φ ∧ AndOK (NProg.adj (R.qftP R.dcQ)) φ)
    (aQ4 : ∀ φ, R.winInv qs S i 9 φ → LowerGateClass.evalL (NProg.coh (R.qftP R.workQ)) φ =
      LowerGateClass.evalL (GradQFT.pgQFT (S i).workQ (S i).p) φ ∧ AndOK (R.qftP R.workQ) φ)
    (aU3 : ∀ φ, R.winInv qs S i 7 φ → LowerGateClass.evalL (NProg.coh R.u3P) φ =
      qs.eval (S i).w.G3 φ ∧ AndOK R.u3P φ)
    (aU4 : ∀ φ, R.winIb qs S i true φ → LowerGateClass.evalL (NProg.coh R.u4B) φ =
      LowerGateClass.evalL (u4G (S i)) φ ∧ AndOK R.u4B φ)
    (aU4f : ∀ φ, R.winIb qs S i false φ → ∀ t ∈ adjTargets R.u4B,
      CleanClosure (fun b => RegEncoding.bit t b = false) φ) :
    ∃ H : WinHyp (qs := qs) R i (S i) 0 (Native.Slots.pattern i),
      H.I 0 = R.Boundary qs S i ∧ H.I 13 = R.Boundary qs S i := by
  have hstart : 0 + (Native.Slots.pattern i).length = R.rawStart i := by
    rw [zero_add, (Native.Slots.pattern_size i).1, Native.Slots.raw_start h.shape hi.le]
  have st := h.winStatic hi hstart
  let H : WinHyp (qs := qs) R i (S i) 0 (Native.Slots.pattern i) := {
    I := R.winInv qs S i
    Ia := R.winIa qs S i
    Ib := R.winIb qs S i
    hA := st.hA
    hW := st.hW
    hflag := st.hflag
    hbank := st.hbank
    hB := st.hB
    hoF := st.hoF
    hoE := st.hoE
    eA2 := st.eA2
    eoh := st.eoh
    eanc := st.eanc
    ed1 := st.ed1
    ed2 := st.ed2
    ed3 := st.ed3
    ed4 := st.ed4
    ed5 := st.ed5
    ed6 := st.ed6
    eB := st.eB
    s1 := st.s1
    s2 := st.s2
    s5 := st.s5
    p0 := h.win_p0 hi
    p1 := h.win_p1 hi
    p2 := h.win_p2 hi d
    p3 := h.win_p3 hi
    p4 := h.win_p4 hi
    p5 := h.win_p5 hi d
    p6 := h.win_p6 hi
    p7 := p7
    p8 := p8
    p8m := p8m
    p8z := p8z
    p8t := p8t
    p8f := p8f
    p9 := h.win_p9 hi
    p10 := h.win_p10 hi d
    p11 := h.win_p11 hi
    p11z := h.win_p11z hi
    p12 := h.win_p12 hi
    aLk := aLk
    aQ1 := aQ1
    aQ2 := aQ2
    aQ3 := aQ3
    aQ4 := aQ4
    aU3 := aU3
    aU4 := aU4
    aU4f := aU4f
    aE := h.win_aE hi
  }
  exact ⟨H, R.winInv_zero qs S i, R.winInv_thirteen qs S i⟩

end Shor.VE2.Native.RunLayout
