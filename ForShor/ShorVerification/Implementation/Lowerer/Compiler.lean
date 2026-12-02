import ForShor.ShorVerification.Implementation.Lowerer.Statement
import ForShor.ShorVerification.Implementation.Lowerer.QFT
import ForShor.ShorVerification.Implementation.Compiler.Statement
import ForShor.ShorVerification.Implementation.Compiler.Proofs.ConstArithmetic

/-!
# The compiler over an abstract phase-product lowerer

`Compiler/Statement.lean` and `Compiler/Proofs/Correctness.lean` with
`L : PhaseProductLowerer` in place of the policy. The constant-arithmetic
lowerers and their correctness are upstream's, unchanged.
-/

namespace Shor

open Operations

namespace PhaseProductLowerer

/-- Every QFT, phase-product and modular-arithmetic block in a gate has the
workspace its lowerer needs under `L`. -/
def GateWorkspaceOK (L : PhaseProductLowerer) : Gate → Prop
  | Gate.seq U V => GateWorkspaceOK L U ∧ GateWorkspaceOK L V
  | Gate.adj U => GateWorkspaceOK L U
  | Gate.QFT r => L.QFTReserveOK r
  | Gate.SignedPhaseProd _ x z => L.WorkspaceOK x z
  | Gate.CSignedPhaseProd ctrl _ x z => L.CWorkspaceOK ctrl x z
  | Gate.CmpGeConst N data scratch flag => ConstArithmeticWorkspace N data scratch flag
  | Gate.CSubConst N data scratch flag => ConstArithmeticWorkspace N data scratch flag
  | Gate.idealCtrlModMul _ _ _ _ => False
  | _ => True

/-- Lower a gate to `LowGate`, sending each phase product to `L` and each QFT
to the QFT built over `L`. -/
def lowerGate (L : PhaseProductLowerer) : (G : Gate) → L.GateWorkspaceOK G → LowGate
  | Gate.id, _ => LowGate.id
  | Gate.seq U V, hworkspace =>
      LowGate.seq (lowerGate L U hworkspace.1) (lowerGate L V hworkspace.2)
  | Gate.adj U, hworkspace => LowGate.adj (lowerGate L U hworkspace)
  | Gate.H qbit, _ => LowGate.H qbit
  | Gate.X qbit, _ => LowGate.X qbit
  | Gate.CNOT ctrl target, _ => LowGate.CNOT ctrl target
  | Gate.Toffoli c₁ c₂ target, _ => LowGate.Toffoli c₁ c₂ target
  | Gate.QFT r, hworkspace => L.lowerQFT r hworkspace
  | Gate.SignedPhaseProd phi x z, _ => L.lowerSignedPhaseProd phi x z
  | Gate.CSignedPhaseProd ctrl phi x z, _ => L.lowerCSignedPhaseProd ctrl phi x z
  | Gate.CmpGeConst N data scratch flag, hworkspace =>
      lowerCmpGeConst N data scratch flag hworkspace
  | Gate.CSubConst N data scratch flag, hworkspace =>
      lowerCSubConst N data scratch flag hworkspace
  | Gate.ShiftL r n, _ => LowGate.ShiftL r n
  | Gate.ShiftR r n, _ => LowGate.ShiftR r n
  | Gate.Negate r, _ => LowGate.Negate r
  | Gate.AddScaled dst src negSrc shift, _ => LowGate.AddScaled dst src negSrc shift
  | Gate.zeroExtend r n, _ => LowGate.zeroExtend r n
  | Gate.signExtend r n, _ => LowGate.signExtend r n
  | Gate.zeroDealloc r n, _ => LowGate.zeroDealloc r n
  | Gate.signDealloc r n, _ => LowGate.signDealloc r n
  | Gate.RadixReverse r m, _ => LowGate.RadixReverse r m

/-- Lowering depends on the gate only, not on the proof it is lowered under. -/
theorem lowerGate_congr (L : PhaseProductLowerer) {g g' : Gate} (e : g = g')
    (hg : L.GateWorkspaceOK g) (hg' : L.GateWorkspaceOK g') :
    L.lowerGate g hg = L.lowerGate g' hg' := by
  subst e
  rfl

/-- The spare qubits each lowered block will use are zero on the state it is
applied to. For a sequence, the second component's condition is checked on the
state after the first component's lowered circuit. -/
noncomputable def GateWorkspaceCleanState (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsCore qs] [LowerGateClass qs] (L : PhaseProductLowerer) :
    (G : Gate) → L.GateWorkspaceOK G → qs.State → Prop
  | Gate.id, _, _ => True
  | Gate.seq U V, hworkspace, ψ =>
      GateWorkspaceCleanState qs L U hworkspace.1 ψ ∧
      GateWorkspaceCleanState qs L V hworkspace.2
        (LowerGateClass.evalL (qs := qs) (L.lowerGate U hworkspace.1) ψ)
  | Gate.adj U, hworkspace, ψ =>
      GateWorkspaceCleanState qs L U hworkspace (qs.eval (Gate.adj U) ψ)
  | Gate.H _, _, _ => True
  | Gate.X _, _, _ => True
  | Gate.QFT r, _, ψ => QFTWorkspaceCleanState qs (L.qftXWork r) (L.qftZWork r) ψ
  | Gate.SignedPhaseProd _ x z, _, ψ => RecursiveWorkspaceCleanState qs x z ψ
  | Gate.CSignedPhaseProd _ _ x z, _, ψ => RecursiveWorkspaceCleanState qs x z ψ
  | Gate.CmpGeConst _ data scratch _, _, ψ => CmpGeConstCleanState qs data scratch ψ
  | Gate.CSubConst N data scratch flag, _, ψ => CSubConstCleanState qs N data scratch flag ψ
  | _, _, _ => True

/-- For an admissible policy, the lowered program of a gate with enough
workspace acts on a clean state exactly as the gate does. -/
def LowerGateCorrect (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (L : PhaseProductLowerer) : Prop :=
  L.policy.Admissible →
    ∀ (G : Gate) (hworkspace : L.GateWorkspaceOK G) (ψ : qs.State),
      L.GateWorkspaceCleanState qs G hworkspace ψ →
      ⟦L.lowerGate G hworkspace⟧ₗ ψ = ⟦G⟧ ψ

/-- **Whole-program lowering correctness over an abstract phase-product
lowerer.** -/
theorem lowerGate_correctness
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) (hP : L.policy.Admissible)
    (G : Gate) (hworkspace : L.GateWorkspaceOK G) (ψ : qs.State)
    (hclean : L.GateWorkspaceCleanState qs G hworkspace ψ) :
    LowerGateClass.evalL (qs := qs) (L.lowerGate G hworkspace) ψ = qs.eval G ψ := by
  induction G generalizing ψ with
  | id =>
      simp [lowerGate, LowerGateClass.evalL_id, QSemantics.eval_id]
  | seq U V ihU ihV =>
      change
        L.GateWorkspaceCleanState qs U hworkspace.1 ψ
          ∧
        L.GateWorkspaceCleanState qs V hworkspace.2
          (LowerGateClass.evalL (qs := qs) (L.lowerGate U hworkspace.1) ψ)
        at hclean
      rcases hclean with ⟨hcleanU, hcleanV⟩
      have hUcorrect :
          LowerGateClass.evalL (qs := qs) (L.lowerGate U hworkspace.1) ψ = qs.eval U ψ :=
        ihU hworkspace.1 ψ hcleanU
      have hcleanV' : L.GateWorkspaceCleanState qs V hworkspace.2 (qs.eval U ψ) := by
        simpa only [hUcorrect] using hcleanV
      calc
        LowerGateClass.evalL (qs := qs) (L.lowerGate (Gate.seq U V) hworkspace) ψ
            =
          LowerGateClass.evalL (qs := qs) (L.lowerGate V hworkspace.2)
            (LowerGateClass.evalL (qs := qs) (L.lowerGate U hworkspace.1) ψ) :=
              LowerGateClass.evalL_seq (L.lowerGate U hworkspace.1) (L.lowerGate V hworkspace.2) ψ
        _ = LowerGateClass.evalL (qs := qs) (L.lowerGate V hworkspace.2) (qs.eval U ψ) := by
              rw [hUcorrect]
        _ = qs.eval V (qs.eval U ψ) := ihV hworkspace.2 (qs.eval U ψ) hcleanV'
        _ = qs.eval (Gate.seq U V) ψ := (qs.eval_seq U V ψ).symm
  | adj U ihU =>
      change L.GateWorkspaceCleanState qs U hworkspace (qs.eval (Gate.adj U) ψ) at hclean
      let φ : qs.State := qs.eval (Gate.adj U) ψ
      have hforward :
          LowerGateClass.evalL (qs := qs) (L.lowerGate U hworkspace) φ = ψ := by
        calc
          LowerGateClass.evalL (qs := qs) (L.lowerGate U hworkspace) φ
              = qs.eval U φ := ihU hworkspace φ hclean
          _ = ψ := qs.eval_apply_adj U ψ
      calc
        LowerGateClass.evalL (qs := qs) (LowGate.adj (L.lowerGate U hworkspace)) ψ
            =
          LowerGateClass.evalL (qs := qs) (LowGate.adj (L.lowerGate U hworkspace))
            (LowerGateClass.evalL (qs := qs) (L.lowerGate U hworkspace) φ) := by
              rw [hforward]
        _ = φ := LowerGateClass.evalL_adj_apply (qs := qs) (L.lowerGate U hworkspace) φ
        _ = qs.eval (Gate.adj U) ψ := rfl
  | H qbit =>
      simpa only [lowerGate] using (LowerGateClass.evalL_H (qs := qs) qbit ψ)
  | X qbit =>
      simpa only [lowerGate] using (LowerGateClass.evalL_X (qs := qs) qbit ψ)
  | CNOT ctrl target =>
      simpa only [lowerGate] using (LowerGateClass.evalL_CNOT (qs := qs) ctrl target ψ)
  | Toffoli c₁ c₂ target =>
      simpa only [lowerGate] using (LowerGateClass.evalL_Toffoli (qs := qs) c₁ c₂ target ψ)
  | QFT r =>
      change QFTWorkspaceCleanState qs (L.qftXWork r) (L.qftZWork r) ψ at hclean
      simpa only [lowerGate] using
        (evalL_lowerQFT qs L hP r ψ { static := hworkspace, clean := hclean })
  | SignedPhaseProd phi x z =>
      change RecursiveWorkspaceCleanState qs x z ψ at hclean
      simpa only [lowerGate] using
        (L.lowerSignedPhaseProd_correct qs hP phi x z ψ hworkspace hclean)
  | CSignedPhaseProd ctrl phi x z =>
      change RecursiveWorkspaceCleanState qs x z ψ at hclean
      simpa only [lowerGate] using
        (L.lowerCSignedPhaseProd_correct qs hP ctrl phi x z ψ hworkspace hclean)
  | CmpGeConst N data scratch flag =>
      change CmpGeConstCleanState qs data scratch ψ at hclean
      simpa only [lowerGate] using
        (evalL_lowerCmpGeConst qs N data scratch flag hworkspace ψ hclean)
  | CSubConst N data scratch flag =>
      change CSubConstCleanState qs N data scratch flag ψ at hclean
      simpa only [lowerGate] using
        (evalL_lowerCSubConst qs N data scratch flag hworkspace ψ hclean)
  | ShiftL r n =>
      simpa only [lowerGate] using (LowerGateClass.evalL_shiftL (qs := qs) r n ψ)
  | ShiftR r n =>
      simpa only [lowerGate] using (LowerGateClass.evalL_shiftR (qs := qs) r n ψ)
  | Negate r =>
      simpa only [lowerGate] using (LowerGateClass.evalL_negate (qs := qs) r ψ)
  | AddScaled dst src negSrc shift =>
      simpa only [lowerGate] using
        (LowerGateClass.evalL_addScaled (qs := qs) dst src negSrc shift ψ)
  | zeroExtend r n =>
      simpa only [lowerGate] using (LowerGateClass.evalL_zeroExtend (qs := qs) r n ψ)
  | signExtend r n =>
      simpa only [lowerGate] using (LowerGateClass.evalL_signExtend (qs := qs) r n ψ)
  | zeroDealloc r n =>
      simpa only [lowerGate] using (LowerGateClass.evalL_zeroDealloc (qs := qs) r n ψ)
  | signDealloc r n =>
      simpa only [lowerGate] using (LowerGateClass.evalL_signDealloc (qs := qs) r n ψ)
  | RadixReverse r m =>
      simpa only [lowerGate] using (LowerGateClass.evalL_radixReverse (qs := qs) r m ψ)
  | idealCtrlModMul c N data ctrl =>
      exact (hworkspace : False).elim

/-- The lowering of `Gate` to `LowGate` through any phase-product lowerer is
correct, provided the lowerer's policy is admissible. -/
theorem lowerGate_correct
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) :
    L.LowerGateCorrect qs :=
  fun hP G hworkspace ψ hclean => lowerGate_correctness qs L hP G hworkspace ψ hclean

end PhaseProductLowerer

end Shor
