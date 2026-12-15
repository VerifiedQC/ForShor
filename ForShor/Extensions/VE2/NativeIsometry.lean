/- VE-2 V5c / Q1. All-state mass preservation, independent of the QFT
gradient invariant and the inverse-AND preconditions for simulation. -/
import ForShor.Extensions.VE2.LoweredDag
import ForShor.Extensions.VE2.Proofs.Compose
import ForShor.Extensions.VE2.Proofs.GradQFT

namespace Shor.VE2.Native.Cat

open Compose GradQFT

/-- Interpret a measured low program in VE-P12. Low unitaries are constant
record controls, so their norm obligations are retained. -/
def asMeasured : MLowGateX → MGateX
  | .unitary g => .ffLow fun _ => g
  | .seq a b => .seq (asMeasured a) (asMeasured b)
  | .measureReset q => .measureReset q
  | .ffPhase q j => .ffPhase q j
  | .ffLow f => .ffLow f

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

abbrev Iso (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (p : MLowGateX) : Prop :=
  (asMeasured p).Isom qs

private theorem basis_iso (g : LowGate)
    (hk : ∀ b : qs.Basis, ∃ c, LowerGateClass.evalL g (qs.ket b) = qs.ket c) : sf_Iso qs g := by
  apply sf_norm_evalL_of_inner
  apply sf_inner_evalL_of_ket
  intro b b'
  obtain ⟨c, hc⟩ := hk b
  obtain ⟨d, hd⟩ := hk b'
  by_cases e : b = b'
  · subst b'
    rw [hc, qs.ket_inner_eq_of_eq rfl, qs.ket_inner_eq_of_eq rfl]
  have ne : c ≠ d := by
    intro eq
    subst d
    have h := congrArg (LowerGateClass.evalL (qs := qs) (LowGate.adj g)) (hc.trans hd.symm)
    rw [LowerGateClass.evalL_adj_apply, LowerGateClass.evalL_adj_apply] at h
    exact e (qs.ket_inj h)
  rw [hc, hd, qs.ket_inner_eq_zero_of_ne ne, qs.ket_inner_eq_zero_of_ne e]

private theorem x_iso (q : ℕ) : sf_Iso qs (LowGate.X q) :=
  basis_iso _ fun b => ⟨_, LowerGateClass.evalL_X_ket q b⟩

private theorem xIf_iso (v : Bool) (q : ℕ) : sf_Iso qs (xIf v q) := by
  cases v
  · exact x_iso q
  · exact sf_Iso_Frag .id

private theorem cz_iso (a b : ℕ) : sf_Iso qs (czL a b) :=
  sf_Iso_Frag (.seq (.phase _ _) (.seq (.phase _ _) (.seq (.cnot _ _)
    (.seq (.phase _ _) (.cnot _ _)))))

private theorem controls_iso (a b : ℕ) (v w : Bool) {g : LowGate} (hg : sf_Iso qs g) :
    sf_Iso qs (xIf v a ;; xIf w b ;; g ;; xIf w b ;; xIf v a) :=
  sf_Iso_seq (xIf_iso v a) (sf_Iso_seq (xIf_iso w b)
    (sf_Iso_seq hg (sf_Iso_seq (xIf_iso w b) (xIf_iso v a))))

private theorem optional_iso {g : LowGate} (hg : sf_Iso qs g) (v : Bool) :
    sf_Iso qs (if v then g else LowGate.id) := by
  cases v
  · exact sf_Iso_Frag .id
  · exact hg

/-- Guards still measure on a skipped branch. No support or slot assumptions. -/
theorem guard_iso (f : Record → Bool) (p : MLowGateX) (hp : Iso qs p) : Iso qs (guard f p) := by
  induction p with
  | unitary g => exact fun r => optional_iso (hp r) (f r)
  | seq a b ha hb => exact ⟨ha hp.1, hb hp.2⟩
  | measureReset _ => trivial
  | ffPhase q j => exact fun r => optional_iso (sf_norm_evalL_Phase q (ffAngle j r)) (f r)
  | ffLow g => exact fun r => optional_iso (hp r) (f r)

/-- Includes the actual measured AND-adjoint, not its coherent replacement. -/
theorem op_iso (o : NOp) : Iso qs o.toX := by
  induction o with
  | x q => exact fun _ => x_iso q
  | cx c t => exact fun _ => sf_norm_evalL_CNOT c t
  | cz a b => exact fun _ => cz_iso a b
  | h q => exact fun _ => sf_norm_evalL_H q
  | rot q j ng => exact fun _ => sf_norm_evalL_Phase q (rotAngle j ng)
  | and a b t v w =>
    have ht : sf_Iso qs (LowGate.Toffoli a b t) :=
      basis_iso _ fun x => ⟨_, LowerGateClass.evalL_Toffoli_ket a b t x⟩
    exact fun _ => controls_iso a b v w ht
  | andAdj a b t v w =>
    have hf : sf_Iso qs (andFixL a b v w) := controls_iso a b v w (cz_iso a b)
    exact ⟨fun _ => sf_norm_evalL_H t, trivial, fun r => optional_iso hf (r.getLastD false)⟩
  | meas _ => trivial
  | ffz f a b => exact fun r => optional_iso (cz_iso a b) (f r)
  | ffrot f q j ng => exact fun r => optional_iso (sf_norm_evalL_Phase q (rotAngle j ng)) (f r)
  | When f o ih => exact guard_iso f o.toX ih

theorem program_iso (p : NProg) : Iso qs p.toX := by
  induction p with
  | nil => exact fun _ => sf_Iso_Frag .id
  | cons o p ih => exact ⟨op_iso o, ih⟩

theorem fold_iso {α : Type*} (f : α → MLowGateX) (l : List α)
    (hf : ∀ x ∈ l, Iso qs (f x)) :
    Iso qs ((l.map f).foldr MLowGateX.seq (.unitary LowGate.id)) := by
  induction l with
  | nil => exact fun _ => sf_Iso_Frag .id
  | cons x l ih =>
    exact ⟨hf x List.mem_cons_self, ih fun y hy => hf y (List.mem_cons_of_mem _ hy)⟩

variable [GateSemanticsFacts qs] [MeasureClass qs] {L : PhaseProductLowerer}

/-- The lowerer is used solely to identify the two measure-reset branches. -/
theorem eval_asMeasured (hL : L.policy.Admissible) (p : MLowGateX) (ψ : MState qs) :
    (asMeasured p).eval ψ = p.eval ψ := by
  induction p generalizing ψ with
  | seq a b ha hb => rw [asMeasured, eval_seq, ha, hb]; rfl
  | measureReset q =>
    funext r
    simp only [asMeasured, MGateX.eval, MLowGateX.eval, PhaseProductLowerer.measureResetBranchL_eq hL]
  | _ => rfl

theorem contract (hL : L.policy.Admissible) {p : MLowGateX} (hp : Iso qs p)
    (ψ φ : MState qs) (hm : Mass qs (ψ - φ)) :
    Mass qs (p.eval ψ - p.eval φ) ∧ mnorm qs (p.eval ψ - p.eval φ) = mnorm qs (ψ - φ) := by
  simpa only [eval_asMeasured hL] using Reference.ve_p12_contract qs (asMeasured p) hp ψ φ hm

end Shor.VE2.Native.Cat
