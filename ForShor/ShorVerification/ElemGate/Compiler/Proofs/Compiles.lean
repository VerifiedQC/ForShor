import ForShor.ShorVerification.ElemGate.Compiler.Proofs.Classical

/-!
# The compilation invariant

`Compiles qs D pool g` is what the induction over a lowered circuit carries: on states whose pool is clean the
program for `g` realizes `g` and the program for its inverse realizes `g`'s adjoint; `g` keeps the pool clean; and `g`
reaches every such state from one. The last part is what the inverse needs, since the gate class states only that an
adjoint undoes its gate.
-/

namespace Shor

open RegEncoding

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [ElemGateClass qs] [MeasureClass qs]
variable {D : DesignParam} {pool : Reg}

/-- The programs for `g` and for its inverse realize them on the states whose `pool` is clean. -/
structure Compiles (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [ElemGateClass qs]
    [MeasureClass qs] (D : DesignParam) (pool : Reg) (g : LowGate) : Prop where
  fwd : (g.compile D pool false).Realizes qs (CleanOn qs pool) (LowerGateClass.evalL g)
  bwd : (g.compile D pool true).Realizes qs (CleanOn qs pool) (LowerGateClass.evalL (.adj g))
  clean : ∀ ψ : qs.State, CleanOn qs pool ψ → CleanOn qs pool (LowerGateClass.evalL g ψ)
  onto : ∀ ψ : qs.State, CleanOn qs pool ψ → ∃ φ, CleanOn qs pool φ ∧ LowerGateClass.evalL g φ = ψ

/-- A program that implements the basis map of `g` on the clean kets realizes `g` on the clean states. -/
theorem realizes_of_implements {P : Prog} {g : LowGate} {f : qs.Basis → qs.Basis}
    (hP : P.Implements qs (fun b => toNat pool b = 0) f)
    (hL : ∀ b, toNat pool b = 0 → LowerGateClass.evalL g (qs.ket b) = qs.ket (f b)) :
    P.Realizes qs (CleanOn qs pool) (LowerGateClass.evalL g) := by
  have hL0 : LowerGateClass.evalL g (0 : qs.State) = 0 := by
    simpa using LowerGateClass.evalL_smul g 0 (0 : qs.State)
  intro σ
  obtain ⟨c, hc, hn⟩ := hP σ
  refine ⟨c, hc.imp fun b z hb ψ hψ => ?_, hn⟩
  induction hψ with
  | ket β hβ => rw [hb β hβ, hL β hβ]
  | zero => rw [map_zero, hL0, smul_zero]
  | add _ _ ih₁ ih₂ => rw [map_add, LowerGateClass.evalL_add, ih₁, ih₂, smul_add]
  | smul a _ ih => rw [map_smul, LowerGateClass.evalL_smul, ih, smul_comm]

namespace Compiles

theorem clean_adj {g : LowGate} (h : Compiles qs D pool g) :
    ∀ ψ : qs.State, CleanOn qs pool ψ → CleanOn qs pool (LowerGateClass.evalL (.adj g) ψ) := by
  intro ψ hψ
  obtain ⟨φ, hφ, rfl⟩ := h.onto ψ hψ
  rw [LowerGateClass.evalL_adj_apply]
  exact hφ

/-- A gate with no arithmetic, compiled to its elementary circuit or that circuit's adjoint, compiles. -/
theorem of_simulates {g : LowGate} (hs : Simulates qs pool g)
    (hc : ∀ inv, g.compile D pool inv = .gate (g.circuit.adjIf inv)) : Compiles qs D pool g where
  fwd := by
    rw [hc false]
    exact (Prog.Realizes.gate _ _).congr hs.agree
  bwd := by
    rw [hc true]
    refine (Prog.Realizes.gate _ _).congr fun ψ hψ => ?_
    obtain ⟨φ, hφ, rfl⟩ := hs.onto ψ hψ
    show ElemGateClass.evalE (.adj g.circuit) (LowerGateClass.evalL g φ) = _
    rw [← hs.agree φ hφ, ElemGateClass.evalE_adj_apply, hs.agree φ hφ, LowerGateClass.evalL_adj_apply]
  clean := hs.clean
  onto := hs.onto

/-- A gate that permutes the basis by `f`, with `f'` a right inverse, both keeping the bits of `pool`, compiles
when its two programs implement `f` and `f'` on the clean kets. -/
theorem of_implements {g : LowGate} (f f' : qs.Basis → qs.Basis)
    (hL : ∀ b, LowerGateClass.evalL g (qs.ket b) = qs.ket (f b)) (hinv : ∀ b, f (f' b) = b)
    (hf : ∀ b, ∀ p ∈ pool.qubits, bit p (f b) = bit p b) (hf' : ∀ b, ∀ p ∈ pool.qubits, bit p (f' b) = bit p b)
    (hfwd : (g.compile D pool false).Implements qs (fun b => toNat pool b = 0) f)
    (hbwd : (g.compile D pool true).Implements qs (fun b => toNat pool b = 0) f') : Compiles qs D pool g := by
  have hL0 : LowerGateClass.evalL g (0 : qs.State) = 0 := by
    simpa using LowerGateClass.evalL_smul g 0 (0 : qs.State)
  have hL' : ∀ b, LowerGateClass.evalL (.adj g) (qs.ket b) = qs.ket (f' b) := fun b => by
    rw [← hinv b, ← hL, LowerGateClass.evalL_adj_apply, hinv]
  refine ⟨realizes_of_implements hfwd fun b _ => hL b, realizes_of_implements hbwd fun b _ => hL' b,
    fun ψ hψ => ?_, fun ψ hψ => ?_⟩
  · induction hψ with
    | ket b hb => rw [hL]; exact .ket _ (by rw [PTP.toNat_congr pool (hf b), hb])
    | zero => rw [hL0]; exact .zero
    | add _ _ ih₁ ih₂ => rw [LowerGateClass.evalL_add]; exact .add ih₁ ih₂
    | smul a _ ih => rw [LowerGateClass.evalL_smul]; exact .smul a ih
  · induction hψ with
    | ket b hb =>
      exact ⟨qs.ket (f' b), .ket _ (by rw [PTP.toNat_congr pool (hf' b), hb]), by rw [hL, hinv]⟩
    | zero => exact ⟨0, .zero, hL0⟩
    | add _ _ ih₁ ih₂ =>
      obtain ⟨φ₁, h₁, e₁⟩ := ih₁
      obtain ⟨φ₂, h₂, e₂⟩ := ih₂
      exact ⟨φ₁ + φ₂, .add h₁ h₂, by rw [LowerGateClass.evalL_add, e₁, e₂]⟩
    | smul a _ ih =>
      obtain ⟨φ, h, e⟩ := ih
      exact ⟨a • φ, .smul a h, by rw [LowerGateClass.evalL_smul, e]⟩

theorem seq {U V : LowGate} (hU : Compiles qs D pool U) (hV : Compiles qs D pool V) :
    Compiles qs D pool (.seq U V) where
  fwd := by
    show (Prog.seq (U.compile D pool false) (V.compile D pool false)).Realizes _ _ _
    exact (hU.fwd.seq hV.fwd hU.clean).congr fun ψ _ => (LowerGateClass.evalL_seq U V ψ).symm
  bwd := by
    show (Prog.seq (V.compile D pool true) (U.compile D pool true)).Realizes _ _ _
    refine (hV.bwd.seq hU.bwd hV.clean_adj).congr fun ψ hψ => ?_
    obtain ⟨φ₂, hφ₂, rfl⟩ := hV.onto ψ hψ
    obtain ⟨φ₁, _, rfl⟩ := hU.onto φ₂ hφ₂
    show LowerGateClass.evalL (.adj U) (LowerGateClass.evalL (.adj V)
      (LowerGateClass.evalL V (LowerGateClass.evalL U φ₁))) = _
    rw [LowerGateClass.evalL_adj_apply, LowerGateClass.evalL_adj_apply, ← LowerGateClass.evalL_seq U V,
      LowerGateClass.evalL_adj_apply]
  clean ψ hψ := by rw [LowerGateClass.evalL_seq]; exact hV.clean _ (hU.clean ψ hψ)
  onto ψ hψ := by
    obtain ⟨φ₂, hφ₂, rfl⟩ := hV.onto ψ hψ
    obtain ⟨φ₁, hφ₁, rfl⟩ := hU.onto φ₂ hφ₂
    exact ⟨φ₁, hφ₁, LowerGateClass.evalL_seq U V φ₁⟩

theorem adj {U : LowGate} (hU : Compiles qs D pool U) : Compiles qs D pool (.adj U) where
  fwd := hU.bwd
  bwd := by
    show (U.compile D pool false).Realizes _ _ _
    refine hU.fwd.congr fun ψ _ => ?_
    have h := LowerGateClass.evalL_adj_apply (LowGate.adj U) (LowerGateClass.evalL U ψ)
    rw [LowerGateClass.evalL_adj_apply U ψ] at h
    exact h.symm
  clean := hU.clean_adj
  onto ψ hψ := ⟨LowerGateClass.evalL U ψ, hU.clean ψ hψ, LowerGateClass.evalL_adj_apply U ψ⟩

end Compiles

end Shor
