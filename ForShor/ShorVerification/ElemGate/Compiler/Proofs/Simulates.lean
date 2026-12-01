import ForShor.ShorVerification.ElemGate.Compiler.Statement

/-!
# The simulation invariant

`Simulates qs pool g` is what a gate with no arithmetic satisfies: on states whose pool is clean its elementary
circuit `g.circuit` acts as `g`, `g` keeps the pool clean, and `g` reaches every such state from one. The third part
is what inverting `g` needs, since both gate classes state only that an adjoint undoes its gate.
-/

namespace Shor

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [ElemGateClass qs]

/-- The elementary circuit of `g` simulates `g` on the states whose `pool` is clean. -/
structure Simulates (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [ElemGateClass qs]
    (pool : Reg) (g : LowGate) : Prop where
  agree : ∀ ψ : qs.State, CleanOn qs pool ψ →
    ElemGateClass.evalE g.circuit ψ = LowerGateClass.evalL g ψ
  clean : ∀ ψ : qs.State, CleanOn qs pool ψ → CleanOn qs pool (LowerGateClass.evalL g ψ)
  onto : ∀ ψ : qs.State, CleanOn qs pool ψ → ∃ φ, CleanOn qs pool φ ∧ LowerGateClass.evalL g φ = ψ

namespace Simulates

variable {pool : Reg}

/-- A gate whose circuit is `id` and that acts as the identity is simulated. -/
theorem of_identity {g : LowGate} (hc : g.circuit = .id)
    (hg : ∀ ψ : qs.State, LowerGateClass.evalL g ψ = ψ) : Simulates qs pool g where
  agree ψ _ := by rw [hc, hg, ElemGateClass.evalE_id]
  clean ψ hψ := by rw [hg]; exact hψ
  onto ψ hψ := ⟨ψ, hψ, hg ψ⟩

/-- Simulation on the clean basis kets extends to every state whose pool is clean. -/
theorem of_ket {g : LowGate}
    (hagree : ∀ b : qs.Basis, RegEncoding.toNat pool b = 0 →
      ElemGateClass.evalE g.circuit (qs.ket b) = LowerGateClass.evalL g (qs.ket b))
    (hclean : ∀ b : qs.Basis, RegEncoding.toNat pool b = 0 →
      CleanOn qs pool (LowerGateClass.evalL g (qs.ket b)))
    (honto : ∀ b : qs.Basis, RegEncoding.toNat pool b = 0 →
      ∃ φ, CleanOn qs pool φ ∧ LowerGateClass.evalL g φ = qs.ket b) : Simulates qs pool g := by
  have hL0 : LowerGateClass.evalL g (0 : qs.State) = 0 := by
    simpa using LowerGateClass.evalL_smul g 0 (0 : qs.State)
  have hE0 : ElemGateClass.evalE g.circuit (0 : qs.State) = 0 := by
    simpa using ElemGateClass.evalE_smul g.circuit 0 (0 : qs.State)
  refine ⟨fun ψ hψ => ?_, fun ψ hψ => ?_, fun ψ hψ => ?_⟩
  · induction hψ with
    | ket b hb => exact hagree b hb
    | zero => rw [hL0, hE0]
    | add _ _ ih₁ ih₂ => rw [ElemGateClass.evalE_add, LowerGateClass.evalL_add, ih₁, ih₂]
    | smul a _ ih => rw [ElemGateClass.evalE_smul, LowerGateClass.evalL_smul, ih]
  · induction hψ with
    | ket b hb => exact hclean b hb
    | zero => rw [hL0]; exact .zero
    | add _ _ ih₁ ih₂ => rw [LowerGateClass.evalL_add]; exact .add ih₁ ih₂
    | smul a _ ih => rw [LowerGateClass.evalL_smul]; exact .smul a ih
  · induction hψ with
    | ket b hb => exact honto b hb
    | zero => exact ⟨0, .zero, hL0⟩
    | add _ _ ih₁ ih₂ =>
      obtain ⟨φ₁, h₁, e₁⟩ := ih₁
      obtain ⟨φ₂, h₂, e₂⟩ := ih₂
      exact ⟨φ₁ + φ₂, .add h₁ h₂, by rw [LowerGateClass.evalL_add, e₁, e₂]⟩
    | smul a _ ih =>
      obtain ⟨φ, h, e⟩ := ih
      exact ⟨a • φ, .smul a h, by rw [LowerGateClass.evalL_smul, e]⟩

theorem id : Simulates qs pool .id := of_identity rfl LowerGateClass.evalL_id

theorem zeroExtend (r : ExtReg) (n : ℕ) : Simulates qs pool (.zeroExtend r n) :=
  of_identity rfl (LowerGateClass.evalL_zeroExtend_id r n)

theorem zeroDealloc (r : ExtReg) (n : ℕ) : Simulates qs pool (.zeroDealloc r n) :=
  of_identity rfl (LowerGateClass.evalL_zeroDealloc_id r n)

end Simulates
end Shor
