import ForShor.Extensions.VE2.ScratchWires
import ForShor.Extensions.VE2.LoweredWinLinked
import ForShor.Extensions.W1.Lowered
import ForShor.Extensions.W1.Step

/-! The exact Q1 boundary, distinct from the ideal trajectory. A wire-set
    inclusion is the precise condition for arbitrary-ket scratch transfer. -/
namespace Shor.VE2.Native.RunLayout

variable {η : ℝ} (R : RunLayout) (S : ℕ → Setup η) (i : ℕ)
  {qs : QSemantics} [RegEncoding qs.Basis]

theorem scratch_iff (x : qs.Basis) : R.Scratch qs S i x ↔
    ∀ q ∈ R.scratchWires S i, RegEncoding.bit q x = false := by
  have reg (r : Reg) : RegEncoding.toNat r x = 0 ↔ ∀ q ∈ r.qubits, RegEncoding.bit q x = false :=
    ⟨W1.Setup.bits_zero_of_toNat_zero r, W1.Setup.toNat_zero_of_bits r⟩
  simp only [Scratch, Setup.U4Clean, reg, scratchWires, auxScratch, List.forall_mem_append,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  tauto

variable {R S i}

theorem SharedScratch.scratch_next (shared : R.SharedScratch S) (i : ℕ) (hi : i + 1 < R.sched.length)
    (x : qs.Basis) (hx : R.Scratch qs S i x) : R.Scratch qs S (i + 1) x := by
  rw [scratch_iff] at hx ⊢
  exact fun q hq => hx q (shared i hi hq)

theorem scratch_necessary (step : ∀ x : qs.Basis, R.Scratch qs S i x → R.Scratch qs S (i + 1) x) :
    R.scratchWires S (i + 1) ⊆ R.scratchWires S i := by
  intro q hq
  by_contra hn
  let x : qs.Basis := RegEncoding.writeNat (qubitReg q) 1 RegEncoding.zero
  have hx : R.Scratch qs S i x := by
    apply (R.scratch_iff S i x).mpr
    intro p hp
    have hne : p ∉ (qubitReg q).qubits := fun h => hn (List.mem_singleton.mp h ▸ hp)
    unfold x
    rw [RegEncoding.bit_writeNat_out _ _ _ _ hne, RegEncoding.bit_zero]
  have hz := (R.scratch_iff S _ x).mp (step x hx) q hq
  unfold x at hz
  rw [bit_writeNat_qubitReg _ _ _ (by decide)] at hz
  contradiction

theorem SharedScratch.boundary_next [LowerGateClass qs] (shared : R.SharedScratch S) (i : ℕ)
    (hi : i + 1 < R.sched.length) (φ : qs.State) (hφ : R.Boundary qs S i φ) :
    R.Boundary qs S (i + 1) φ := by
  obtain ⟨χ, hc, he⟩ := hφ
  exact ⟨χ, W1.Step.cc_mono (fun x hx => ⟨hx.1, shared.scratch_next i hi x hx.2⟩) hc, he⟩

theorem Prepared.scratch {b : qs.Basis} (p : R.Prepared S qs b) (hi : i < R.sched.length) :
    R.Scratch qs S i b := by
  have hv := p.valid i hi
  exact ⟨p.hp, p.bank, p.flag, hv.1.2.2, hv.2.2.1, hv.2.2.2⟩

#print axioms SharedScratch.scratch_next
#print axioms scratch_necessary
#print axioms SharedScratch.boundary_next
end Shor.VE2.Native.RunLayout
