import ForShor.ShorVerification.ElemGate.Compiler.Proofs.Elementary
import ForShor.ShorVerification.ElemGate.Compiler.Proofs.Wiring
import ForShor.ShorVerification.ElemGate.Compiler.Proofs.Arithmetic
import ForShor.ShorVerification.ElemGate.Compiler.Proofs.Compiles

/-!
# Correctness of the compiler from `LowGate` to programs

`compile_correct` is `CompileCorrect D qs`: under a correct design, the compiled program realizes the lowered circuit
on every state whose pool is clean, and the lowered circuit leaves the pool clean.
-/

namespace Shor

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [ElemGateClass qs] [MeasureClass qs]

/-- Every lowered circuit compiles. -/
theorem compiles {D : DesignParam} (hD : D.Correct qs) (pool : Reg) (g : LowGate)
    (hdisj : ∀ p ∈ pool.qubits, p ∉ g.support) (hsize : g.scratch D ≤ regSize pool) :
    Compiles qs D pool g := by
  induction g with
  | id => exact .of_simulates .id fun _ => rfl
  | seq U V ihU ihV =>
    refine .seq (ihU (fun p hp h => hdisj p hp ?_) ?_) (ihV (fun p hp h => hdisj p hp ?_) ?_)
    · exact List.mem_append_left _ h
    · exact le_trans (le_max_left _ _) hsize
    · exact List.mem_append_right _ h
    · exact le_trans (le_max_right _ _) hsize
  | adj U ih => exact .adj (ih hdisj hsize)
  | H q => exact .of_simulates (.H q hdisj) fun _ => rfl
  | X q => exact .of_simulates (.X q hdisj) fun _ => rfl
  | Phase q θ => exact .of_simulates (.Phase q θ hdisj) fun _ => rfl
  | CNOT c t => exact .of_simulates (.CNOT c t hdisj) fun _ => rfl
  | Toffoli c₁ c₂ t => exact .of_simulates (.Toffoli c₁ c₂ t hdisj) fun _ => rfl
  | ShiftL r n => exact .of_simulates (.ShiftL r n hdisj) fun _ => rfl
  | ShiftR r n => exact .of_simulates (.ShiftR r n hdisj) fun _ => rfl
  | Negate r => exact .Negate hD r hdisj hsize
  | AddScaled dst src negSrc sh => exact .AddScaled hD dst src negSrc sh hdisj hsize
  | zeroExtend r n => exact .of_simulates (.zeroExtend r n) fun _ => rfl
  | signExtend r n => exact .of_simulates (.signExtend r n hdisj) fun _ => rfl
  | zeroDealloc r n => exact .of_simulates (.zeroDealloc r n) fun _ => rfl
  | signDealloc r n => exact .of_simulates (.signDealloc r n hdisj) fun _ => rfl
  | RadixReverse r m => exact .of_simulates (.RadixReverse r m hdisj) fun _ => rfl

/-- The compiler realizes every lowered circuit on the states whose pool is clean. -/
theorem compile_correct (D : DesignParam) : CompileCorrect D qs := fun hD g pool hdisj hsize =>
  have h := compiles hD pool g hdisj hsize
  ⟨h.fwd, h.clean⟩

/-- When the compiled program has one branch, as it does for a design without measurement, that branch acts as the
lowered circuit up to a phase on every state whose pool is clean. -/
theorem compile_correct_of_branches_eq_singleton {D : DesignParam} (hD : D.Correct qs) (g : LowGate) (pool : Reg)
    (hdisj : ∀ q ∈ pool.qubits, q ∉ g.support) (hsize : g.scratch D ≤ regSize pool) (σ : Store) (b : Branch qs)
    (hb : (g.compile D pool false).branches qs σ = [b]) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ψ : qs.State, CleanOn qs pool ψ → b.op ψ = z • LowerGateClass.evalL g ψ := by
  obtain ⟨c, ⟨hl, hc⟩, hn⟩ := (compile_correct D hD g pool hdisj hsize).1 σ
  rw [hb] at hl hc
  match c, hl with
  | [z], _ =>
    refine ⟨z, ?_, hc b z (by simp)⟩
    have h : ‖z‖ ^ 2 = 1 := by simpa [normSqSum] using hn
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h

end Shor
