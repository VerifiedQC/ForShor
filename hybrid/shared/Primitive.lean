import ForShor.Shared.PhaseProduct.Physical.Circuit
import ForShor.ShorVerification.Framework.Semantics.LowGateSemantics

namespace StreamedComparator.ForShor

open PhaseProduct.Physical
open Shor

/-- Translation rejects phase gates rather than silently erasing them. -/
def lowerGate : PhaseProduct.Physical.Gate Nat → Option LowGate
  | .x t => some (.X t)
  | .cx c t => some (.CNOT c t)
  | .ccx a b t => some (.Toffoli a b t)
  | .phase _ _ => none

def lower : Circuit Nat → Option LowGate
  | [] => some .id
  | g :: p => do
    let G ← lowerGate g
    let P ← lower p
    pure (G ;; P)

/-- Every phase-free physical sequence has a translation, and a phase anywhere rejects it. -/
theorem lower_eq_none_iff (p : Circuit Nat) :
    lower p = none ↔ ∃ t angle, PhaseProduct.Physical.Gate.phase t angle ∈ p := by
  induction p with
  | nil => simp [lower]
  | cons g p ih =>
    cases g <;> cases hp : lower p <;> simp_all [lower, lowerGate]
    exact ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩

def bits {B : Type*} [RegEncoding B] (b : B) : Bits Nat :=
  fun q => RegEncoding.bit q b

private theorem bit_eq_bits {B : Type*} [RegEncoding B] (b : B) (q : Nat) :
    RegEncoding.bit q b = bits b q := rfl

private theorem flip_bits {B : Type*} [RegEncoding B] (t : Nat) (b : B) :
    bits (RegEncoding.writeNat (qubitReg t) (if bits b t then 0 else 1) b) =
      Function.update (bits b) t (!bits b t) := by
  funext q
  by_cases hit : q = t
  · subst q
    have h := RegEncoding.bit_eq_testBit_toNat
      (qubitReg t) (RegEncoding.writeNat (qubitReg t) (if bits b t then 0 else 1) b)
      (⟨0, by change 0 < 1; decide⟩ : Fin (regSize (qubitReg t)))
    change RegEncoding.bit t _ = Nat.testBit _ 0 at h
    rw [Function.update_self, bits, h, RegEncoding.toNat_writeNat_of_lt]
    · cases bits b t <;> simp
    · change (if bits b t then 0 else 1) < 2; cases bits b t <;> decide
  · rw [Function.update_of_ne hit]
    exact RegEncoding.bit_writeNat_out _ _ _ _ (by simpa [qubitReg, Reg.singleton] using hit)

private theorem eval_lowerGate (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    {g : PhaseProduct.Physical.Gate Nat} {G : LowGate} (hg : g.Valid) (hl : lowerGate g = some G)
    (b : qs.Basis) :
    ∃ b', bits b' = g.step (bits b) ∧
      LowerGateClass.evalL (qs := qs) G (qs.ket b) = qs.ket b' := by
  cases g with
  | x t =>
    cases hl
    exact ⟨_, flip_bits t b, LowerGateClass.evalL_X_ket (qs := qs) t b⟩
  | cx c t =>
    cases hl
    change c ≠ t at hg
    refine ⟨cnotBasis c t b, ?_, LowerGateClass.evalL_CNOT_ket (qs := qs) c t b⟩
    change bits (cnotBasis c t b) = Function.update (bits b) t (xor (bits b c) (bits b t))
    cases hc : bits b c
    · simp [cnotBasis, hg, bit_eq_bits, hc, Function.update_eq_self]
    · simp only [cnotBasis, hg, ite_false, bit_eq_bits, hc, ite_true, Bool.true_xor]
      exact flip_bits t b
  | ccx a c t =>
    cases hl
    obtain ⟨ha, ht, hc⟩ := hg
    refine ⟨toffoliBasis a c t b, ?_, LowerGateClass.evalL_Toffoli_ket (qs := qs) a c t b⟩
    change bits (toffoliBasis a c t b) =
      Function.update (bits b) t (xor (bits b a && bits b c) (bits b t))
    cases h₁ : bits b a <;> cases h₂ : bits b c <;>
      simp [toffoliBasis, ha, ht, hc, bit_eq_bits, h₁, h₂]
    exact flip_bits t b
  | phase => simp [lowerGate] at hl

/-- Successful primitive translation gives the shared physical output bits,
zero phase, and the corresponding actual ForShor output ket. -/
theorem eval_lower_ket (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    {p : Circuit Nat} {L : LowGate} (hv : Valid p) (hl : lower p = some L)
    (b : qs.Basis) :
    ∃ b', run p (bits b) = (bits b', 0) ∧
      LowerGateClass.evalL (qs := qs) L (qs.ket b) = qs.ket b' := by
  induction p generalizing L b with
  | nil =>
    cases hl
    exact ⟨b, run_nil _, LowerGateClass.evalL_id (qs := qs) _⟩
  | cons g p ih =>
    cases hg : lowerGate g with
    | none => simp [lower, hg] at hl
    | some G =>
      cases hp : lower p with
      | none => simp [lower, hg, hp] at hl
      | some P =>
        have hL : G ;; P = L := by simpa [lower, hg, hp] using hl
        obtain ⟨mid, hmid, hG⟩ := eval_lowerGate qs (hv g (by simp)) hg b
        obtain ⟨out, hout, hP⟩ := ih (fun u hu => hv u (List.mem_cons_of_mem _ hu)) hp mid
        refine ⟨out, ?_, ?_⟩
        · have hangle : g.angle (bits b) = 0 := by
            cases g <;> simp_all [lowerGate, PhaseProduct.Physical.Gate.angle]
          simp [run_cons, ← hmid, hout, hangle]
        · rw [← hL, LowerGateClass.evalL_seq, hG, hP]

/-- Basis extensionality identifies the output using its full physical bit assignment. -/
theorem eval_lower_ket_of_bits (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    {p : Circuit Nat} {L : LowGate} (hv : Valid p) (hl : lower p = some L)
    {b out : qs.Basis} (h : (run p (bits b)).1 = bits out) :
    LowerGateClass.evalL (qs := qs) L (qs.ket b) = qs.ket out := by
  obtain ⟨b', hr, he⟩ := eval_lower_ket qs hv hl b
  have eq : b' = out := RegEncoding.basis_ext _ _ (by
    intro q
    exact congrFun (congrArg Prod.fst hr |>.symm.trans h) q)
  simpa [eq] using he

/-- Equality of primitive basis outputs on the clean code extends to its complex span. -/
theorem eval_lower_eq_on_span (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    {p p' : Circuit Nat} {L L' : LowGate}
    (hv : Valid p) (hv' : Valid p') (hl : lower p = some L) (hl' : lower p' = some L')
    (clean : Bits Nat → Prop)
    (same : ∀ b : qs.Basis, clean (bits b) → (run p (bits b)).1 = (run p' (bits b)).1)
    {ψ : qs.State} (hψ : ψ ∈ Submodule.span ℂ (qs.ket '' {b | clean (bits b)})) :
    LowerGateClass.evalL (qs := qs) L ψ = LowerGateClass.evalL (qs := qs) L' ψ := by
  induction hψ using Submodule.span_induction with
  | mem ξ hξ =>
    obtain ⟨b, hb, rfl⟩ := hξ
    obtain ⟨out, hout, he⟩ := eval_lower_ket qs hv' hl' b
    rw [he]
    exact eval_lower_ket_of_bits qs hv hl ((same b hb).trans (congrArg Prod.fst hout))
  | zero =>
    have zero_eval (G : LowGate) : LowerGateClass.evalL (qs := qs) G 0 = 0 := by
      simpa using LowerGateClass.evalL_smul (qs := qs) G (0 : ℂ) (0 : qs.State)
    rw [zero_eval, zero_eval]
  | add ξ χ _ _ hξ hχ => simp only [LowerGateClass.evalL_add, hξ, hχ]
  | smul a ξ _ hξ => simp only [LowerGateClass.evalL_smul, hξ]

private def witness : Circuit Nat := [.x 0, .cx 0 1, .ccx 0 1 2]
def witnessLow : LowGate := LowGate.X 0 ;; (LowGate.CNOT 0 1 ;; (LowGate.Toffoli 0 1 2 ;; LowGate.id))

theorem primitive_witness (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    ∃ out : qs.Basis,
      (∀ q, RegEncoding.bit q out = decide (q = 0 ∨ q = 1 ∨ q = 2)) ∧
      LowerGateClass.evalL (qs := qs) witnessLow (qs.ket RegEncoding.zero) = qs.ket out := by
  have hv : Valid witness := by
    intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp [PhaseProduct.Physical.Gate.Valid]
  obtain ⟨out, hr, he⟩ := eval_lower_ket qs hv (L := witnessLow) rfl RegEncoding.zero
  refine ⟨out, ?_, he⟩
  intro q
  have hq := congrFun (congrArg Prod.fst hr).symm q
  change bits out q = _ at hq
  change bits out q = _
  rw [hq]
  simp only [witness, run_cons, run_nil, PhaseProduct.Physical.Gate.step]
  have hzero : bits (RegEncoding.zero : qs.Basis) = fun _ => false := by
    funext k
    exact RegEncoding.bit_zero k
  rw [hzero]
  by_cases h0 : q = 0 <;> by_cases h1 : q = 1 <;> by_cases h2 : q = 2 <;>
    simp_all [Function.update]

#print axioms lower_eq_none_iff
#print axioms eval_lower_ket
#print axioms eval_lower_ket_of_bits
#print axioms eval_lower_eq_on_span
#print axioms primitive_witness

end StreamedComparator.ForShor
