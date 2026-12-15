import ForShor.Extensions.VE2.LoweredPure
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowFootprintReach

/-! Existence of an abstract phase reference, with no extra qubits. This is
exponential truth-table synthesis, NOT a costed implementation of IF's leaves. -/
namespace Shor.VE2.Native.D4

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
  {α : Type} {W S : Finset ℕ}

def Depends {B : Type} [RegEncoding B] (S : Finset ℕ) (f : B → α) : Prop :=
  ∀ b b', (∀ q ∈ S, RegEncoding.bit q b = RegEncoding.bit q b') → f b = f b'

def HasPhase (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (W : Finset ℕ) (f : qs.Basis → ℚ) : Prop :=
  ∃ g : LowGate, g.ownedFoot ⊆ W ∧ ∀ b, LowerGateClass.evalL g (qs.ket b) =
    Complex.exp (2 * Real.pi * Complex.I * ((f b : ℝ) : ℂ)) • qs.ket b

private def sgn {B : Type} [RegEncoding B] (q : ℕ) (b : B) : ℚ :=
  if RegEncoding.bit q b then -1 else 1

private theorem add {f g : qs.Basis → ℚ} (hf : HasPhase qs W f) (hg : HasPhase qs W g) :
    HasPhase qs W (fun b => f b + g b) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨u ;; v, Finset.union_subset hu hv, fun b => ?_⟩
  rw [LowerGateClass.evalL_seq, eu, LowerGateClass.evalL_smul, ev, smul_smul, ← Complex.exp_add]
  push_cast
  rw [mul_add]

/-- Set the two phases of a single borrowed bit, including the global phase. -/
private theorem pair {q : ℕ} (hq : q ∈ W) (x y : ℚ) :
    HasPhase qs W (fun b => if RegEncoding.bit q b then y else x) := by
  refine ⟨.Phase q (2 * y) ;; .X q ;; .Phase q (2 * x) ;; .X q, ?_, fun b => ?_⟩
  · simp [LowGate.ownedFoot, hq]
  · simp only [LowerGateClass.evalL_seq, evalL_Phase_ket', LowerGateClass.evalL_smul,
      evalL_X_flip, bit_flipB_self, flipB_flipB]
    cases e : RegEncoding.bit q b <;> simp [Angle.toReal] <;> ring_nf

/-- Conjugate a signed phase by CNOT to multiply its sign by the control sign. -/
private theorem signed {q t : ℕ} (hq : q ∈ W) (ht : t ∈ W) (hne : q ≠ t)
    {f : qs.Basis → ℚ} (he : ∀ b, f (flipB t b) = f b)
    (h : HasPhase qs W (fun b => sgn t b * f b)) :
    HasPhase qs W (fun b => sgn t b * (sgn q b * f b)) := by
  obtain ⟨u, hu, eu⟩ := h
  refine ⟨.CNOT q t ;; u ;; .CNOT q t, ?_, fun b => ?_⟩
  · have hc : (LowGate.CNOT q t).ownedFoot ⊆ W :=
      Finset.insert_subset_iff.mpr ⟨hq, Finset.singleton_subset_iff.mpr ht⟩
    exact Finset.union_subset hc (Finset.union_subset hu hc)
  · rw [LowerGateClass.evalL_seq, LowerGateClass.evalL_seq, evalL_CNOT_flip hne, eu,
      LowerGateClass.evalL_smul, evalL_CNOT_flip hne]
    cases eq : RegEncoding.bit q b <;> cases et : RegEncoding.bit t b <;>
      simp [sgn, eq, et, he, bit_flipB_ne hne, flipB_flipB]

private theorem split_turn {q : ℕ} {f : qs.Basis → ℚ} (hf : Depends (insert q S) f) :
    ∃ a d : qs.Basis → ℚ, Depends S a ∧ Depends S d ∧ ∀ b, f b = a b + sgn q b * d b := by
  let r (v : ℕ) (b : qs.Basis) := f (RegEncoding.writeNat (qubitReg q) v b)
  have hr (v : ℕ) : Depends S (r v) := by
    intro b b' hb
    apply hf
    intro p hp
    by_cases eq : p = q
    · subst p
      exact RegEncoding.bit_writeNat_in _ _ _ _ _ (by simp [qubitReg, Reg.singleton])
    · rw [bit_writeNat_qubitReg_ne eq, bit_writeNat_qubitReg_ne eq]
      exact hb p ((Finset.mem_insert.mp hp).resolve_left eq)
  refine ⟨fun b => (r 0 b + r 1 b) / 2, fun b => (r 0 b - r 1 b) / 2, ?_, ?_, ?_⟩
  · intro b b' hb
    dsimp only
    rw [hr 0 b b' hb, hr 1 b b' hb]
  · intro b b' hb
    dsimp only
    rw [hr 0 b b' hb, hr 1 b b' hb]
  · intro b
    dsimp only
    have same (v : ℕ) (hv : v < 2) (eq : v.testBit 0 = RegEncoding.bit q b) : r v b = f b := by
      apply hf
      intro p _
      by_cases e : p = q
      · subst p
        rw [bit_writeNat_qubitReg_self q v hv, eq]
      · exact bit_writeNat_qubitReg_ne e _ _
    cases e : RegEncoding.bit q b
    · rw [same 0 (by decide) (by rw [e]; rfl)]
      simp only [sgn, e, Bool.false_eq_true, ite_false]
      ring
    · rw [same 1 (by decide) (by rw [e]; rfl)]
      simp only [sgn, e, ite_true]
      ring

private theorem synth (hw : W.Nonempty) (sub : S ⊆ W) (f : qs.Basis → ℚ) (hf : Depends S f) :
    HasPhase qs W f ∧ ∀ t ∈ W, t ∉ S → HasPhase qs W (fun b => sgn t b * f b) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨q, hq⟩ := hw
    let c := f RegEncoding.zero
    have hc (b : qs.Basis) : f b = c := hf b RegEncoding.zero (by simp)
    constructor
    · have e : f = fun b => if RegEncoding.bit q b then c else c := by funext b; simp [hc b]
      rw [e]
      exact pair hq _ _
    · intro t ht _
      have e : (fun b => sgn t b * f b) = fun b => if RegEncoding.bit t b then -c else c := by
        funext b
        rw [hc b]
        cases h : RegEncoding.bit t b <;> simp [sgn, h]
      rw [e]
      exact pair ht _ _
  | @insert q S hq ih =>
    obtain ⟨a, d, ha, hd, e⟩ := split_turn hf
    obtain ⟨hqW, hs⟩ := Finset.insert_subset_iff.mp sub
    have A := ih hs a ha
    have D := ih hs d hd
    rw [show f = fun b => a b + sgn q b * d b from funext e]
    refine ⟨add A.1 (D.2 q hqW hq), ?_⟩
    intro t ht ho
    rw [Finset.mem_insert, not_or] at ho
    have he (b : qs.Basis) : d (flipB t b) = d b :=
      hd _ _ fun p hp => bit_flipB_ne (show p ≠ t from fun h => ho.2 (h ▸ hp)) b
    simp only [mul_add]
    exact add (A.2 t ht ho.2) (signed hqW ht (Ne.symm ho.1) he (D.2 t ht ho.2))

/-- Every rational phase on the advertised inputs admits a LowGate reference. -/
theorem oracle (hw : W.Nonempty) (f : qs.Basis → ℚ) (hf : Depends W f) : HasPhase qs W f :=
  (synth hw (Finset.Subset.refl W) f hf).1

end Shor.VE2.Native.D4
