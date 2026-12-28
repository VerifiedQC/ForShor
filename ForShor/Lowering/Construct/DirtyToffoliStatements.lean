import ForShor.Lowering.Construct.DirtyToffoli

/-!
# Statement layer: the measured four-T dirty-target Toffoli

`DirtyToffoli.lean` proves, by hand and at every `LowerGateClass`, the exact construction of the
ancilla-free seven-T Toffoli, of the four-T logical AND and of the coherent eight-T clean-helper
Toffoli, together with the exact costs of all three and of the measured four-T form.

What is left is the **exact construction of the measured form** (`clean_helper_4t`): the claim
that computing the AND, copying it onto the dirty target, and uncomputing the AND by
measurement with the `condOnLast` Clifford correction is the Toffoli on every record branch.
That claim needs the channel layer's measurement algebra (`MeasureClass.measProj`,
`measureResetBranchL`), not just the ket laws, so it is stated here and proved by its own run.

The statement is exact, not an estimate: each of the two outcome branches carries weight `1` and
the state `2^{-1/2} · |Toffoli(b)⟩`, with the helper returned to `|0⟩` (the helper's bit of
`toffoliBasis c₁ c₂ t b` is the helper's bit of `b`, which the hypothesis pins to `false`).
-/

namespace ForShor.Lowering.Construct.DirtyToffoli

open Shor Shor.VE2 ForShor.Lowering.Tree ForShor.Lowering.Construct.X

/-- **The exact construction of the measured four-T dirty-target Toffoli.** On a helper known to
be `|0⟩`, the measured form's channel sends the one-leaf branch at `|b⟩` to exactly two leaves,
with records `[false]` and `[true]`, each of weight `1` and state `2^{-1/2} · |Toffoli(b)⟩`: the
measurement outcome is unbiased, the `condOnLast` correction removes the outcome-dependent sign,
and the helper is returned to `|0⟩`. -/
def measuredConstructionStmt : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
    (r : ExtReg) (c₁ c₂ t h : ℕ),
    c₁ ≠ c₂ → c₁ ≠ t → c₂ ≠ t → c₁ ≠ h → c₂ ≠ h → h ≠ t →
    ∀ b : qs.Basis, RegEncoding.bit h b = false →
      evalChX (measured r c₁ c₂ t h) [⟨1, [], qs.ket b⟩]
        = [⟨1, [false], ((1 / Real.sqrt (2 : ℝ) : ℂ)) • qs.ket (toffoliBasis c₁ c₂ t b)⟩,
           ⟨1, [true], ((1 / Real.sqrt (2 : ℝ) : ℂ)) • qs.ket (toffoliBasis c₁ c₂ t b)⟩]

/-- **The correction is necessary** (the negative control): without the `condOnLast` Clifford
correction the two branches differ, so the measured form without it is not a Toffoli. -/
def measuredNeedsCorrectionStmt : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs],
    ∃ (r : ExtReg) (c₁ c₂ t h : ℕ) (b : qs.Basis),
      RegEncoding.bit h b = false ∧
      evalChX
          (.seq (.unitary (LowGate.zeroExtend r 1))
            (.seq (.unitary (andCompute c₁ c₂ h))
              (.seq (.unitary (gseq (copyGates t h)))
                (.seq (.measureReset h) (.unitary (LowGate.zeroDealloc r 1))))))
          [⟨1, [], qs.ket b⟩]
        ≠ [⟨1, [false], ((1 / Real.sqrt (2 : ℝ) : ℂ)) • qs.ket (toffoliBasis c₁ c₂ t b)⟩,
           ⟨1, [true], ((1 / Real.sqrt (2 : ℝ) : ℂ)) • qs.ket (toffoliBasis c₁ c₂ t b)⟩]

end ForShor.Lowering.Construct.DirtyToffoli
