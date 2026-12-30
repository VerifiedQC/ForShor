import ForShor.Lowering.Construct.Lookup

/-!
# Statement layer for the table-lookup construction

The target of `Construct/Lookup.lean` that is not proved there, as a `Prop` with no `sorry` and
no axiom.

* `measuredAgreesStmt` — the measured form (`loadXOps`, Gidney's measured AND uncompute,
  arXiv:1709.06648) leaves every branch in the state the coherent lookup produces, with the
  uniform Born weight of its measurements. This is the deferred-measurement statement for the
  `condOnLast` fragment of `Shor.VE2.MLowGateX`.
-/

namespace ForShor.Lowering.Construct.Lookup

open Shor Shor.AF.Quotient Shor.VE2 ForShor.Lowering.Tree ForShor.Lowering.Construct
open ForShor.Lowering.Construct.X

/-- **Claim 1 — the measured lookup is the coherent one on every branch.** Every leaf of the
channel run of `loadXOps` from a basis ket with clean AND ancillas carries the state the
coherent lookup produces, scaled by the Born factor of its measurements (one factor of a half
in probability per measured AND uncompute). -/
def measuredAgreesStmt : Prop :=
  ∀ {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
    (addr anc tgt : List ℕ) (T : ℕ → ℕ), LoadWiring addr anc tgt →
    ∀ β : qs.Basis, (∀ q ∈ anc, RegEncoding.bit q β = false) →
      ∀ l ∈ evalChX (qs := qs) (loadXOps addr anc tgt T) [⟨1, [], qs.ket β⟩],
        ∃ z : ℂ,
          l.st = z • LowerGateClass.evalL (toLow (loadOps addr anc tgt T)) (qs.ket β) ∧
          ‖z‖ ^ 2 = (1 / 2 : ℝ) ^ measCount (loadXOps addr anc tgt T)

end ForShor.Lowering.Construct.Lookup
