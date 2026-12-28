import ForShor.Lowering.Construct.Lookup

/-!
# Statement layer for the table-lookup construction

The two targets of `Construct/Lookup.lean` that are not proved there. Each is a `Prop`, with
no `sorry` and no axiom: the measured form's agreement with the coherent lookup on every
record, and the measured unlookup with its phase fixup.

* `measuredAgreesStmt` — the measured form (`loadXOps`, Gidney's measured AND uncompute,
  arXiv:1709.06648) leaves every branch in the state the coherent lookup produces, with the
  uniform Born weight of its measurements. This is the deferred-measurement statement for the
  `condOnLast` fragment of `Shor.VE2.MLowGateX`.
* `measuredUnlookupStmt` — the `MeasuredGeneralSplit` unlookup: an X-basis measurement of the
  payload register followed by a record-controlled Clifford phase fixup over a half-width
  address, which returns the register to its entry state on every branch, at
  `2 ^ (a / 2) - 1` ANDs (the Rust's measured-unlookup row) and `|tgt|` measurements.
  Its fixup reads the WHOLE record, not only the last outcome, so it is NOT in the
  `condOnLast` shape of `Construct/MeasuredX.lean`: it is stated here over a general `ffLow`,
  and admitting it needs either a shape extension or a separate owner ruling.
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

/-- **Claim 2 — the measured (`MeasuredGeneralSplit`) unlookup.** There is a construction over
the extended language that erases the loaded payload register with an X-basis measurement and
a record-controlled Clifford phase fixup: `2 ^ (a / 2) - 1` ANDs, `|tgt|` measurements, every
rotation a `Z` (angle `1`) or none, and on every branch the register is back in its entry
state. -/
def measuredUnlookupStmt : Prop :=
  ∀ (nm : NegationMethod) (addr anc tgt : List ℕ) (T : ℕ → ℕ), LoadWiring addr anc tgt →
    addr ≠ [] → addr.length ≤ anc.length + 1 →
    ∃ g : MLowGateX,
      toffoliCountX nm g = 2 ^ (addr.length / 2) - 1 ∧
      measCount g = tgt.length ∧
      (∀ a ∈ rotationAnglesX g, a = (0 : ℚ) ∨ a = 1) ∧
      ∀ {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
        (β : qs.Basis), (∀ q ∈ anc, RegEncoding.bit q β = false) →
        (∀ q ∈ tgt, RegEncoding.bit q β = false) →
        ∀ l ∈ evalChX (qs := qs) (.seq (loadXOps addr anc tgt T) g) [⟨1, [], qs.ket β⟩],
          ∃ z : ℂ, l.st = z • qs.ket β

end ForShor.Lowering.Construct.Lookup
