import ForShor.Lowering.Construct.LoadFreeMeasured

/-!
# Statement layer of the measured load-free site

Definitions and `Prop`s only: no proof, no `sorry`, no axiom. `Construct/LoadFreeMeasured.lean`
builds the measured site (`measuredSite`) and proves, by hand, its exact counts: no Toffoli, one
measurement per AND, the rotation multiset, the T law `4 * siteAnds + 1 + [siteTop odd]`, the walks
and the validator obligation. What it does not prove is the semantics of the measurement
branches, which is the target below (Gidney, arXiv:1709.06648, Fig. 3).
-/

namespace ForShor.Lowering.Construct.LoadFreeMeasured

open Shor Shor.VE2 ForShor.Lowering.Tree ForShor.Lowering.Construct.X
open ForShor.Lowering.Construct.LoadFree

/-- The wires of a site are pairwise distinct: the site wire `q`, the catalyst wires `g i` for
`i < W - 3`, and the carries `c i` for `1 ≤ i ≤ W - 3`. -/
def SiteWiring (W : ℕ) (g c : ℕ → ℕ) (q : ℕ) : Prop :=
  (∀ i, i < W - 3 → g i ≠ q) ∧ (∀ i, 1 ≤ i → i ≤ W - 3 → c i ≠ q) ∧
  (∀ i j, i < W - 3 → j < W - 3 → g i = g j → i = j) ∧
  (∀ i j, 1 ≤ i → i ≤ W - 3 → 1 ≤ j → j ≤ W - 3 → c i = c j → i = j) ∧
  (∀ i j, i < W - 3 → 1 ≤ j → j ≤ W - 3 → g i ≠ c j)

/-- **The measured site is the coherent site, branch by branch.** From a basis ket whose carries
are clean, every leaf of the channel run of `measuredSite` carries the state the coherent site
`Kick.lower W (Kick.siteKickOps …)` produces, scaled by the Born factor of its measurements: one
factor of a half in probability per measured AND uncompute. Both outcomes of each measurement
occur, and the `condOnLast` `CZ` repairs the `1` branch, which is what makes the uncompute free
of T. The carries are the circuit's own clean ancillas (the caller's carry window zeroes them),
and the four-T AND is a Toffoli only onto a clean target, so the hypothesis is load bearing. -/
def MeasuredSiteAgreesStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] : Prop :=
  ∀ (K W : ℕ) (g c : ℕ → ℕ) (q : ℕ), 4 ≤ W → SiteWiring W g c q →
    ∀ β : qs.Basis, (∀ i, 1 ≤ i → i ≤ W - 3 → RegEncoding.bit (c i) β = false) →
      ∀ l ∈ evalChX (qs := qs) (measuredSite K W g c q) [⟨1, [], qs.ket β⟩],
        ∃ z : ℂ,
          l.st = z • LowerGateClass.evalL (Shor.AF.Kick.lower W (Shor.AF.Kick.siteKickOps q K W g c))
            (qs.ket β) ∧
          ‖z‖ ^ 2 = (1 / 2 : ℝ) ^ siteAnds K W

end ForShor.Lowering.Construct.LoadFreeMeasured
