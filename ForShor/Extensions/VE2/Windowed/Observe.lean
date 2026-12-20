import ForShor.Extensions.VE2.Windowed.EraseDefs

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open scoped Classical
noncomputable section

/-- A public test sees the branch state but has no private record argument. -/
def MassObservation (F : Model.qs.State → ℝ) : Prop :=
  ∀ (a : ℂ) (v : Model.qs.State), F (a • v) = ‖a‖ ^ 2 * F v

def prefixInput (h : Record) (c : ℂ) (φ : Model.qs.State) : MState Model.qs :=
  fun r => if r = h then c • φ else 0

def suffixRecords (h : Record) (n : ℕ) : Finset Record :=
  Finset.univ.image (fun u : Fin n → Bool => h ++ List.ofFn u)

/-- Sum observed masses after evaluating each branch separately. -/
def publicMass (F : Model.qs.State → ℝ) (p : NProg) (Ψ : MState Model.qs) : ℝ :=
  ∑' r : Record, F (p.toX.eval Ψ r)

end
end Shor.VE2.Native.GeneralLeaf
