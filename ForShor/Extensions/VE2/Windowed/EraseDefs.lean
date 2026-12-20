import ForShor.Extensions.VE2.SparseJoin

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open Borrowed Leaf NativeBody BasisTrace
open scoped Classical
noncomputable section

/-- With H.prog = Q ++ G, only the final adjoint of Q is replaced. -/
def eraseProgram (w A : ℕ) (H : Wired.Heap) (G U : NProg) : NProg :=
  H.prog ++ body w A H ++ NProg.adj G ++ U

/-- Both gate conditions and every measured branch, priced on the actual word. -/
def MeasuredAction (p : NProg) (φ χ : Model.qs.State) : Prop :=
  p.Pure ∧ AndOK p φ ∧ Forward.CohOK p φ ∧
    LowerGateClass.evalL (qs := Model.qs) p.coh φ = χ ∧
    ∀ (pre : Record) (c : ℂ),
      let Ψ : MState Model.qs := fun r => if r = pre then c • φ else 0
      Forward.OK p Ψ ∧ ∀ r : Record, p.toX.eval Ψ r =
        if r.length = pre.length + p.numMeas ∧ r.take pre.length = pre then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ p.numMeas • (c • χ)
        else 0

/-- The leaf contract at precision 32 with an explicit physical program. -/
def MeasuredOn (τ : ℚ) (w wz A : ℕ) (H : Wired.Heap) (p : NProg) : Prop :=
  ∀ (b : Model.qs.Basis) (x z : ℕ → Bool), Live w wz H x z b →
    let target := Borrowed.word 33 (leafTurn τ w wz A 32 x z)
    let φ := Grad.gradState (qs := Model.qs) (cat w H) b
    MeasuredAction p φ (Grad.kick 33 target • φ)

end
end Shor.VE2.Native.GeneralLeaf
