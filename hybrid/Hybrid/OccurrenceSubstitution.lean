import Hybrid.SplitTransfer
import Hybrid.PhysicalTransport

namespace Hybrid
open Shor ArithmeticAQFT

/-- Equality on the full ambient state, including all spectator identities. -/
def Same (a b : LowGate) : Prop := ∀ ψ : Model.State, evalLowCLM a ψ = evalLowCLM b ψ

namespace Same

theorem of_basis {a b : LowGate}
    (h : ∀ x : Model.ModelBasis, evalLowCLM a (Model.ket x) = evalLowCLM b (Model.ket x)) : Same a b := by
  have hh : (evalLowCLM a).toLinearMap = (evalLowCLM b).toLinearMap := Model.lift_ext h
  intro ψ
  exact congrArg (fun f : Model.State →ₗ[ℂ] Model.State => f ψ) hh

theorem seq {a b c d : LowGate} (h : Same a b) (k : Same c d) : Same (a ;; c) (b ;; d) := by
  intro ψ
  change evalLowCLM c (evalLowCLM a ψ) = evalLowCLM d (evalLowCLM b ψ)
  rw [h,k]

theorem adj {a b : LowGate} (h : Same a b) : Same a.adj b.adj := by
  intro ψ
  calc
    evalLowCLM a.adj ψ = evalLowCLM a.adj (evalLowCLM b (evalLowCLM b.adj ψ)) := by rw [evalLow_adj_right]
    _ = evalLowCLM a.adj (evalLowCLM a (evalLowCLM b.adj ψ)) := by rw [h]
    _ = evalLowCLM b.adj ψ := evalLow_adj_left _ _
end Same

theorem middle_same (m n : Middle) (hm : MiddleExact Model.qs (fun _ => True) m)
    (hn : MiddleExact Model.qs (fun _ => True) n) (x z : Reg) (h : Shor.Disjoint x z) (θ : Angle) :
    Same (m x z θ) (n x z θ) := by
  apply Same.of_basis
  intro b
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) =
    LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b)
  rw [hm x z h θ b trivial,hn x z h θ b trivial]

theorem ct_same (m n : Middle) (hm : MiddleExact Model.qs (fun _ => True) m)
    (hn : MiddleExact Model.qs (fun _ => True) n) (a : ℤ) (ha : Odd a) (r : Reg) :
    Same (scaledCT m a r) (scaledCT n a r) := by
  apply Same.of_basis
  intro b
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) =
    LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b)
  rw [scaledCT_basis Model.qs m (fun _ => True) hm a ha r (by intro r hr n b hn hb; trivial) b trivial,
      scaledCT_basis Model.qs n (fun _ => True) hn a ha r (by intro r hr n b hn hb; trivial) b trivial]

/-- Each transform occurrence and each arithmetic product has its own resolver.
The actual reverse accumulator transform is the matched emitted adjoint. -/
structure TransferChoices where
  accumulator : Middle
  scaledLow : Middle
  ordinaryLow : Middle
  first : Middle
  second : Middle
  high : Middle

def TransferChoices.Exact (p : TransferChoices) : Prop :=
  MiddleExact Model.qs (fun _ => True) p.accumulator ∧
  MiddleExact Model.qs (fun _ => True) p.scaledLow ∧
  MiddleExact Model.qs (fun _ => True) p.ordinaryLow ∧
  MiddleExact Model.qs (fun _ => True) p.first ∧
  MiddleExact Model.qs (fun _ => True) p.second ∧
  MiddleExact Model.qs (fun _ => True) p.high

def TransferChoices.circuit (p : TransferChoices) (a : ℤ) (x high z : Reg) : LowGate :=
  let F := scaledCT p.accumulator 1 z
  let input := if regSize high = 0 then p.first x z (2*(a:ℚ)/(ASize x*ASize z))
    else p.high high z (2*(a:ℚ)/ASize z) ;; p.first x z (2*(a:ℚ)/(ASize x*ASize z))
  splitActions F input
    (scaledCT p.scaledLow a x ;; (scaledCT p.ordinaryLow 1 x).adj)
    (p.second x z (-2/(ASize x*ASize z)))

theorem TransferChoices.same_reference (p : TransferChoices) (hp : p.Exact)
    (m : Middle) (hm : MiddleExact Model.qs (fun _ => True) m)
    (a : ℤ) (ha : Odd a) (x high z : Reg) (hx : Shor.Disjoint x z) (hh : Shor.Disjoint high z) :
    Same (p.circuit a x high z) (splitTransferWithHigh m a x high z) := by
  have hf := ct_same p.accumulator m hp.1 hm 1 (by decide) z
  have hi := middle_same p.first m hp.2.2.2.1 hm x z hx (2*(a:ℚ)/(ASize x*ASize z))
  have hl := (ct_same p.scaledLow m hp.2.1 hm a ha x).seq
    (ct_same p.ordinaryLow m hp.2.2.1 hm 1 (by decide) x).adj
  have hs := middle_same p.second m hp.2.2.2.2.1 hm x z hx (-2/(ASize x*ASize z))
  have hhigh := middle_same p.high m hp.2.2.2.2.2 hm high z hh (2*(a:ℚ)/ASize z)
  unfold circuit splitTransferWithHigh
  split
  · simpa only [splitTransfer,splitActions,fourierMul] using hf.seq (hi.seq (hl.seq (hs.seq hf.adj)))
  · simpa only [splitTransferRegion,splitActions,fourierMul] using hf.seq ((hhigh.seq hi).seq (hl.seq (hs.seq hf.adj)))

#print axioms Same.of_basis
#print axioms Same.adj
#print axioms ct_same
#print axioms TransferChoices.same_reference
end Hybrid
