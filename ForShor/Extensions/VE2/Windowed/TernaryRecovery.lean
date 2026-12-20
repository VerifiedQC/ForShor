import ForShor.Extensions.VE2.Windowed.TernaryTerm

open Shor Shor.W1 Shor.VE2
namespace Shor.VE2.Native.Ternary
open PTPMultiply GeneralLeaf GeneralLeaf.Rec56.Dynamic.Lease Installed
open W1.F0 Shor.Reference W1.RunENV RunLayout LayoutNV M1 Words Compose

variable (p : Parts) {R : RunLayout} {S : ℕ → Setup (referencePrecision ℓe)} {i : ℕ} (f : Bool)

theorem cut (hw : R.FixedHardware) (hm : R.MatchWindow i (S i))
    (c : ∀ r, Context p R S i f r) :
    CutTerms (full p R S i f) (site R i f) (input R i f) := by
  intro r
  let x := input R i f r
  let out := LowerGateClass.evalL (qs := Model.qs) (site R i f) x
  refine ⟨1, fun _ => 1, fun _ => x, fun _ => out, Nat.zero_lt_one, ?_, ?_, ?_⟩
  · intro _ _
    let ctx := c r
    have h := measuredAction_linear ctx.pos ctx.a (fun j => Model.qs.ket (ctx.basis j))
      (fun j => target R S i f (ctx.basis j))
      (fun j hj => term p f hw hm (ctx.basis j) (ctx.clean j hj) (ctx.act j hj))
    rw [← ctx.expand] at h
    exact (measuredAction_append h ctx.leave).1
  · simp only [Finset.range_one, Finset.sum_singleton, one_smul, x]
  · simp only [Finset.range_one, Finset.sum_singleton, one_smul, out, x]

#print axioms cut

theorem ledger :
    let q := mul p R S i f
    let m := mid p R S i f
    let t := p.siblings i f
    let u := full p R S i f
    let old := R.allQubits ++ Low.reserved (S i) (p.extras i)
    u.tcost = q.tcost + m.tcost + (NProg.adj q).tcost + t.tcost ∧
    u.numMeas = q.numMeas + m.numMeas + (NProg.adj q).numMeas + t.numMeas ∧
    (old ++ (Low.paid (addr p R S i)).qubits).toFinset.card = old.toFinset.card + 1962 := by
  dsimp only [full, block]
  refine ⟨?_, ?_, (Low.allocation (p.extras i) R (S i)).2.2.1⟩
  · rw [NProg.tcost_append, NProg.tcost_append, NProg.tcost_append]
  · rw [NProg.numMeas_append, NProg.numMeas_append, NProg.numMeas_append]

#print axioms ledger

theorem recovery {ws : List ℕ} (fit : FitsWindows ws) (eligible : CertifiedCount ws.length)
    (syn : Words.WordAccuracy Model.qs) (inputs : RunInputs ws S R)
    (outer : ∀ j < R.sched.length, ∀ g r, Context p R S j g r)
    (legs : ∀ j < R.sched.length, ∀ r, Context56 (parts56 p R S) R S j r) :
    Recovery56Result ws S R (parts56 p R S) := by
  refine recovery56_of_sites (parts56 p R S) fit eligible syn inputs ?_ legs ?_
  · intro j hj
    exact cut p false inputs.hw (inputs.inst.linked.window j hj) (outer j hj false)
  · intro j hj
    exact cut p true inputs.hw (inputs.inst.linked.window j hj) (outer j hj true)

#print axioms recovery

end Shor.VE2.Native.Ternary
