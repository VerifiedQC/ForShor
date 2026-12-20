import ForShor.Extensions.VE2.WireFinish

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Wired

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs]

private theorem Good.pair_run {n m s : ℕ} {p : NProg} {x y : qs.Basis}
    (g : Good qs n m p s x y) :
    let pair : NProg := p ++ NProg.adj p
    pair.Pure ∧ pair.numMeas = s ∧ EncodeY.Runs qs pair x x := by
  intro pair
  have count : pair.numMeas = p.numMeas + (NProg.adj p).numMeas :=
    NProg.numMeas_append p (NProg.adj p)
  rw [g.meas, g.erase, Nat.zero_add] at count
  exact ⟨pure_append g.pure (pure_adj g.pure), count,
    g.run.append (EncodeY.inverse_runs qs g.cl g.run)⟩

variable [MeasureClass qs]

theorem pair_on_span (p : NProg) (n m s : ℕ)
    (hg : ∀ x : qs.Basis, Clean n x → ∃ y, Good qs n m p s x y) :
    let pair : NProg := p ++ NProg.adj p
    pair.Pure ∧ pair.numMeas = s ∧
      ∀ φ : qs.State, CleanClosure (Clean n) φ →
        LowerGateClass.evalL pair.coh φ = φ ∧ AndOK pair φ ∧ Forward.CohOK pair φ := by
  intro pair
  have onKet (x : qs.Basis) (hx : Clean n x) :
      pair.Pure ∧ pair.numMeas = s ∧ EncodeY.Runs qs pair x x := by
    obtain ⟨y, g⟩ := hg x hx
    exact g.pair_run
  have run (x : qs.Basis) (hx : Clean n x) := (onKet x hx).2.2
  -- A legal generator supplies the wire inequalities even for the zero vector.
  obtain ⟨hp, count, seed⟩ := onKet RegEncoding.zero (fun q _ => RegEncoding.bit_zero q)
  refine ⟨hp, count, ?_⟩
  intro φ h
  refine ⟨?_, andOK_of_cc pair (P := Clean n) (fun x hx => (run x hx).adjoints)
    (andOK_zero_of pair seed.adjoints) h,
    Forward.coh_of_cc pair (P := Clean n) (Forward.coh_zero pair seed.computes)
      (fun x hx => (run x hx).computes) h⟩
  induction h with
  | zero => rw [MGate.lowGate_evalL_zero_state]
  | ket x hx => exact (run x hx).ket
  | add _ _ ih₁ ih₂ => rw [LowerGateClass.evalL_add, ih₁, ih₂]
  | smul a _ ih => rw [LowerGateClass.evalL_smul, ih]

/-- WireSpan: coherent restoration and both AND obligations on the entire clean span. -/
theorem wired60_span :
    let p := (compileHeap (fun j => 76-j) Leaf.rec60.τ 77 117 77).prog
    let pair : NProg := p ++ NProg.adj p
    pair.Pure ∧ pair.numMeas = 2908 ∧
      ∀ φ : qs.State, CleanClosure (Clean 77) φ →
        LowerGateClass.evalL pair.coh φ = φ ∧ AndOK pair φ ∧ Forward.CohOK pair φ := by
  let d := compileHeap (fun j => 76-j) Leaf.rec60.τ 77 117 77
  refine pair_on_span (qs := qs) d.prog 77 d.next 2908 ?_
  intro x hx
  obtain ⟨y, good, _⟩ := wired60 (qs := qs) x hx
  exact ⟨y, good⟩

/-- WireSpan: each old record keeps its own branch on every outcome extension. -/
theorem wired60_span_measured (k : ℕ) (Ψ : MState qs)
    (hs : ∀ r : Record, r.length ≠ k → Ψ r = 0)
    (hc : ∀ r : Record, CleanClosure (Clean 77) (Ψ r)) :
    let p := (compileHeap (fun j => 76-j) Leaf.rec60.τ 77 117 77).prog
    let pair : NProg := p ++ NProg.adj p
    pair.numMeas = 2908 ∧ Forward.OK pair Ψ ∧
      (∀ r z : Record, r.length = k → z.length = 2908 →
        pair.toX.eval Ψ (r ++ z) = ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2908 • Ψ r) ∧
      (∀ u : Record, u.length ≠ k + 2908 → pair.toX.eval Ψ u = 0) := by
  intro p pair
  obtain ⟨hp, count, span⟩ := wired60_span (qs := qs)
  have onRecord (r : Record) := span (Ψ r) (hc r)
  have ha : ∀ r, AndOK pair (Ψ r) := fun r => (onRecord r).2.1
  have hf : ∀ r, Forward.CohOK pair (Ψ r) := fun r => (onRecord r).2.2
  have legal := Forward.of_pure pair hp (k := k) (Ψ := Ψ) hs ha hf
  obtain ⟨branch, offLength⟩ := pureAnd (qs := qs) pair hp k Ψ hs ha
  change pair.numMeas = 2908 at count
  rw [count] at branch offLength
  refine ⟨count, legal, ?_, offLength⟩
  intro r z hr hz
  rw [branch r z hr hz, (onRecord r).1]

end Shor.VE2.Native.Wired
