import ForShor.Extensions.VE2.ForwardLayout
import ForShor.Extensions.VE2.ForwardRun

open Shor

namespace Shor.VE2.Native.Forward

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- Actual incoming branches: run prep, the first `i` complete measured
windows including readout, and this window's work and address preparation. -/
noncomputable def start (R : RunLayout) (i : ℕ) (Ψ : MState qs) : MState qs :=
  (R.window i).pre.toX.eval ((((List.range i).map (fun j => (R.window j).toX)).foldr
    MLowGateX.seq (.unitary LowGate.id)).eval (R.prepP.toX.eval Ψ))

/-- The prefix includes the real site operators and the actual record updates. -/
noncomputable def before (R : RunLayout) (i c : ℕ) (Φ : MState qs) (j : ℕ) : MState qs :=
  ((R.comps i c).take j).foldl (fun state comp => comp.toX.eval state) Φ

/-- Entry obligations only. No intermediate AND predicate or assertion about
an individual compute is a hypothesis. The first two QFTs share one lease. -/
structure Entries (R : RunLayout) (i c : ℕ) (Φ : MState qs) : Prop where
  select : Clean (R.hp.qubits.take (c - R.k - 1)).toFinset Φ
  first : Clean (R.hp.qubits.take (R.p - 2)).toFinset (before R i c Φ 2)
  second : Clean (R.hp.qubits.take (R.p - 2)).toFinset (before R i c Φ 5)
  third : Clean (R.hp.qubits.take (R.p - 2)).toFinset (before R i c Φ 8)
  arith : Clean (R.flag :: R.hp.qubits.take (2*R.n+1)).toFinset (before R i c Φ 6)
  signed : Clean (R.hp.qubits.take 8270).toFinset (before R i c Φ 7)
  bank : Clean (R.hp.qubits.take (16382 + (c-14))).toFinset (before R i c Φ 10)

structure Leases (R : RunLayout) (i c : ℕ) (Φ : MState qs) : Prop extends Entries R i c Φ where
  arithSupport : ∃ k : ℕ, ∀ r : Record, r.length ≠ k → before R i c Φ 6 r = 0
  flagSlot : ∀ r : Record, r.length ≠ R.oFlag i → before R i c Φ 7 r = 0

theorem Rule.returns {A B : List ℕ} {p : NProg} (h : Rule A B p) {Ψ : MState qs}
    (hc : Clean A.toFinset Ψ) : Clean B.toFinset (p.toX.eval Ψ) := by
  obtain ⟨hp, hb⟩ := h _ (fun _ hx => List.mem_toFinset.mpr hx)
  exact fun _ ht => (sound _ hp hc).2 _ (hb _ (List.mem_toFinset.mp ht))

private theorem across_idx {l : List NComp} {Φ : MState qs}
    (h : ∀ j u, l[j]? = some u → component u
      ((l.take j).foldl (fun state comp => comp.toX.eval state) Φ)) : Across NComp.toX component l Φ := by
  induction l generalizing Φ with
  | nil => trivial
  | cons u l ih =>
    refine ⟨h 0 u rfl, ih ?_⟩
    intro j v hj
    exact h (j+1) v hj

variable [GateSemanticsFacts qs]

theorem all_calls {R : RunLayout} {i c : ℕ} {Φ : MState qs} (spec : NativeU4Spec qs)
    (h : R.Shape) (hc : c = 27 ∨ c = 26) (e : Leases R i c Φ) :
    Across NComp.toX component (R.comps i c) Φ := by
  have work := qftP h R.workQ (Or.inr rfl)
  have data := qftP h R.dcQ (Or.inl rfl)
  obtain ⟨k,hk⟩ := e.arithSupport
  apply across_idx
  intro j u hu
  change component u (before R i c Φ j)
  have hj := (List.getElem?_eq_some_iff.mp hu).1
  change j < 11 at hj
  interval_cases j <;> simp [RunLayout.comps] at hu <;> subst u
  · exact lookupP h i c hc e.select
  · trivial
  · exact work.2.ok e.first
  · exact data.1.ok (work.2.returns e.first)
  · trivial
  · exact data.2.ok e.second
  · exact u3P h hk e.arith
  · exact u4P spec h i e.flagSlot e.signed
  · exact work.1.ok e.third
  · trivial
  · exact eraseP h i c hc e.bank

/-- Selected31's actual native AND computes, conditional on the Q1e body law
and the clean component entries and record routing of the measured execution. -/
theorem certified {R : RunLayout} (h : R.Shape) (spec : NativeU4Spec qs) (Ψ : MState qs)
    (entries : ∀ i < R.sched.length, Leases R i (R.sched.getD i 0) (start R i Ψ)) :
    run R.run Ψ := by
  apply (run_iff R Ψ).mpr
  intro i hi
  apply all_calls spec h _ (entries i hi)
  rw [h.sched] at hi ⊢
  exact sched31_mem i hi

end Shor.VE2.Native.Forward

#check @Shor.VE2.Native.Forward.certified
#print axioms Shor.VE2.Native.Forward.all_calls
#print axioms Shor.VE2.Native.Forward.certified
