import PhaseProduct.Physical.Scoped
import PhaseProduct.Physical.ScaledAdd

namespace PhaseProduct.Physical

variable {Q : Type} [DecidableEq Q]

/-- A data-transform occurrence owns its gates under its own borrowed authority.
Its clean entry is a separate obligation at the point where it is executed. -/
structure ArithmeticCall (e : Authority Q) where
  id : String
  grant : Grant Q
  layout : Layout Q
  binding : Binding e grant layout
  program : Circuit Q
  permitted : ∀ g ∈ program, Permitted (childAuthority e grant layout) g

/-- A ScaledAdd occurrence binds both ordered data views and the actual clean
carry to the child layout. Its contract is about the same emitted gates. -/
structure ArithmeticCall.ScaledAddView {e : Authority Q} (a : ArithmeticCall e)
    (carry : Q) (src dst : List Q) (coefficient : ℤ) : Prop where
  good : ScaledAdd.Good carry src dst
  data : ∀ q, a.layout q = .data ↔ q ∈ src ∨ q ∈ dst
  carryClean : a.layout carry = .clean
  semantics : ScaledAdd.Spec carry src dst coefficient a.program

/-- Each arithmetic borrow returns all non-data wires at its own boundary. -/
theorem ArithmeticCall.ScaledAddView.returned {e : Authority Q} {a : ArithmeticCall e}
    {c : Q} {src dst : List Q} {k : ℤ} (v : a.ScaledAddView c src dst k) (s : Bits Q)
    (q : Q) (hq : a.layout q ≠ .data) : (run a.program s).1 q = s q :=
  v.semantics.frame s q (fun hd => hq ((v.data q).mpr (Or.inr hd)))

theorem ArithmeticCall.ScaledAddView.modular {e : Authority Q} {a : ArithmeticCall e}
    {c : Q} {src dst : List Q} {k : ℤ} (v : a.ScaledAddView c src dst k) (s : Bits Q)
    (hs : Clean a.layout s) :
    ScaledAdd.value (run a.program s).1 dst =
      (ScaledAdd.value s dst + k * ScaledAdd.value s src) % (2 : ℤ)^dst.length :=
  v.semantics.modular s (hs c v.carryClean)

omit [DecidableEq Q] in
theorem ArithmeticCall.valid {e : Authority Q} (a : ArithmeticCall e) : Valid a.program :=
  fun g hg => (a.permitted g hg).1

omit [DecidableEq Q] in
private theorem gate_inv_permitted {e : Authority Q} {g : Gate Q}
    (h : Permitted e g) : Permitted e g.inv := by
  cases g <;> exact h

/-- The inverse occurrence re-binds the same explicit loan and uses the literal
adjoint. The caller must prove clean entry again at this later point. -/
def ArithmeticCall.adjoint {e : Authority Q} (a : ArithmeticCall e) (id : String) :
    ArithmeticCall e where
  id := id
  grant := a.grant
  layout := a.layout
  binding := a.binding
  program := inverse a.program
  permitted := by
    intro g hg
    simp only [inverse, List.mem_map, List.mem_reverse] at hg
    obtain ⟨u,hu,rfl⟩ := hg
    exact gate_inv_permitted (a.permitted u hu)

omit [DecidableEq Q] in
private theorem binding_permitted {e : Authority Q} {g : Grant Q} {l : Layout Q}
    (b : Binding e g l) {u : Gate Q} (h : Permitted (childAuthority e g l) u) :
    Permitted e u :=
  ⟨h.1, fun q hq => b.confined q (h.2.1 hq), fun q hq H => h.2.2 q hq (Or.inl H)⟩

/-- Three scoped occurrences. Arithmetic is a data transform. Only the middle
occurrence uses the restoring PhaseProduct interface from milestone 5. -/
structure CleanSandwich (e : Authority Q) where
  compute : ArithmeticCall e
  phaseId : String
  phaseGrant : Grant Q
  phaseLayout : Layout Q
  phaseBinding : Binding e phaseGrant phaseLayout
  phaseEffect : Logical phaseLayout → ℚ
  phaseChild : Certified (childAuthority e phaseGrant phaseLayout) phaseEffect
  uncompute : ArithmeticCall e
  uncompute_program : uncompute.program = inverse compute.program
  source : List Q
  destination : List Q
  coefficient : ℤ
  computeCarry : Q
  uncomputeCarry : Q
  forwardView : compute.ScaledAddView computeCarry source destination coefficient
  inverseView : uncompute.ScaledAddView uncomputeCarry source destination (-coefficient)

namespace CleanSandwich

variable {e : Authority Q} (a : CleanSandwich e)

def phaseCall : Trace Q := .call a.phaseId a.phaseGrant a.phaseLayout a.phaseEffect a.phaseChild.trace

def program : Circuit Q := a.compute.program ++ (a.phaseCall.program ++ a.uncompute.program)

def computed (s : Bits Q) : Bits Q := (run a.compute.program s).1

/-- Readiness follows the literal execution order, including nested phase calls
and the re-borrow by the inverse after the phase program finishes. -/
def Ready (s : Bits Q) : Prop :=
  Clean a.compute.layout s ∧ a.phaseCall.Ready (a.computed s) ∧
    Clean a.uncompute.layout (run a.phaseCall.program (a.computed s)).1

theorem ready_of (s : Bits Q) (hin : Clean a.compute.layout s)
    (hphase : Clean a.phaseLayout (a.computed s)) (hback : Clean a.uncompute.layout (a.computed s)) :
    a.Ready s := by
  refine ⟨hin, ⟨hphase, a.phaseChild.ready _ hphase⟩, ?_⟩
  change Clean a.uncompute.layout (run a.phaseChild.trace.program (a.computed s)).1
  rw [(a.phaseChild.correct _ hphase).1]
  exact hback

theorem permitted : ∀ g ∈ a.program, Permitted e g := by
  intro g hg
  rcases List.mem_append.mp hg with hf | hr
  · exact binding_permitted a.compute.binding (a.compute.permitted g hf)
  rcases List.mem_append.mp hr with hm | hb
  · exact Trace.permitted (t := a.phaseCall)
      ⟨a.phaseBinding, a.phaseChild.authorized, a.phaseChild.correct⟩ g hm
  · exact binding_permitted a.uncompute.binding (a.uncompute.permitted g hb)

theorem valid : Valid a.program := fun g hg => (a.permitted g hg).1

theorem supported : Supported a.program e.access := fun g hg => (a.permitted g hg).2.1

/-- The inverse cancels the full arithmetic phase and restores every wire.
The phase contract is invoked once, on the actual computed clean state. -/
theorem run_ready (s : Bits Q) (hr : a.Ready s) :
    (run a.program s).1 = s ∧
      unitPhase (run a.program s).2 = unitPhase (a.phaseEffect (toLogical a.phaseLayout (a.computed s))) := by
  obtain ⟨hstate,hangle⟩ := a.phaseChild.correct (a.computed s) hr.2.1.1
  have hi := run_inverse a.compute.valid s
  change run (inverse a.compute.program) (a.computed s) = _ at hi
  unfold program
  simp only [run_append, a.uncompute_program]
  change (run (inverse a.compute.program) (run a.phaseChild.trace.program (a.computed s)).1).1 = s ∧
    unitPhase ((run a.compute.program s).2 + ((run a.phaseChild.trace.program (a.computed s)).2 +
      (run (inverse a.compute.program) (run a.phaseChild.trace.program (a.computed s)).1).2)) = _
  rw [hstate, hi]
  refine ⟨rfl, ?_⟩
  trans unitPhase (run a.phaseChild.trace.program (a.computed s)).2
  · congr 1
    ring
  · exact hangle

/-- Exact rational exponents are also preserved when the phase child proves
the stronger rational contract on its clean code. -/
theorem run_exact (s : Bits Q) (hr : a.Ready s)
    (hex : Exact a.phaseChild.trace.program a.phaseLayout a.phaseEffect) :
    run a.program s = (s, a.phaseEffect (toLogical a.phaseLayout (a.computed s))) := by
  have hc := hex (a.computed s) hr.2.1.1
  have hi := run_inverse a.compute.valid s
  change run (inverse a.compute.program) (a.computed s) = _ at hi
  unfold program
  simp only [run_append, a.uncompute_program]
  change ((run (inverse a.compute.program) (run a.phaseChild.trace.program (a.computed s)).1).1,
    (run a.compute.program s).2 + ((run a.phaseChild.trace.program (a.computed s)).2 +
      (run (inverse a.compute.program) (run a.phaseChild.trace.program (a.computed s)).1).2)) = _
  rw [hc, hi]
  congr 1
  ring

/-- Input-independent scope data plus the two caller proofs needed for a
complete invocation: actual entry readiness and logical identification of the
computed phase, on every root-clean input. -/
structure Invocation (supply : RootSupply Q) (e : Authority Q) (f : Logical e.role → ℚ) where
  rootId : String
  admission : RootAdmission supply e
  body : CleanSandwich e
  ready : ∀ s, Clean e.role s → body.Ready s
  effect : ∀ s, Clean e.role s →
    body.phaseEffect (toLogical body.phaseLayout (body.computed s)) = f (toLogical e.role s)

variable {supply : RootSupply Q} {f : Logical e.role → ℚ}

theorem Invocation.correct (i : Invocation supply e f) : PhysicalExact i.body.program e.role f := by
  intro s hs
  obtain ⟨hstate,hphase⟩ := i.body.run_ready s (i.ready s hs)
  exact ⟨hstate, hphase.trans (congrArg unitPhase (i.effect s hs))⟩

theorem Invocation.support (i : Invocation supply e f) :
    Supported i.body.program ((supply.data ∪ supply.controls) ∪ (supply.grant.clean ∪ supply.grant.dirty)) :=
  fun g hg _q hq => i.admission.access (i.body.supported g hg hq)

theorem Invocation.reference {R : Type} (i : Invocation supply e f) (ψ : Payload e.role × R → ℂ) :
    evolve i.body.program i.body.valid (embed e.role ψ) = embed e.role (ideal e.role f ψ) :=
  i.correct.reference i.body.valid ψ

end CleanSandwich
end PhaseProduct.Physical
