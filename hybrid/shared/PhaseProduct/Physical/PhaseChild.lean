import PhaseProduct.Physical.Compositional
import PhaseProduct.Physical.GridSlot

namespace PhaseProduct.Physical

variable {Q : Type} [DecidableEq Q]

/-- A supplied restoring occurrence, bound to the caller, its ordered slot view and its
literal circuit. Every nested call remains present in the certified trace. -/
structure PhaseChild (e : Authority Q) (id : String) (g : Grant Q) (l : Layout Q)
    (sl : Slot) (view : GridView (childAuthority e g l) sl) (literal : Circuit Q) where
  binding : Binding e g l
  offer : StrictOffer e g l
  trace : Trace Q
  alignment : trace.program = literal
  authorized : trace.Authorized (childAuthority e g l)
  loans : trace.StrictLoans (childAuthority e g l)
  ready : ∀ s, Clean l s → trace.Ready s
  exactLiteral : Exact literal l (fun u => spec sl (view.input u))

namespace PhaseChild

variable {e : Authority Q} {id : String} {g : Grant Q} {l : Layout Q}
    {sl : Slot} {v : GridView (childAuthority e g l) sl} {p : Circuit Q}

def certified (a : PhaseChild e id g l sl v p) :
    Certified (childAuthority e g l) (fun u => spec sl (v.input u)) :=
  ⟨a.trace, a.authorized, a.ready, (a.alignment.symm ▸ a.exactLiteral).physical⟩

def mixed (a : PhaseChild e id g l sl v p) : MixedTrace e :=
  MixedTrace.phase id g l a.binding _ a.certified

theorem strictLoans (a : PhaseChild e id g l sl v p) :
    a.mixed.body.StrictLoans none := ⟨a.offer, a.loans⟩

/-- The parent supplies clean entry at this particular reached state. -/
theorem step (a : PhaseChild e id g l sl v p) (s : Bits Q) (hs : Clean l s) :
    Compositional.Step a.mixed s s (spec sl (v.input (toLogical l s))) := by
  refine ⟨⟨hs, a.ready s hs⟩, ?_⟩
  change run a.trace.program s = _
  rw [a.alignment]
  exact a.exactLiteral s hs

#print axioms strictLoans
#print axioms step
end PhaseChild
end PhaseProduct.Physical
