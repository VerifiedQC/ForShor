import PhaseProduct.Physical.MixedTrace

namespace PhaseProduct.Physical.Compositional.LoanExample

/-- A wire held by the immediate caller as delegated clean workspace. -/
def authority : Authority Unit where
  role := fun _ => .clean
  origin := fun _ => .callerClean
  locked := ∅
  delegate := Set.univ

def grant : Grant Unit := ⟨Set.univ,∅,Set.univ⟩

theorem binding : Binding authority grant authority.role := by
  constructor <;> simp [authority,grant,Grant.WellFormed,Authority.mayLend,Authority.controls,
    Authority.workspace,Authority.access]

def flip : MixedTrace authority :=
  MixedTrace.gates authority [.x ()] (by simp [Permitted,authority,Authority.access,
    Authority.controls,Gate.Valid,Gate.address,Gate.writes])

/-- Even a literal identity arithmetic provider requires its selected clean
entry. The two call sites below carry distinct occurrence identities. -/
def loan (id : String) : MixedTrace authority :=
  MixedTrace.transform id grant authority.role binding [] (by simp) [] (by simp)
    (by simp) (by simp)

theorem strict_loan (id : String) : (loan id).body.StrictLoans none := by
  change StrictOffer authority grant authority.role
  constructor <;> simp [authority,grant]

def initial : Bits Unit := fun _ => false

theorem reached_clean_loan :
    Clean authority.role initial ∧
    ¬(MixedTrace.seq flip (loan "early")).Ready initial ∧
    (MixedTrace.seq flip (MixedTrace.seq flip (loan "later"))).Ready initial ∧
    ((loan "early").body.StrictLoans none ∧ (loan "later").body.StrictLoans none) := by
  refine ⟨fun _ _ => rfl,?_,?_,?_⟩
  · intro h
    have bad := h.2 () (by rfl)
    change true = false at bad
    contradiction
  · exact ⟨trivial,trivial,fun q _ => by cases q; rfl⟩
  · exact ⟨strict_loan _,strict_loan _⟩

#print axioms reached_clean_loan

end PhaseProduct.Physical.Compositional.LoanExample
