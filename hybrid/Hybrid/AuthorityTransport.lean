import PhaseProduct.Physical.MixedTrace

namespace PhaseProduct.Physical

variable {Q : Type} [DecidableEq Q]

/-- Origins and locks may differ provided their observable control set agrees. -/
structure AuthorityEquiv (e e' : Authority Q) : Prop where
  role : e.role = e'.role
  controls : e.controls = e'.controls
  delegate : e.delegate = e'.delegate

namespace AuthorityEquiv

omit [DecidableEq Q] in
theorem access {e e' : Authority Q} (h : AuthorityEquiv e e') : e.access = e'.access := by
  simp only [Authority.access, h.role]

omit [DecidableEq Q] in
theorem workspace {e e' : Authority Q} (h : AuthorityEquiv e e') : e.workspace = e'.workspace := by
  simp only [Authority.workspace, h.role]

omit [DecidableEq Q] in
theorem mayLend {e e' : Authority Q} (h : AuthorityEquiv e e') : e.mayLend = e'.mayLend := by
  simp only [Authority.mayLend, h.access, h.controls, h.workspace, h.delegate]

omit [DecidableEq Q] in
theorem child {e e' : Authority Q} (h : AuthorityEquiv e e') (g : Grant Q) (l : Layout Q) :
    AuthorityEquiv (childAuthority e g l) (childAuthority e' g l) := by
  refine ⟨rfl, ?_, rfl⟩
  ext q
  change (q ∈ e.controls ∨ l q = .control ∨ e.origin q = .rootControl) ↔
    (q ∈ e'.controls ∨ l q = .control ∨ e'.origin q = .rootControl)
  constructor <;> intro hc
  · rcases hc with hc | hc | hc
    · exact Or.inl (h.controls ▸ hc)
    · exact Or.inr (Or.inl hc)
    · exact Or.inl (h.controls ▸ (Or.inr (Or.inr hc) : q ∈ e.controls))
  · rcases hc with hc | hc | hc
    · exact Or.inl (h.controls.symm ▸ hc)
    · exact Or.inr (Or.inl hc)
    · exact Or.inl (h.controls.symm ▸ (Or.inr (Or.inr hc) : q ∈ e'.controls))

end AuthorityEquiv

omit [DecidableEq Q] in
theorem Binding.transport {e e' : Authority Q} {g : Grant Q} {l : Layout Q}
    (h : AuthorityEquiv e e') (b : Binding e g l) : Binding e' g l := by
  cases b with
  | mk wf off conf dirty clean ctrl inherited =>
    constructor
    · exact wf
    · simpa only [← h.mayLend] using off
    · simpa only [← h.access] using conf
    · simpa only [← h.mayLend] using dirty
    · simpa only [← h.mayLend] using clean
    · simpa only [← h.controls] using ctrl
    · simpa only [← h.workspace] using inherited

omit [DecidableEq Q] in
theorem StrictOffer.transport {e e' : Authority Q} {g : Grant Q} {l : Layout Q}
    (h : AuthorityEquiv e e') (b : StrictOffer e g l) : StrictOffer e' g l := by
  exact ⟨by simpa only [← h.role] using b.parentClean, b.separate⟩

theorem Trace.authorized_transport {e e' : Authority Q} {t : Trace Q}
    (h : AuthorityEquiv e e') (ht : t.Authorized e) : t.Authorized e' := by
  induction t generalizing e e' with
  | gates p =>
    intro gate hg
    obtain ⟨hv, hs, hw⟩ := ht gate hg
    exact ⟨hv, by simpa only [← h.access] using hs,
      by simpa only [← h.controls] using hw⟩
  | seq a b ia ib => exact ⟨ia h ht.1, ib h ht.2⟩
  | call id g l f b ih =>
    exact ⟨ht.1.transport h, ih (h.child g l) ht.2.1, ht.2.2⟩

omit [DecidableEq Q] in
theorem Trace.strictLoans_transport {e e' : Authority Q} {t : Trace Q}
    (h : AuthorityEquiv e e') (ht : t.StrictLoans e) : t.StrictLoans e' := by
  induction t generalizing e e' with
  | gates p => trivial
  | seq a b ia ib => exact ⟨ia h ht.1, ib h ht.2⟩
  | call id g l f b ih => exact ⟨ht.1.transport h, ih (h.child g l) ht.2⟩

#print axioms Trace.authorized_transport
#print axioms Trace.strictLoans_transport

end PhaseProduct.Physical
