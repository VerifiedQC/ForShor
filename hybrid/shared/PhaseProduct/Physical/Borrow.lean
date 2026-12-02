import PhaseProduct.Physical.Interface

namespace PhaseProduct.Physical

variable {Q : Type}

inductive Origin where
  | rootData | rootControl | callerClean | callerArbitrary | «protected»
  deriving DecidableEq, Repr

structure Authority (Q : Type) where
  role : Layout Q
  origin : Q → Origin
  /-- Active semantic controls inherited even when a child does not address them. -/
  locked : Set Q
  /-- Redelegation of a wire held as workspace requires this explicit right. -/
  delegate : Set Q

def Authority.access (e : Authority Q) : Set Q := {q | e.role q ≠ .frame}
def Authority.controls (e : Authority Q) : Set Q :=
  {q | q ∈ e.locked ∨ e.role q = .control ∨ e.origin q = .rootControl}
def Authority.workspace (e : Authority Q) : Set Q :=
  {q | e.role q = .clean ∨ e.role q = .dirty}
def Authority.mayLend (e : Authority Q) : Set Q :=
  {q | q ∈ e.access ∧ q ∉ e.controls ∧ (q ∈ e.workspace → q ∈ e.delegate)}

structure Grant (Q : Type) where
  clean : Set Q := ∅
  dirty : Set Q := ∅
  delegate : Set Q := ∅

def Grant.WellFormed (g : Grant Q) : Prop :=
  (∀ q ∈ g.clean, q ∉ g.dirty) ∧ g.delegate ⊆ g.clean ∪ g.dirty

/-- Lending authority and roles are checked by physical identity prior to the call.
The binding does not inspect the quantum state. -/
structure Binding (e : Authority Q) (g : Grant Q) (l : Layout Q) : Prop where
  wellFormed : g.WellFormed
  offered : g.clean ∪ g.dirty ⊆ e.mayLend
  confined : ∀ q, l q ≠ .frame → q ∈ e.access
  dirtyGrant : ∀ q, l q = .dirty → q ∈ g.clean ∪ g.dirty ∧ q ∈ e.mayLend
  cleanGrant : ∀ q, l q = .clean → q ∈ g.clean ∧ q ∈ e.mayLend
  preserveControl : ∀ q, q ∈ e.controls → l q ≠ .frame → l q = .control
  /-- A callee may only receive an outstanding workspace loan by an explicit re-loan. -/
  inherited : ∀ q, q ∈ e.workspace → l q ≠ .frame → l q = .dirty ∨ l q = .clean

def childAuthority (e : Authority Q) (g : Grant Q) (l : Layout Q) : Authority Q where
  role := l
  origin := e.origin
  locked := e.controls
  delegate := {q | q ∈ g.delegate ∧ (l q = .clean ∨ l q = .dirty)}

theorem binding_no_amplification {e : Authority Q} {g : Grant Q} {l : Layout Q}
    (b : Binding e g l) {q : Q} (loan : q ∈ e.workspace) (active : l q ≠ .frame) :
    q ∈ e.delegate ∧ q ∈ g.clean ∪ g.dirty := by
  rcases b.inherited q loan active with hd | hc
  · obtain ⟨hg,ha⟩ := b.dirtyGrant q hd
    exact ⟨ha.2.2 loan, hg⟩
  · obtain ⟨hg,ha⟩ := b.cleanGrant q hc
    exact ⟨ha.2.2 loan, Or.inl hg⟩

theorem binding_controls_protected {e : Authority Q} {g : Grant Q} {l : Layout Q}
    (b : Binding e g l) {q : Q} (hc : q ∈ e.controls) :
    l q ≠ .dirty ∧ l q ≠ .clean := by
  exact ⟨fun hd => (b.dirtyGrant q hd).2.2.1 hc, fun hh => (b.cleanGrant q hh).2.2.1 hc⟩

theorem nested_delegation {e : Authority Q} {g g' : Grant Q} {l m : Layout Q}
    (b : Binding e g l) (c : Binding (childAuthority e g l) g' m)
    {q : Q} (hd : l q = .dirty) (hm : m q = .dirty) :
    q ∈ g.clean ∪ g.dirty ∧ q ∈ g.delegate ∧ q ∈ g'.clean ∪ g'.dirty ∧ q ∈ e.mayLend := by
  obtain ⟨hg,ha⟩ := b.dirtyGrant q hd
  obtain ⟨hg',hb⟩ := c.dirtyGrant q hm
  have hdel := hb.2.2 (Or.inr hd)
  exact ⟨hg,hdel.1,hg',ha⟩

def Gate.writes : Gate Q → Set Q
  | .x t | .cx _ t | .ccx _ _ t => {t}
  | .phase _ _ => ∅

def Permitted (e : Authority Q) (g : Gate Q) : Prop :=
  g.Valid ∧ g.address ⊆ e.access ∧ ∀ q ∈ g.writes, q ∉ e.controls

variable [DecidableEq Q]

/-- A sequential derivation indexed by the active authority, entry basis state,
and the gates it emits. While a child executes only its own authority is in scope.
A clean grant entails a separate clean-at-entry proof. -/
inductive Checked : Authority Q → Bits Q → Circuit Q → Prop
  | nil (e s) : Checked e s []
  | gate {e s g} : Permitted e g → Checked e s [g]
  | seq {e s p q} : Checked e s p → Checked e (run p s).1 q → Checked e s (p ++ q)
  | call {e s p} (g : Grant Q) (l : Layout Q) (f : Logical l → ℚ) :
      Binding e g l → Clean l s → Checked (childAuthority e g l) s p →
      Exact p l f → Checked e s p

theorem Checked.of_gates {e : Authority Q} {p : Circuit Q}
    (h : ∀ g ∈ p, Permitted e g) (s : Bits Q) : Checked e s p := by
  induction p generalizing s with
  | nil => exact .nil _ _
  | cons g p ih =>
    exact Checked.seq (Checked.gate (h g (List.mem_cons_self ..)))
      (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) _)

theorem Checked.valid {e : Authority Q} {s : Bits Q} {p : Circuit Q} (hp : Checked e s p) :
    Valid p := by
  induction hp with
  | nil => simp [Valid]
  | gate h => simpa [Valid] using h.1
  | seq _ _ ihp ihq =>
    intro g hg
    exact (List.mem_append.mp hg).elim (ihp g) (ihq g)
  | call _ _ _ _ _ _ _ ih => exact ih

theorem Checked.supported {e : Authority Q} {s : Bits Q} {p : Circuit Q} (hp : Checked e s p) :
    Supported p e.access := by
  induction hp with
  | nil => simp [Supported]
  | gate h => simpa [Supported] using h.2.1
  | seq _ _ ihp ihq =>
    intro g hg
    exact (List.mem_append.mp hg).elim (ihp g) (ihq g)
  | call grant l _ b _ _ _ ih =>
    intro g hg q hq
    exact b.confined q (ih g hg hq)

theorem Checked.controls {e : Authority Q} {s : Bits Q} {p : Circuit Q} (hp : Checked e s p) :
    ∀ g ∈ p, ∀ q ∈ g.writes, q ∉ e.controls := by
  induction hp with
  | nil => simp
  | gate h => simpa using h.2.2
  | seq _ _ ihp ihq =>
    intro g hg
    exact (List.mem_append.mp hg).elim (ihp g) (ihq g)
  | call grant l _ _ _ _ _ ih =>
    intro g hg q hq hc
    exact ih g hg q hq (Or.inl hc)

end PhaseProduct.Physical
