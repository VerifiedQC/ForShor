import Hybrid.CTProvider
import Hybrid.ChosenSteps
import Hybrid.Admission
import ApproxQFT.Proofs.Workspace
import Hybrid.Construction
import Hybrid.AuthorityTransport

namespace PhaseProduct.Physical

variable {Q : Type} [DecidableEq Q]

/-- Off-scope controls can stay locked without changing an existing local
trace. Agreement is needed at every accessible physical identity. -/
structure AuthorityEquivOnAccess (a b : Authority Q) : Prop where
  role : a.role = b.role
  delegate : a.delegate = b.delegate
  control : ∀ q ∈ a.access, q ∈ a.controls ↔ q ∈ b.controls

namespace AuthorityEquivOnAccess

omit [DecidableEq Q] in
theorem access {a b : Authority Q} (h : AuthorityEquivOnAccess a b) : a.access = b.access := by
  simp [Authority.access,h.role]

omit [DecidableEq Q] in
theorem mayLend {a b : Authority Q} (h : AuthorityEquivOnAccess a b) : a.mayLend = b.mayLend := by
  ext q
  change (q ∈ a.access ∧ q ∉ a.controls ∧ (q ∈ a.workspace → q ∈ a.delegate)) ↔
    (q ∈ b.access ∧ q ∉ b.controls ∧ (q ∈ b.workspace → q ∈ b.delegate))
  constructor
  · rintro ⟨ha,hc,hd⟩
    exact ⟨h.access ▸ ha,fun hb => hc ((h.control q ha).mpr hb),
      by simpa only [Authority.workspace,h.role,h.delegate] using hd⟩
  · rintro ⟨hb,hc,hd⟩
    have ha : q ∈ a.access := h.access.symm ▸ hb
    exact ⟨ha,fun hh => hc ((h.control q ha).mp hh),
      by simpa only [Authority.workspace,←h.role,←h.delegate] using hd⟩

omit [DecidableEq Q] in
theorem binding {a b : Authority Q} (h : AuthorityEquivOnAccess a b)
    {g : Grant Q} {l : Layout Q} (t : Binding a g l) : Binding b g l where
  wellFormed := t.wellFormed
  offered := fun _ hq => h.mayLend ▸ t.offered hq
  confined := fun q hq => h.access ▸ t.confined q hq
  dirtyGrant := fun q hq => ⟨(t.dirtyGrant q hq).1,h.mayLend ▸ (t.dirtyGrant q hq).2⟩
  cleanGrant := fun q hq => ⟨(t.cleanGrant q hq).1,h.mayLend ▸ (t.cleanGrant q hq).2⟩
  preserveControl := fun q hc hq => t.preserveControl q ((h.control q (t.confined q hq)).mpr hc) hq
  inherited := fun q hq => t.inherited q (by simpa only [Authority.workspace,h.role] using hq)

omit [DecidableEq Q] in
theorem child {a b : Authority Q} (h : AuthorityEquivOnAccess a b)
    {g : Grant Q} {l : Layout Q} (t : Binding a g l) :
    AuthorityEquivOnAccess (childAuthority a g l) (childAuthority b g l) := by
  refine ⟨rfl,rfl,?_⟩
  intro q hq
  have ha := t.confined q hq
  change (q ∈ a.controls ∨ l q = .control ∨ a.origin q = .rootControl) ↔
    (q ∈ b.controls ∨ l q = .control ∨ b.origin q = .rootControl)
  constructor
  · rintro (hc|hc|hc)
    · exact Or.inl ((h.control q ha).mp hc)
    · exact Or.inr (Or.inl hc)
    · exact Or.inl ((h.control q ha).mp (Or.inr (Or.inr hc)))
  · rintro (hc|hc|hc)
    · exact Or.inl ((h.control q ha).mpr hc)
    · exact Or.inr (Or.inl hc)
    · exact Or.inl ((h.control q ha).mpr (Or.inr (Or.inr hc)))

omit [DecidableEq Q] in
private theorem writes_address (g : Gate Q) : g.writes ⊆ g.address := by
  cases g <;> simp [Gate.writes,Gate.address]

omit [DecidableEq Q] in
theorem permitted {a b : Authority Q} (h : AuthorityEquivOnAccess a b)
    {u : Gate Q} (p : Permitted a u) : Permitted b u :=
  ⟨p.1, h.access ▸ p.2.1,fun q hq hc =>
    p.2.2 q hq ((h.control q (p.2.1 (writes_address u hq))).mpr hc)⟩

theorem authorized {a b : Authority Q} (h : AuthorityEquivOnAccess a b)
    {t : Trace Q} (ht : t.Authorized a) : t.Authorized b := by
  induction t generalizing a b with
  | gates p => exact fun _ hq => h.permitted (ht _ hq)
  | seq u v iu iv => exact ⟨iu h ht.1,iv h ht.2⟩
  | call id g l f body ih => exact ⟨h.binding ht.1,ih (h.child ht.1) ht.2.1,ht.2.2⟩

theorem strict {a b : Authority Q} (h : AuthorityEquivOnAccess a b)
    {t : Trace Q} (ha : t.Authorized a) (hs : t.StrictLoans a) : t.StrictLoans b := by
  induction t generalizing a b with
  | gates p => trivial
  | seq u v iu iv => exact ⟨iu h ha.1 hs.1,iv h ha.2 hs.2⟩
  | call id g l f body ih =>
    exact ⟨⟨by simpa only [←h.role] using hs.1.parentClean,hs.1.separate⟩,
      ih (h.child ha.1) ha.2.1 hs.2⟩

end AuthorityEquivOnAccess
end PhaseProduct.Physical


namespace PhaseProduct.Physical
variable {Q : Type} [DecidableEq Q]

omit [DecidableEq Q] in
/-- Address and write authority is unchanged by inversion of a physical gate. -/
private theorem permitted_inverse {e : Authority Q} {g : Gate Q}
    (h : Permitted e g) : Permitted e g.inv := by
  cases g <;> exact h

def Trace.inverseScope : Trace Q → Trace Q
  | .gates p => .gates (inverse p)
  | .seq g h => .seq h.inverseScope g.inverseScope
  | .call id grant l f b => .call id grant l (fun s => -f s) b.inverseScope

omit [DecidableEq Q] in
theorem Trace.inverseScope_program (t : Trace Q) :
    t.inverseScope.program = inverse t.program := by
  induction t with
  | gates p => rfl
  | seq g h ig ih => simp [Trace.inverseScope,Trace.program,ig,ih,inverse,List.reverse_append]
  | call _ _ _ _ _ ih => exact ih

private theorem valid_trace {e : Authority Q} {t : Trace Q} (a : t.Authorized e) : Valid t.program :=
  fun g hg => (Trace.permitted a g hg).1

private theorem phase_neg_congr {a b : ℚ} (h : unitPhase a = unitPhase b) :
    unitPhase (-a) = unitPhase (-b) := by
  have hn : unitPhase a ≠ 0 := Complex.exp_ne_zero _
  have ha : unitPhase a * unitPhase (-a) = 1 := by
    rw [←unitPhase_add,add_neg_cancel]
    simp [unitPhase,PhaseProduct.phase]
  have hb : unitPhase a * unitPhase (-b) = 1 := by
    rw [h,←unitPhase_add,add_neg_cancel]
    simp [unitPhase,PhaseProduct.phase]
  exact mul_left_cancel₀ hn (ha.trans hb.symm)

theorem Trace.inverseScope_authorized {e : Authority Q} {t : Trace Q}
    (a : t.Authorized e) : t.inverseScope.Authorized e := by
  induction t generalizing e with
  | gates p =>
    intro g hg
    simp only [inverse,List.mem_map,List.mem_reverse] at hg
    obtain ⟨u,hu,rfl⟩ := hg
    exact permitted_inverse (a u hu)
  | seq u v iu iv => exact ⟨iv a.2,iu a.1⟩
  | call id grant l f body ih =>
    refine ⟨a.1,ih a.2.1,?_⟩
    intro s hs
    have hf := a.2.2 s hs
    have run' := run_inverse (valid_trace a.2.1) s
    rw [hf.1] at run'
    rw [Trace.inverseScope_program,run']
    exact ⟨rfl,phase_neg_congr hf.2⟩

omit [DecidableEq Q] in
theorem Trace.inverseScope_strict {e : Authority Q} {t : Trace Q}
    (h : t.StrictLoans e) : t.inverseScope.StrictLoans e := by
  induction t generalizing e with
  | gates p => trivial
  | seq u v iu iv => exact ⟨iv h.2,iu h.1⟩
  | call id grant l f body ih => exact ⟨h.1,ih h.2⟩

/-- Every reversed loan is ready at its actual inverse entry, the
corresponding forward exit. This does not assume a clean loan starts at
an arbitrary code state unrelated to the matched forward call. -/
theorem Trace.inverseScope_ready {e : Authority Q} {t : Trace Q}
    (a : t.Authorized e) (s : Bits Q) (h : t.Ready s) :
    t.inverseScope.Ready (run t.program s).1 := by
  induction t generalizing e s with
  | gates p => trivial
  | seq u v iu iv =>
    have hv := iv a.2 (run u.program s).1 h.2
    have hu := iu a.1 s h.1
    change v.inverseScope.Ready (run (u.program ++ v.program) s).1 ∧
      u.inverseScope.Ready (run v.inverseScope.program (run (u.program ++ v.program) s).1).1
    rw [run_append,Trace.inverseScope_program,run_inverse (valid_trace a.2)]
    exact ⟨hv,hu⟩
  | call id grant l f body ih =>
    have hf := (a.2.2 s h.1).1
    change Clean l (run body.program s).1 ∧ body.inverseScope.Ready (run body.program s).1
    exact ⟨by rw [hf]; exact h.1,ih a.2.1 s h.2⟩

#print axioms Trace.inverseScope_program
#print axioms Trace.inverseScope_authorized
#print axioms Trace.inverseScope_strict
#print axioms Trace.inverseScope_ready

end PhaseProduct.Physical

namespace Hybrid
open Shor ArithmeticAQFT PhaseProduct.Physical

/-- A no-workspace site's immediate caller gives data views and lawful
read-only enables. An outer locked control can remain outside this site. -/
structure SiteAccess (parent : Authority Nat) (site : PhaseSite) : Prop where
  operand : ∀ q ∈ site.left ++ site.right, parent.role q = .data ∧ q ∉ parent.controls
  enable : ∀ q ∈ site.control, parent.role q = .control ∨ parent.role q = .data

namespace SiteAccess

variable {e : Authority Nat} {site : PhaseSite}

private theorem access_cases {q : Nat} (h : q ∈ site.rootAuthority.access) :
    q ∈ site.left ++ site.right ∨ q ∈ site.control := by
  by_contra hn
  have hd : q ∉ site.left ++ site.right := fun hq => hn (Or.inl hq)
  have hc : q ∉ site.control := fun hq => hn (Or.inr hq)
  have frame : site.rootAuthority.role q = .frame := by
    change (if q ∈ site.control then _ else if q ∈ site.left ++ site.right then _ else _) = _
    rw [ite_eq_right hc,ite_eq_right hd]
  exact h frame

private theorem parent_role {q : Nat} (h : SiteAccess e site) (hq : q ∈ site.rootAuthority.access) :
    e.role q = .data ∨ e.role q = .control := by
  rcases access_cases hq with hd | hc
  · exact Or.inl (h.operand q hd).1
  · exact (h.enable q hc).symm

theorem binding (h : SiteAccess e site) :
    Binding e ({} : Grant Nat) site.rootAuthority.role := by
  constructor
  · simp [Grant.WellFormed]
  · simp
  · intro q hq
    change e.role q ≠ .frame
    rcases h.parent_role hq with hd | hc <;> simp [*]
  · exact fun q hq => (site.root_noDirty q hq).elim
  · exact fun q hq => (site.root_noClean q hq).elim
  · intro q hc hq
    apply (site.root_control_role q).mpr
    rcases access_cases hq with hd | he
    · exact ((h.operand q hd).2 hc).elim
    · exact he
  · intro q hw hq
    rcases h.parent_role hq with hd | hc <;> rcases hw with hw | hw <;> simp_all

theorem localEquiv (h : SiteAccess e site) :
    AuthorityEquivOnAccess site.rootAuthority (childAuthority e {} site.rootAuthority.role) := by
  refine ⟨rfl,?_ ,?_⟩
  · ext q
    simp [PhaseSite.rootAuthority,childAuthority]
  · intro q hq
    rw [site.root_control]
    change q ∈ site.control ↔
      q ∈ e.controls ∨ site.rootAuthority.role q = .control ∨ e.origin q = .rootControl
    rw [site.root_control_role]
    constructor
    · exact fun hq => Or.inr (Or.inl hq)
    · intro h
      rcases h with hc | hc | hc
      · exact (site.root_control_role q).mp (h.binding.preserveControl q hc hq)
      · exact hc
      · exact (site.root_control_role q).mp
          (h.binding.preserveControl q (Or.inr (Or.inr hc)) hq)

end SiteAccess

/-- The same exact provider, rebound as a chronological call under its
actual enclosing authority. The outer boundary is workspace-free; its
internal loans remain explicit and checked. -/
structure BoundPhase (e : Authority Nat) (site : PhaseSite) where
  provider : PhaseProvider site
  root : provider.authority = site.rootAuthority
  access : SiteAccess e site

namespace BoundPhase
variable {e : Authority Nat} {site : PhaseSite}

def trace (a : BoundPhase e site) : Trace Nat := a.provider.call {}

def circuit (a : BoundPhase e site) : LowGate := lowerPhysical a.trace.program

theorem circuit_eq (a : BoundPhase e site) : a.circuit = a.provider.circuit := rfl

theorem authorized (a : BoundPhase e site) : a.trace.Authorized e := by
  have hparent : a.provider.trace.Authorized site.rootAuthority := a.root ▸ a.provider.authorized
  have hout := a.access.localEquiv.authorized hparent
  have hbind : Binding e ({} : Grant Nat) a.provider.authority.role := a.root.symm ▸ a.access.binding
  have hin : a.provider.trace.Authorized (childAuthority e {} a.provider.authority.role) :=
    a.root.symm ▸ hout
  exact ⟨hbind,hin,a.provider.certified.correct⟩

theorem strict (a : BoundPhase e site) : a.trace.StrictLoans e := by
  have ha : a.provider.trace.Authorized site.rootAuthority := a.root ▸ a.provider.authorized
  have hs : a.provider.trace.StrictLoans site.rootAuthority := a.root ▸ a.provider.loans
  have hinner := a.access.localEquiv.strict ha hs
  refine ⟨⟨by simp,by simp⟩,?_⟩
  exact a.root.symm ▸ hinner

theorem ready (a : BoundPhase e site) (s : Bits Nat) : a.trace.Ready s := by
  apply a.provider.call_ready
  intro q hq
  exact (site.root_noClean q (by rw [←a.root]; exact hq)).elim

theorem restores (a : BoundPhase e site) (s : Bits Nat) :
    run a.trace.program s = (s,site.exponent s) :=
  a.provider.exact s (fun q hq => (site.root_noClean q (by rw [←a.root]; exact hq)).elim)

theorem inherited_origin (a : BoundPhase e site) (q : Nat) :
    (childAuthority e {} a.provider.authority.role).origin q = e.origin q := rfl

theorem inherited_lock (a : BoundPhase e site) (q : Nat) (h : q ∈ e.controls) :
    q ∈ (childAuthority e {} a.provider.authority.role).controls := Or.inl h

end BoundPhase

def PhaseProvider.bindAt {e : Authority Nat} {site : PhaseSite} (p : PhaseProvider site)
    (root : p.authority = site.rootAuthority) (access : SiteAccess e site) : BoundPhase e site :=
  ⟨p,root,access⟩

#print axioms PhaseProduct.Physical.AuthorityEquivOnAccess.authorized
#print axioms PhaseProduct.Physical.AuthorityEquivOnAccess.strict
#print axioms BoundPhase.authorized
#print axioms BoundPhase.strict
#print axioms BoundPhase.ready
#print axioms BoundPhase.inherited_origin
#print axioms BoundPhase.inherited_lock


/-- The old work reserve enters at its original caller-clean role and is
promoted to temporary data only within this invocation. -/
structure PreparedComparator (l : Layout) (globalCtrl : Nat) : Prop where
  ctrl_ne_helper : globalCtrl ≠ l.helper
  ctrl_outside : globalCtrl ∉ l.flag :: l.top :: (l.work.qubits ++ l.data.qubits)

namespace PreparedComparator
variable {l : Layout} {globalCtrl : Nat}

def operands (l : Layout) : List Nat := l.flag :: l.top :: (l.work.qubits ++ l.data.qubits)

def supply (l : Layout) (globalCtrl : Nat) : RootSupply Nat where
  data := {q | q ∈ operands l}
  controls := {globalCtrl}
  grant := {clean := {l.helper}, delegate := {l.helper}}

def root (l : Layout) (globalCtrl : Nat) : Authority Nat where
  role q := if q = globalCtrl then .control else if q = l.helper then .clean
    else if q ∈ operands l then .data else .frame
  origin q := if q = globalCtrl then .rootControl else if q = l.helper then .callerClean
    else if q ∈ operands l then .rootData else .protected
  locked := {globalCtrl}
  delegate := {l.helper}

private theorem helper_outside (l : Layout) : l.helper ∉ operands l := by
  simp [operands,l.flag_ne_helper.symm,l.top_ne_helper.symm,l.helper_not_low,
    l.helper_not_high,l.helper_not_data]

private theorem ctrl_only (q : Nat) :
    q ∈ (root l globalCtrl).controls ↔ q = globalCtrl := by
  by_cases hc : q = globalCtrl <;> by_cases hh : q = l.helper <;>
    by_cases hd : q ∈ operands l <;> simp [Authority.controls,root,hc,hh,hd]

theorem admission (a : PreparedComparator l globalCtrl) :
    RootAdmission (supply l globalCtrl) (root l globalCtrl) := by
  constructor
  · simp [supply,Grant.WellFormed]
  · constructor
    · intro q hq hc
      have he : q = globalCtrl := hc
      exact a.ctrl_outside (he ▸ hq)
    · intro q hq
      change q ∈ ({l.helper} : Set Nat) ∪ ∅ → False
      intro hh
      have he : q = l.helper := by simpa using hh
      subst q
      rcases hq with hq | hq
      · exact helper_outside l hq
      · exact a.ctrl_ne_helper hq.symm
  · intro q
    by_cases hc : q = globalCtrl
    · have ho : globalCtrl ∉ operands l := a.ctrl_outside
      simp [root,supply,hc,ho]
    · by_cases hh : q = l.helper
      · simp [root,supply,hh,helper_outside,a.ctrl_ne_helper.symm]
      · by_cases hd : q ∈ operands l <;> simp [root,supply,hc,hh,hd]
  · intro q
    by_cases hc : q = globalCtrl <;> by_cases hh : q = l.helper <;>
      by_cases hd : q ∈ operands l <;> simp [root,supply,hc,hh,hd]
  · intro q h
    by_cases hc : q = globalCtrl <;> by_cases hh : q = l.helper <;>
      by_cases hd : q ∈ operands l <;> simp_all [root,supply]
  · intro q h
    by_cases hc : q = globalCtrl <;> by_cases hh : q = l.helper <;>
      by_cases hd : q ∈ operands l <;> simp_all [root]
  · intro q
    by_cases hc : q = globalCtrl
    · simp [root,supply,RootSupply.OriginAt,hc]
    · by_cases hh : q = l.helper
      · simp [root,supply,RootSupply.OriginAt,hh,a.ctrl_ne_helper.symm]
      · by_cases hd : q ∈ operands l <;> simp [root,supply,RootSupply.OriginAt,hc,hh,hd]
  · intro q
    rfl
  · exact fun _ hq => hq

def scope (a : PreparedComparator l globalCtrl) : RootPreparedScope (root l globalCtrl) where
  supply := supply l globalCtrl
  admission := a.admission
  prepared := [l.helper]
  clean := by intro q hq; have he := List.mem_singleton.mp hq; subst q; simp [root,a.ctrl_ne_helper.symm]
  originClean := by intro q hq; have he := List.mem_singleton.mp hq; subst q; simp [root,a.ctrl_ne_helper.symm]
  delegated := by intro q hq; have he := List.mem_singleton.mp hq; subst q; rfl

theorem helper_provenance (a : PreparedComparator l globalCtrl) :
    l.helper ∈ a.scope.supply.grant.clean ∧ l.helper ∈ a.scope.supply.grant.delegate ∧
      a.scope.authority.origin l.helper = .callerClean :=
  a.scope.provenance (by simp [scope])

theorem helper_role (a : PreparedComparator l globalCtrl) :
    a.scope.authority.role l.helper = .data := by
  simp [scope,RootPreparedScope.authority]

theorem global_lock (a : PreparedComparator l globalCtrl) :
    globalCtrl ∈ a.scope.authority.controls := Or.inl ((ctrl_only globalCtrl).mpr rfl)

def mutable (l : Layout) : List Nat := l.flag :: l.top :: (l.work.qubits ++ l.accum.qubits)

theorem mutable_cases {q : Nat} (h : q ∈ mutable l) :
    q = l.helper ∨ q ∈ operands l := by
  simp [mutable,operands,List.mem_append] at h ⊢
  tauto

theorem mutable_ctrl {q : Nat} (a : PreparedComparator l globalCtrl) (h : q ∈ mutable l) :
    q ≠ globalCtrl := by
  intro he
  subst q
  exact (mutable_cases h).elim a.ctrl_ne_helper a.ctrl_outside

theorem mutable_role {q : Nat} (a : PreparedComparator l globalCtrl) (h : q ∈ mutable l) :
    a.scope.authority.role q = .data := by
  rcases mutable_cases h with he | hd
  · rw [he]
    exact a.helper_role
  · by_cases he : q = l.helper
    · rw [he]
      exact a.helper_role
    · simp [scope,RootPreparedScope.authority,root,he,a.mutable_ctrl h,hd]

theorem mutable_unlocked {q : Nat} (a : PreparedComparator l globalCtrl) (h : q ∈ mutable l) :
    q ∉ a.scope.authority.controls := by
  rintro (hc | hc | hc)
  · exact a.mutable_ctrl h ((ctrl_only q).mp hc)
  · rw [a.mutable_role h] at hc
    contradiction
  · exact a.mutable_ctrl h ((ctrl_only q).mp (Or.inr (Or.inr hc)))

theorem site_access (a : PreparedComparator l globalCtrl) {site : PhaseSite}
    (left : site.left ⊆ mutable l) (right : site.right ⊆ mutable l)
    (enable : ∀ q ∈ site.control, q ∈ mutable l ∨ q = globalCtrl) :
    SiteAccess a.scope.authority site := by
  constructor
  · intro q hq
    have h := (List.mem_append.mp hq).elim (fun hd => left hd) (fun hd => right hd)
    exact ⟨a.mutable_role h,a.mutable_unlocked h⟩
  · intro q hq
    rcases enable q hq with h | rfl
    · exact Or.inr (a.mutable_role h)
    · left
      simp [scope,RootPreparedScope.authority,root,a.ctrl_ne_helper]

end PreparedComparator

/-- The constructors track actual LowGate occurrence order. An adjoint
retains its matched authorization evidence and executes that trace in reverse. -/
inductive QuantumAuthorized (e : Authority Nat) : LowGate → Prop where
  | id : QuantumAuthorized e .id
  | seq {u v} : QuantumAuthorized e u → QuantumAuthorized e v → QuantumAuthorized e (u ;; v)
  | adj {u} : QuantumAuthorized e u → QuantumAuthorized e u.adj
  | h (q : Nat) : q ∈ e.access → q ∉ e.controls → QuantumAuthorized e (.H q)
  | radix (r : Reg) (k : Nat) : (∀ q ∈ r.qubits, q ∈ e.access ∧ q ∉ e.controls) →
      QuantumAuthorized e (.RadixReverse r k)
  | physical (u : PhaseProduct.Physical.Gate Nat) : Permitted e u →
      QuantumAuthorized e (StreamedComparator.ForShor.lowerPhaseGate u)
  | phase {site : PhaseSite} (p : BoundPhase e site) : QuantumAuthorized e p.circuit

def MiddleAuthorized (e : Authority Nat) (wires : List Nat) (m : Middle) : Prop :=
  ∀ x z θ, Shor.Disjoint x z → x.qubits ⊆ wires → z.qubits ⊆ wires →
    QuantumAuthorized e (m x z θ)

theorem scaledCT_authorized (e : Authority Nat) (wires : List Nat)
    (m : Middle) (hm : MiddleAuthorized e wires m)
    (mutable : ∀ q ∈ wires, q ∈ e.access ∧ q ∉ e.controls)
    (k : Int) (r : Reg) (hr : r.qubits ⊆ wires) :
    QuantumAuthorized e (scaledCT m k r) := by
  rw [scaledCT]
  split
  · exact .id
  split
  · have hmemb : r.lowQubit (by omega) ∈ r.qubits := List.get_mem _ _
    have h := mutable _ (hr hmemb)
    exact .h _ h.1 h.2
  next n0 n1 =>
    have hl : (leftReg r).qubits ⊆ wires := fun _ h => hr (List.mem_of_mem_take h)
    have hz : (rightReg r).qubits ⊆ wires := fun _ h => hr (List.mem_of_mem_drop h)
    have hd : Shor.Disjoint (leftReg r) (rightReg r) :=
      List.disjoint_take_drop r.nodup (le_refl (halfSplitPoint r).1)
    exact .seq (scaledCT_authorized e wires m hm mutable k (rightReg r) hz)
      (.seq (hm _ _ _ hd hl hz)
        (.seq (scaledCT_authorized e wires m hm mutable k (leftReg r) hl)
          (.radix _ _ (fun _ hq => mutable _ (hr hq)))))
termination_by regSize r
decreasing_by all_goals simp only [regSize_leftReg,regSize_rightReg]; omega

#print axioms PreparedComparator.admission
#print axioms PreparedComparator.helper_provenance
#print axioms PreparedComparator.site_access
#print axioms PreparedComparator.global_lock
#print axioms scaledCT_authorized


namespace CTResolver

theorem authorized_on {l : Layout} {ctrl : Nat} (R : CTResolver) (a : PreparedComparator l ctrl) :
    MiddleAuthorized a.scope.authority (PreparedComparator.mutable l) R.middle := by
  intro x z θ hd hx hz
  have ha : SiteAccess a.scope.authority ⟨R.tag x z θ,x.qubits,z.qubits,none,θ⟩ :=
    a.site_access hx hz (by simp)
  simp only [CTResolver.middle,dite_eq_left hd]
  exact QuantumAuthorized.phase ((R.choose x z θ hd).bindAt (R.root x z θ hd) ha)

end CTResolver

namespace TransferChoices
def Authorized (p : TransferChoices) (e : Authority Nat) (wires : List Nat) : Prop :=
  MiddleAuthorized e wires p.accumulator ∧ MiddleAuthorized e wires p.scaledLow ∧
  MiddleAuthorized e wires p.ordinaryLow ∧ MiddleAuthorized e wires p.first ∧
  MiddleAuthorized e wires p.second ∧ MiddleAuthorized e wires p.high

theorem circuit_authorized (p : TransferChoices) {e : Authority Nat} {wires : List Nat}
    (hp : p.Authorized e wires) (hm : ∀ q ∈ wires, q ∈ e.access ∧ q ∉ e.controls)
    (a : Int) (x high z : Reg) (hx : x.qubits ⊆ wires) (hh : high.qubits ⊆ wires)
    (hz : z.qubits ⊆ wires) (hd : Shor.Disjoint x z) (hdh : Shor.Disjoint high z) :
    QuantumAuthorized e (p.circuit a x high z) := by
  have hf := scaledCT_authorized e wires p.accumulator hp.1 hm 1 z hz
  have hxl := scaledCT_authorized e wires p.scaledLow hp.2.1 hm a x hx
  have hxs := scaledCT_authorized e wires p.ordinaryLow hp.2.2.1 hm 1 x hx
  have h1 := hp.2.2.2.1 x z (2*(a:ℚ)/(ASize x*ASize z)) hd hx hz
  have h2 := hp.2.2.2.2.1 x z (-2/(ASize x*ASize z)) hd hx hz
  have hhi := hp.2.2.2.2.2 high z (2*(a:ℚ)/ASize z) hdh hh hz
  unfold TransferChoices.circuit splitActions
  split
  · exact .seq hf (.seq h1 (.seq (.seq hxl (.adj hxs)) (.seq h2 (.adj hf))))
  · exact .seq hf (.seq (.seq hhi h1) (.seq (.seq hxl (.adj hxs)) (.seq h2 (.adj hf))))
end TransferChoices

#print axioms CTResolver.authorized_on
#print axioms TransferChoices.circuit_authorized


namespace PreparedComparator
variable {l : Layout} {ctrl : Nat}

private theorem permitted_address (a : PreparedComparator l ctrl) {q : Nat}
    (h : q ∈ mutable l) : q ∈ a.scope.authority.access := by
  simp [Authority.access,a.mutable_role h]

private theorem maskedCopy_authorized (a : PreparedComparator l ctrl) :
    QuantumAuthorized a.scope.authority (maskedCopy l) := by
  have ht : l.top ∈ mutable l := by simp [mutable]
  have hf : l.flag ∈ mutable l := by simp [mutable]
  have hh : l.helper ∈ mutable l := by simp [mutable]
  have hX : Permitted a.scope.authority (.x l.top) := by
    refine ⟨trivial,?_,?_⟩
    · simpa [PhaseProduct.Physical.Gate.address] using a.permitted_address ht
    · simpa [PhaseProduct.Physical.Gate.writes] using a.mutable_unlocked ht
  have hT : Permitted a.scope.authority (.ccx l.top l.helper l.flag) := by
    refine ⟨?_,?_,?_⟩
    · simp [PhaseProduct.Physical.Gate.Valid,l.top_ne_helper,l.flag_ne_top.symm,l.flag_ne_helper.symm]
    · simp [PhaseProduct.Physical.Gate.address,Set.insert_subset_iff,
        a.permitted_address ht,a.permitted_address hh,a.permitted_address hf]
    · simpa [PhaseProduct.Physical.Gate.writes] using a.mutable_unlocked hf
  exact .seq (.physical _ hX) (.seq (.physical _ hT) (.physical _ hX))

/-- Permissions for the exact chosen circuit at both copy positions,
every CT child, and the matched body adjoint. -/
theorem chosen_authorized (a : PreparedComparator l ctrl) (p : TransferChoices) (M : Nat)
    (hp : p.Authorized a.scope.authority (mutable l)) :
    QuantumAuthorized a.scope.authority (chosenComparator p l M) := by
  have hL : l.lowWork.qubits ⊆ mutable l := by intro q hq; simp [mutable,hq]
  have hH : l.highWork.qubits ⊆ mutable l := by intro q hq; simp [mutable,hq]
  have hA : l.accum.qubits ⊆ mutable l := by
    intro q hq
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hq))
  have hc := p.circuit_authorized hp
    (fun _ hq => ⟨a.permitted_address hq,a.mutable_unlocked hq⟩) (-(M:Int))
    l.lowWork l.highWork l.accum hL hH hA l.low_accum l.high_accum
  have hm := a.maskedCopy_authorized
  exact .seq hm (.seq hc (.seq hm (.adj hc)))

/-- The actual operator returns even an arbitrary helper assignment.
The caller's clean input is the special case needed at region release. -/
theorem chosen_release (p : TransferChoices) (hp : p.Exact)
    (l : Layout) {N M : Nat} (ad : StreamAdmission l N M)
    (b : Model.ModelBasis) :
    evalLowCLM (chosenComparator p l M) (Model.ket b) =
      Model.ket (streamedComparatorBasis l N b) ∧
    streamedComparatorBasis l N b l.helper = b l.helper := by
  have h := chosenComparator_same p hp l M ad.odd p.accumulator hp.1 (Model.ket b)
  constructor
  · rw [h,evalLowCLM_apply]
    exact streamedComparator_basis p.accumulator (fun _ => True) hp.1 l ad
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ => trivial) b trivial
  · apply streamedComparatorBasis_frame
    exact l.flag_ne_helper.symm

end PreparedComparator

#print axioms PreparedComparator.chosen_authorized
#print axioms PreparedComparator.chosen_release


theorem lowerPhysical_inverse_same {p : Circuit Nat} (valid : Valid p) :
    Same (lowerPhysical (inverse p)) (lowerPhysical p).adj := by
  have cancel : Same (lowerPhysical p ;; lowerPhysical (inverse p)) .id := by
    apply Same.of_basis
    intro b
    obtain ⟨mid,hmid,hp⟩ :=
      StreamedComparator.ForShor.eval_lower_phased_ket Model.qs valid b
    have inv := run_inverse valid (physicalBits b)
    change physicalBits mid = (run p (physicalBits b)).1 at hmid
    rw [←hmid] at inv
    have hq := StreamedComparator.ForShor.eval_lower_phased_ket_of_run Model.qs
      (inverse_valid valid) inv
    change evalLowCLM (lowerPhysical p) (Model.ket b) =
      unitPhase (run p (physicalBits b)).2 • Model.ket mid at hp
    change evalLowCLM (lowerPhysical (inverse p)) (Model.ket mid) =
      unitPhase (-(run p (physicalBits b)).2) • Model.ket b at hq
    change evalLowCLM (lowerPhysical (inverse p))
      (evalLowCLM (lowerPhysical p) (Model.ket b)) = Model.ket b
    rw [hp,map_smul,hq,smul_smul,←unitPhase_add,add_neg_cancel]
    simp [unitPhase,PhaseProduct.phase]
  intro ψ
  calc
    evalLowCLM (lowerPhysical (inverse p)) ψ =
      evalLowCLM (lowerPhysical (inverse p))
        (evalLowCLM (lowerPhysical p) (evalLowCLM (lowerPhysical p).adj ψ)) := by
      rw [evalLow_adj_right]
    _ = evalLowCLM (lowerPhysical p).adj ψ :=
      cancel (evalLowCLM (lowerPhysical p).adj ψ)

namespace BoundPhase
variable {e : Authority Nat} {site : PhaseSite}

theorem adjoint_scope (p : BoundPhase e site) :
    p.trace.inverseScope.Authorized e ∧ p.trace.inverseScope.StrictLoans e ∧
      (∀ s, p.trace.inverseScope.Ready s) ∧
      Same (lowerPhysical p.trace.inverseScope.program) p.circuit.adj := by
  refine ⟨Trace.inverseScope_authorized (t := p.trace) p.authorized,
    Trace.inverseScope_strict (t := p.trace) p.strict,?_,?_⟩
  · intro s
    have h := Trace.inverseScope_ready (t := p.trace) p.authorized s (p.ready s)
    rwa [p.restores] at h
  · rw [Trace.inverseScope_program]
    exact lowerPhysical_inverse_same (fun g hg => (Trace.permitted p.authorized g hg).1)
end BoundPhase

#print axioms lowerPhysical_inverse_same
#print axioms BoundPhase.adjoint_scope


/-- Rebind using the actual upstream data/carry, work and global control
identities. The helper is the original first work reserve. -/
theorem core_preparedComparator (ctx : ArithmeticContext)
    (iso : FullControlIsolated ctx) : PreparedComparator (coreLayout ctx) ctx.ctrl := by
  have hdata : ctx.ctrl ∉ ctx.data.active.qubits :=
    fun hm => iso.1 (List.mem_append_left _ hm)
  have htop : ctx.ctrl ≠ dataTop ctx :=
    fun he => iso.1 (List.mem_append_right _ (he.symm ▸ dataTop_mem ctx))
  have hwork : ctx.ctrl ∉ ctx.work.active.qubits :=
    fun hm => iso.2.1 (List.mem_append_left _ hm)
  have hhelp : ctx.ctrl ≠ step4Helper ctx :=
    fun he => iso.2.1 (List.mem_append_right _ (he.symm ▸ step4Helper_mem ctx))
  have hflag : ctx.ctrl ≠ ctx.flag := iso.2.2.2
  refine ⟨hhelp,?_⟩
  change ctx.ctrl ∉ ctx.flag :: dataTop ctx :: ((coreLayout ctx).work.qubits ++ ctx.data.active.qubits)
  rw [coreLayout_work]
  simp [hflag,htop,hwork,hdata]

theorem core_prepared_helper_zero (ctx : ArithmeticContext) (b : Model.ModelBasis)
    (fresh : ctx.work.FreshFor 1 b) : b (coreLayout ctx).helper = false := by
  have hq : (coreLayout ctx).helper ∈ (ctx.work.newBits 1).qubits := by
    change step4Helper ctx ∈ ctx.work.reserve.qubits.take 1
    cases hh : ctx.work.reserve.qubits with
    | nil =>
      have hm := step4Helper_mem ctx
      rw [hh] at hm
      contradiction
    | cons q qs => simp [step4Helper,hh]
  exact (read_zero_iff (ctx.work.newBits 1).qubits b).mp fresh _ hq

#print axioms core_preparedComparator
#print axioms core_prepared_helper_zero

end Hybrid
