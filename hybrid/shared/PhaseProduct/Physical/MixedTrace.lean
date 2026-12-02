import PhaseProduct.Physical.CleanCompute

namespace PhaseProduct.Physical

variable {Q : Type} [DecidableEq Q]

/-- The region enters through an ordinary binding. Only explicitly delegated
clean wires acquire a temporary data role within the restoring region. -/
structure PreparedScope (e : Authority Q) where
  grant : Grant Q
  layout : Layout Q
  binding : Binding e grant layout
  prepared : List Q
  clean : ∀ q ∈ prepared, layout q = .clean
  parentClean : ∀ q ∈ prepared, e.role q = .clean
  originClean : ∀ q ∈ prepared, e.origin q = .callerClean
  delegated : ∀ q ∈ prepared, q ∈ grant.delegate

def PreparedScope.authority {e : Authority Q} (r : PreparedScope e) : Authority Q where
  role q := if q ∈ r.prepared then .data else r.layout q
  origin := e.origin
  locked := e.controls
  delegate := (childAuthority e r.grant r.layout).delegate

theorem PreparedScope.provenance {e : Authority Q} (r : PreparedScope e) {q : Q}
    (hq : q ∈ r.prepared) :
    q ∈ r.grant.clean ∧ q ∈ e.mayLend ∧ q ∈ r.grant.delegate ∧
      r.authority.origin q = e.origin q :=
  ⟨(r.binding.cleanGrant q (r.clean q hq)).1, (r.binding.cleanGrant q (r.clean q hq)).2,
    r.delegated q hq, rfl⟩

omit [DecidableEq Q] in
private theorem permitted_up {e : Authority Q} {g : Grant Q} {l : Layout Q}
    (b : Binding e g l) {u : Gate Q} (h : Permitted (childAuthority e g l) u) :
    Permitted e u :=
  ⟨h.1, fun q hq => b.confined q (h.2.1 hq), fun q hq hc => h.2.2 q hq (Or.inl hc)⟩

theorem PreparedScope.permitted {e : Authority Q} (r : PreparedScope e)
    {u : Gate Q} (h : Permitted r.authority u) : Permitted e u := by
  refine ⟨h.1, ?_, fun q hq hc => h.2.2 q hq (Or.inl hc)⟩
  intro q hq
  apply r.binding.confined q
  by_cases hp : q ∈ r.prepared
  · simp [r.clean q hp]
  · simpa only [Authority.access, Set.mem_ofPred_eq, PreparedScope.authority, ite_eq_right hp]
      using h.2.1 hq

/-- At the root, the supplied admission is the incoming binding. Entering a
prepared region does not require lending spectator wires a second time. -/
structure RootPreparedScope (e : Authority Q) where
  supply : RootSupply Q
  admission : RootAdmission supply e
  prepared : List Q
  clean : ∀ q ∈ prepared, e.role q = .clean
  originClean : ∀ q ∈ prepared, e.origin q = .callerClean
  delegated : ∀ q ∈ prepared, q ∈ e.delegate

def RootPreparedScope.authority {e : Authority Q} (r : RootPreparedScope e) : Authority Q where
  role q := if q ∈ r.prepared then .data else e.role q
  origin := e.origin
  locked := e.controls
  delegate := e.delegate

theorem RootPreparedScope.provenance {e : Authority Q} (r : RootPreparedScope e) {q : Q}
    (hq : q ∈ r.prepared) : q ∈ r.supply.grant.clean ∧ q ∈ r.supply.grant.delegate ∧
      r.authority.origin q = .callerClean :=
  ⟨r.admission.cleanRole q (r.clean q hq), r.admission.delegate (r.delegated q hq), r.originClean q hq⟩

theorem RootPreparedScope.permitted {e : Authority Q} (r : RootPreparedScope e)
    {u : Gate Q} (h : Permitted r.authority u) : Permitted e u := by
  refine ⟨h.1, ?_, fun q hq hc => h.2.2 q hq (Or.inl hc)⟩
  intro q hq
  by_cases hp : q ∈ r.prepared
  · simp [Authority.access, r.clean q hp]
  · simpa only [Authority.access, Set.mem_ofPred_eq, RootPreparedScope.authority, ite_eq_right hp]
      using h.2.1 hq

/-- Gate-level programs retain occurrence identity, ordered operand views and each
binding. A mixed arithmetic occurrence explicitly changes the destination. -/
inductive MixedBody : Authority Q → Type where
  | gates (e : Authority Q) (p : Circuit Q) (allowed : ∀ u ∈ p, Permitted e u) : MixedBody e
  | arith {e : Authority Q} (a : ArithmeticCall e) {c : Q} {src dst : List Q} {k : ℤ}
      (view : a.ScaledAddView c src dst k) : MixedBody e
  | transform {e : Authority Q} (id : String) (g : Grant Q) (l : Layout Q) (b : Binding e g l)
      (p : Circuit Q) (allowed : ∀ u ∈ p, Permitted (childAuthority e g l) u)
      (dst : List Q) (data : ∀ q ∈ dst, l q = .data)
      (frame : ∀ s, Clean l s → ∀ q, q ∉ dst → (run p s).1 q = s q)
      (zero : ∀ s, Clean l s → (run p s).2 = 0) : MixedBody e
  | phase {e : Authority Q} (id : String) (g : Grant Q) (l : Layout Q) (b : Binding e g l)
      (f : Logical l → ℚ) (a : Certified (childAuthority e g l) f) : MixedBody e
  | seq {e : Authority Q} (first second : MixedBody e) : MixedBody e
  | region {e : Authority Q} (id : String) (scope : PreparedScope e)
      (body : MixedBody scope.authority) : MixedBody e
  | rootRegion {e : Authority Q} (id : String) (scope : RootPreparedScope e)
      (body : MixedBody scope.authority) : MixedBody e

def MixedBody.program {e : Authority Q} : MixedBody e → Circuit Q
  | .gates _ p _ => p
  | .arith a _ => a.program
  | .transform _ _ _ _ p _ _ _ _ _ => p
  | .phase _ _ _ _ _ a => a.trace.program
  | .seq a b => a.program ++ b.program
  | .region _ _ b => b.program
  | .rootRegion _ _ b => b.program

/-- Readiness at a sequence point uses the physical state after the literal prefix. -/
def MixedBody.Ready {e : Authority Q} : MixedBody e → Bits Q → Prop
  | .gates .., _ => True
  | .arith a _, s => Clean a.layout s
  | .transform _ _ l _ _ _ _ _ _ _, s => Clean l s
  | .phase _ _ l _ _ a, s => Clean l s ∧ a.trace.Ready s
  | .seq a b, s => a.Ready s ∧ b.Ready (run a.program s).1
  | .region _ r b, s => Clean r.layout s ∧ b.Ready s
  | .rootRegion _ _ b, s => Clean e.role s ∧ b.Ready s

/-- A prepared loan has a separate whole-region return obligation. Inner
occurrences must independently satisfy their own contracts. -/
def MixedBody.Closed {e : Authority Q} : MixedBody e → Prop
  | .gates .. | .arith .. | .transform .. | .phase .. => True
  | .seq a b => a.Closed ∧ b.Closed
  | .region _ r b => b.Closed ∧
      ∀ s, Clean r.layout s → b.Ready s → (run b.program s).1 = s
  | .rootRegion _ _ b => b.Closed ∧
      ∀ s, Clean e.role s → b.Ready s → (run b.program s).1 = s

/-- A rational exponent ledger for the ordered trace. The phase call reads its
actual entry, which may have been modified by any preceding data transforms.
Literal gate fragments contribute their own ledger. -/
def MixedBody.ledger {e : Authority Q} : MixedBody e → Bits Q → ℚ
  | .gates _ p _, s => (run p s).2
  | .arith .., _ | .transform .., _ => 0
  | .phase _ _ l _ f _, s => f (toLogical l s)
  | .seq a b, s => a.ledger s + b.ledger (run a.program s).1
  | .region _ _ b, s | .rootRegion _ _ b, s => b.ledger s

/-- Exact rational phase is a stronger leaf contract than physical equality
modulo turns. All other occurrence contracts are carried by the trace. -/
def MixedBody.ExactPhases {e : Authority Q} : MixedBody e → Prop
  | .phase _ _ l _ f a => Exact a.trace.program l f
  | .seq a b => a.ExactPhases ∧ b.ExactPhases
  | .region _ _ b | .rootRegion _ _ b => b.ExactPhases
  | .gates .. | .arith .. | .transform .. => True

theorem MixedBody.run_ledger {e : Authority Q} (t : MixedBody e) (s : Bits Q)
    (hr : t.Ready s) (he : t.ExactPhases) : (run t.program s).2 = t.ledger s := by
  induction t generalizing s with
  | gates => rfl
  | arith _ v => exact v.semantics.zero s
  | transform _ _ _ _ _ _ _ _ _ zero => exact zero s hr
  | phase _ _ _ _ _ a => exact congrArg Prod.snd (he s hr.1)
  | seq a b ia ib =>
    change (run (a.program ++ b.program) s).2 = _
    rw [run_append]
    exact congrArg₂ (· + ·) (ia s hr.1 he.1) (ib _ hr.2 he.2)
  | region _ _ _ ih => exact ih s hr.2 he
  | rootRegion _ _ _ ih => exact ih s hr.2 he

theorem MixedBody.permitted {e : Authority Q} (t : MixedBody e) :
    ∀ g ∈ t.program, Permitted e g := by
  induction t with
  | gates _ _ h => exact h
  | arith a _ => exact fun g hg => permitted_up a.binding (a.permitted g hg)
  | transform _ _ _ b _ hp _ _ _ _ => exact fun g hg => permitted_up b (hp g hg)
  | phase _ _ _ b _ a => exact fun g hg => permitted_up b (Trace.permitted a.authorized g hg)
  | seq _ _ ha hb => exact fun g hg => (List.mem_append.mp hg).elim (ha g) (hb g)
  | region _ r _ ih => exact fun g hg => r.permitted (ih g hg)
  | rootRegion _ r _ ih => exact fun g hg => r.permitted (ih g hg)

/-- Serialized offers additionally associate clean loans with an immediate
caller-clean role and keep all offered workspace separate from logical wires. -/
structure StrictOffer (e : Authority Q) (g : Grant Q) (l : Layout Q) : Prop where
  parentClean : ∀ q, q ∈ g.clean → e.role q = .clean
  separate : ∀ q, q ∈ g.clean ∪ g.dirty → l q ≠ .data ∧ l q ≠ .control

def Trace.StrictLoans (e : Authority Q) : Trace Q → Prop
  | .gates _ => True
  | .seq a b => a.StrictLoans e ∧ b.StrictLoans e
  | .call _ g l _ b => StrictOffer e g l ∧ b.StrictLoans (childAuthority e g l)

/-- The root region consumes the very supply admitted at invocation. Only
ordinary explicitly bound regions are available at nested call sites. -/
def MixedBody.StrictLoans {e : Authority Q} : MixedBody e → Option (RootSupply Q) → Prop
  | .gates .., _ => True
  | .arith a _, _ => StrictOffer e a.grant a.layout
  | .transform _ g l _ _ _ _ _ _ _, _ => StrictOffer e g l
  | .phase _ g l _ _ a, _ => StrictOffer e g l ∧ a.trace.StrictLoans (childAuthority e g l)
  | .seq a b, _ => a.StrictLoans none ∧ b.StrictLoans none
  | .region _ r b, _ => StrictOffer e r.grant r.layout ∧ b.StrictLoans none
  | .rootRegion _ r b, supply => supply = some r.supply ∧ b.StrictLoans none

structure MixedTrace (e : Authority Q) where
  body : MixedBody e
  closed : body.Closed

namespace MixedTrace

variable {e : Authority Q}

abbrev program (t : MixedTrace e) := t.body.program
abbrev Ready (t : MixedTrace e) := t.body.Ready
theorem permitted (t : MixedTrace e) : ∀ g ∈ t.program, Permitted e g := t.body.permitted
theorem valid (t : MixedTrace e) : Valid t.program := fun g hg => (t.permitted g hg).1

def gates (e : Authority Q) (p : Circuit Q) (allowed : ∀ u ∈ p, Permitted e u) : MixedTrace e :=
  ⟨.gates e p allowed, trivial⟩

def nil (e : Authority Q) : MixedTrace e := gates e [] (by simp)

def arith (a : ArithmeticCall e) {c : Q} {src dst : List Q} {k : ℤ}
    (v : a.ScaledAddView c src dst k) : MixedTrace e := ⟨.arith a v, trivial⟩

def transform (id : String) (g : Grant Q) (l : Layout Q) (b : Binding e g l)
    (p : Circuit Q) (allowed : ∀ u ∈ p, Permitted (childAuthority e g l) u)
    (dst : List Q) (data : ∀ q ∈ dst, l q = .data)
    (frame : ∀ s, Clean l s → ∀ q, q ∉ dst → (run p s).1 q = s q)
    (zero : ∀ s, Clean l s → (run p s).2 = 0) : MixedTrace e :=
  ⟨.transform id g l b p allowed dst data frame zero, trivial⟩

def phase (id : String) (g : Grant Q) (l : Layout Q) (b : Binding e g l)
    (f : Logical l → ℚ) (a : Certified (childAuthority e g l) f) : MixedTrace e :=
  ⟨.phase id g l b f a, trivial⟩

def seq (a b : MixedTrace e) : MixedTrace e := ⟨.seq a.body b.body, a.closed, b.closed⟩

def sequence (e : Authority Q) : List (MixedTrace e) → MixedTrace e
  | [] => nil e
  | a :: rest => seq a (sequence e rest)

def region (id : String) (r : PreparedScope e) (body : MixedTrace r.authority)
    (returns : ∀ s, Clean r.layout s → body.Ready s → (run body.program s).1 = s) : MixedTrace e :=
  ⟨.region id r body.body, body.closed, returns⟩

def rootRegion (id : String) (r : RootPreparedScope e) (body : MixedTrace r.authority)
    (returns : ∀ s, Clean e.role s → body.Ready s → (run body.program s).1 = s) : MixedTrace e :=
  ⟨.rootRegion id r body.body, body.closed, returns⟩

theorem phase_ready (id : String) (g : Grant Q) (l : Layout Q) (b : Binding e g l)
    (f : Logical l → ℚ) (a : Certified (childAuthority e g l) f) (s : Bits Q)
    (hs : Clean l s) : (phase id g l b f a).Ready s := ⟨hs, a.ready s hs⟩

/-- Even a fully authorized phase call is unavailable if a preceding transform
left just one of its selected clean wires nonzero. -/
theorem not_ready_after (a : MixedTrace e) (id : String) (g : Grant Q) (l : Layout Q)
    (b : Binding e g l) (f : Logical l → ℚ) (child : Certified (childAuthority e g l) f)
    (s : Bits Q) (q : Q) (hq : l q = .clean) (live : (run a.program s).1 q = true) :
    ¬(seq a (phase id g l b f child)).Ready s := by
  intro hr
  have hz := hr.2.1 q hq
  rw [live] at hz
  contradiction

theorem arith_return {a : ArithmeticCall e} {c : Q} {src dst : List Q} {k : ℤ}
    (v : a.ScaledAddView c src dst k) (s : Bits Q) (q : Q) (hq : a.layout q ≠ .data) :
    (run (arith a v).program s).1 q = s q := v.returned s q hq

/-- Readiness of the inverse is proved on the actual output of the middle trace. -/
theorem sandwich_ready (a b u : MixedTrace e) (s : Bits Q) (ha : a.Ready s)
    (hb : b.Ready (run a.program s).1) (hu : u.Ready (run b.program (run a.program s).1).1) :
    (seq a (seq b u)).Ready s := ⟨ha,hb,hu⟩

/-- Adjoints cancel their entire state and phase action. The middle effect is
evaluated at its entry after the full (possibly multi-occurrence) prefix. -/
theorem sandwich_run (a b u : MixedTrace e) (s : Bits Q) (angle : ℚ)
    (hi : u.program = inverse a.program)
    (hb : run b.program (run a.program s).1 = ((run a.program s).1, angle)) :
    run (seq a (seq b u)).program s = (s, angle) := by
  change run (a.program ++ (b.program ++ u.program)) s = _
  rw [run_append, run_append, hb, hi, run_inverse a.valid]
  apply Prod.ext
  · rfl
  · dsimp
    ring

theorem seq_run (a b : MixedTrace e) (s t v : Bits Q) (p q : ℚ)
    (ha : run a.program s = (t,p)) (hb : run b.program t = (v,q)) :
    run (seq a b).program s = (v,p+q) := by
  change run (a.program ++ b.program) s = _
  simp only [run_append,ha,hb]

structure Invocation (supply : RootSupply Q) (e : Authority Q) (f : Logical e.role → ℚ) where
  rootId : String
  admission : RootAdmission supply e
  trace : MixedTrace e
  ready : ∀ s, Clean e.role s → trace.Ready s
  exact : Exact trace.program e.role f
  loans : trace.body.StrictLoans (some supply)

theorem Invocation.support {supply : RootSupply Q} {f : Logical e.role → ℚ}
    (i : Invocation supply e f) :
    Supported i.trace.program ((supply.data ∪ supply.controls) ∪ (supply.grant.clean ∪ supply.grant.dirty)) :=
  fun g hg _ hq => i.admission.access ((i.trace.permitted g hg).2.1 hq)

theorem Invocation.reference {R : Type} {supply : RootSupply Q} {f : Logical e.role → ℚ}
    (i : Invocation supply e f) (ψ : Payload e.role × R → ℂ) :
    evolve i.trace.program i.trace.valid (embed e.role ψ) = embed e.role (ideal e.role f ψ) :=
  i.exact.physical.reference i.trace.valid ψ

#print axioms MixedBody.run_ledger
#print axioms MixedBody.permitted
#print axioms PreparedScope.provenance
#print axioms RootPreparedScope.provenance
#print axioms not_ready_after
#print axioms arith_return
#print axioms sandwich_run
#print axioms Invocation.reference

end MixedTrace
end PhaseProduct.Physical
