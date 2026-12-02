import PhaseProduct.Physical.Composition

namespace PhaseProduct.Physical

variable {Q : Type} [DecidableEq Q]

/-- Physical equality permits all exact identities of the ideal phase gate. -/
def PhysicalExact (p : Circuit Q) (l : Layout Q) (f : Logical l → ℚ) : Prop :=
  ∀ s, Clean l s → (run p s).1 = s ∧ unitPhase (run p s).2 = unitPhase (f (toLogical l s))

theorem Exact.physical {p : Circuit Q} {l : Layout Q} {f : Logical l → ℚ}
    (h : Exact p l f) : PhysicalExact p l f := by
  intro s hs
  rw [h s hs]
  exact ⟨rfl,rfl⟩

theorem PhysicalExact.append {l : Layout Q} {p q : Circuit Q} {f g : Logical l → ℚ}
    (hp : PhysicalExact p l f) (hq : PhysicalExact q l g) :
    PhysicalExact (p ++ q) l (fun v => f v + g v) := by
  intro s hs
  obtain ⟨hp',hφ⟩ := hp s hs
  obtain ⟨hq',hψ⟩ := hq s hs
  simp [run_append,hp',hq',unitPhase_add,hφ,hψ]

theorem PhysicalExact.reference {R : Type} {p : Circuit Q} {l : Layout Q} {f : Logical l → ℚ}
    (hw : PhysicalExact p l f) (hv : Valid p) (ψ : Payload l × R → ℂ) :
    evolve p hv (embed l ψ) = embed l (ideal l f ψ) := by
  funext ⟨t,r⟩
  obtain ⟨s,hs⟩ := (basisEquiv p hv).surjective t
  change (run p s).1 = t at hs
  subst t
  rw [evolve_at]
  by_cases h : Clean l s
  · obtain ⟨he,hφ⟩ := hw s h
    simp [he,hφ,embed,h,ideal,clean_decode h]
  · have ho : ¬Clean l (run p s).1 := by
      intro ht
      have he := (basisEquiv p hv).injective (hw (run p s).1 ht).1
      exact h (he ▸ ht)
    rw [embed_outside _ _ _ _ h, embed_outside _ _ _ _ ho, mul_zero]

theorem unitPhase_one : unitPhase 1 = -1 := by
  simpa [unitPhase, PhaseProduct.phase, mul_comm] using Complex.exp_pi_mul_I

theorem unitPhase_period (a : ℚ) (n : ℤ) : unitPhase (a + 2*n) = unitPhase a := by
  rw [unitPhase_add]
  have h : unitPhase (2*n) = 1 := by
    unfold unitPhase PhaseProduct.phase
    convert Complex.exp_int_mul_two_pi_mul_I n using 2
    push_cast
    ring
  rw [h,mul_one]

theorem dirty_full_turn (q : Q) (l : Layout Q) :
    PhysicalExact [.phase q 2] l (fun _ => 0) := by
  intro s _
  have h := unitPhase_period 0 1
  cases hs : s q <;> simp_all [run, Gate.step, Gate.angle]

/-- A residual Z on an unconstrained dirty input fails exact identity. -/
theorem dirty_half_turn_rejected {l : Layout Q} {q : Q} (hq : l q = .dirty) :
    ¬PhysicalExact [.phase q 1] l (fun _ => 0) := by
  intro h
  let s : Bits Q := fun r => decide (r = q)
  have hc : Clean l s := by
    intro r hr
    have hn : r ≠ q := by rintro rfl; simp_all
    simp [s,hn]
  have hz := (h s hc).2
  have hz' : unitPhase 1 = unitPhase 0 := by simpa [run,Gate.angle,s] using hz
  rw [unitPhase_one] at hz'
  norm_num [unitPhase, PhaseProduct.phase] at hz'

/-- A fixed classical construction tree. Its grant, roles, semantic effect and
body are selected once for an occurrence, prior to supplying a quantum input. -/
inductive Trace (Q : Type) where
  | gates (p : Circuit Q)
  | seq (first second : Trace Q)
  | call (id : String) (g : Grant Q) (l : Layout Q) (f : Logical l → ℚ) (body : Trace Q)

def Trace.program : Trace Q → Circuit Q
  | .gates p => p
  | .seq a b => a.program ++ b.program
  | .call _ _ _ _ b => b.program

def Trace.Authorized (e : Authority Q) : Trace Q → Prop
  | .gates p => ∀ g ∈ p, Permitted e g
  | .seq a b => a.Authorized e ∧ b.Authorized e
  | .call _ g l f b => Binding e g l ∧ b.Authorized (childAuthority e g l) ∧ PhysicalExact b.program l f

def Trace.Ready : Trace Q → Bits Q → Prop
  | .gates _, _ => True
  | .seq a b, s => a.Ready s ∧ b.Ready (run a.program s).1
  | .call _ _ l _ b, s => Clean l s ∧ b.Ready s

theorem Trace.permitted {e : Authority Q} {t : Trace Q} (h : t.Authorized e) :
    ∀ g ∈ t.program, Permitted e g := by
  induction t generalizing e with
  | gates => exact h
  | seq a b ia ib =>
    intro g hg
    exact (List.mem_append.mp hg).elim (ia h.1 g) (ib h.2 g)
  | call id grant l f b ih =>
    intro g hg
    obtain ⟨hv, ha, hc⟩ := ih h.2.1 g hg
    exact ⟨hv,fun q hq => h.1.confined q (ha hq),fun q hq H => hc q hq (Or.inl H)⟩

/-- Conditional provider certification under the given authority. Root invocations
must separately establish caller-supplied authority with `RootAdmission`. -/
structure Certified (e : Authority Q) (f : Logical e.role → ℚ) where
  trace : Trace Q
  authorized : trace.Authorized e
  ready : ∀ s, Clean e.role s → trace.Ready s
  correct : PhysicalExact trace.program e.role f

variable {e : Authority Q} {f g : Logical e.role → ℚ}

theorem Certified.valid (a : Certified e f) : Valid a.trace.program :=
  fun g hg => (Trace.permitted a.authorized g hg).1

theorem Certified.supported (a : Certified e f) : Supported a.trace.program e.access :=
  fun g hg => (Trace.permitted a.authorized g hg).2.1

theorem Certified.reference {R : Type} (a : Certified e f) (ψ : Payload e.role × R → ℂ) :
    evolve a.trace.program a.valid (embed e.role ψ) = embed e.role (ideal e.role f ψ) :=
  a.correct.reference a.valid ψ

def Certified.seq (a : Certified e f) (b : Certified e g) :
    Certified e (fun u => f u + g u) where
  trace := .seq a.trace b.trace
  authorized := ⟨a.authorized,b.authorized⟩
  ready s hs := ⟨a.ready s hs, by rw [(a.correct s hs).1]; exact b.ready s hs⟩
  correct := a.correct.append b.correct

theorem bound_replacement {e : Authority Q} {g : Grant Q} {l : Layout Q} {f : Logical l → ℚ}
    (id : String) (b : Binding e g l) (old new : Certified (childAuthority e g l) f) :
    (Trace.call id g l f new.trace).Authorized e ∧
    (∀ s, Clean l s → (Trace.call id g l f new.trace).Ready s) ∧
    (∀ (R : Type) (ψ : Payload l × R → ℂ),
      evolve old.trace.program old.valid (embed l ψ) = evolve new.trace.program new.valid (embed l ψ)) :=
  ⟨⟨b,new.authorized,new.correct⟩, fun s hs => ⟨hs,new.ready s hs⟩,
    fun _ ψ => (old.reference ψ).trans (new.reference ψ).symm⟩

/-- Two independently named children may sequentially bind the same wire. The
second starts in the parent's saved entry basis state and both phases are retained. -/
theorem scoped_returns {e : Authority Q} {g h : Grant Q} {l m : Layout Q}
    {f : Logical l → ℚ} {v : Logical m → ℚ} (first second : String)
    (bl : Binding e g l) (bm : Binding e h m)
    (a : Certified (childAuthority e g l) f) (b : Certified (childAuthority e h m) v)
    (s : Bits Q) (hl : Clean l s) (hm : Clean m s) :
    let t := Trace.seq (.call first g l f a.trace) (.call second h m v b.trace)
    t.Authorized e ∧ t.Ready s ∧ (run t.program s).1 = s ∧
      unitPhase (run t.program s).2 = unitPhase (f (toLogical l s) + v (toLogical m s)) := by
  obtain ⟨ha,hφ⟩ := a.correct s hl
  obtain ⟨hb,hψ⟩ := b.correct s hm
  refine ⟨⟨⟨bl,a.authorized,a.correct⟩,bm,b.authorized,b.correct⟩,?_,?_,?_⟩
  · exact ⟨⟨hl,a.ready s hl⟩, by simpa only [Trace.Ready, Trace.program, ha] using And.intro hm (b.ready s hm)⟩
  · simp only [Trace.program,run_append,ha,hb]
  · simp only [Trace.program,run_append,ha,unitPhase_add,hφ,hψ,childAuthority]

/-- Declarations of the physical caller. Workspace offers and delegation rights
are explicit, including at the root. Unlisted physical wires are protected. -/
structure RootSupply (Q : Type) where
  data : Set Q
  controls : Set Q
  grant : Grant Q := {}

def RootSupply.OriginAt (s : RootSupply Q) (q : Q) : Origin → Prop
  | .rootData => q ∈ s.data
  | .rootControl => q ∈ s.controls
  | .callerClean => q ∈ s.grant.clean
  | .callerArbitrary => q ∈ s.grant.dirty
  | .protected => q ∉ s.data ∪ s.controls ∧ q ∉ s.grant.clean ∪ s.grant.dirty

structure RootAdmission (s : RootSupply Q) (e : Authority Q) : Prop where
  wellFormed : s.grant.WellFormed
  separated : (∀ q ∈ s.data, q ∉ s.controls) ∧
    (∀ q ∈ s.data ∪ s.controls, q ∉ s.grant.clean ∪ s.grant.dirty)
  dataRole : ∀ q, e.role q = .data ↔ q ∈ s.data
  controlRole : ∀ q, e.role q = .control ↔ q ∈ s.controls
  cleanRole : ∀ q, e.role q = .clean → q ∈ s.grant.clean
  dirtyRole : ∀ q, e.role q = .dirty → q ∈ s.grant.clean ∪ s.grant.dirty
  origin : ∀ q, s.OriginAt q (e.origin q)
  locked : ∀ q, q ∈ e.locked ↔ q ∈ s.controls
  delegate : e.delegate ⊆ s.grant.delegate

omit [DecidableEq Q] in
theorem RootAdmission.access {s : RootSupply Q} {e : Authority Q} (h : RootAdmission s e) :
    e.access ⊆ (s.data ∪ s.controls) ∪ (s.grant.clean ∪ s.grant.dirty) := by
  intro q hq
  cases hr : e.role q with
  | data => exact Or.inl (Or.inl ((h.dataRole q).mp hr))
  | control => exact Or.inl (Or.inr ((h.controlRole q).mp hr))
  | clean => exact Or.inr (Or.inl (h.cleanRole q hr))
  | dirty => exact Or.inr (h.dirtyRole q hr)
  | frame => exact False.elim (hq hr)

omit [DecidableEq Q] in
theorem RootAdmission.protected_frame {s : RootSupply Q} {e : Authority Q} (h : RootAdmission s e)
    {q : Q} (ho : e.origin q = .protected) : e.role q = .frame := by
  by_contra hr
  have H := h.origin q
  rw [ho] at H
  exact (h.access hr).elim H.1 H.2

omit [DecidableEq Q] in
theorem protected_dirty_denied (s : RootSupply Q) {e : Authority Q} {q : Q}
    (origin : e.origin q = .protected) (role : e.role q = .dirty) : ¬RootAdmission s e := by
  intro admission
  have hf := admission.protected_frame origin
  rw [role] at hf
  contradiction

structure Invocation (s : RootSupply Q) (e : Authority Q) (f : Logical e.role → ℚ) where
  admission : RootAdmission s e
  provider : Certified e f

theorem Invocation.strict_support {s : RootSupply Q} {e : Authority Q} {f : Logical e.role → ℚ}
    (a : Invocation s e f) (hc : s.grant.clean = ∅) (hd : s.grant.dirty = ∅) :
    Supported a.provider.trace.program (s.data ∪ s.controls) := by
  intro g hg q hq
  have h := a.admission.access (a.provider.supported g hg hq)
  simpa [hc,hd] using h

theorem Invocation.clean_return {s : RootSupply Q} {e : Authority Q} {f : Logical e.role → ℚ}
    (a : Invocation s e f) (u : Bits Q) (hu : ∀ q ∈ s.grant.clean, u q = false) :
    ∀ q ∈ s.grant.clean, (run a.provider.trace.program u).1 q = false := by
  have h : Clean e.role u := fun q hq => hu q (a.admission.cleanRole q hq)
  rw [(a.provider.correct u h).1]
  exact hu

/- A clean-only offer can fund a dirty loan that actually toggles and restores
the physical qubit. The exact certificate holds for both dirty input labels. -/
namespace CleanLoan

def owner : Authority Unit := ⟨fun _ => .clean, fun _ => .callerClean, ∅, Set.univ⟩
def offer : Grant Unit := {clean := Set.univ}
def layout : Layout Unit := fun _ => .dirty
def body : Trace Unit := .gates [.x (),.x ()]

theorem binding : Binding owner offer layout := by
  constructor <;> simp [Grant.WellFormed, owner,offer,layout,Authority.mayLend,Authority.controls,
    Authority.access,Authority.workspace]

def provider : Certified (childAuthority owner offer layout) (fun _ => 0) where
  trace := body
  authorized := by
    simp [body, Trace.Authorized, Permitted, Gate.Valid, Gate.address, Gate.writes, childAuthority,
      owner, layout, Authority.access, Authority.controls]
  ready _ _ := trivial
  correct := Exact.physical (by
    intro s _
    apply Prod.ext
    · funext q
      cases q
      simp [body,Trace.program,run,Gate.step]
    · simp [body,Trace.program,run,Gate.angle])

theorem clean_to_dirty :
    (Trace.call "clean-as-dirty" offer layout (fun _ => 0) body).Authorized owner ∧
    ∀ s : Bits Unit, s () = false → (run body.program s).1 () = false := by
  refine ⟨⟨binding,provider.authorized,provider.correct⟩,?_⟩
  intro s h
  have H := (provider.correct s (by simp [Clean,childAuthority,layout])).1
  change (run body.program s).1 = s at H
  rw [H,h]

end CleanLoan
end PhaseProduct.Physical
