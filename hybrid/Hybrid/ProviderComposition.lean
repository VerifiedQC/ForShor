import Hybrid.PhaseProvider
import Hybrid.AuthorityTransport

namespace Hybrid
open PhaseProduct.Physical
open PhaseProduct.Physical.KMY

/-- A restoring subslot with its complete scoped implementation. No workspace
is added by this composition; inner input loans remain in the supplied trace. -/
structure PhasePart (parent : PhaseSite) where
  site : PhaseSite
  provider : PhaseProvider site
  root : provider.authority = site.rootAuthority
  control : site.control = parent.control
  left : site.left ⊆ parent.left
  right : site.right ⊆ parent.right

namespace PhasePart
variable {parent : PhaseSite}

def grant : Grant Nat := {}

theorem data_sub (p : PhasePart parent) : p.site.left ++ p.site.right ⊆ parent.left ++ parent.right := by
  intro q hq
  exact (List.mem_append.mp hq).elim
    (fun h => List.mem_append_left _ (p.left h))
    (fun h => List.mem_append_right _ (p.right h))

theorem binding (p : PhasePart parent) :
    Binding parent.rootAuthority grant p.site.rootAuthority.role := by
  constructor
  · simp [grant,Grant.WellFormed]
  · simp [grant]
  · intro q hq
    by_cases hc : q ∈ p.site.control
    · have hp : parent.rootAuthority.role q = .control :=
        (parent.root_control_role q).mpr (p.control ▸ hc)
      simp [Authority.access,hp]
    · have hd : q ∈ p.site.left ++ p.site.right := by
        by_contra hn
        have hc' : p.site.control ≠ some q := by simpa using hc
        have hn' : ¬(q ∈ p.site.left ∨ q ∈ p.site.right) := by simpa using hn
        exact hq (by simp [PhaseSite.rootAuthority,hc',hn'])
      have hp := p.data_sub hd
      change parent.rootAuthority.role q ≠ .frame
      simp only [PhaseSite.rootAuthority]
      split <;> simp_all
  · intro q hq
    exact (p.site.root_noDirty q hq).elim
  · intro q hq
    exact (p.site.root_noClean q hq).elim
  · intro q hq _
    apply (p.site.root_control_role q).mpr
    rw [p.control]
    exact (parent.root_control q).mp hq
  · intro q hq
    exact hq.elim (fun h => (parent.root_noClean q h).elim)
      (fun h => (parent.root_noDirty q h).elim)

theorem equivalent (p : PhasePart parent) :
    AuthorityEquiv p.provider.authority
      (childAuthority parent.rootAuthority grant p.provider.authority.role) := by
  rw [p.root]
  refine ⟨rfl, ?_, ?_⟩
  · ext q
    rw [p.site.root_control]
    change q ∈ p.site.control ↔ q ∈ parent.rootAuthority.controls ∨
      p.site.rootAuthority.role q = .control ∨ parent.rootAuthority.origin q = .rootControl
    rw [parent.root_control,p.site.root_control_role,p.control]
    constructor
    · exact fun h => Or.inl h
    · rintro (h|h|h)
      · exact h
      · exact h
      · by_contra hn
        simp only [PhaseSite.rootAuthority,hn,ite_false] at h
        split at h <;> contradiction
  · ext q
    simp [PhaseSite.rootAuthority,childAuthority,grant]

def trace (p : PhasePart parent) : Trace Nat := p.provider.call grant

theorem authorized (p : PhasePart parent) : p.trace.Authorized parent.rootAuthority := by
  refine ⟨?_, Trace.authorized_transport p.equivalent p.provider.authorized,
    p.provider.certified.correct⟩
  simpa only [p.root] using p.binding

theorem strict (p : PhasePart parent) : p.trace.StrictLoans parent.rootAuthority := by
  refine ⟨?_,Trace.strictLoans_transport p.equivalent p.provider.loans⟩
  constructor <;> simp [grant]

theorem noClean (p : PhasePart parent) : p.provider.NoClean := by
  rw [PhaseProvider.NoClean,p.root]
  exact p.site.root_noClean

theorem ready (p : PhasePart parent) (s : Bits Nat) : p.trace.Ready s :=
  ⟨fun q h => (p.noClean q h).elim,
   p.provider.ready s (fun q h => (p.noClean q h).elim)⟩

theorem exact (p : PhasePart parent) (s : Bits Nat) :
    run p.trace.program s = (s,p.site.exponent s) :=
  p.provider.exact s (fun q h => (p.noClean q h).elim)

end PhasePart

namespace PhaseComposition
variable {site : PhaseSite}

def trace : List (PhasePart site) → Trace Nat
  | [] => .gates []
  | p::ps => .seq p.trace (trace ps)

def exponent (ps : List (PhasePart site)) (s : Bits Nat) : ℚ :=
  (ps.map fun p => p.site.exponent s).sum

theorem authorized (ps : List (PhasePart site)) : (trace ps).Authorized site.rootAuthority := by
  induction ps with
  | nil => simp [trace,Trace.Authorized]
  | cons p ps ih => exact ⟨p.authorized,ih⟩

theorem strict (ps : List (PhasePart site)) : (trace ps).StrictLoans site.rootAuthority := by
  induction ps with
  | nil => trivial
  | cons p ps ih => exact ⟨p.strict,ih⟩

theorem exact (ps : List (PhasePart site)) (s : Bits Nat) :
    run (trace ps).program s = (s,exponent ps s) := by
  induction ps with
  | nil => simp [trace,Trace.program,exponent]
  | cons p ps ih =>
    simp only [trace,Trace.program,run_append,p.exact,ih,exponent,List.map_cons,List.sum_cons]

theorem ready (ps : List (PhasePart site)) (s : Bits Nat) : (trace ps).Ready s := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨p.ready s, ?_⟩
    simpa only [p.exact] using ih

/-- All original nested calls survive; composition is not flattening away leases. -/
def provider (site : PhaseSite) (apart : site.Apart) (ps : List (PhasePart site))
    (sum_phase : ∀ s, exponent ps s = site.exponent s) : PhaseProvider site where
  authority := site.rootAuthority
  apart := apart
  dataRoles := site.root_data apart
  controlRoles := site.root_control_role
  trace := trace ps
  authorized := authorized ps
  loans := strict ps
  ready s _ := ready ps s
  exact s _ := by rw [exact,sum_phase]

end PhaseComposition

/-- Bilinear rectangular decomposition without preparing any extra word. -/
theorem rectangular_phase (x0 x1 z0 z1 : List Nat) (s : Bits Nat) (c : Option Nat) (phi : ℚ) :
    phi * enableBit c s * value (x0++x1) s * value (z0++z1) s =
      phi * enableBit c s * value x0 s * value z0 s +
      (phi * 2^z0.length) * enableBit c s * value x0 s * value z1 s +
      (phi * 2^x0.length) * enableBit c s * value x1 s * value z0 s +
      (phi * 2^(x0.length+z0.length)) * enableBit c s * value x1 s * value z1 s := by
  rw [value_append,value_append,pow_add]
  ring

#print axioms PhasePart.equivalent
#print axioms PhasePart.authorized
#print axioms PhasePart.strict
#print axioms PhaseComposition.exact
#print axioms PhaseComposition.provider
#print axioms rectangular_phase
end Hybrid
