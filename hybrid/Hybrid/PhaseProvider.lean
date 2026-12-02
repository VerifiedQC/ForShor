import Hybrid.PhysicalTransport
import PhaseProduct.Physical.GridSlot
import PhaseProduct.Physical.MixedTrace
import PhaseProduct.Physical.Policy

namespace Hybrid
open Shor ArithmeticAQFT PhaseProduct PhaseProduct.Physical
open PhaseProduct.Physical.KMY

/-- The policy is selected per occurrence. Coefficients are in pi units. -/
structure PhaseSite where
  id : String
  left : List Nat
  right : List Nat
  control : Option Nat
  coefficient : ℚ
  deriving DecidableEq

def PhaseSite.fromTurns (id : String) (left right : List Nat)
    (control : Option Nat) (turns : ℚ) : PhaseSite :=
  ⟨id,left,right,control,2*turns⟩

def PhaseSite.exponent (a : PhaseSite) (s : Bits Nat) : ℚ :=
  a.coefficient * enableBit a.control s * value a.left s * value a.right s

def PhaseSite.slot (a : PhaseSite) : Slot :=
  unsignedSlot a.control a.left a.right a.coefficient

def PhaseSite.Apart (a : PhaseSite) : Prop :=
  a.left.Nodup ∧ a.right.Nodup ∧ KMY.Apart a.control a.left a.right


/-- The two libraries read the same ordered little-endian physical list. -/
theorem value_physicalBits (xs : List Nat) (b : Model.ModelBasis) :
    KMY.value xs (physicalBits b) = (Model.toNatList xs b : ℚ) := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [KMY.value,Model.toNatList_cons,ih]
    change bitVal (b q) + 2 * (Model.toNatList xs b : ℚ) = (Nat.bit (b q) (Model.toNatList xs b) : ℚ)
    cases b q <;> simp [bitVal,Nat.bit] <;> ring

theorem value_register (r : Reg) (b : Model.ModelBasis) :
    KMY.value r.qubits (physicalBits b) = (RegEncoding.toNat r b : ℚ) :=
  value_physicalBits r.qubits b

#print axioms value_register

/-- A concrete provider for the exact named slot. The trace is retained at
every nested call and the circuit is derived from that trace, not supplied
as an unrelated implementation. -/
structure PhaseProvider (site : PhaseSite) where
  authority : Authority Nat
  apart : site.Apart
  dataRoles : ∀ q, authority.role q = .data ↔ q ∈ site.left ++ site.right
  controlRoles : ∀ q, authority.role q = .control ↔ q ∈ site.control
  trace : Trace Nat
  authorized : trace.Authorized authority
  loans : trace.StrictLoans authority
  ready : ∀ s, Clean authority.role s → trace.Ready s
  exact : ∀ s, Clean authority.role s → run trace.program s = (s,site.exponent s)

namespace PhaseProvider
variable {site : PhaseSite}

def program (p : PhaseProvider site) : Circuit Nat := p.trace.program

def circuit (p : PhaseProvider site) : LowGate := lowerPhysical p.program

theorem valid (p : PhaseProvider site) : Valid p.program :=
  fun g hg => (Trace.permitted p.authorized g hg).1

theorem support (p : PhaseProvider site) :
    ∀ q ∈ p.circuit.usedQubits, q ∈ p.authority.access :=
  lowerPhysical_confined (fun g hg => (Trace.permitted p.authorized g hg).2.1)

theorem protected_control (p : PhaseProvider site) {g : PhaseProduct.Physical.Gate Nat}
    (hg : g ∈ p.program) {q : Nat} (hq : q ∈ g.writes) : q ∉ p.authority.controls :=
  (Trace.permitted p.authorized g hg).2.2 _ hq

theorem eval_ket (p : PhaseProvider site) (b : Model.ModelBasis)
    (hc : Clean p.authority.role (physicalBits b)) :
    evalLowCLM p.circuit (Model.ket b) =
      PhaseProduct.phase 1 (site.exponent (physicalBits b)) • Model.ket b :=
  lowerPhysical_ket p.valid (p.exact _ hc)

theorem eval_clean_state (p : PhaseProvider site) (ψ : Model.State)
    (hc : ∀ b ∈ ψ.support, Clean p.authority.role (physicalBits b)) :
    evalLowCLM p.circuit ψ = diagonal (site.exponent ∘ physicalBits) ψ :=
  lowerPhysical_clean_state p.valid _ _ (fun b => p.exact (physicalBits b)) ψ hc

def NoClean (p : PhaseProvider site) : Prop := ∀ q, p.authority.role q ≠ .clean

theorem eval_ket_of_noClean (p : PhaseProvider site) (hc : p.NoClean)
    (b : Model.ModelBasis) :
    evalLowCLM p.circuit (Model.ket b) =
      PhaseProduct.phase 1 (site.exponent (physicalBits b)) • Model.ket b :=
  p.eval_ket b (fun q h => (hc q h).elim)

theorem eval_of_noClean (p : PhaseProvider site) (hc : p.NoClean) :
    (evalLowCLM p.circuit).toLinearMap = diagonal (site.exponent ∘ physicalBits) :=
  lowerPhysical_diagonal p.valid _ (fun b => p.exact (physicalBits b) (fun q h => (hc q h).elim))

theorem admitted_support (p : PhaseProvider site) (s : RootSupply Nat)
    (a : RootAdmission s p.authority) :
    ∀ q ∈ p.circuit.usedQubits, q ∈ (s.data ∪ s.controls) ∪ (s.grant.clean ∪ s.grant.dirty) :=
  fun q hq => a.access (p.support q hq)

/-- A call keeps the entire internal trace, the immediate caller's binding,
and the offered-loan conditions. The exponent reads only the named inputs. -/
def effect (p : PhaseProvider site) (u : Logical p.authority.role) : ℚ :=
  site.exponent (logicalBits p.authority.role u)

theorem effect_at (p : PhaseProvider site) (s : Bits Nat) :
    p.effect (toLogical p.authority.role s) = site.exponent s := by
  unfold effect PhaseSite.exponent
  have hl := value_agree site.left (logicalBits p.authority.role (toLogical p.authority.role s)) s
    (fun q hq => logicalBits_at _ _ (Or.inl ((p.dataRoles q).mpr (List.mem_append_left _ hq))))
  have hr := value_agree site.right (logicalBits p.authority.role (toLogical p.authority.role s)) s
    (fun q hq => logicalBits_at _ _ (Or.inl ((p.dataRoles q).mpr (List.mem_append_right _ hq))))
  have he : enableBit site.control (logicalBits p.authority.role (toLogical p.authority.role s)) =
      enableBit site.control s := by
    cases h : site.control with
    | none => simp [enableBit]
    | some c =>
      have hc := logicalBits_at p.authority.role s (Or.inr ((p.controlRoles c).mpr (by simp [h])))
      simp [enableBit,hc]
  rw [hl,hr,he]

def certified (p : PhaseProvider site) : Certified p.authority p.effect where
  trace := p.trace
  authorized := p.authorized
  ready := p.ready
  correct := Exact.physical (fun s h => by rw [p.effect_at]; exact p.exact s h)

theorem reference {R : Type} (p : PhaseProvider site) (ψ : Payload p.authority.role × R → ℂ) :
    evolve p.program p.valid (embed p.authority.role ψ) =
      embed p.authority.role (ideal p.authority.role p.effect ψ) :=
  p.certified.reference ψ

def call (p : PhaseProvider site) (g : Grant Nat) : Trace Nat :=
  .call site.id g p.authority.role p.effect p.trace

theorem call_authorized (p : PhaseProvider site) (parent : Authority Nat) (g : Grant Nat)
    (binding : Binding parent g p.authority.role)
    (authority : childAuthority parent g p.authority.role = p.authority) :
    (p.call g).Authorized parent := by
  change Binding parent g p.authority.role ∧
    p.trace.Authorized (childAuthority parent g p.authority.role) ∧
    PhysicalExact p.trace.program p.authority.role p.effect
  rw [authority]
  exact ⟨binding,p.authorized,p.certified.correct⟩

theorem call_ready (p : PhaseProvider site) (g : Grant Nat) (s : Bits Nat)
    (clean : Clean p.authority.role s) : (p.call g).Ready s :=
  ⟨clean,p.ready s clean⟩


section Supplied
variable {site : PhaseSite} {parent : Authority Nat} {grant : Grant Nat} {l : Layout Nat}
variable {v : GridView (childAuthority parent grant l) site.slot}
variable {literal : Circuit Nat}

private theorem matching_input (s : Bits Nat)
    (hl : ∀ i, v.left i = site.left.get i)
    (hr : ∀ i, v.right i = site.right.get i) (hc : v.control = site.control) :
    v.input (toLogical l s) = slotInput site.control site.left site.right site.coefficient s := by
  have left : (v.input (toLogical l s)).x = fun i => s (site.left.get i) := by
    funext i
    exact congrArg s (hl i)
  have right : (v.input (toLogical l s)).z = fun i => s (site.right.get i) := by
    funext i
    exact congrArg s (hr i)
  have ctrl : (v.input (toLogical l s)).control = site.control.elim true s := by
    rw [←hc]
    cases hh : v.control with
    | none => simp [GridView.input,hh]
    | some q =>
      have hq := v.semantic q (by simp [hh])
      simp [GridView.input,toLogical,hh,hq]
  cases h : v.input (toLogical l s) with
  | mk x z ctrl' =>
    rw [h] at left right ctrl
    change x = _ at left
    change z = _ at right
    change ctrl' = _ at ctrl
    rw [left,right,ctrl]
    rfl

/-- The fields of an existing supplied-policy occurrence, exposed here for
direct transport without compiling the rational-specific exporter. -/
structure PolicyOccurrence (parent : Authority Nat) (site : PhaseSite) (grant : Grant Nat)
    (layout : Layout Nat) (view : GridView (childAuthority parent grant layout) site.slot)
    (literal : Circuit Nat) where
  binding : Binding parent grant layout
  offer : StrictOffer parent grant layout
  trace : Trace Nat
  alignment : trace.program = literal
  authorized : trace.Authorized (childAuthority parent grant layout)
  loans : trace.StrictLoans (childAuthority parent grant layout)
  ready : ∀ s, Clean layout s → trace.Ready s
  exactLiteral : Exact literal layout (fun u => spec site.slot (view.input u))

/-- Import an actual supplied-policy occurrence. The site fixes the
coefficient, widths, control polarity and identity before adaptation. -/
def fromChild (h : site.Apart) (a : PolicyOccurrence parent site grant l v literal)
    (hl : ∀ i, v.left i = site.left.get i)
    (hr : ∀ i, v.right i = site.right.get i) (hc : v.control = site.control) :
    PhaseProvider site where
  authority := childAuthority parent grant l
  apart := h
  dataRoles := by
    intro q
    constructor
    · intro hq
      rcases v.dataCovered q hq with ⟨i,hi⟩ | ⟨i,hi⟩
      · rw [hl] at hi
        exact List.mem_append_left _ (hi ▸ List.get_mem ..)
      · rw [hr] at hi
        exact List.mem_append_right _ (hi ▸ List.get_mem ..)
    · intro hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨i,hi⟩ := List.get_of_mem hq
        rw [←hi]
        simpa only [hl i] using v.leftData i
      · obtain ⟨i,hi⟩ := List.get_of_mem hq
        rw [←hi]
        simpa only [hr i] using v.rightData i
  controlRoles := fun q => ⟨fun hq => hc ▸ v.controlCovered q hq,
    fun hq => v.semantic q (hc.symm ▸ hq)⟩
  trace := a.trace
  authorized := a.authorized
  loans := a.loans
  ready := a.ready
  exact s hc' := by
    rw [a.alignment,a.exactLiteral s hc']
    change (s,spec site.slot (v.input (toLogical l s))) = _
    rw [matching_input s hl hr hc]
    exact congrArg (fun θ : ℚ => (s,θ)) (slot_eq site.control site.left site.right site.coefficient s).symm

theorem fromChild_literal (h : site.Apart) (a : PolicyOccurrence parent site grant l v literal)
    (hl : ∀ i, v.left i = site.left.get i) (hr : ∀ i, v.right i = site.right.get i)
    (hc : v.control = site.control) : (fromChild h a hl hr hc).program = literal :=
  a.alignment

theorem fromChild_call (h : site.Apart) (a : PolicyOccurrence parent site grant l v literal)
    (hl : ∀ i, v.left i = site.left.get i) (hr : ∀ i, v.right i = site.right.get i)
    (hc : v.control = site.control) :
    let p := fromChild h a hl hr hc
    (p.call grant).Authorized parent ∧ (p.call grant).StrictLoans parent :=
  ⟨(fromChild h a hl hr hc).call_authorized parent grant a.binding rfl,⟨a.offer,a.loans⟩⟩

end Supplied

end PhaseProvider

#print axioms PhaseProvider.eval_clean_state
#print axioms PhaseProvider.eval_of_noClean
#print axioms PhaseProvider.admitted_support
#print axioms PhaseProvider.reference
#print axioms PhaseProvider.call_authorized
#print axioms PhaseProvider.fromChild_literal
#print axioms PhaseProvider.fromChild_call


namespace PhaseSite

def rootSupply (site : PhaseSite) : RootSupply Nat :=
  { data := {q | q ∈ site.left ++ site.right}
    controls := {q | q ∈ site.control} }

def rootAuthority (site : PhaseSite) : Authority Nat where
  role q := if q ∈ site.control then .control else if q ∈ site.left ++ site.right then .data else .frame
  origin q := if q ∈ site.control then .rootControl else if q ∈ site.left ++ site.right then .rootData else .protected
  locked := site.rootSupply.controls
  delegate := ∅

theorem root_control (site : PhaseSite) (q : Nat) :
    q ∈ site.rootAuthority.controls ↔ q ∈ site.control := by
  by_cases hc : site.control = some q <;>
    by_cases hd : q ∈ site.left ∨ q ∈ site.right <;>
    simp [Authority.controls,rootAuthority,rootSupply,hc,hd]

theorem controls_apart {site : PhaseSite} (h : site.Apart) {q : Nat}
    (hc : q ∈ site.control) : q ∉ site.left ++ site.right := by
  intro hm
  obtain ⟨hl,hr⟩ := h.2.2.2 q hc
  exact (List.mem_append.mp hm).elim (fun hq => hl q hq rfl) (fun hq => hr q hq rfl)

theorem root_data {site : PhaseSite} (h : site.Apart) (q : Nat) :
    site.rootAuthority.role q = .data ↔ q ∈ site.left ++ site.right := by
  by_cases hc : site.control = some q
  · have hq : q ∉ site.left ++ site.right := controls_apart h (by simpa)
    simpa [rootAuthority,hc] using hq
  · by_cases hd : q ∈ site.left ∨ q ∈ site.right <;>
      simp [rootAuthority,hc,hd]

theorem root_control_role (site : PhaseSite) (q : Nat) :
    site.rootAuthority.role q = .control ↔ q ∈ site.control := by
  by_cases hc : site.control = some q <;>
    by_cases hd : q ∈ site.left ∨ q ∈ site.right <;>
    simp [rootAuthority,hc,hd]

theorem root_noClean (site : PhaseSite) (q : Nat) : site.rootAuthority.role q ≠ .clean := by
  by_cases hc : site.control = some q <;>
    by_cases hd : q ∈ site.left ∨ q ∈ site.right <;>
    simp [rootAuthority,hc,hd]

theorem root_noDirty (site : PhaseSite) (q : Nat) : site.rootAuthority.role q ≠ .dirty := by
  by_cases hc : site.control = some q <;>
    by_cases hd : q ∈ site.left ∨ q ∈ site.right <;>
    simp [rootAuthority,hc,hd]

theorem root_admitted {site : PhaseSite} (h : site.Apart) :
    RootAdmission site.rootSupply site.rootAuthority := by
  constructor
  · simp [rootSupply, Grant.WellFormed]
  · exact ⟨fun _ hw hc => controls_apart h hc hw, by simp [rootSupply]⟩
  · exact root_data h
  · exact root_control_role site
  · exact fun q hq => (root_noClean site q hq).elim
  · exact fun q hq => (root_noDirty site q hq).elim
  · intro q
    by_cases hc : site.control = some q <;>
      by_cases hd : q ∈ site.left ∨ q ∈ site.right <;>
      simp [rootAuthority,rootSupply,RootSupply.OriginAt,hc,hd]
  · intro q
    rfl
  · simp [rootSupply,rootAuthority]

/-- The explicit direct-grid provider uses only the named operands and enable. -/
def grid (site : PhaseSite) (h : site.Apart) : PhaseProvider site where
  authority := site.rootAuthority
  apart := h
  dataRoles := root_data h
  controlRoles := root_control_role site
  trace := .gates (product site.control site.left site.right site.coefficient)
  authorized := by
    change ∀ g ∈ product site.control site.left site.right site.coefficient, Permitted site.rootAuthority g
    have ha : ∀ q ∈ site.left ++ site.right, q ∈ site.rootAuthority.access := fun q hq =>
      by simp [Authority.access,(root_data h q).mpr hq]
    have hc : ∀ q ∈ site.control, q ∈ site.rootAuthority.access := fun q hq =>
      by simp [Authority.access,(root_control_role site q).mpr hq]
    have ⟨hv,hs⟩ := safe_product h.2.2 hc
      (fun q hq => ha q (List.mem_append_left _ hq))
      (fun q hq => ha q (List.mem_append_right _ hq)) site.coefficient
    have hw := writes_product site.control site.left site.right site.coefficient
      {q | q ∉ site.rootAuthority.controls}
      (fun q hq hc => controls_apart h ((root_control site q).mp hc) (List.mem_append_left _ hq))
      (fun q hq hc => controls_apart h ((root_control site q).mp hc) (List.mem_append_right _ hq))
    exact fun g hg => ⟨hv g hg,hs g hg,hw g hg⟩
  loans := trivial
  ready _ _ := trivial
  exact s _ := run_product h.2.2 _ s

theorem grid_noClean (site : PhaseSite) (h : site.Apart) : (site.grid h).NoClean :=
  root_noClean site

theorem grid_support (site : PhaseSite) (h : site.Apart) :
    ∀ q ∈ (site.grid h).circuit.usedQubits, q ∈ site.left ++ site.right ∨ q ∈ site.control := by
  intro q hq
  have hc := (site.grid h).admitted_support _ (root_admitted h) q hq
  simpa [rootSupply] using hc

end PhaseSite

#print axioms PhaseSite.grid_noClean
#print axioms PhaseSite.grid_support


/-- Selection outcomes distinguish a slot mismatch from a provider domain
restriction and from a candidate without checked evidence. -/
inductive PhaseSelectionError where
  | mismatch
  | unsupported (reason : String)
  | unverified (reason : String)
  deriving DecidableEq, Repr

inductive SuppliedPhase where
  | checked (actual : PhaseSite) (proof : PhaseProvider actual)
  | unsupported (reason : String)
  | unverified (reason : String)

def selectPhase (required : PhaseSite) : SuppliedPhase → Except PhaseSelectionError (PhaseProvider required)
  | .checked actual proof =>
    if h : actual = required then .ok (h ▸ proof) else .error .mismatch
  | .unsupported reason => .error (.unsupported reason)
  | .unverified reason => .error (.unverified reason)

theorem selectPhase_checked (site : PhaseSite) (a : PhaseProvider site) :
    selectPhase site (.checked site a) = .ok a := by simp [selectPhase]

theorem selectPhase_mismatch {site actual : PhaseSite} (a : PhaseProvider actual)
    (different : actual ≠ site) :
    selectPhase site (.checked actual a) = .error .mismatch := by
  simp [selectPhase,different]

#print axioms selectPhase_checked
#print axioms selectPhase_mismatch

end Hybrid

