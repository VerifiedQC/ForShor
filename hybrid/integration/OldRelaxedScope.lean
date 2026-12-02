import OldRelaxedCore
import Hybrid.LoanStep3

namespace Hybrid.OldRelaxed

open Shor ArithmeticAQFT PhaseProduct.Physical

private def scratchRoot (ctx : ArithmeticContext) : Authority Nat where
  role q := if q = ctx.ctrl then .control else if q ∈ ctx.scratch.active.qubits then .clean
    else if q ∈ ctx.work.active.qubits then .data else .frame
  origin q := if q = ctx.ctrl then .rootControl else if q ∈ ctx.scratch.active.qubits then .callerClean
    else if q ∈ ctx.work.active.qubits then .rootData else .protected
  locked := {ctx.ctrl}
  delegate := {q | q ∈ ctx.scratch.active.qubits}

private def scratchSupply (ctx : ArithmeticContext) : RootSupply Nat where
  data := {q | q ∈ ctx.work.active.qubits}
  controls := {ctx.ctrl}
  grant := {clean := {q | q ∈ ctx.scratch.active.qubits}, delegate := {q | q ∈ ctx.scratch.active.qubits}}

private theorem scratchAdmission (ctx : ArithmeticContext) (iso : FullControlIsolated ctx) :
    RootAdmission (scratchSupply ctx) (scratchRoot ctx) := by
  have hcW : ctx.ctrl ∉ ctx.work.active.qubits := fun h => iso.2.1 (List.mem_append_left _ h)
  have hcS : ctx.ctrl ∉ ctx.scratch.active.qubits := fun h => iso.2.2.1 (List.mem_append_left _ h)
  have hd := ctx.hstep4.mulWorkspace.xz_disjoint
  have hdis : ∀ q ∈ ctx.work.active.qubits, q ∉ ctx.scratch.active.qubits := fun q hx hz => hd hx hz
  constructor
  · simp [scratchSupply, Grant.WellFormed]
  · constructor
    · intro q hq hc
      have he : q = ctx.ctrl := hc
      exact hcW (he ▸ hq)
    · intro q hq
      change q ∈ ({q | q ∈ ctx.scratch.active.qubits} : Set Nat) ∪ ∅ → False
      intro hh
      have hs : q ∈ ctx.scratch.active.qubits := by simpa using hh
      rcases hq with hw | hc
      · exact hdis q hw hs
      · have he : q = ctx.ctrl := hc
        exact hcS (he ▸ hs)
  all_goals
    intro q
    by_cases hc : q = ctx.ctrl <;> by_cases hs : q ∈ ctx.scratch.active.qubits <;>
      by_cases hw : q ∈ ctx.work.active.qubits <;>
      simp_all [scratchRoot, scratchSupply, RootSupply.OriginAt]

/-- The old scratch word stays caller-clean in provenance while the multiplication
and matched uncomputation use it as temporary data. -/
def scratchScope (ctx : ArithmeticContext) (iso : FullControlIsolated ctx) :
    RootPreparedScope (scratchRoot ctx) where
  supply := scratchSupply ctx
  admission := scratchAdmission ctx iso
  prepared := ctx.scratch.active.qubits
  clean := by
    intro q hq
    have hc : q ≠ ctx.ctrl := fun h => iso.2.2.1 (List.mem_append_left _ (h ▸ hq))
    simp [scratchRoot,hq,hc]
  originClean := by
    intro q hq
    have hc : q ≠ ctx.ctrl := fun h => iso.2.2.1 (List.mem_append_left _ (h ▸ hq))
    simp [scratchRoot,hq,hc]
  delegated := fun _ hq => hq

theorem scratch_provenance (ctx : ArithmeticContext) (iso : FullControlIsolated ctx)
    (q : Nat) (hq : q ∈ ctx.scratch.active.qubits) :
    q ∈ (scratchScope ctx iso).supply.grant.clean ∧
    q ∈ (scratchScope ctx iso).supply.grant.delegate ∧
    (scratchScope ctx iso).authority.origin q = .callerClean :=
  (scratchScope ctx iso).provenance hq

private theorem operands_mutable (ctx : ArithmeticContext) (iso : FullControlIsolated ctx) :
    ∀ q ∈ ctx.work.active.qubits ++ ctx.scratch.active.qubits,
      (scratchScope ctx iso).authority.role q = .data ∧ q ∉ (scratchScope ctx iso).authority.controls := by
  intro q hq
  have hc : q ≠ ctx.ctrl := by
    intro he
    subst q
    rcases List.mem_append.mp hq with hw | hs
    · exact iso.2.1 (List.mem_append_left _ hw)
    · exact iso.2.2.1 (List.mem_append_left _ hs)
  have hr : (scratchScope ctx iso).authority.role q = .data := by
    rcases List.mem_append.mp hq with hw | hs
    · by_cases hs : q ∈ ctx.scratch.active.qubits <;>
        simp [scratchScope,RootPreparedScope.authority,scratchRoot,hc,hw,hs]
    · simp [scratchScope,RootPreparedScope.authority,hs]
  refine ⟨hr,?_⟩
  by_cases hs : q ∈ ctx.scratch.active.qubits <;> by_cases hw : q ∈ ctx.work.active.qubits <;>
    simp [Authority.controls,scratchScope,RootPreparedScope.authority,scratchRoot,hc,hs,hw]

def boundScratchProduct (ctx : ArithmeticContext) (iso : FullControlIsolated ctx)
    (phases : Phases ctx) : BoundPhase (scratchScope ctx iso).authority
      ⟨"OldStep4/mul",ctx.work.active.qubits,ctx.scratch.active.qubits,none,mulCoefficient ctx.N ctx.scratch⟩ :=
  phases.scratchProduct.provider.bindAt phases.scratchProduct.root
    ⟨operands_mutable ctx iso, by simp⟩

theorem multiply_authorized (ctx : ArithmeticContext) (iso : FullControlIsolated ctx)
    (R : CTResolver) (phases : Phases ctx) :
    QuantumAuthorized (scratchScope ctx iso).authority
      (multiply R.middle ctx.N ctx.work ctx.scratch phases.scratchProduct) ∧
    QuantumAuthorized (scratchScope ctx iso).authority
      (multiply R.middle ctx.N ctx.work ctx.scratch phases.scratchProduct).adj := by
  let e := (scratchScope ctx iso).authority
  let wires := ctx.work.active.qubits ++ ctx.scratch.active.qubits
  have hdata : ∀ q ∈ wires, e.role q = .data ∧ q ∉ e.controls := operands_mutable ctx iso
  have hmut : ∀ q ∈ wires, q ∈ e.access ∧ q ∉ e.controls := by
    intro q hq
    obtain ⟨hd,hc⟩ := hdata q hq
    exact ⟨by simp [Authority.access,hd],hc⟩
  have hct := scaledCT_authorized e wires R.middle (R.authorized_on_data e wires hdata)
    hmut 1 ctx.scratch.active (fun _ h => List.mem_append_right _ h)
  have hp : QuantumAuthorized e phases.scratchProduct.circuit :=
    .phase (boundScratchProduct ctx iso phases)
  have h : QuantumAuthorized e (multiply R.middle ctx.N ctx.work ctx.scratch phases.scratchProduct) :=
    .seq hct (.seq hp (.adj hct))
  exact ⟨h,.adj h⟩

theorem scratch_global_lock (ctx : ArithmeticContext) (iso : FullControlIsolated ctx) :
    ctx.ctrl ∈ (scratchScope ctx iso).authority.controls := by
  apply Or.inl
  change ctx.ctrl ∈ (scratchRoot ctx).controls
  simp [Authority.controls,scratchRoot]

#print axioms scratch_global_lock
#print axioms scratchScope
#print axioms scratch_provenance
#print axioms boundScratchProduct
#print axioms multiply_authorized

end Hybrid.OldRelaxed