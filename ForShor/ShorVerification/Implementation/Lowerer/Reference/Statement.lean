import ForShor.ShorVerification.Implementation.Reference.Standard.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.BalancedNeed

/-!
# `Reference.Standard.Statement` over an abstract phase-product lowerer

The policy-parameterized declarations of `Reference/Standard/Statement.lean`, with
`L : PhaseProductLowerer` in place of the policy. Declarations of that file that
do not mention the policy are used from it as they are; its private helpers
that the ported proofs need are repeated here, unchanged.
-/

namespace Shor

namespace PhaseProductLowerer

namespace Reference

open _root_.Shor.Reference

/-- The phase-product reserve the layout gives a site: enough for the product itself
and for every block of the default rule's split of it, each block lowered through `L`
(`PhaseProductLowerer.Balanced.siteNeed`). At `ofPolicy P` it is upstream's
`Reference.referenceSiteReserve P` (`referenceSiteReserve_ofPolicy`). -/
def referenceSiteReserve (L : PhaseProductLowerer) (wx wz : ℕ) : ℕ × ℕ :=
  (max (L.need wx wz).1 (PhaseProductLowerer.Balanced.siteNeed L _root_.Shor.Balanced.defaultRule wx wz).1,
   max (L.need wx wz).2 (PhaseProductLowerer.Balanced.siteNeed L _root_.Shor.Balanced.defaultRule wx wz).2)

/-- The reserve budget of the layout at these widths: the lowerer's
`shorWorkspaceNeed`, with each phase-product site's reserve `referenceSiteReserve`. -/
def referenceWorkspaceNeed (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ShorWorkspaceNeed :=
  shorWorkspaceNeedOf (qftWorkspaceNeed L) (referenceSiteReserve L)
    (widthShell (referenceXWidth inst))
    (widthShell (referenceDataWidth inst))
    (widthShell (referenceWorkWidth inst m))
    (widthShell (referenceScratchWidth inst m))

def referenceXReserveSize (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  (referenceWorkspaceNeed L inst m).exponent

/-- Two bits are additionally guaranteed for Algorithm 1's data growth. -/
def referenceDataReserveSize (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ℕ :=
  max 2 (referenceWorkspaceNeed L inst m).data

/-- One bit is additionally guaranteed for Algorithm 1's work growth. -/
def referenceWorkReserveSize (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ℕ :=
  max 1 (referenceWorkspaceNeed L inst m).auxiliary

/-- One reserve bit is guaranteed for the concrete Step-3 subtraction unit. -/
def referenceScratchReserveSize (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance)
    (m : ℕ) : ℕ :=
  max 1 (referenceWorkspaceNeed L inst m).scratch

def referenceDataStart (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  referenceXReserveStart inst + referenceXReserveSize L inst m

def referenceDataReserveStart (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ℕ :=
  referenceDataStart L inst m + referenceDataWidth inst

def referenceWorkStart (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  referenceDataReserveStart L inst m + referenceDataReserveSize L inst m

def referenceWorkReserveStart (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ℕ :=
  referenceWorkStart L inst m + referenceWorkWidth inst m

def referenceScratchStart (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  referenceWorkReserveStart L inst m + referenceWorkReserveSize L inst m

def referenceScratchReserveStart (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance)
    (m : ℕ) : ℕ :=
  referenceScratchStart L inst m + referenceScratchWidth inst m

def referenceFlag (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  referenceScratchReserveStart L inst m + referenceScratchReserveSize L inst m

def referenceXReserve (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : Reg :=
  Reg.interval (referenceXReserveStart inst) (referenceXReserveSize L inst m)

def referenceDataActive (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : Reg :=
  Reg.interval (referenceDataStart L inst m) (referenceDataWidth inst)

def referenceDataReserve (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    Reg :=
  Reg.interval (referenceDataReserveStart L inst m) (referenceDataReserveSize L inst m)

def referenceWorkActive (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : Reg :=
  Reg.interval (referenceWorkStart L inst m) (referenceWorkWidth inst m)

def referenceWorkReserve (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    Reg :=
  Reg.interval (referenceWorkReserveStart L inst m) (referenceWorkReserveSize L inst m)

def referenceScratchActive (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    Reg :=
  Reg.interval (referenceScratchStart L inst m) (referenceScratchWidth inst m)

def referenceScratchReserve (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    Reg :=
  Reg.interval (referenceScratchReserveStart L inst m) (referenceScratchReserveSize L inst m)

def referenceX (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ExtReg :=
  ExtReg.withReserve (referenceXActive inst) (referenceXReserve L inst m)
    (interval_disjoint_of_end_le (by simp [referenceXReserveStart]))

def referenceData (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ExtReg :=
  ExtReg.withReserve (referenceDataActive L inst m) (referenceDataReserve L inst m)
    (interval_disjoint_of_end_le (by simp [referenceDataReserveStart]))

def referenceWork (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ExtReg :=
  ExtReg.withReserve (referenceWorkActive L inst m) (referenceWorkReserve L inst m)
    (interval_disjoint_of_end_le (by simp [referenceWorkReserveStart]))

def referenceScratch (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ExtReg :=
  ExtReg.withReserve (referenceScratchActive L inst m) (referenceScratchReserve L inst m)
    (interval_disjoint_of_end_le (by simp [referenceScratchReserveStart]))

/-- The layout of an instance at precision level `m`. -/
def allocateReferenceLayout (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ReferenceShorLayout :=
  { x := referenceX L inst m
    data := referenceData L inst m
    work := referenceWork L inst m
    scratch := referenceScratch L inst m
    flag := referenceFlag L inst m }

/-- The layout facts the modular multiplication and the Step-4 comparator need. -/
structure LayoutOK (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : Prop where
  modMul : ModMulCircuitWorkspaceOK (referenceData L inst m) (referenceWork L inst m)
  scratch_canGrow : (referenceScratch L inst m).CanGrow 1
  work_scratch_disjoint :
    ExtReg.OwnedDisjoint (referenceWork L inst m) (referenceScratch L inst m)
  data_scratch_disjoint :
    ExtReg.OwnedDisjoint ((referenceData L inst m).grow 1) (referenceScratch L inst m)
  flag_not_data : referenceFlag L inst m ∉ ((referenceData L inst m).grow 1).ownedQubits
  flag_not_work : referenceFlag L inst m ∉ (referenceWork L inst m).ownedQubits
  flag_not_scratch : referenceFlag L inst m ∉ (referenceScratch L inst m).ownedQubits
  scratch_width :
    regSize (referenceScratch L inst m).active =
      cmpLtNWWidth inst.N ((referenceData L inst m).grow 1).active (referenceWork L inst m).active

/-- The comparator's registers, from the layout facts. -/
def LayoutOK.step4Workspace {L : PhaseProductLowerer} {inst : ShorOrderFindingInstance} {m : ℕ}
    (h : LayoutOK L inst m) :
    CmpLtNWWorkspace inst.N ((referenceData L inst m).grow 1) (referenceWork L inst m)
      (referenceScratch L inst m) (referenceFlag L inst m) where
  data_can_grow := ExtReg.canGrow_grow (n := 1) (k := 1) h.modMul.1
  mulWorkspace :=
    Gate.PhaseProdWorkspace.ofExtRegs (referenceWork L inst m) (referenceScratch L inst m)
      h.modMul.2.1 h.scratch_canGrow h.work_scratch_disjoint
  mul_xReserve_eq := rfl
  mul_zReserve_eq := rfl
  data_work_disjoint := h.modMul.2.2.grow_left 1
  data_scratch_disjoint := h.data_scratch_disjoint
  work_scratch_disjoint := h.work_scratch_disjoint
  flag_not_data := h.flag_not_data
  flag_not_work := h.flag_not_work
  flag_not_scratch := h.flag_not_scratch
  scratch_width := h.scratch_width

/-- The order-finding gate on the layout, from the layout facts. -/
abbrev LayoutOK.gate {L : PhaseProductLowerer} {inst : ShorOrderFindingInstance} {m : ℕ}
    (h : LayoutOK L inst m) : Gate :=
  orderFindingApprox inst.a inst.N (referenceX L inst m) (referenceData L inst m)
    (referenceWork L inst m) (referenceScratch L inst m) (referenceFlag L inst m)
    h.modMul h.step4Workspace

/-- Everything building the circuit needs: the layout facts and the lowering's
workspace. -/
structure Ready (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : Prop where
  layout : LayoutOK L inst m
  lowering : GateWorkspaceOK L layout.gate

/-- The lowered order-finding circuit on the layout, from a proof that it is ready.
By proof irrelevance it does not depend on which proof. -/
def referenceShorCircuitOf {L : PhaseProductLowerer} {inst : ShorOrderFindingInstance} {m : ℕ}
    (h : Ready L inst m) : LowGate :=
  orderFindingApproxLow L inst.a inst.N (referenceX L inst m) (referenceData L inst m)
    (referenceWork L inst m) (referenceScratch L inst m) (referenceFlag L inst m)
    h.layout.modMul h.layout.step4Workspace h.lowering

/-- The program: the circuit, measuring the exponent register. -/
def referenceProgramOf {L : PhaseProductLowerer} {inst : ShorOrderFindingInstance} {m : ℕ}
    (h : Ready L inst m) : ShorOrderFindingProgram :=
  { circuit := referenceShorCircuitOf h
    output := (referenceX L inst m).active }

section

variable (qs : QSemantics) [RegEncoding qs.Basis] [MeasureClass qs] [LowerGateClass qs]

/-- Every instance's layout is ready at every precision level. -/
def ReferenceReady (L : PhaseProductLowerer) : Prop :=
  ∀ (inst : ShorOrderFindingInstance) (m : ℕ), Ready L inst m

/-- At precision level `m`, the reference program meets the declared bound
`referenceSuccessProbabilityAt m`. -/
def ReferenceSuccessAt (L : PhaseProductLowerer) (m : ℕ) : Prop :=
  ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
  ∀ (inst : ShorOrderFindingInstance) (h : Ready L inst m),
    referenceSuccessProbabilityAt m inst.N ≤
      probability_of_success
        (qs := qs)
        (evalC := LowerGateClass.evalL (qs := qs))
        (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := (referenceProgramOf h).output)
        (r := ord inst.a inst.N inst.coprime)
        (Q := ASize (referenceProgramOf h).output)
        (C := (referenceProgramOf h).circuit)
        (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis)))

end

end Reference
end PhaseProductLowerer

end Shor
