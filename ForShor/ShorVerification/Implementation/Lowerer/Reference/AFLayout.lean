import ForShor.ShorVerification.Implementation.Lowerer.Reference.Statement
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Peak
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMulAFL

/-!
# The ancilla-free reference layout and its peak claims (J5, P-AF7)

**Design covered: ForShor's reference order-finding circuit with the scratch comparator** (Steps 3/4
`CmpGeConst`/`CSubConst` and `cmpLtNW` on the scratch register, `submittedComparator := .scratch`),
every `PhaseProdUsing`/`CPhaseProdUsing` site replaced by its ancilla-free square+strip site
(`AF.fullBoardAF ρ`: unsigned, unextended, no balanced padding), lowered through an ancilla-free
lowerer (need `0`), the QFTs by the lowerer's own QFT lowering. Two readouts:

* **coherent** exponent register (`orderFindingApprox`): `ReferencePeakAFStmt`,
  `ReferencePeakAFIsN`, `Reference2048PeakAFIs`; D §2's "AF native + unsigned" row, **12,893** at
  `n = 2048` (exponent width 4,095; 12,894 at 4,096);
* **semiclassical** readout (`orderFindingSemiclassical`, one recycled control): `SemiclassicalPeakAFStmt`;
  **8,799** at `n = 2048`.

In both, the peak extra over the base registers is the Step-3 comparator's `step3Peak = 3`
(`oneQubit` negation): the AF sites contribute `0`.

**Not covered: the HRS-PP-hybrid comparator** (D §2's **4,399 / 4,400**, no scratch register). It
needs the hybrid's own layout (`hybrid/`, `SiteProvider`/`PolicyPools`) with AF sites; see
`build_scope/packages/P-AF7/MISSING_DEFS.md` (round 4) for what that needs.

**The layout.** `allocateReferenceLayout` (`Reference/Statement.lean`) sizes each register's reserve
by `shorWorkspaceNeedOf (qftWorkspaceNeed L) (referenceSiteReserve L)`, where
`referenceSiteReserve L` includes the balanced split's padding (`Balanced.siteNeed`). The AF layout
here is the same allocation with the site reserve `0` (`afSiteReserve`): no padding reserve. The
active widths are unchanged (`referenceXWidth`, `referenceDataWidth`, `referenceWorkWidth`,
`referenceScratchWidth`). The reserve minima the gate's types require (`ModMulCircuitWorkspaceOK`:
data `CanGrow 2`, work `CanGrow 1`; the Step-3 unit) are kept. The AF sites never touch the sign-bit
reserves, so those qubits are allocated but never live: they are not in any peak.

Evaluated at a 2048-bit instance and `m2048` with `ofPolicyShaved AfPp2048` (2026-12-10): active widths
`(4095, 2048, 2347, 4398)` as upstream; reserves `(x, data, work, scratch) = (2, 3, 2, 2)` here
against `(2, 301, 2, 297)` in `allocateReferenceLayout` at the same lowerer (the balanced padding).
So 12,898 qubits are allocated, of which 12,893 are ever live.
-/

namespace Shor

namespace PhaseProductLowerer

namespace ReferenceAF

open _root_.Shor.Reference
open QubitCount

/-! ## The layout -/

/-- The phase-product reserve of an ancilla-free site: none (no padding, no product reserve). -/
def afSiteReserve : ℕ → ℕ → ℕ × ℕ := fun _ _ => (0, 0)

/-- The reserve budget of the AF layout: `referenceWorkspaceNeed` with every site's reserve `0`. -/
def workspaceNeed (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ShorWorkspaceNeed :=
  shorWorkspaceNeedOf (qftWorkspaceNeed L) afSiteReserve
    (widthShell (referenceXWidth inst))
    (widthShell (referenceDataWidth inst))
    (widthShell (referenceWorkWidth inst m))
    (widthShell (referenceScratchWidth inst m))

def xReserveSize (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  (workspaceNeed L inst m).exponent

/-- Algorithm 1's data growth (two bits, as upstream). -/
def dataReserveSize (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  max 2 (workspaceNeed L inst m).data

/-- Algorithm 1's work growth (one bit, as upstream). -/
def workReserveSize (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  max 1 (workspaceNeed L inst m).auxiliary

/-- The Step-3 subtraction unit (one bit, as upstream). -/
def scratchReserveSize (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  max 1 (workspaceNeed L inst m).scratch

def dataStart (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  referenceXReserveStart inst + xReserveSize L inst m

def dataReserveStart (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  dataStart L inst m + referenceDataWidth inst

def workStart (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  dataReserveStart L inst m + dataReserveSize L inst m

def workReserveStart (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  workStart L inst m + referenceWorkWidth inst m

def scratchStart (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  workReserveStart L inst m + workReserveSize L inst m

def scratchReserveStart (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  scratchStart L inst m + referenceScratchWidth inst m

def flag (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ℕ :=
  scratchReserveStart L inst m + scratchReserveSize L inst m

/-- The exponent register (active part at `referenceXActive inst`, as upstream). -/
def x (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ExtReg :=
  ExtReg.withReserve (referenceXActive inst)
    (Reg.interval (referenceXReserveStart inst) (xReserveSize L inst m))
    (interval_disjoint_of_end_le (by simp [referenceXReserveStart]))

def data (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ExtReg :=
  ExtReg.withReserve (Reg.interval (dataStart L inst m) (referenceDataWidth inst))
    (Reg.interval (dataReserveStart L inst m) (dataReserveSize L inst m))
    (interval_disjoint_of_end_le (by simp [dataReserveStart]))

def work (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ExtReg :=
  ExtReg.withReserve (Reg.interval (workStart L inst m) (referenceWorkWidth inst m))
    (Reg.interval (workReserveStart L inst m) (workReserveSize L inst m))
    (interval_disjoint_of_end_le (by simp [workReserveStart]))

def scratch (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : ExtReg :=
  ExtReg.withReserve (Reg.interval (scratchStart L inst m) (referenceScratchWidth inst m))
    (Reg.interval (scratchReserveStart L inst m) (scratchReserveSize L inst m))
    (interval_disjoint_of_end_le (by simp [scratchReserveStart]))

/-- **The ancilla-free reference layout** of an instance at precision level `m`. -/
def allocateLayout (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) :
    ReferenceShorLayout :=
  { x := x L inst m
    data := data L inst m
    work := work L inst m
    scratch := scratch L inst m
    flag := flag L inst m }

/-! ## The circuit on the layout -/

/-- The layout facts the multiplication and the Step-4 comparator need (as `Reference.LayoutOK`). -/
structure LayoutOK (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : Prop where
  modMul : ModMulCircuitWorkspaceOK (data L inst m) (work L inst m)
  scratch_canGrow : (scratch L inst m).CanGrow 1
  work_scratch_disjoint : ExtReg.OwnedDisjoint (work L inst m) (scratch L inst m)
  data_scratch_disjoint : ExtReg.OwnedDisjoint ((data L inst m).grow 1) (scratch L inst m)
  flag_not_data : flag L inst m ∉ ((data L inst m).grow 1).ownedQubits
  flag_not_work : flag L inst m ∉ (work L inst m).ownedQubits
  flag_not_scratch : flag L inst m ∉ (scratch L inst m).ownedQubits
  scratch_width :
    regSize (scratch L inst m).active =
      cmpLtNWWidth inst.N ((data L inst m).grow 1).active (work L inst m).active

/-- The comparator's registers, from the layout facts. -/
def LayoutOK.step4Workspace {L : PhaseProductLowerer} {inst : ShorOrderFindingInstance} {m : ℕ}
    (h : LayoutOK L inst m) :
    CmpLtNWWorkspace inst.N ((data L inst m).grow 1) (work L inst m) (scratch L inst m)
      (flag L inst m) where
  data_can_grow := ExtReg.canGrow_grow (n := 1) (k := 1) h.modMul.1
  mulWorkspace :=
    Gate.PhaseProdWorkspace.ofExtRegs (work L inst m) (scratch L inst m)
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

/-- The upstream order-finding gate on the AF layout. -/
abbrev LayoutOK.gate {L : PhaseProductLowerer} {inst : ShorOrderFindingInstance} {m : ℕ}
    (h : LayoutOK L inst m) : Gate :=
  orderFindingApprox inst.a inst.N (x L inst m) (data L inst m) (work L inst m) (scratch L inst m)
    (flag L inst m) h.modMul h.step4Workspace

/-- The same with ancilla-free square+strip sites (`AF.fullBoardAF ρ`). -/
abbrev LayoutOK.gateAF {L : PhaseProductLowerer} {inst : ShorOrderFindingInstance} {m : ℕ}
    (rho : ℚ) (h : LayoutOK L inst m) : Gate :=
  AF.fullBoardAF rho h.gate

/-- Everything building the AF circuit needs: the layout facts and the lowering's workspace. -/
structure Ready (L : PhaseProductLowerer) (rho : ℚ) (inst : ShorOrderFindingInstance) (m : ℕ) :
    Prop where
  layout : LayoutOK L inst m
  lowering : GateWorkspaceOK L (layout.gateAF rho)

/-- **The ancilla-free reference circuit** (coherent readout), lowered through `L`. -/
def circuitOf {L : PhaseProductLowerer} {rho : ℚ} {inst : ShorOrderFindingInstance} {m : ℕ}
    (h : Ready L rho inst m) : LowGate :=
  L.lowerGate (h.layout.gateAF rho) h.lowering

/-- The base set the circuit is counted from (the five registers' active qubits, the data carry
and the flag). -/
def baseSet (L : PhaseProductLowerer) (inst : ShorOrderFindingInstance) (m : ℕ) : Finset ℕ :=
  orderFindingBaseSet (x L inst m) (data L inst m) (work L inst m) (scratch L inst m) (flag L inst m)

/-! ## Statements -/

/-- **Statement (scratch comparator, coherent readout).** Through an admissible lowerer whose
products walk at `0`, the AF reference circuit peaks at the base registers plus
`Rec.orderFindingPeakLAF` at the reference widths (the form of `referencePeakL`). -/
def ReferencePeakAFStmt (L : PhaseProductLowerer) (rho : ℚ) : Prop :=
  PlanWalk L AF.zeroWalk → CPlanWalk L AF.zeroWalk → L.policy.Admissible →
    ∀ (inst : ShorOrderFindingInstance) (m : ℕ) (h : Ready L rho inst m),
      (circuitOf h).peakQubitsFor L.policy.negation (baseSet L inst m)
        = referenceXWidth inst + (referenceDataWidth inst + 1) + referenceWorkWidth inst m
            + referenceScratchWidth inst m + 1
          + Rec.orderFindingPeakLAF L AF.zeroWalk (referenceXWidth inst) (referenceDataWidth inst)
              (referenceWorkWidth inst m) (referenceScratchWidth inst m)

/-- **Statement (`n`-bit instance, scratch comparator, coherent).** For every `n`-bit modulus at the
reference precision `m2048`, the AF reference circuit peaks at `xW + (4n + 603) + N` (where
`4n + 603 = (n + 1) + (n + 299) + (2n + 3 + 299) + 1`, which is `8795` at `n = 2048`). -/
def ReferencePeakAFIsN (n : ℕ) (L : PhaseProductLowerer) (rho : ℚ) (N : ℕ) : Prop :=
  ∀ (inst : ShorOrderFindingInstance), (2 ^ (n - 1) ≤ inst.N ∧ inst.N < 2 ^ n) →
    ∀ h : Ready L rho inst m2048,
      (circuitOf h).peakQubitsFor L.policy.negation (baseSet L inst m2048)
        = referenceXWidth inst + (4 * n + 603) + N

/-- **Statement (2048 instance, scratch comparator, coherent).** For every 2048-bit modulus at the
reference precision `m2048`, the AF reference circuit peaks at `xW + 8795 + N` (the form of
`ReferencePeakIs`; `8795` = data with carry 2049 + work 2347 + scratch 4398 + flag). The target is
`N = 3`: **12,893** at `xW = 4095` (D §2, "AF native + unsigned"). -/
abbrev Reference2048PeakAFIs (L : PhaseProductLowerer) (rho : ℚ) (N : ℕ) : Prop :=
  ReferencePeakAFIsN 2048 L rho N

/-- **Statement (the AF layout is ready).** At every instance and precision the layout facts hold
and the AF circuit's lowering workspace exists (the form of `ReferenceReady`). -/
def ReadyStmt (L : PhaseProductLowerer) (rho : ℚ) : Prop :=
  ∀ (inst : ShorOrderFindingInstance) (m : ℕ), Ready L rho inst m

/-- The unitary parts of a measured program, each passed through `f`. -/
def mapUnitary (f : Gate → Gate) : MGate → MGate
  | .unitary g => .unitary (f g)
  | .seq a b => .seq (mapUnitary f a) (mapUnitary f b)
  | g => g

/-- **Statement (scratch comparator, semiclassical readout).** The semiclassical circuit with AF
square+strip sites, lowered through `L` (products walked at `0`), returns to its base set and peaks
at its size plus one multiplication's AF peak (the form of `semiclassical_peak_eq`). At the
reference widths of `n = 2048` that is `1 + 2049 + 2347 + 4398 + 1 + 3` = **8,799** (D §2). -/
def SemiclassicalPeakAFStmt (L : PhaseProductLowerer) (rho : ℚ) : Prop :=
  PlanWalk L AF.zeroWalk → CPlanWalk L AF.zeroWalk → L.policy.Admissible →
    ∀ (a N c m : ℕ) (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
      (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
      (hws : MWorkspaceOK L
        (mapUnitary (AF.fullBoardAF rho) (orderFindingSemiclassical a N c m y work scratch flag hw hs4))),
      SemiclassicalLayout c y work scratch flag →
      (L.lowerM (mapUnitary (AF.fullBoardAF rho)
          (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) hws).peakQubitsFor
          L.policy.negation (orderFindingBaseSetSC c y work scratch flag)
        = (orderFindingBaseSetSC c y work scratch flag).card
          + if m = 0 then 0 else Rec.modMulPeakWithLAF L AF.zeroWalk y.width work.width scratch.width

end ReferenceAF

end PhaseProductLowerer

end Shor
