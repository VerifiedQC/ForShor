import ForShor.ShorVerification.Implementation.AF.KickLower
import ForShor.ShorVerification.Submission.ShaveJ5
import ForShor.ShorVerification.Submission.ShaveJ5Tree
import ForShor.ShorVerification.Implementation.Lowerer.Reference.AFLayout

/-!
# The full-board circuits in kick form (K1 §1.5; lane K)

The J5 board (`ShaveJ5.lean`: the upstream order finding on the reference layout, every macro site its square+strip
site at `ρ = 1`, lowered through `ofPolicyShaved P` or `ofTreeShaved P t`) with every phase product of a kicked scope
in kick form (`AF.KickLower.lowerGateK`). The pass runs on the **upstream** gate, before `fullBoardAF`, so the scope
of a macro site is read off its registers:

| site | control, operands | scope |
|---|---|---|
| Step 1 | controlled, (data, work) | `step1` |
| Step 2 | (work, data.grow 1) | `step2` |
| Step 4 | (work, scratch) | `step4` |
| Step 5 | controlled, (data.grow 1, work) | `step5` |
| `QFT r` | `r.active` = work / data.grow 1 / scratch / x | `qftWork` / `qftData` / `qftScratch` / `qftExponent` |

The catalyst and the carries are allocated above the layout's last qubit. The transient `t` of the only controlled
sites (Steps 1 and 5) is the first qubit of the Step-3/4 scratch (`scratchHost`): Steps 1, 2 and 5 do not touch the
scratch, and Steps 3 and 4 return it exactly on every basis state (the comparator is `mul ;; diff ;; CNOT ;; †diff ;;
†mul`), so it is clean at every controlled site on the whole support. The flag is not: after Step 4 it is `1` on part
of the discarded-label mass (finding T5 of P-AF16, `lanes/K/t5/flag_dirty.py`: up to 2.7e-3 per multiplication at
N = 15), so a flag-hosted transient would add dirty-mass error, not rounding. The scratch is in the board's base set:
no qubit is added. The uncontrolled products are configured with `KLayout.tIdle` (their streams never name the
transient).

With every scope `none` the circuits are the printed J5 circuits gate by gate (cell `K1-R2`).
-/

namespace Shor
namespace AF
namespace KickBoards

open KickLower PhaseProductLowerer

/-- The scopes of a reference layout's sites. -/
def j5Classifier (RL : Reference.ReferenceShorLayout) : Classifier where
  site ctrl x z :=
    let dc := (RL.data.grow 1).active
    match ctrl with
    | some _ =>
        if x = RL.data.active ∧ z = RL.work.active then some .step1
        else if x = dc ∧ z = RL.work.active then some .step5 else none
    | none =>
        if x = RL.work.active ∧ z = dc then some .step2
        else if x = RL.work.active ∧ z = RL.scratch.active then some .step4 else none
  qft r :=
    if r.active = RL.work.active then some .qftWork
    else if r.active = (RL.data.grow 1).active then some .qftData
    else if r.active = RL.scratch.active then some .qftScratch
    else if r.active = RL.x.active then some .qftExponent else none
  prod _ _ _ := none

/-- One past every qubit of the layout (active parts, reserves, flag). -/
def layoutTop (RL : Reference.ReferenceShorLayout) : ℕ :=
  1 + ([RL.flag] ++ RL.x.active.qubits ++ RL.x.reserve.qubits ++ RL.data.active.qubits ++ RL.data.reserve.qubits ++
    RL.work.active.qubits ++ RL.work.reserve.qubits ++ RL.scratch.active.qubits ++
    RL.scratch.reserve.qubits).foldl max 0

/-- The catalyst-class layout of a run above `base`: catalyst `W` (any AF-B2r scope) or `W − 3`, carries `W − 2` or
`W − 3`, the transient hosted at `tHost` (or fresh). AF-B3 alone needs none. -/
def runLayout (σ : KScopes) (p : KParams) (base : ℕ) (tHost : Option ℕ) : KLayout :=
  let b2 := KScope.all.any fun s => match σ s with | some (.b2u) | some (.b2r _) => true | _ => false
  let catW := if !b2 then 0 else if σ.anyB2r then p.W else p.W - 3
  let carW := if !b2 then 0 else if σ.anyB2r then p.W - 2 else p.W - 3
  KLayout.above base catW carW tHost

/-- The transient's host: the scratch's first qubit (the flag if the scratch were empty; it never is,
`referenceScratchWidth ≥ 2`). -/
def scratchHost (RL : Reference.ReferenceShorLayout) : ℕ := RL.scratch.active.qubits.headD RL.flag

/-- The J5 run's kick machinery on the reference layout `RL`: t on the scratch's first qubit. -/
def j5Run (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (mode : KMode := .gadget) : KRun :=
  { p := p, lay := runLayout σ p (layoutTop RL) (some (scratchHost RL)), σ := σ, mode := mode }

/-- **The semiclassical J5 circuit in kick form** (policy `t = .bands`, or a tree). -/
def j5SemiclassicalK (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance)
    (m : ℕ) (mode : KMode := .gadget) : MLowGate :=
  let L := ofPolicyShaved P
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  lowerMK P .bands L (j5Run σ p RL mode) 1 (j5Classifier RL) (ReferenceAF.j5SemiclassicalGate P inst m)
    (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK L inst m _)

/-- **The coherent J5 circuit in kick form**, given the lowering workspace of the upstream gate on the AF layout
(`P-AF12`'s `hws`). -/
def j5CoherentK (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) {inst : ShorOrderFindingInstance} {m : ℕ}
    (h : ReferenceAF.LayoutOK (ofPolicyShaved P) inst m) (hws : (ofPolicyShaved P).GateWorkspaceOK h.gate)
    (mode : KMode := .gadget) : LowGate :=
  let L := ofPolicyShaved P
  let RL := ReferenceAF.allocateLayout L inst m
  lowerGateK P .bands L (j5Run σ p RL mode) 1 (j5Classifier RL) h.gate hws

/-- The run's kick machinery of the semiclassical J5 circuit (for the printer and the certificates). -/
def j5SemiclassicalRun (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance)
    (m : ℕ) : KRun :=
  j5Run σ p (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst m)

def j5CoherentRun (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (inst : ShorOrderFindingInstance) (m : ℕ) :
    KRun :=
  j5Run σ p (ReferenceAF.allocateLayout (ofPolicyShaved P) inst m)

/-- **The tree's semiclassical J5 circuit in kick form** (`ReferenceAF.j5TreeSemiclassical`, every product through
the tree `t`). -/
def j5TreeSemiclassicalK (P : ShorLoweringPolicy) (t : ShorLoweringTree) (σ : KScopes) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) (mode : KMode := .gadget) : MLowGate :=
  let L := ofTreeShaved P t
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout L inst m
  lowerMK P t L (j5Run σ p RL mode) 1 (j5Classifier RL) (ReferenceAF.j5TreeSemiclassicalGate P t inst m)
    (PhaseProductLowerer.Reference.referenceSemiclassicalWorkspaceOK L inst m _)

/-- The unitary parts of an `MLowGate`, for the ledger. -/
def ledgerUnitsM : MLowGate → ℚ
  | .unitary g => ledgerUnits g
  | .seq a b => ledgerUnitsM a + ledgerUnitsM b
  | _ => 0

/-- **The rounding ledger of a run** (radians): `π · 2 · units / 2^W`, the units summed over every kick the circuit
executes (the ledger-mode circuit). -/
noncomputable def epsOf (p : KParams) (units : ℚ) : ℝ := Real.pi * 2 * (units : ℝ) / 2 ^ p.W

end KickBoards
end AF
end Shor
