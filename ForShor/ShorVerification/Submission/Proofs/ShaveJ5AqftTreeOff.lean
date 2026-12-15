import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickRunPeak
import ForShor.ShorVerification.Submission.ShaveJ5AqftKickCert

/-! Plain J5 tree driver runs, and the circuit identity when all kick scopes are off. -/

set_option autoImplicit false

namespace Hybrid.J5Aqft

open Shor Shor.Readout Shor.QubitCount ArithmeticAQFT PhaseProductLowerer
open Shor.AF.KickBoards Shor.AF.KickForm Shor.AF.KickLower Shor.AF.SF16 Shor.AF.SF17p
open TreeKickWalk

/-- Plain tree run on the lowerer's semiclassical reference layout. -/
def j5AqftTreeSemiclassical (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ch : Role → FourierChoice)
    (inst : ShorOrderFindingInstance) (m : ℕ) (hw : scWorkspace P t inst m) : MLowGate :=
  let rl := scLayout P t inst m
  measuredCircuit rl.data.active (fun j => j5AqftTreeCoreR P t ch (scContext P t inst m j) (hw j))
    (scControl P t inst m) (regSize rl.x.active)

/-- Plain tree run on the coherent AF layout, with the tree's own lowered inverse QFT. -/
def j5AqftTreeCoherent (P : ShorLoweringPolicy) (t : ShorLoweringTree) (ch : Role → FourierChoice)
    (inst : ShorOrderFindingInstance) (m : ℕ) (hq : coQftWorkspace P t inst m) (hw : coWorkspace P t inst m) : LowGate :=
  let rl := coLayout P t inst m
  coherentCircuit rl.x.active rl.data.active
    (fun e q => if h : q ∈ rl.x.active.qubits then
      j5AqftTreeCoreR P t ch (coContext P t inst m e q) (hw e q h) else .id)
    ((ofTreeShaved P t).lowerGate (IQFT rl.x) hq)

namespace TreePlain

abbrev off : KScopes := fun _ => none

variable {P : ShorLoweringPolicy} {t : ShorLoweringTree} {p : KParams}
  {rl : Shor.Reference.ReferenceShorLayout} {inst : ShorOrderFindingInstance} {m : ℕ}

theorem no_kick_context {f : Form} {c : ℕ} {L : Finset ℕ} : ¬ J5Ctx P off p rl f c L := by
  intro C
  have h : none = some f := C.form .step1
  cases h

theorem off_layout (p : KParams) (rl : Shor.Reference.ReferenceShorLayout) (mode : KMode) :
    let lay := (j5Run off p rl mode).lay
    lay.cat.qubits = [] ∧ lay.car.qubits = [] ∧ lay.t = scratchHost rl ∧
      lay.tFresh = false ∧ lay.tIdle = layoutTop rl := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem off_attach (p : KParams) (rl : Shor.Reference.ReferenceShorLayout) (mode : KMode) (ψ : Model.State) :
    KickCert.att (j5Run off p rl mode) ψ = ψ := rfl

theorem off_runState (p : KParams) (rl : Shor.Reference.ReferenceShorLayout) (mode : KMode)
    (qs : QSemantics) [RegEncoding qs.Basis] (b : qs.Basis) :
    Shor.AF.KickCert.runState qs (j5Run off p rl mode) b = qs.ket b := rfl

/-- The idle index survives in the certificate's clean-state predicate, not in the live set. -/
theorem off_coreT (p : KParams) (rl : Shor.Reference.ReferenceShorLayout) :
    KickCert.coreT off p rl = AFP12.sf_S rl.data rl.work rl.scratch ∪ {layoutTop rl} ∪
      {q | q ∈ rl.x.reserve.qubits} ∪ sf_Shost rl := by
  obtain ⟨hc, hr, _, _, hi⟩ := off_layout p rl .gadget
  ext q
  simp [KickCert.coreT, sf_S0, sf16r2_catSet, hc, hr, hi]

def scBase (P : ShorLoweringPolicy) (t : ShorLoweringTree) (inst : ShorOrderFindingInstance) (m : ℕ) : Finset ℕ :=
  let rl := scLayout P t inst m
  orderFindingBaseSetSC (scControl P t inst m) rl.data rl.work rl.scratch rl.flag

theorem off_scLive (P : ShorLoweringPolicy) (t : ShorLoweringTree) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) : scLive P t off p inst m = scBase P t inst m := by
  have hc := (off_layout p (scLayout P t inst m) .gadget).1
  change scBase P t inst m ∪ (j5Run off p (scLayout P t inst m)).lay.cat.qubits.toFinset = _
  rw [hc]; simp

theorem off_coLive (P : ShorLoweringPolicy) (t : ShorLoweringTree) (p : KParams)
    (inst : ShorOrderFindingInstance) (m : ℕ) :
    coLive P t off p inst m = ReferenceAF.baseSet (ofTreeShaved P t) inst m := by
  have hc := (off_layout p (coLayout P t inst m) .gadget).1
  change ReferenceAF.baseSet (ofTreeShaved P t) inst m ∪
    (j5Run off p (coLayout P t inst m)).lay.cat.qubits.toFinset = _
  rw [hc]; simp

theorem qft_off (P : ShorLoweringPolicy) (t : ShorLoweringTree) (k : KRun) (hk : ∀ s, k.σ s = none)
    (cls : Classifier) (r : ExtReg) (h : (ofTreeShaved P t).GateWorkspaceOK (.QFT r)) :
    lowerGateK P t (ofTreeShaved P t) k 1 cls (.QFT r) h = (ofTreeShaved P t).lowerQFT r h := by
  cases hc : cls.qft r with
  | none => simp only [lowerGateK, hc]
  | some s => simp only [lowerGateK, hc, lowerQFTK, hk]

/-- The macro case must match the J5 square+strip rewrite, not ordinary upstream lowering. -/
theorem gate_off (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (hk : ∀ s, k.σ s = none) (cls : Classifier) (g : Gate) (h : (ofTreeShaved P t).GateWorkspaceOK g) :
    lowerGateK P t (ofTreeShaved P t) k 1 cls g h = sf_printedTq t P g h := by
  induction g with
  | seq a b ia ib =>
    cases hm : macroArgs? (.seq a b) with
    | none =>
      rw [sf16r2_lowerGateK_seqTq _ _ _ _ _ _ _ h hm, sf16r2_printed_seqTq _ _ _ _ h hm, ia, ib]
    | some args =>
      obtain ⟨ctrl, φ, x, z⟩ := args
      rw [sf_N9_printed_siteTq t P hP ctrl φ x z _ hm h]
      cases hc : cls.site ctrl x z with
      | none => simp only [lowerGateK, hm, hc]
      | some s => simp only [lowerGateK, hm, hc, siteS, hk]
  | adj a ia => exact congrArg LowGate.adj (ia h)
  | QFT r => exact qft_off P t k hk cls r h
  | SignedPhaseProd φ x z =>
    rw [lowerGateK]
    cases cls.prod none x z with
    | none => rfl
    | some s => simp only [prodS, hk]; rfl
  | CSignedPhaseProd c φ x z =>
    rw [lowerGateK]
    cases cls.prod (some c) x z with
    | none => rfl
    | some s => simp only [prodC, hk]; rfl
  | idealCtrlModMul => exact False.elim h
  | _ => rfl

theorem lower_off (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun)
    (hk : ∀ s, k.σ s = none) (cls : Classifier) (ch : Role → FourierChoice) (ctx : ArithmeticContext)
    (q : ArithmeticPlan) (hw : (ofTreeShaved P t).GateWorkspaceOK (q.erase ctx)) :
    j5LowerRKT P t k cls ⟨ofTreeShaved P t, ch⟩ ctx q hw =
      j5LowerR ⟨ofTreeShaved P t, ch⟩ ctx q (j5Erase_wsOK _ rfl ctx q hw) := by
  induction q with
  | atom g _ => exact gate_off P hP t k hk cls g hw
  | qft s =>
    dsimp only [j5LowerRKT, j5LowerR]
    cases ch (siteRole s) with
    | exact => exact congrArg (scratchRelease ctx .exact s) (qft_off P t k hk cls _ hw)
    | classic | directCT | arithmeticCT => rfl
  | seq a b ia ib => exact congrArg₂ LowGate.seq (ia hw.1) (ib hw.2)
  | adj a ia => exact congrArg LowGate.adj (ia hw)

theorem core_off (hP : P.Admissible) (k : KRun) (hk : ∀ s, k.σ s = none) (cls : Classifier)
    (ch : Role → FourierChoice) (ctx : ArithmeticContext) (hw : (ofTreeShaved P t).GateWorkspaceOK ctx.coreGate) :
    j5AqftTreeCoreRK P t k cls ch ctx hw = j5AqftTreeCoreR P t ch ctx hw :=
  lower_off P hP t k hk cls ch ctx (corePlan ctx) hw

/- The run constructors in the kick API fix gadget mode. Expose the same circuit
   shapes at any mode to check the ledger on precisely the same schedule. -/
def scOffMode (P : ShorLoweringPolicy) (t : ShorLoweringTree) (p : KParams) (mode : KMode)
    (ch : Role → FourierChoice) (inst : ShorOrderFindingInstance) (m : ℕ) (hw : scWorkspace P t inst m) : MLowGate :=
  let rl := scLayout P t inst m
  let k := (j5TreeSemiclassicalRun P t off p inst m).withMode mode
  measuredCircuit rl.data.active
    (fun j => j5AqftTreeCoreRK P t k (j5Classifier rl) ch (scContext P t inst m j) (hw j))
    (scControl P t inst m) (regSize rl.x.active)

def coOffMode (P : ShorLoweringPolicy) (t : ShorLoweringTree) (p : KParams) (mode : KMode)
    (ch : Role → FourierChoice) (inst : ShorOrderFindingInstance) (m : ℕ)
    (hq : coQftWorkspace P t inst m) (hw : coWorkspace P t inst m) : LowGate :=
  let rl := coLayout P t inst m
  let k := (j5TreeCoherentRun P t off p inst m).withMode mode
  coherentCircuit rl.x.active rl.data.active
    (fun e q => if h : q ∈ rl.x.active.qubits then
      j5AqftTreeCoreRK P t k (j5Classifier rl) ch (coContext P t inst m e q) (hw e q h) else .id)
    (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier rl) (IQFT rl.x) hq)

theorem scOffMode_eq (hP : P.Admissible) (p : KParams) (mode : KMode) (ch : Role → FourierChoice)
    (hw : scWorkspace P t inst m) :
    scOffMode P t p mode ch inst m hw = j5AqftTreeSemiclassical P t ch inst m hw := by
  let k := (j5TreeSemiclassicalRun P t off p inst m).withMode mode
  let rl := scLayout P t inst m
  exact congrArg (fun U => measuredCircuit rl.data.active U (scControl P t inst m) (regSize rl.x.active))
    (funext fun j => core_off (t := t) hP k (fun _ => rfl) (j5Classifier rl) ch (scContext P t inst m j) (hw j))

theorem coOffMode_eq (hP : P.Admissible) (p : KParams) (mode : KMode) (ch : Role → FourierChoice)
    (hq : coQftWorkspace P t inst m) (hw : coWorkspace P t inst m) :
    coOffMode P t p mode ch inst m hq hw = j5AqftTreeCoherent P t ch inst m hq hw := by
  let k := (j5TreeCoherentRun P t off p inst m).withMode mode
  let rl := coLayout P t inst m
  dsimp only [coOffMode, j5AqftTreeCoherent]
  refine congrArg₂ (coherentCircuit rl.x.active rl.data.active) ?_ ?_
  · funext e q
    split
    · exact core_off hP k (fun _ => rfl) (j5Classifier rl) ch (coContext P t inst m e q) _
    · rfl
  · exact congrArg LowGate.adj (qft_off P t k (fun _ => rfl) (j5Classifier rl) rl.x hq)

theorem measured_off (hP : P.Admissible) (p : KParams) (ch : Role → FourierChoice) (hw : scWorkspace P t inst m) :
    j5AqftTreeSemiclassicalK P t off p ch inst m hw = j5AqftTreeSemiclassical P t ch inst m hw :=
  scOffMode_eq hP p .gadget ch hw

theorem coherent_off (hP : P.Admissible) (p : KParams) (ch : Role → FourierChoice)
    (hq : coQftWorkspace P t inst m) (hw : coWorkspace P t inst m) :
    j5AqftTreeCoherentK P t off p ch inst m hq hw = j5AqftTreeCoherent P t ch inst m hq hw :=
  coOffMode_eq hP p .gadget ch hq hw

end TreePlain
end Hybrid.J5Aqft
