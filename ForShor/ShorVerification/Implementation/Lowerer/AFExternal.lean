import ForShor.ShorVerification.Implementation.AF.External
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Recursion.Recursion

/-!
# The ancilla-free lowerer with an external dirty borrow: dirty authority and statements (M5b, P-AF8)

The owner's ruling (M5b): **a node may borrow a dirty qubit**, including the flag at Step 4. **The
controls of the current call are never lent.** This file generalises the lowerer facts to a declared
set of borrowed wires and states, for package P-AF8, what the external lowerer must satisfy. The
design follows the relaxed contract of `projects/pp-tree` (`RELAXED_CONTRACT_STAGE_B.md`: a binding
is *confined* plus *preserve control*; the dirty loan is refused by exactness, not by a grant). Only
the design is taken from there; no Lean is copied.

| Object | What |
|---|---|
| `DirtyFootprint L B` | `Footprint L` with the call's declared borrowed wires `B c x z` allowed in the lowered circuit; `B` lies outside the operands and never holds the call's control |
| `Footprint.toDirty`, `DirtyFootprint.toFootprint` | strict ⇒ dirty at any `B`, and dirty at `B = ∅` ⇒ strict (proved) |
| `DirtyIdentityOn qs U B` | ket level: on every basis value, `U` is a phase times the identity, and the phase does not depend on the bits of `B` (borrowed wires restored exactly, whatever they hold) |
| `dirtyIdentityOn_of_ketExact`, `cDirtyIdentityOn_of_ketExact` | a circuit equal to the product on every basis ket is dirty-identity on any `B` outside its operands (and control) (proved) |
| `ExtPlanReadyStmt P β`, `ExtCPlanReadyStmt P β` | **P-AF8**: readiness of the external plans, the `ready`/`cready` types at need `0` |
| `ofPolicyShavedExtOf P β hr hc` | the external lowerer given those proofs (a `PhaseProductLowerer`) |
| `ExtBodyRunStmt`, `ExtCBodyRunStmt` | **P-AF8 core**: the external body's bit-level action is the product's, and every wire, `g` included, comes back, for every value of `g` (the `body_run` shape, A10) |
| `ExtKetExactStmt P β` | **P-AF8**: the lowered external circuit equals the product on every basis ket (so, by the lemma above, it is dirty-identity on what it borrows) |
| `ExtFootprintStmt P J`, `ExtWalkStmt P J`, `ExtCWalkStmt P J` | **P-AF8**: footprint inside the operands, control and `freshLent J`; peak `|Ls|` (no extra qubit) once `J` is live |
| consumers | order finding, the QFT and the reference certificate through `ofPolicyShavedExtOf P β`, for **every** borrow choice `β` (proved one-liners of the generic theorems); corollaries for the flag, the exponent register and an abstract idle (QROAM junk) register |

**Why every choice is correct.** `AF.extWire` keeps a requested wire only if it is outside the
call's operands and is not its control, and otherwise falls back to the internal borrow. The lowered
product is then the product as an operator (`ExtKetExactStmt`), so it acts as the identity on the
borrowed wire. Any wire outside the current call is idle at that moment, wherever else it is in use:
the flag (at Step 4 it is no operand of the products), an exponent qubit other than the current
control under coherent readout, or a QROAM junk word. Which wire is chosen affects only the
resources (`ExtWalkStmt`: no extra qubit when the borrowed register is already live).
-/

namespace Shor

open Gate Operations QubitCount

namespace PhaseProductLowerer

/-! ## Dirty authority -/

/-- **The dirty footprint**: the lowered circuits of `L` name only their gate's qubits and the
call's declared borrowed wires `B c x z` (`c` the control, or `none`). The borrowed wires lie
outside the operands, and a call's control is never among them. -/
structure DirtyFootprint (L : PhaseProductLowerer) (B : Option ℕ → ExtReg → ExtReg → Set ℕ) : Prop where
  low : ∀ (phi : Angle) (x z : ExtReg), L.WorkspaceOK x z →
    ∀ p ∈ (L.lowerSignedPhaseProd phi x z).lowFootprint,
      p ∈ (Gate.SignedPhaseProd phi x z).qubitSupport ∨ p ∈ B none x z
  clow : ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg), L.CWorkspaceOK ctrl x z →
    ∀ p ∈ (L.lowerCSignedPhaseProd ctrl phi x z).lowFootprint,
      p ∈ (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport ∨ p ∈ B (some ctrl) x z
  owned : ∀ (phi : Angle) (x z : ExtReg), L.WorkspaceOK x z →
    ∀ p ∈ (L.lowerSignedPhaseProd phi x z).ownedFoot,
      p ∈ (Gate.SignedPhaseProd phi x z).qubitSupport ∨ p ∈ B none x z
  cowned : ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg), L.CWorkspaceOK ctrl x z →
    ∀ p ∈ (L.lowerCSignedPhaseProd ctrl phi x z).ownedFoot,
      p ∈ (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport ∨ p ∈ B (some ctrl) x z
  lent_outside : ∀ (c : Option ℕ) (x z : ExtReg) (p : ℕ), p ∈ B c x z →
    p ∉ x.ownedQubits ∧ p ∉ z.ownedQubits
  controls_not_lent : ∀ (ctrl : ℕ) (x z : ExtReg), ctrl ∉ B (some ctrl) x z

/-- Strict ⇒ dirty: a footprint is a dirty footprint with nothing borrowed. -/
theorem Footprint.toDirty {L : PhaseProductLowerer} (hF : Footprint L) :
    DirtyFootprint L (fun _ _ _ => ∅) where
  low phi x z h p hp := Or.inl (hF.low phi x z h p hp)
  clow ctrl phi x z h p hp := Or.inl (hF.clow ctrl phi x z h p hp)
  owned phi x z h p hp := Or.inl (hF.owned phi x z h p hp)
  cowned ctrl phi x z h p hp := Or.inl (hF.cowned ctrl phi x z h p hp)
  lent_outside _ _ _ _ hp := absurd hp (Set.notMem_empty _)
  controls_not_lent _ _ _ := Set.notMem_empty _

/-- Dirty with nothing borrowed ⇒ strict. -/
theorem DirtyFootprint.toFootprint {L : PhaseProductLowerer}
    (hD : DirtyFootprint L (fun _ _ _ => ∅)) : Footprint L where
  low phi x z h p hp := (hD.low phi x z h p hp).resolve_right (Set.notMem_empty _)
  clow ctrl phi x z h p hp := (hD.clow ctrl phi x z h p hp).resolve_right (Set.notMem_empty _)
  owned phi x z h p hp := (hD.owned phi x z h p hp).resolve_right (Set.notMem_empty _)
  cowned ctrl phi x z h p hp := (hD.cowned ctrl phi x z h p hp).resolve_right (Set.notMem_empty _)

end PhaseProductLowerer

/-- **Ket-level dirty identity.** On every basis value `U` multiplies the ket by a phase, so every
wire (each borrowed one included) is restored exactly, and the phase does not depend on the bits of
`B`. A phase-corrupted dirty loan fails the second clause. -/
def DirtyIdentityOn (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (U : LowGate)
    (B : Set ℕ) : Prop :=
  ∃ φ : qs.Basis → ℂ, (∀ b, LowerGateClass.evalL (qs := qs) U (qs.ket b) = φ b • qs.ket b) ∧
    ∀ b b', (∀ q, q ∉ B → RegEncoding.bit q b = RegEncoding.bit q b') → φ b = φ b'

section DirtyIdentity

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- A circuit that is the signed product on every basis ket is dirty-identity on every set of wires
outside the operands' active qubits. -/
theorem dirtyIdentityOn_of_ketExact (U : LowGate) (phi : Angle) (x z : ExtReg) (B : Set ℕ)
    (hx : ∀ q ∈ x.active.qubits, q ∉ B) (hz : ∀ q ∈ z.active.qubits, q ∉ B)
    (hU : ∀ b, LowerGateClass.evalL (qs := qs) U (qs.ket b) =
      qs.eval (Gate.SignedPhaseProd phi x z) (qs.ket b)) :
    DirtyIdentityOn qs U B := by
  refine ⟨fun b => Complex.exp (((Angle.toReal phi : ℝ) : ℂ) * Complex.I *
    (((extToInt x b : ℤ) : ℂ) * (((extToInt z b : ℤ) : ℂ)))), fun b => ?_, fun b b' h => ?_⟩
  · rw [hU, PhaseSemantics.eval_SignedPhaseProd_ket]
  · have ex : extToInt x b = extToInt x b' := PTP.extToInt_congr x (fun q hq => h q (hx q hq))
    have ez : extToInt z b = extToInt z b' := PTP.extToInt_congr z (fun q hq => h q (hz q hq))
    simp only [ex, ez]

/-- The controlled twin: the control must lie outside `B` as well. -/
theorem cDirtyIdentityOn_of_ketExact (U : LowGate) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (B : Set ℕ) (hc : ctrl ∉ B) (hx : ∀ q ∈ x.active.qubits, q ∉ B)
    (hz : ∀ q ∈ z.active.qubits, q ∉ B)
    (hU : ∀ b, LowerGateClass.evalL (qs := qs) U (qs.ket b) =
      qs.eval (Gate.CSignedPhaseProd ctrl phi x z) (qs.ket b)) :
    DirtyIdentityOn qs U B := by
  refine ⟨fun b => if RegEncoding.bit ctrl b then Complex.exp (((Angle.toReal phi : ℝ) : ℂ) *
    Complex.I * (((extToInt x b : ℤ) : ℂ) * (((extToInt z b : ℤ) : ℂ)))) else 1,
    fun b => ?_, fun b b' h => ?_⟩
  · rw [hU, PhaseSemantics.eval_CSignedPhaseProd_ket]
    by_cases hb : RegEncoding.bit ctrl b <;> simp [hb]
  · have ex : extToInt x b = extToInt x b' := PTP.extToInt_congr x (fun q hq => h q (hx q hq))
    have ez : extToInt z b = extToInt z b' := PTP.extToInt_congr z (fun q hq => h q (hz q hq))
    simp only [ex, ez, h ctrl hc]

end DirtyIdentity

namespace AF

/-- The wires `firstFresh J` may lend to the call `(c, x, z)` (and so to any of its children): the
wires of `J` fresh for the call. -/
def freshLent (J : List ℕ) (c : Option ℕ) (x z : ExtReg) : Set ℕ := {q | q ∈ J ∧ Fresh c x z q = true}

theorem freshLent_outside (J : List ℕ) (c : Option ℕ) (x z : ExtReg) (p : ℕ)
    (hp : p ∈ freshLent J c x z) : p ∉ x.ownedQubits ∧ p ∉ z.ownedQubits := by
  have hf := hp.2
  refine ⟨fun hm => ?_, fun hm => ?_⟩ <;> simp_all [Fresh]

theorem freshLent_controls_not_lent (J : List ℕ) (ctrl : ℕ) (x z : ExtReg) :
    ctrl ∉ freshLent J (some ctrl) x z := by
  intro hp
  have hf := hp.2
  simp [Fresh] at hf

/-! ## The statements (package P-AF8) -/

/-- **Statement (P-AF8 core, A10).** On disjoint operands where `T` shaves, with a wire `g` outside
both, the external body acts on bits as the signed product: every wire, `g` included, comes back,
and the phase is the product's, whatever `g` holds (the `body_run` shape). -/
def ExtBodyRunStmt : Prop :=
  ∀ (T : ToomCookTable) (g : ℕ) (phi : Angle) (x z : ExtReg),
    T.Admissible → ExtReg.OwnedDisjoint x z → Shaveable T x.width z.width →
    g ∉ x.ownedQubits → g ∉ z.ownedQubits →
    ∀ s : ℕ → Bool, run (opsGate (bodyOpsExt T g phi x z)) s = (s, phi * (sval x s : ℚ) * (sval z s : ℚ))

/-- **Statement (P-AF8 core).** The controlled twin (`g` is not the control). -/
def ExtCBodyRunStmt : Prop :=
  ∀ (T : ToomCookTable) (g ctrl : ℕ) (phi : Angle) (x z : ExtReg),
    T.Admissible → ExtReg.OwnedDisjoint x z → ExtReg.CtrlDisjoint ctrl x z →
    Shaveable T x.width z.width → g ∉ x.ownedQubits → g ∉ z.ownedQubits → g ≠ ctrl →
    ∀ s : ℕ → Bool, run (opsGate (cBodyOpsExt T g ctrl phi x z)) s =
      (s, if s ctrl then phi * (sval x s : ℚ) * (sval z s : ℚ) else 0)

/-- **Statement (P-AF8).** The external plan is ready on every disjoint state (the type of
`PhaseProductLowerer.ready` at need `0` and plan `signedPlanExt P β`). -/
def ExtPlanReadyStmt (P : ShorLoweringPolicy) (β : ExtBorrow) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs],
    P.Admissible →
    ∀ (phi : Angle) (x z : ExtReg) (ψ : qs.State),
      WorkspaceOKOf zeroNeed x z → RecursiveWorkspaceCleanState qs x z ψ →
      PhaseLoweringOffersReady qs (signedPlanExt P β phi x z) ψ

/-- **Statement (P-AF8).** The controlled twin. -/
def ExtCPlanReadyStmt (P : ShorLoweringPolicy) (β : ExtBorrow) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs],
    P.Admissible →
    ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (ψ : qs.State),
      CWorkspaceOKOf zeroNeed ctrl x z → RecursiveWorkspaceCleanState qs x z ψ →
      PhaseLoweringOffersReady qs (cSignedPlanExt P β ctrl phi x z) ψ

/-- **Statement (P-AF8).** The lowered external circuit is the product on every basis ket, every
value of every borrowed wire included. -/
def ExtKetExactStmt (P : ShorLoweringPolicy) (β : ExtBorrow) : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs],
    P.Admissible →
    (∀ (phi : Angle) (x z : ExtReg), WorkspaceOKOf zeroNeed x z → ∀ b : qs.Basis,
      LowerGateClass.evalL (qs := qs) (lowerGateRec (signedPlanExt P β phi x z)) (qs.ket b) =
        qs.eval (Gate.SignedPhaseProd phi x z) (qs.ket b)) ∧
    (∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg), CWorkspaceOKOf zeroNeed ctrl x z → ∀ b : qs.Basis,
      LowerGateClass.evalL (qs := qs) (lowerGateRec (cSignedPlanExt P β ctrl phi x z)) (qs.ket b) =
        qs.eval (Gate.CSignedPhaseProd ctrl phi x z) (qs.ket b))

/-- From `ExtKetExactStmt`: the lowered external product is dirty-identity on the wires it may
borrow from `J` (proved). -/
theorem ketExact_dirtyIdentity {P : ShorLoweringPolicy} {J : List ℕ}
    (h : ExtKetExactStmt P (firstFresh J)) (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] [LowerGateClass qs] (hP : P.Admissible) (phi : Angle) (x z : ExtReg)
    (hws : WorkspaceOKOf zeroNeed x z) :
    DirtyIdentityOn qs (lowerGateRec (signedPlanExt P (firstFresh J) phi x z)) (freshLent J none x z) :=
  dirtyIdentityOn_of_ketExact _ phi x z _
    (fun q hq hB => (freshLent_outside J none x z q hB).1 (List.mem_append_left _ hq))
    (fun q hq hB => (freshLent_outside J none x z q hB).2 (List.mem_append_left _ hq))
    ((h qs hP).1 phi x z hws)

/-- The controlled form: the call's control is never lent, so it stays outside the borrowed set. -/
theorem cKetExact_dirtyIdentity {P : ShorLoweringPolicy} {J : List ℕ}
    (h : ExtKetExactStmt P (firstFresh J)) (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] [LowerGateClass qs] (hP : P.Admissible) (ctrl : ℕ) (phi : Angle)
    (x z : ExtReg) (hws : CWorkspaceOKOf zeroNeed ctrl x z) :
    DirtyIdentityOn qs (lowerGateRec (cSignedPlanExt P (firstFresh J) ctrl phi x z))
      (freshLent J (some ctrl) x z) :=
  cDirtyIdentityOn_of_ketExact _ ctrl phi x z _ (freshLent_controls_not_lent J ctrl x z)
    (fun q hq hB => (freshLent_outside J _ x z q hB).1 (List.mem_append_left _ hq))
    (fun q hq hB => (freshLent_outside J _ x z q hB).2 (List.mem_append_left _ hq))
    ((h qs hP).2 ctrl phi x z hws)

end AF

namespace PhaseProductLowerer

/-- **The ancilla-free lowerer with external dirty borrows** (need `(0, 0)`), given its two
readiness proofs. At `AF.noBorrow` every node borrows internally. -/
def ofPolicyShavedExtOf (P : ShorLoweringPolicy) (β : AF.ExtBorrow) (hr : AF.ExtPlanReadyStmt P β)
    (hc : AF.ExtCPlanReadyStmt P β) : PhaseProductLowerer where
  policy := P
  need := AF.zeroNeed
  plan := AF.signedPlanExt P β
  cplan := AF.cSignedPlanExt P β
  ready := fun qs _ _ _ hP phi x z ψ hws hclean => hr qs hP phi x z ψ hws hclean
  cready := fun qs _ _ _ hP ctrl phi x z ψ hws hclean => hc qs hP ctrl phi x z ψ hws hclean

@[simp] theorem ofPolicyShavedExtOf_policy (P : ShorLoweringPolicy) (β : AF.ExtBorrow) (hr hc) :
    (ofPolicyShavedExtOf P β hr hc).policy = P := rfl

@[simp] theorem ofPolicyShavedExtOf_need (P : ShorLoweringPolicy) (β : AF.ExtBorrow) (hr hc) :
    (ofPolicyShavedExtOf P β hr hc).need = AF.zeroNeed := rfl

end PhaseProductLowerer

namespace AF

/-- **Statement (P-AF8).** Borrowing from `J`, the lowered circuits stay inside their gate's qubits and
the wires of `J` fresh for the call. The last two fields of `DirtyFootprint` are proved
(`freshLent_outside`, `freshLent_controls_not_lent`); the four footprint fields are the claim. -/
def ExtFootprintStmt (P : ShorLoweringPolicy) (J : List ℕ) : Prop :=
  ∀ (hr : ExtPlanReadyStmt P (firstFresh J)) (hc : ExtCPlanReadyStmt P (firstFresh J)),
    PhaseProductLowerer.DirtyFootprint (PhaseProductLowerer.ofPolicyShavedExtOf P (firstFresh J) hr hc)
      (freshLent J)

/-- **Statement (P-AF8).** With the borrowed register `J` live, the external product returns the live
set, peaks at its size (no extra qubit) and is well formed. -/
def ExtWalkStmt (P : ShorLoweringPolicy) (J : List ℕ) : Prop :=
  P.Admissible → ∀ (phi : Angle) (x z : ExtReg), WorkspaceOKOf zeroNeed x z → ∀ (Ls : Finset ℕ),
    regQubitSet x.active ⊆ Ls → regQubitSet z.active ⊆ Ls → (∀ q ∈ J, q ∈ Ls) →
    _root_.Disjoint Ls (regQubitSet x.reserve ∪ regQubitSet z.reserve) →
    after (lowerGateRec (signedPlanExt P (firstFresh J) phi x z)) true Ls = Ls ∧
    (lowerGateRec (signedPlanExt P (firstFresh J) phi x z)).peakQubitsFor P.negation Ls = Ls.card ∧
    WellFormed (lowerGateRec (signedPlanExt P (firstFresh J) phi x z)) true Ls

/-- **Statement (P-AF8).** The controlled twin, the control live. -/
def ExtCWalkStmt (P : ShorLoweringPolicy) (J : List ℕ) : Prop :=
  P.Admissible → ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg), CWorkspaceOKOf zeroNeed ctrl x z →
    ∀ (Ls : Finset ℕ), ctrl ∈ Ls → regQubitSet x.active ⊆ Ls → regQubitSet z.active ⊆ Ls →
    (∀ q ∈ J, q ∈ Ls) → _root_.Disjoint Ls (regQubitSet x.reserve ∪ regQubitSet z.reserve) →
    after (lowerGateRec (cSignedPlanExt P (firstFresh J) ctrl phi x z)) true Ls = Ls ∧
    (lowerGateRec (cSignedPlanExt P (firstFresh J) ctrl phi x z)).peakQubitsFor P.negation Ls =
      Ls.card ∧
    WellFormed (lowerGateRec (cSignedPlanExt P (firstFresh J) ctrl phi x z)) true Ls

/-! ## The idle registers of the owner's ruling -/

/-- Borrow the flag (idle at Step 4: no operand of the Step 4 products, and refused where it is the
call's control). -/
def flagBorrow (flag : ℕ) : ExtBorrow := firstFresh [flag]

/-- Borrow an exponent qubit other than the current control (coherent readout: the whole exponent
register is live). -/
def exponentBorrow (x : ExtReg) : ExtBorrow := firstFresh x.active.qubits

/-- Borrow from an abstract idle register (variant (e): QROAM junk words). -/
def junkBorrow (junk : Reg) : ExtBorrow := firstFresh junk.qubits

/-- Under coherent readout a controlled product borrows an exponent qubit whenever the exponent
register has a wire other than the control outside the operands, and never the control. -/
theorem exponentBorrow_lends {x : ExtReg} {ctrl : ℕ} {X Z : ExtReg}
    (h : ∃ q ∈ x.active.qubits, Fresh (some ctrl) X Z q = true) :
    ∃ g ∈ x.active.qubits, extWire (exponentBorrow x) (some ctrl) X Z = some g ∧ g ≠ ctrl := by
  obtain ⟨g, hg, he⟩ := firstFresh_lends h
  exact ⟨g, hg, he, fun hc => extWire_ne_ctrl _ ctrl X Z (hc ▸ he)⟩

end AF

namespace PhaseProductLowerer

/-! ## Consumers: correct for every borrow choice

The external lowerer is a `PhaseProductLowerer`, so the generic theorems apply to it unchanged. The
premises are the two P-AF8 readiness statements. -/

section consumers

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- **Order finding (ModMul included) with external dirty borrows**, for every borrow choice `β`. -/
theorem ofPolicyShavedExtOf_evalL_lowerGate_circuit (P : ShorLoweringPolicy) (β : AF.ExtBorrow)
    (hr : AF.ExtPlanReadyStmt P β) (hc : AF.ExtCPlanReadyStmt P β) (hP : P.Admissible)
    {η : ℝ} {a N : ℕ} {x y work scratch : ExtReg} {flag : ℕ} {b0 : qs.Basis}
    (h : LoweredShorReady qs (ofPolicyShavedExtOf P β hr hc) η a N x y work scratch flag b0)
    (hws : (ofPolicyShavedExtOf P β hr hc).GateWorkspaceOK h.circuit) :
    LowerGateClass.evalL (qs := qs) ((ofPolicyShavedExtOf P β hr hc).lowerGate h.circuit hws)
        (qs.ket b0) = qs.eval h.circuit (qs.ket b0) :=
  LoweredShorReady.evalL_lowerGate_circuit hP h hws

/-- Borrowing the flag. -/
theorem orderFinding_flagBorrow (P : ShorLoweringPolicy) (hP : P.Admissible) {η : ℝ} {a N : ℕ}
    {x y work scratch : ExtReg} {flag : ℕ} {b0 : qs.Basis}
    (hr : AF.ExtPlanReadyStmt P (AF.flagBorrow flag)) (hc : AF.ExtCPlanReadyStmt P (AF.flagBorrow flag))
    (h : LoweredShorReady qs (ofPolicyShavedExtOf P (AF.flagBorrow flag) hr hc) η a N x y work
      scratch flag b0)
    (hws : (ofPolicyShavedExtOf P (AF.flagBorrow flag) hr hc).GateWorkspaceOK h.circuit) :
    LowerGateClass.evalL (qs := qs)
        ((ofPolicyShavedExtOf P (AF.flagBorrow flag) hr hc).lowerGate h.circuit hws) (qs.ket b0) =
      qs.eval h.circuit (qs.ket b0) :=
  ofPolicyShavedExtOf_evalL_lowerGate_circuit P _ hr hc hP h hws

/-- Borrowing an exponent qubit other than the current control (coherent readout). -/
theorem orderFinding_exponentBorrow (P : ShorLoweringPolicy) (hP : P.Admissible) {η : ℝ} {a N : ℕ}
    {x y work scratch : ExtReg} {flag : ℕ} {b0 : qs.Basis}
    (hr : AF.ExtPlanReadyStmt P (AF.exponentBorrow x)) (hc : AF.ExtCPlanReadyStmt P (AF.exponentBorrow x))
    (h : LoweredShorReady qs (ofPolicyShavedExtOf P (AF.exponentBorrow x) hr hc) η a N x y work
      scratch flag b0)
    (hws : (ofPolicyShavedExtOf P (AF.exponentBorrow x) hr hc).GateWorkspaceOK h.circuit) :
    LowerGateClass.evalL (qs := qs)
        ((ofPolicyShavedExtOf P (AF.exponentBorrow x) hr hc).lowerGate h.circuit hws) (qs.ket b0) =
      qs.eval h.circuit (qs.ket b0) :=
  ofPolicyShavedExtOf_evalL_lowerGate_circuit P _ hr hc hP h hws

/-- Borrowing from an abstract idle register (QROAM junk words). -/
theorem orderFinding_junkBorrow (P : ShorLoweringPolicy) (hP : P.Admissible) (junk : Reg) {η : ℝ}
    {a N : ℕ} {x y work scratch : ExtReg} {flag : ℕ} {b0 : qs.Basis}
    (hr : AF.ExtPlanReadyStmt P (AF.junkBorrow junk)) (hc : AF.ExtCPlanReadyStmt P (AF.junkBorrow junk))
    (h : LoweredShorReady qs (ofPolicyShavedExtOf P (AF.junkBorrow junk) hr hc) η a N x y work
      scratch flag b0)
    (hws : (ofPolicyShavedExtOf P (AF.junkBorrow junk) hr hc).GateWorkspaceOK h.circuit) :
    LowerGateClass.evalL (qs := qs)
        ((ofPolicyShavedExtOf P (AF.junkBorrow junk) hr hc).lowerGate h.circuit hws) (qs.ket b0) =
      qs.eval h.circuit (qs.ket b0) :=
  ofPolicyShavedExtOf_evalL_lowerGate_circuit P _ hr hc hP h hws

end consumers

/-- **The QFT** through the external lowerer. -/
theorem ofPolicyShavedExtOf_lowerQFT_correct (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (β : AF.ExtBorrow)
    (hr : AF.ExtPlanReadyStmt P β) (hc : AF.ExtCPlanReadyStmt P β) (r : ExtReg) :
    (ofPolicyShavedExtOf P β hr hc).LowerQFTCorrect qs r :=
  lowerQFT_correct qs (ofPolicyShavedExtOf P β hr hc) r

/-- **The reference certificate** through the external lowerer, at every precision level. -/
theorem ofPolicyShavedExtOf_referenceSuccessAt (qs : QSemantics) [RegEncoding qs.Basis]
    [MeasureClass qs] [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy)
    (β : AF.ExtBorrow) (hr : AF.ExtPlanReadyStmt P β) (hc : AF.ExtCPlanReadyStmt P β)
    (hP : P.Admissible) (m : ℕ) :
    Reference.ReferenceSuccessAt qs (ofPolicyShavedExtOf P β hr hc) m :=
  Reference.referenceSuccessAt qs (ofPolicyShavedExtOf P β hr hc) hP m

end PhaseProductLowerer

end Shor
