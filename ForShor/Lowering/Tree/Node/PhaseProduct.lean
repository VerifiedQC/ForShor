import ForShor.Lowering.Tree.Node.Arith
import ForShor.Lowering.Tree.ChannelPhase
import ForShor.ShorVerification.Implementation.Lowerer.Facts
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.NaiveLeaf
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Unsigned
import ForShor.ShorVerification.Implementation.PhaseTripleProduct.Proofs.Gates.Leaf

/-!
# Node lemmas for the phase-product family

The `node_sound_*` validators of the phase product through any `PhaseProductLowerer` (with its
controlled form), the naive leaf (with its controlled form), the unsigned phase product, the
phase-triple-product leaf, and the phase product at a lowering tree.

Every one of these constructions is BUILT OUT OF ROTATIONS, so none of them is claimed exact.
Each validator carries its error ledger `e` as a parameter with the obligation
`E.errSound e den`, and the `*_opNorm` corollaries discharge it at a channel cost environment
from an operator-norm bound against the ideal up to a global phase (`OpNormErrUpToPhase`); the
ledger is empty only against the identity
ideal (`exactEnv`), where the construction is its own ideal. The contract's `rotations` field is
the construction's own angle multiset and `tExact` charges every angle through `E.tOfAngle`.

Each node lemma states its `Sat` peak value beside the `Honours` half: the leaves allocate
nothing (peak = the entry live set's size), the lowered product's peak is the lowerer's own
need, the unsigned node's is that need at the grown widths plus the two borrowed bits, and at a
lowering tree it is the tree's planned reserve `Shor.Tree.peakNeed`.

The negative control shows the other direction: with no reserve on the operands, the cost a
provider would publish from the policy's planned reserve is NOT `Sat` for the construction.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- The operands of a phase-product node as functions of the width `n` (`ctx.n`), its angle,
and the control qubit of its controlled form. -/
structure PPRegs where
  x : ℕ → ExtReg
  z : ℕ → ExtReg
  ctrl : ℕ → ℕ
  phi : Angle

/-- Admissibility of a phase-product node at `ctx`: the lowerer's policy is admissible, the
workspace fits, the operands are live and their reserves are not; under control, the
controlled workspace fits and the control is live. -/
def ppWf (Lw : PhaseProductLowerer) (R : PPRegs) (_p : Params) (ctx : Ctx) : Prop :=
  Lw.policy.Admissible ∧ Lw.WorkspaceOK (R.x ctx.n) (R.z ctx.n) ∧
    regQubitSet (R.x ctx.n).active ⊆ ctx.live ∧ regQubitSet (R.z ctx.n).active ⊆ ctx.live ∧
    _root_.Disjoint ctx.live
      (regQubitSet (R.x ctx.n).reserve ∪ regQubitSet (R.z ctx.n).reserve) ∧
    (ctx.controlled = true →
      Lw.CWorkspaceOK (R.ctrl ctx.n) (R.x ctx.n) (R.z ctx.n) ∧ R.ctrl ctx.n ∈ ctx.live)

/-- The phase-product node: `Lw.lowerSignedPhaseProd`, and under control
`Lw.lowerCSignedPhaseProd`. -/
def ppContract (E : CostEnv) (Lw : PhaseProductLowerer) (R : PPRegs) (e : List ErrorItem)
    (_p : Params) (ctx : Ctx) : NodeContract :=
  { unitaryNodeContract E
      (.unitary (Lw.lowerSignedPhaseProd R.phi (R.x ctx.n) (R.z ctx.n))) ctx.live with
    err := e
    ctrl? := if ctx.controlled then
      some { unitaryNodeContract E
        (.unitary (Lw.lowerCSignedPhaseProd (R.ctrl ctx.n) R.phi (R.x ctx.n) (R.z ctx.n)))
          ctx.live with err := e, controlled := true }
      else none }

/-! ## The naive (leaf) phase product -/

/-- Admissibility of a leaf: owned-disjoint operands, both live (with their reserves), and,
under control, a live control outside both operands. -/
def ppLeafWf (R : PPRegs) (_p : Params) (ctx : Ctx) : Prop :=
  ExtReg.OwnedDisjoint (R.x ctx.n) (R.z ctx.n) ∧
    (R.x ctx.n).ownedQubits.toFinset ⊆ ctx.live ∧ (R.z ctx.n).ownedQubits.toFinset ⊆ ctx.live ∧
    (ctx.controlled = true →
      R.ctrl ctx.n ∈ ctx.live ∧ R.ctrl ctx.n ∉ (R.x ctx.n).ownedQubits ∧
        R.ctrl ctx.n ∉ (R.z ctx.n).ownedQubits)

/-- The leaf node: `LowGate.Naive_SignedPhaseProd`, and under control
`LowGate.Naive_CSignedPhaseProd`. -/
def ppLeafContract (E : CostEnv) (R : PPRegs) (e : List ErrorItem) (_p : Params) (ctx : Ctx) :
    NodeContract :=
  { unitaryNodeContract E
      (.unitary (LowGate.Naive_SignedPhaseProd R.phi (R.x ctx.n) (R.z ctx.n))) ctx.live with
    err := e
    ctrl? := if ctx.controlled then
      some { unitaryNodeContract E
        (.unitary (LowGate.Naive_CSignedPhaseProd (R.ctrl ctx.n) R.phi (R.x ctx.n) (R.z ctx.n)))
          ctx.live with err := e, controlled := true }
      else none }

/-! ## The unsigned phase product (one reserve bit per operand) -/

/-- The operands of an unsigned node at width `n`, with their one-bit workspaces. -/
structure PPUnsignedRegs where
  x : ℕ → Reg
  z : ℕ → Reg
  ws : (n : ℕ) → Gate.PhaseProdWorkspace (x n) (z n)
  phi : Angle

/-- The unsigned node, lowered by `Lw.lowerGate` (the library's compiler) given the workspace
proof `hws`; no controlled form is offered. -/
def ppUnsignedContract (E : CostEnv) (Lw : PhaseProductLowerer) (R : PPUnsignedRegs)
    (hws : ∀ n, Lw.GateWorkspaceOK (Gate.PhaseProdUsing R.phi (R.x n) (R.z n) (R.ws n)))
    (e : List ErrorItem) (_p : Params) (ctx : Ctx) : NodeContract :=
  { unitaryNodeContract E
      (.unitary (Lw.lowerGate (Gate.PhaseProdUsing R.phi (R.x ctx.n) (R.z ctx.n) (R.ws ctx.n))
        (hws ctx.n))) ctx.live with
    err := e
    ctrl? := none }

/-! ## The phase-triple-product leaf -/

/-- The three operands of a PTP leaf at width `n`. -/
structure PTPRegs where
  x : ℕ → ExtReg
  y : ℕ → ExtReg
  z : ℕ → ExtReg
  phi : Angle

/-- The PTP leaf node: `PTP.ptpLeafCCPhase`; no controlled form is offered. -/
def ptpLeafContract (E : CostEnv) (R : PTPRegs) (e : List ErrorItem) (_p : Params) (ctx : Ctx) :
    NodeContract :=
  { unitaryNodeContract E
      (.unitary (PTP.ptpLeafCCPhase R.phi (R.x ctx.n) (R.y ctx.n) (R.z ctx.n))) ctx.live with
    err := e
    ctrl? := none }

end ForShor.Lowering.Tree

namespace ForShor.Lowering.Tree

open Shor

/-- Admissibility of the unsigned node. -/
def ppUnsignedWf (Lw : PhaseProductLowerer) (R : PPUnsignedRegs) (_p : Params) (ctx : Ctx) : Prop :=
  Lw.policy.Admissible ∧ regQubitSet (R.x ctx.n) ⊆ ctx.live ∧ regQubitSet (R.z ctx.n) ⊆ ctx.live ∧
    _root_.Disjoint ctx.live
      (regQubitSet (R.ws ctx.n).xReserve ∪ regQubitSet (R.ws ctx.n).zReserve)

/-- Admissibility of the PTP leaf. -/
def ptpLeafWf (R : PTPRegs) (_p : Params) (ctx : Ctx) : Prop :=
  PTP.LeafDisjoint (R.x ctx.n) (R.y ctx.n) (R.z ctx.n) ∧
    (R.x ctx.n).ownedQubits.toFinset ⊆ ctx.live ∧ (R.y ctx.n).ownedQubits.toFinset ⊆ ctx.live ∧
    (R.z ctx.n).ownedQubits.toFinset ⊆ ctx.live

/-! ## The channel environment with the identity ideal -/

section chan
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- The channel cost environment with the IDENTITY ideal skeleton: a construction is its own
ideal, so its ledger is empty. -/
noncomputable def exactEnv (E₀ : CostEnv) (U : LowUnitary qs) : CostEnv :=
  channelCostEnv E₀ U (fun l => l) (fun m => m) (fun _ _ => rfl)

theorem idealLow_id (g : LowGate) : idealLow (fun l => l) g = g := by
  induction g <;> simp_all [idealLow]

theorem idealM_id (m : MLowGate) : idealM (fun l => l) (fun m => m) m = m := by
  induction m <;> simp_all [idealM, idealLow_id]

/-- At the identity ideal skeleton a construction is its own ideal, so its ledger is empty.
This is the ONLY route by which a phase-product node here gets an empty ledger; against a
synthesised ideal the rotations owe items (`node_sound_pp_opNorm`). -/
theorem exactEnv_errSound_nil (E₀ : CostEnv) (U : LowUnitary qs) (m : MLowGate) :
    (exactEnv E₀ U).errSound [] m := by
  show Close qs (ledgerTV []) m (idealM (fun l => l) (fun m => m) m)
  rw [idealM_id]
  intro b c hb
  rw [sf_tvB_self]; simp [ledgerTV]

theorem exactEnv_negation (E₀ : CostEnv) (U : LowUnitary qs) :
    (exactEnv E₀ U).negation = E₀.negation := rfl

end chan


inductive Prim : LowGate → Prop
  | id : Prim .id
  | seq {U V : LowGate} : Prim U → Prim V → Prim (.seq U V)
  | H (q : ℕ) : Prim (.H q)
  | X (q : ℕ) : Prim (.X q)
  | Phase (q : ℕ) (a : Angle) : Prim (.Phase q a)
  | CNOT (c t : ℕ) : Prim (.CNOT c t)
  | Toffoli (a b t : ℕ) : Prim (.Toffoli a b t)

theorem Prim_sequence : ∀ gs : List LowGate, (∀ g ∈ gs, Prim g) →
    Prim (LowGate.sequence gs)
  | [], _ => by simpa [LowGate.sequence] using Prim.id
  | g :: gs, h => by
    simp only [LowGate.sequence]
    exact Prim.seq (h g (by simp)) (Prim_sequence gs (fun x hx => h x (by simp [hx])))

theorem Prim_CPhase (a b : ℕ) (θ : Angle) : Prim (LowGate.CPhase a b θ) := by
  unfold LowGate.CPhase
  split_ifs
  · exact Prim.Phase _ _
  · exact Prim.seq (Prim.Phase _ _) (Prim.seq (Prim.Phase _ _) (Prim.seq (Prim.CNOT _ _)
      (Prim.seq (Prim.Phase _ _) (Prim.CNOT _ _))))

theorem Prim_CCPhase (a b c : ℕ) (θ : Angle) : Prim (LowGate.CCPhase a b c θ) := by
  unfold LowGate.CCPhase
  split_ifs
  · exact Prim_CPhase _ _ _
  · exact Prim_CPhase _ _ _
  · exact Prim_CPhase _ _ _
  · exact Prim.seq (Prim_CPhase _ _ _) (Prim.seq (Prim.Phase _ _) (Prim.seq (Prim.Toffoli _ _ _)
      (Prim.seq (Prim.Phase _ _) (Prim.Toffoli _ _ _))))

theorem Prim_after {g : LowGate} (h : Prim g) (L : Finset ℕ) :
    QubitCount.after g true L = L ∪ g.usedQubits := by
  induction h generalizing L with
  | id => simp [QubitCount.after, LowGate.usedQubits]
  | seq hU hV ihU ihV =>
    simp only [QubitCount.after, LowGate.usedQubits, ihU, ihV, Finset.union_assoc]
  | H _ => rfl
  | X _ => rfl
  | Phase _ _ => rfl
  | CNOT _ _ => rfl
  | Toffoli _ _ _ => rfl

theorem Prim_peak (anc : LowGate → ℕ) (hanc : ∀ g, Prim g → anc g = 0)
    {g : LowGate} (h : Prim g) (L : Finset ℕ) :
    QubitCount.peak anc g true L = (L ∪ g.usedQubits).card := by
  induction h generalizing L with
  | id => simp [QubitCount.peak, LowGate.usedQubits]
  | seq hU hV ihU ihV =>
    simp only [QubitCount.peak, LowGate.usedQubits, ihU, ihV, Prim_after hU,
      Finset.union_assoc]
    exact max_eq_right (Finset.card_le_card (by
      intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto))
  | H q => simp only [QubitCount.peak]; rw [hanc _ (.H q)]; rfl
  | X q => simp only [QubitCount.peak]; rw [hanc _ (.X q)]; rfl
  | Phase q a => simp only [QubitCount.peak]; rw [hanc _ (.Phase q a)]; rfl
  | CNOT c t => simp only [QubitCount.peak]; rw [hanc _ (.CNOT c t)]; rfl
  | Toffoli a b t => simp only [QubitCount.peak]; rw [hanc _ (.Toffoli a b t)]; rfl

theorem Prim_scratchFor (m : NegationMethod) {g : LowGate} (h : Prim g) :
    QubitCount.scratchFor m g = 0 := by
  induction h with
  | id => rfl
  | seq hU hV ihU ihV =>
    simp only [QubitCount.scratchFor, LowGate.resources, GateResources.seq]
    simp_all [QubitCount.scratchFor]
  | H _ => rfl
  | X _ => rfl
  | Phase _ _ => rfl
  | CNOT _ _ => rfl
  | Toffoli _ _ _ => rfl

theorem Prim_wf {g : LowGate} (h : Prim g) (L : Finset ℕ) (hs : g.usedQubits ⊆ L) :
    QubitCount.WellFormed g true L := by
  induction h generalizing L with
  | id => trivial
  | seq hU hV ihU ihV =>
    simp only [LowGate.usedQubits, Finset.union_subset_iff] at hs
    refine ⟨ihU L hs.1, ihV _ ?_⟩
    rw [Prim_after hU, Finset.union_eq_left.mpr hs.1]; exact hs.2
  | H _ => exact hs
  | X _ => exact hs
  | Phase _ _ => exact hs
  | CNOT _ _ => exact hs
  | Toffoli _ _ _ => exact hs

theorem Prim_toffoli (M : LowGateResourceModel) {g : LowGate} (h : Prim g) :
    (LowGate.resources M g).toffoli = PTP.toffCount g := by
  induction h with
  | id => rfl
  | seq hU hV ihU ihV =>
    simp [LowGate.resources, GateResources.seq, PTP.toffCount, ihU, ihV]
  | H _ => rfl
  | X _ => rfl
  | Phase _ _ => rfl
  | CNOT _ _ => rfl
  | Toffoli _ _ _ => rfl

theorem card_rotationAngles (g : LowGate) :
    Multiset.card (rotationAngles g) = PTP.rotCount g := by
  induction g with
  | seq U V ihU ihV => simp [rotationAngles, PTP.rotCount, ihU, ihV]
  | adj U ih => simp [rotationAngles, PTP.rotCount, ih]
  | Phase _ _ => simp [rotationAngles, PTP.rotCount]
  | _ => rfl

theorem rotationAngles_sequence (gs : List LowGate) :
    rotationAngles (LowGate.sequence gs) = (gs.map rotationAngles).sum := by
  induction gs with
  | nil => simp [LowGate.sequence, rotationAngles]
  | cons g gs ih => simp [LowGate.sequence, rotationAngles, ih]

theorem usedQubits_CPhase_subset (a b : ℕ) (θ : Angle) :
    LowGate.usedQubits (LowGate.CPhase a b θ) ⊆ {a, b} := by
  intro q hq
  simp only [LowGate.CPhase] at hq
  split_ifs at hq <;> simp [LowGate.usedQubits] at hq <;> simp <;> tauto

theorem usedQubits_CCPhase_subset (a b c : ℕ) (θ : Angle) :
    LowGate.usedQubits (LowGate.CCPhase a b c θ) ⊆ {a, b, c} := by
  intro q hq
  simp only [LowGate.CCPhase, LowGate.CPhase] at hq
  split_ifs at hq <;> simp [LowGate.usedQubits] at hq <;> simp <;> tauto

theorem usedQubits_sequence_subset (S : Finset ℕ) (l : List LowGate)
    (h : ∀ g ∈ l, g.usedQubits ⊆ S) : (LowGate.sequence l).usedQubits ⊆ S := by
  induction l with
  | nil => simp [LowGate.sequence, LowGate.usedQubits]
  | cons g gs ih =>
    simp only [LowGate.sequence, LowGate.usedQubits]
    exact Finset.union_subset (h g (by simp))
      (ih (fun x hx => h x (by simp [hx])))


theorem rotCount_CPhase_ne {a b : ℕ} (h : a ≠ b) (θ : Angle) :
    PTP.rotCount (LowGate.CPhase a b θ) = 3 := by
  simp [LowGate.CPhase, h, PTP.rotCount]

theorem toffCount_CPhase (a b : ℕ) (θ : Angle) : PTP.toffCount (LowGate.CPhase a b θ) = 0 := by
  unfold LowGate.CPhase
  split_ifs <;> simp [PTP.toffCount]

theorem rotCount_CCPhase_distinct {a b c : ℕ} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c)
    (θ : Angle) : PTP.rotCount (LowGate.CCPhase a b c θ) = 5 := by
  simp [LowGate.CCPhase, h1, h2, h3, rotCount_CPhase_ne, PTP.rotCount]

theorem toffCount_CCPhase_distinct {a b c : ℕ} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c)
    (θ : Angle) : PTP.toffCount (LowGate.CCPhase a b c θ) = 2 := by
  simp [LowGate.CCPhase, h1, h2, h3, toffCount_CPhase, PTP.toffCount]

theorem mem_naiveSignedPhaseGates {phi : Angle} {x z : ExtReg} {g : LowGate}
    (hg : g ∈ LowGate.naiveSignedPhaseGates phi x z) :
    ∃ xt ∈ signedTerms x, ∃ zt ∈ signedTerms z,
      g = LowGate.CPhase xt.1 zt.1 (phi * (xt.2 : ℚ) * (zt.2 : ℚ)) := by
  simp only [LowGate.naiveSignedPhaseGates, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨xt, hx, zt, hz, rfl⟩ := hg
  exact ⟨xt, hx, zt, hz, rfl⟩

theorem mem_naiveCSignedPhaseGates {ctrl : ℕ} {phi : Angle} {x z : ExtReg} {g : LowGate}
    (hg : g ∈ LowGate.naiveCSignedPhaseGates ctrl phi x z) :
    ∃ xt ∈ signedTerms x, ∃ zt ∈ signedTerms z,
      g = LowGate.CCPhase ctrl xt.1 zt.1 (phi * (xt.2 : ℚ) * (zt.2 : ℚ)) := by
  simp only [LowGate.naiveCSignedPhaseGates, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨xt, hx, zt, hz, rfl⟩ := hg
  exact ⟨xt, hx, zt, hz, rfl⟩

theorem prim_Naive (phi : Angle) (x z : ExtReg) :
    Prim (LowGate.Naive_SignedPhaseProd phi x z) := by
  unfold LowGate.Naive_SignedPhaseProd
  apply Prim_sequence
  intro g hg
  obtain ⟨xt, hx, zt, hz, rfl⟩ := mem_naiveSignedPhaseGates hg
  exact Prim_CPhase _ _ _

theorem prim_NaiveC (ctrl : ℕ) (phi : Angle) (x z : ExtReg) :
    Prim (LowGate.Naive_CSignedPhaseProd ctrl phi x z) := by
  unfold LowGate.Naive_CSignedPhaseProd
  apply Prim_sequence
  intro g hg
  obtain ⟨xt, hx, zt, hz, rfl⟩ := mem_naiveCSignedPhaseGates hg
  exact Prim_CCPhase _ _ _ _

theorem ppLeaf_rotCount (phi : Angle) (x z : ExtReg) (h : ExtReg.OwnedDisjoint x z) :
    PTP.rotCount (LowGate.Naive_SignedPhaseProd phi x z) = 3 * (x.width * z.width) := by
  unfold LowGate.Naive_SignedPhaseProd
  rw [PTP.count_sequence PTP.rotCount rfl (fun _ _ => rfl),
    PTP.sum_const_of_mem _ 3 _ ?_, LowerGateClass.naiveSignedPhaseGates_length]
  intro g hg
  obtain ⟨xt, hx, zt, hz, rfl⟩ := mem_naiveSignedPhaseGates hg
  exact rotCount_CPhase_ne (LowerGateClass.signedTerms_ne_of_ownedDisjoint x z h hx hz) _

/-- The leaf carries exactly `3 |x| |z|` rotations (C2). -/
theorem ppLeaf_rotations (phi : Angle) (x z : ExtReg) (h : ExtReg.OwnedDisjoint x z) :
    Multiset.card (rotationAngles (LowGate.Naive_SignedPhaseProd phi x z)) =
      3 * (x.width * z.width) := by
  rw [card_rotationAngles, ppLeaf_rotCount phi x z h]

theorem ppLeaf_toffCount (phi : Angle) (x z : ExtReg) :
    PTP.toffCount (LowGate.Naive_SignedPhaseProd phi x z) = 0 := by
  unfold LowGate.Naive_SignedPhaseProd
  rw [PTP.count_sequence PTP.toffCount rfl (fun _ _ => rfl),
    PTP.sum_const_of_mem _ 0 _ ?_, zero_mul]
  intro g hg
  obtain ⟨xt, hx, zt, hz, rfl⟩ := mem_naiveSignedPhaseGates hg
  exact toffCount_CPhase _ _ _

/-- The leaf carries no Toffoli (C2). -/
theorem ppLeaf_toffoli (m : NegationMethod) (phi : Angle) (x z : ExtReg) :
    toffoliCount m (.unitary (LowGate.Naive_SignedPhaseProd phi x z)) = 0 := by
  show (LowGate.resources (shorGateResourceModelFor m) _).toffoli = 0
  rw [Prim_toffoli _ (prim_Naive phi x z), ppLeaf_toffCount]

theorem ppLeafC_rotCount (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (h : ExtReg.OwnedDisjoint x z)
    (hcx : ctrl ∉ x.ownedQubits) (hcz : ctrl ∉ z.ownedQubits) :
    PTP.rotCount (LowGate.Naive_CSignedPhaseProd ctrl phi x z) = 5 * (x.width * z.width) := by
  unfold LowGate.Naive_CSignedPhaseProd
  rw [PTP.count_sequence PTP.rotCount rfl (fun _ _ => rfl),
    PTP.sum_const_of_mem _ 5 _ ?_, LowGate.naiveCSignedPhaseGates_length]
  intro g hg
  obtain ⟨xt, hx, zt, hz, rfl⟩ := mem_naiveCSignedPhaseGates hg
  have h1 : ctrl ≠ xt.1 := fun e => hcx (e ▸ List.mem_append_left _ (LowerGateClass.signedTerms_fst_mem hx))
  have h2 : ctrl ≠ zt.1 := fun e => hcz (e ▸ List.mem_append_left _ (LowerGateClass.signedTerms_fst_mem hz))
  exact rotCount_CCPhase_distinct h1 h2 (LowerGateClass.signedTerms_ne_of_ownedDisjoint x z h hx hz) _

theorem ppLeafC_toffCount (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (h : ExtReg.OwnedDisjoint x z)
    (hcx : ctrl ∉ x.ownedQubits) (hcz : ctrl ∉ z.ownedQubits) :
    PTP.toffCount (LowGate.Naive_CSignedPhaseProd ctrl phi x z) = 2 * (x.width * z.width) := by
  unfold LowGate.Naive_CSignedPhaseProd
  rw [PTP.count_sequence PTP.toffCount rfl (fun _ _ => rfl),
    PTP.sum_const_of_mem _ 2 _ ?_, LowGate.naiveCSignedPhaseGates_length]
  intro g hg
  obtain ⟨xt, hx, zt, hz, rfl⟩ := mem_naiveCSignedPhaseGates hg
  have h1 : ctrl ≠ xt.1 := fun e => hcx (e ▸ List.mem_append_left _ (LowerGateClass.signedTerms_fst_mem hx))
  have h2 : ctrl ≠ zt.1 := fun e => hcz (e ▸ List.mem_append_left _ (LowerGateClass.signedTerms_fst_mem hz))
  exact toffCount_CCPhase_distinct h1 h2 (LowerGateClass.signedTerms_ne_of_ownedDisjoint x z h hx hz) _

theorem ppLeafC_rotations (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (h : ExtReg.OwnedDisjoint x z)
    (hcx : ctrl ∉ x.ownedQubits) (hcz : ctrl ∉ z.ownedQubits) :
    Multiset.card (rotationAngles (LowGate.Naive_CSignedPhaseProd ctrl phi x z)) =
      5 * (x.width * z.width) := by
  rw [card_rotationAngles, ppLeafC_rotCount ctrl phi x z h hcx hcz]

theorem ppLeafC_toffoli (m : NegationMethod) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (h : ExtReg.OwnedDisjoint x z) (hcx : ctrl ∉ x.ownedQubits) (hcz : ctrl ∉ z.ownedQubits) :
    toffoliCount m (.unitary (LowGate.Naive_CSignedPhaseProd ctrl phi x z)) =
      2 * (x.width * z.width) := by
  show (LowGate.resources (shorGateResourceModelFor m) _).toffoli = _
  rw [Prim_toffoli _ (prim_NaiveC ctrl phi x z), ppLeafC_toffCount ctrl phi x z h hcx hcz]

theorem rotationAngles_CPhase_ne {a b : ℕ} (h : a ≠ b) (θ : Angle) :
    rotationAngles (LowGate.CPhase a b θ) = {θ / 2, θ / 2, -(θ / 2)} := by
  simp [LowGate.CPhase, h, rotationAngles, neg_div, Multiset.insert_eq_cons]

theorem tOfAngle_CPhase_ne (E : CostEnv) {a b : ℕ} (h : a ≠ b) (θ : Angle) :
    ((rotationAngles (LowGate.CPhase a b θ)).map E.tOfAngle).sum = 3 * E.tOfAngle (θ / 2) := by
  rw [rotationAngles_CPhase_ne h]
  simp [E.tOfAngle_neg]; ring


theorem usedQubits_naive_subset (phi : Angle) (x z : ExtReg) (L : Finset ℕ)
    (hx : x.ownedQubits.toFinset ⊆ L) (hz : z.ownedQubits.toFinset ⊆ L) :
    (LowGate.Naive_SignedPhaseProd phi x z).usedQubits ⊆ L := by
  unfold LowGate.Naive_SignedPhaseProd
  apply usedQubits_sequence_subset
  intro g hg
  obtain ⟨xt, hxt, zt, hzt, rfl⟩ := mem_naiveSignedPhaseGates hg
  refine (usedQubits_CPhase_subset _ _ _).trans ?_
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact hx (List.mem_toFinset.mpr (List.mem_append_left _ (LowerGateClass.signedTerms_fst_mem hxt)))
  · exact hz (List.mem_toFinset.mpr (List.mem_append_left _ (LowerGateClass.signedTerms_fst_mem hzt)))

theorem usedQubits_naiveC_subset (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (L : Finset ℕ)
    (hc : ctrl ∈ L) (hx : x.ownedQubits.toFinset ⊆ L) (hz : z.ownedQubits.toFinset ⊆ L) :
    (LowGate.Naive_CSignedPhaseProd ctrl phi x z).usedQubits ⊆ L := by
  unfold LowGate.Naive_CSignedPhaseProd
  apply usedQubits_sequence_subset
  intro g hg
  obtain ⟨xt, hxt, zt, hzt, rfl⟩ := mem_naiveCSignedPhaseGates hg
  refine (usedQubits_CCPhase_subset _ _ _ _).trans ?_
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact hc
  · exact hx (List.mem_toFinset.mpr (List.mem_append_left _ (LowerGateClass.signedTerms_fst_mem hxt)))
  · exact hz (List.mem_toFinset.mpr (List.mem_append_left _ (LowerGateClass.signedTerms_fst_mem hzt)))

theorem ppLeaf_walk (E : CostEnv) (phi : Angle) (x z : ExtReg) (L : Finset ℕ)
    (hx : x.ownedQubits.toFinset ⊆ L) (hz : z.ownedQubits.toFinset ⊆ L) :
    QubitCount.WellFormed (LowGate.Naive_SignedPhaseProd phi x z) true L ∧
    QubitCount.after (LowGate.Naive_SignedPhaseProd phi x z) true L = L ∧
    MLowGate.peakQubitsFor E.negation (.unitary (LowGate.Naive_SignedPhaseProd phi x z)) L =
      L.card := by
  have hu := usedQubits_naive_subset phi x z L hx hz
  have hp := prim_Naive phi x z
  refine ⟨Prim_wf hp L hu, by rw [Prim_after hp, Finset.union_eq_left.mpr hu], ?_⟩
  show QubitCount.peak (QubitCount.scratchFor E.negation) _ true L = _
  rw [Prim_peak _ (fun g hg => Prim_scratchFor E.negation hg) hp,
    Finset.union_eq_left.mpr hu]

theorem ppLeafC_walk (E : CostEnv) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (L : Finset ℕ)
    (hc : ctrl ∈ L) (hx : x.ownedQubits.toFinset ⊆ L) (hz : z.ownedQubits.toFinset ⊆ L) :
    QubitCount.WellFormed (LowGate.Naive_CSignedPhaseProd ctrl phi x z) true L ∧
    QubitCount.after (LowGate.Naive_CSignedPhaseProd ctrl phi x z) true L = L ∧
    MLowGate.peakQubitsFor E.negation (.unitary (LowGate.Naive_CSignedPhaseProd ctrl phi x z)) L =
      L.card := by
  have hu := usedQubits_naiveC_subset ctrl phi x z L hc hx hz
  have hp := prim_NaiveC ctrl phi x z
  refine ⟨Prim_wf hp L hu, by rw [Prim_after hp, Finset.union_eq_left.mpr hu], ?_⟩
  show QubitCount.peak (QubitCount.scratchFor E.negation) _ true L = _
  rw [Prim_peak _ (fun g hg => Prim_scratchFor E.negation hg) hp,
    Finset.union_eq_left.mpr hu]



/-! ## The leaf nodes

The naive leaf is a sequence of `CPhase`/`CCPhase` gates: it is built ENTIRELY out of
rotations, so it is never claimed exact. Its validator carries the error ledger `e` as a
parameter, with the obligation `E.errSound e den` — the same discipline as the QFT node. The
contract's `rotations` field is the leaf's own angle multiset and `tExact` charges each angle
through `E.tOfAngle`, so the rotations are paid for in the cost as well as in the ledger. -/

/-- The controlled form of the generic node core, with the ledger. -/
theorem honours_unitaryNodeContract_ctrl (E : CostEnv) (g : LowGate) (e : List ErrorItem)
    (herr : E.errSound e (.unitary g)) (L : Finset ℕ)
    (hafter : MLowGate.after (.unitary g) L = L) (hwf : wfM (.unitary g) L) :
    Honours E { unitaryNodeContract E (.unitary g) L with err := e, controlled := true } :=
  { honours_unitaryNodeContract E g e herr L hafter hwf with }


/-- **The naive phase-product leaf node, for every `CostEnv`, with its rotation ledger.** The
second half is the `Sat` peak value: the leaf allocates nothing, so its peak is the entry live
set's own size. -/
theorem node_sound_ppLeaf (E : CostEnv) (R : PPRegs) (e : List ErrorItem)
    (herr : ∀ n, E.errSound e
      (.unitary (LowGate.Naive_SignedPhaseProd R.phi (R.x n) (R.z n)))) :
    NodeSoundStatement E (ppLeafWf R) (ppLeafContract E R e) ∧
      (∀ (p : Params) (ctx : Ctx), ppLeafWf R p ctx →
        (ppLeafContract E R e p ctx).peak ctx.live = ctx.live.card) := by
  constructor
  · intro p ctx hwf
    obtain ⟨_, hx, hz, _⟩ := hwf
    obtain ⟨hw, ha, _⟩ := ppLeaf_walk E R.phi (R.x ctx.n) (R.z ctx.n) ctx.live hx hz
    exact honours_unitaryNodeContract E _ e (herr ctx.n) ctx.live ha hw
  · intro p ctx hwf
    obtain ⟨_, hx, hz, _⟩ := hwf
    exact (ppLeaf_walk E R.phi (R.x ctx.n) (R.z ctx.n) ctx.live hx hz).2.2

/-- The controlled leaf, with the ledger of the controlled construction. -/
theorem node_sound_ppLeaf_ctrl (E : CostEnv) (R : PPRegs) (e : List ErrorItem)
    (herr : ∀ n, E.errSound e
      (.unitary (LowGate.Naive_CSignedPhaseProd (R.ctrl n) R.phi (R.x n) (R.z n)))) :
    NodeCtrlSoundStatement E (ppLeafWf R) (ppLeafContract E R e) := by
  intro p ctx hwf c hc
  obtain ⟨_, hx, hz, hctl⟩ := hwf
  simp only [ppLeafContract] at hc
  split_ifs at hc with hctx
  · simp only [Option.mem_def, Option.some.injEq] at hc
    subst hc
    obtain ⟨hcl, _, _⟩ := hctl hctx
    obtain ⟨hw, ha, _⟩ := ppLeafC_walk E (R.ctrl ctx.n) R.phi (R.x ctx.n) (R.z ctx.n) ctx.live hcl hx hz
    exact ⟨honours_unitaryNodeContract_ctrl E _ e (herr ctx.n) ctx.live ha hw, rfl⟩
  · simp at hc

theorem node_ppLeaf_construction {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (E : CostEnv) (R : PPRegs) (e : List ErrorItem) (p : Params) (ctx : Ctx) (b : qs.Basis) :
    (ppLeafContract E R e p ctx).den =
      .unitary (LowGate.Naive_SignedPhaseProd R.phi (R.x ctx.n) (R.z ctx.n)) ∧
    LowerGateClass.evalL (qs := qs)
        (LowGate.Naive_SignedPhaseProd R.phi (R.x ctx.n) (R.z ctx.n)) (qs.ket b) =
      Complex.exp (((Angle.toReal R.phi : ℝ) : ℂ) * Complex.I *
        (((extToInt (R.x ctx.n) b : ℤ) : ℂ) * ((extToInt (R.z ctx.n) b : ℤ) : ℂ))) • qs.ket b :=
  ⟨rfl, LowerGateClass.evalL_naive_signedPhaseProd_ket _ _ _ b⟩

theorem node_ppLeafC_construction {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (E : CostEnv) (R : PPRegs) (e : List ErrorItem) (p : Params) (ctx : Ctx) (hc : ctx.controlled = true)
    (b : qs.Basis) :
    (ppLeafContract E R e p ctx).ctrl? = some { unitaryNodeContract E
        (.unitary (LowGate.Naive_CSignedPhaseProd (R.ctrl ctx.n) R.phi (R.x ctx.n) (R.z ctx.n)))
          ctx.live with err := e, controlled := true } ∧
    LowerGateClass.evalL (qs := qs)
        (LowGate.Naive_CSignedPhaseProd (R.ctrl ctx.n) R.phi (R.x ctx.n) (R.z ctx.n)) (qs.ket b) =
      if RegEncoding.bit (R.ctrl ctx.n) b = true then
        Complex.exp (((Angle.toReal R.phi : ℝ) : ℂ) * Complex.I *
          (((extToInt (R.x ctx.n) b : ℤ) : ℂ) * ((extToInt (R.z ctx.n) b : ℤ) : ℂ))) • qs.ket b
      else qs.ket b :=
  ⟨by simp [ppLeafContract, hc], LowerGateClass.evalL_naive_csignedPhaseProd_ket _ _ _ _ b⟩



section walk
variable (Lw : PhaseProductLowerer) (F : PhaseProductLowerer.Facts Lw) (R : PPRegs)
  (p : Params) (ctx : Ctx)
include F

theorem pp_walk (h : ppWf Lw R p ctx) :
    QubitCount.after (Lw.lowerSignedPhaseProd R.phi (R.x ctx.n) (R.z ctx.n)) true ctx.live
      = ctx.live ∧
    MLowGate.peakQubitsFor Lw.policy.negation
        (.unitary (Lw.lowerSignedPhaseProd R.phi (R.x ctx.n) (R.z ctx.n))) ctx.live
      = ctx.live.card + F.peak.need (R.x ctx.n).width (R.z ctx.n).width ∧
    QubitCount.WellFormed (Lw.lowerSignedPhaseProd R.phi (R.x ctx.n) (R.z ctx.n)) true
      ctx.live :=
  F.peak.walk h.1 R.phi _ _ h.2.1 ctx.live h.2.2.1 h.2.2.2.1 h.2.2.2.2.1

theorem pp_cwalk (h : ppWf Lw R p ctx) (hc : ctx.controlled = true) :
    QubitCount.after (Lw.lowerCSignedPhaseProd (R.ctrl ctx.n) R.phi (R.x ctx.n) (R.z ctx.n))
      true ctx.live = ctx.live ∧
    MLowGate.peakQubitsFor Lw.policy.negation
        (.unitary (Lw.lowerCSignedPhaseProd (R.ctrl ctx.n) R.phi (R.x ctx.n) (R.z ctx.n)))
        ctx.live
      = ctx.live.card + F.peak.need (R.x ctx.n).width (R.z ctx.n).width ∧
    QubitCount.WellFormed
      (Lw.lowerCSignedPhaseProd (R.ctrl ctx.n) R.phi (R.x ctx.n) (R.z ctx.n)) true
      ctx.live :=
  F.peak.cwalk h.1 _ R.phi _ _ (h.2.2.2.2.2 hc).1 ctx.live (h.2.2.2.2.2 hc).2 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1

end walk


/-- Value lemma: needs `hneg` (it fixes the environment's negation method to the lowerer's). -/
theorem ppContract_peak_value (Lw : PhaseProductLowerer) (F : PhaseProductLowerer.Facts Lw)
    (R : PPRegs) (E : CostEnv) (e : List ErrorItem) (hneg : E.negation = Lw.policy.negation) (p : Params) (ctx : Ctx)
    (h : ppWf Lw R p ctx) :
    (ppContract E Lw R e p ctx).peak ctx.live =
      ctx.live.card + F.peak.need (R.x ctx.n).width (R.z ctx.n).width := by
  show MLowGate.peakQubitsFor E.negation _ _ = _
  rw [hneg]; exact (pp_walk Lw F R p ctx h).2.1

theorem ppContract_peak_value_ctrl (Lw : PhaseProductLowerer) (F : PhaseProductLowerer.Facts Lw)
    (R : PPRegs) (E : CostEnv) (e : List ErrorItem) (hneg : E.negation = Lw.policy.negation) (p : Params) (ctx : Ctx)
    (h : ppWf Lw R p ctx) (hc : ctx.controlled = true) :
    ∀ c ∈ (ppContract E Lw R e p ctx).ctrl?, c.peak ctx.live =
      ctx.live.card + F.peak.need (R.x ctx.n).width (R.z ctx.n).width := by
  intro c hc'
  simp only [ppContract, hc, ite_true, Option.mem_def, Option.some.injEq] at hc'
  subst hc'
  show MLowGate.peakQubitsFor E.negation _ _ = _
  rw [hneg]; exact (pp_cwalk Lw F R p ctx h hc).2.1




theorem node_sound_pp (Lw : PhaseProductLowerer) (F : PhaseProductLowerer.Facts Lw) (R : PPRegs)
    (E : CostEnv) (e : List ErrorItem)
    (herr : ∀ n, E.errSound e (.unitary (Lw.lowerSignedPhaseProd R.phi (R.x n) (R.z n)))) :
    NodeSoundStatement E (ppWf Lw R) (ppContract E Lw R e) ∧
      (E.negation = Lw.policy.negation → ∀ (p : Params) (ctx : Ctx), ppWf Lw R p ctx →
        (ppContract E Lw R e p ctx).peak ctx.live
          = ctx.live.card + F.peak.need (R.x ctx.n).width (R.z ctx.n).width) := by
  constructor
  · intro p ctx h
    obtain ⟨h1, -, h3⟩ := pp_walk Lw F R p ctx h
    exact honours_unitaryNodeContract E _ e (herr ctx.n) _ h1 h3
  · intro hneg p ctx h
    exact ppContract_peak_value Lw F R E e hneg p ctx h

theorem node_sound_pp_ctrl (Lw : PhaseProductLowerer) (F : PhaseProductLowerer.Facts Lw)
    (R : PPRegs) (E : CostEnv) (e : List ErrorItem)
    (herr : ∀ n, E.errSound e
      (.unitary (Lw.lowerCSignedPhaseProd (R.ctrl n) R.phi (R.x n) (R.z n)))) :
    NodeCtrlSoundStatement E (ppWf Lw R) (ppContract E Lw R e) := by
  intro p ctx h c hc
  by_cases hct : ctx.controlled = true
  · simp only [ppContract, hct, ite_true, Option.mem_def, Option.some.injEq] at hc
    subst hc
    obtain ⟨h1, -, h3⟩ := pp_cwalk Lw F R p ctx h hct
    exact ⟨honours_unitaryNodeContract_ctrl E _ e (herr ctx.n) _ h1 h3, rfl⟩
  · simp [ppContract, hct] at hc

section construction
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

theorem node_pp_construction (E : CostEnv) (Lw : PhaseProductLowerer) (R : PPRegs)
    (e : List ErrorItem) (p : Params)
    (ctx : Ctx) (h : ppWf Lw R p ctx) :
    (ppContract E Lw R e p ctx).den =
      .unitary (Lw.lowerSignedPhaseProd R.phi (R.x ctx.n) (R.z ctx.n)) ∧
    ∀ ψ : qs.State, RecursiveWorkspaceCleanState qs (R.x ctx.n) (R.z ctx.n) ψ →
      LowerGateClass.evalL (qs := qs) (Lw.lowerSignedPhaseProd R.phi (R.x ctx.n) (R.z ctx.n)) ψ =
        qs.eval (Gate.SignedPhaseProd R.phi (R.x ctx.n) (R.z ctx.n)) ψ :=
  ⟨rfl, fun ψ hc => Lw.lowerSignedPhaseProd_correct qs h.1 _ _ _ ψ h.2.1 hc⟩

theorem node_pp_construction_ctrl (E : CostEnv) (Lw : PhaseProductLowerer) (R : PPRegs)
    (e : List ErrorItem) (p : Params) (ctx : Ctx) (h : ppWf Lw R p ctx) (hct : ctx.controlled = true) :
    (ppContract E Lw R e p ctx).ctrl?.map CoreContract.den =
      some (.unitary (Lw.lowerCSignedPhaseProd (R.ctrl ctx.n) R.phi (R.x ctx.n) (R.z ctx.n))) ∧
    ∀ ψ : qs.State, RecursiveWorkspaceCleanState qs (R.x ctx.n) (R.z ctx.n) ψ →
      LowerGateClass.evalL (qs := qs)
          (Lw.lowerCSignedPhaseProd (R.ctrl ctx.n) R.phi (R.x ctx.n) (R.z ctx.n)) ψ =
        qs.eval (Gate.CSignedPhaseProd (R.ctrl ctx.n) R.phi (R.x ctx.n) (R.z ctx.n)) ψ := by
  refine ⟨by simp [ppContract, hct, unitaryNodeContract], fun ψ hc => ?_⟩
  exact Lw.lowerCSignedPhaseProd_correct qs h.1 _ _ _ _ ψ (h.2.2.2.2.2 hct).1 hc

end construction


/-- **The phase-product node at a lowering tree.** The peak half states the tree's own reserve
need (`Shor.Tree.peakNeed P t`) as the contract's peak, so the reserve the tree plans for is
the reserve the node is charged for. -/
theorem node_sound_pp_tree (E : CostEnv) (P : ShorLoweringPolicy)
    (t : ShorLoweringTree) (R : PPRegs) (e : List ErrorItem)
    (herr : ∀ n, E.errSound e (.unitary
      ((PhaseProductLowerer.ofTree P t).lowerSignedPhaseProd R.phi (R.x n) (R.z n)))) :
    NodeSoundStatement E (ppWf (PhaseProductLowerer.ofTree P t) R)
      (ppContract E (PhaseProductLowerer.ofTree P t) R e) ∧
      (E.negation = P.negation → ∀ (p : Params) (ctx : Ctx),
        ppWf (PhaseProductLowerer.ofTree P t) R p ctx →
        (ppContract E (PhaseProductLowerer.ofTree P t) R e p ctx).peak ctx.live
          = ctx.live.card + Shor.Tree.peakNeed P t (R.x ctx.n).width (R.z ctx.n).width) :=
  node_sound_pp _ (PhaseProductLowerer.treeFacts P t) R E e herr

theorem node_sound_pp_tree_ctrl (E : CostEnv)
    (P : ShorLoweringPolicy) (t : ShorLoweringTree) (R : PPRegs) (e : List ErrorItem)
    (herr : ∀ n, E.errSound e (.unitary
      ((PhaseProductLowerer.ofTree P t).lowerCSignedPhaseProd (R.ctrl n) R.phi (R.x n) (R.z n)))) :
    NodeCtrlSoundStatement E (ppWf (PhaseProductLowerer.ofTree P t) R)
      (ppContract E (PhaseProductLowerer.ofTree P t) R e) :=
  node_sound_pp_ctrl _ (PhaseProductLowerer.treeFacts P t) R E e herr

theorem node_sound_pp_tree_peak (E : CostEnv) (e : List ErrorItem) (P : ShorLoweringPolicy)
    (t : ShorLoweringTree) (hneg : E.negation = P.negation) (R : PPRegs) (p : Params) (ctx : Ctx)
    (h : ppWf (PhaseProductLowerer.ofTree P t) R p ctx) :
    (ppContract E (PhaseProductLowerer.ofTree P t) R e p ctx).peak ctx.live =
      ctx.live.card + Shor.Tree.peakNeed P t (R.x ctx.n).width (R.z ctx.n).width :=
  ppContract_peak_value _ (PhaseProductLowerer.treeFacts P t) R E e hneg p ctx h


theorem lowerGate_ppUsing_eq_wrap (Lw : PhaseProductLowerer) (phi : Angle) (x z : Reg)
    (ws : Gate.PhaseProdWorkspace x z) (h : Lw.GateWorkspaceOK (Gate.PhaseProdUsing phi x z ws)) :
    Lw.lowerGate (Gate.PhaseProdUsing phi x z ws) h =
      QubitCount.wrap ws.xExt ws.zExt
        (Lw.lowerSignedPhaseProd phi (ws.xExt.grow 1) (ws.zExt.grow 1)) := rfl

theorem ppUnsignedContract_ctrl_none (E : CostEnv) (e : List ErrorItem) (Lw : PhaseProductLowerer)
    (R : PPUnsignedRegs)
    (hws : ∀ n, Lw.GateWorkspaceOK (Gate.PhaseProdUsing R.phi (R.x n) (R.z n) (R.ws n)))
    (p : Params) (ctx : Ctx) :
    (ppUnsignedContract E Lw R hws e p ctx).ctrl? = none := rfl

theorem node_sound_ppUnsigned_ctrl_refusal (E : CostEnv) (e : List ErrorItem)
    (Lw : PhaseProductLowerer) (R : PPUnsignedRegs)
    (hws : ∀ n, Lw.GateWorkspaceOK (Gate.PhaseProdUsing R.phi (R.x n) (R.z n) (R.ws n)))
    (wf : Params → Ctx → Prop) :
    NodeCtrlSoundStatement E wf (ppUnsignedContract E Lw R hws e) := by
  intro p ctx _ c hc; simp [ppUnsignedContract] at hc



section
variable {x z : Reg}

theorem allocBits_xExt_subset (ws : Gate.PhaseProdWorkspace x z) :
    QubitCount.allocBits ws.xExt 1 ⊆ regQubitSet ws.xReserve := by
  intro q hq
  simp only [QubitCount.allocBits, regQubitSet, ExtReg.newBits, Reg.take, Gate.PhaseProdWorkspace.xExt,
    ExtReg.withReserve, List.mem_toFinset] at hq ⊢
  exact List.mem_of_mem_take hq

theorem allocBits_zExt_subset (ws : Gate.PhaseProdWorkspace x z) :
    QubitCount.allocBits ws.zExt 1 ⊆ regQubitSet ws.zReserve := by
  intro q hq
  simp only [QubitCount.allocBits, regQubitSet, ExtReg.newBits, Reg.take, Gate.PhaseProdWorkspace.zExt,
    ExtReg.withReserve, List.mem_toFinset] at hq ⊢
  exact List.mem_of_mem_take hq

theorem ws_reserves_finset_disjoint (ws : Gate.PhaseProdWorkspace x z) :
    _root_.Disjoint (regQubitSet ws.xReserve) (regQubitSet ws.zReserve) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  have := ws.reserve_disjoint
  simp only [regQubitSet, List.mem_toFinset] at h1 h2
  exact this h1 h2

theorem grow_width (ws : Gate.PhaseProdWorkspace x z) :
    (ws.xExt.grow 1).width = x.width + 1 ∧ (ws.zExt.grow 1).width = z.width + 1 := by
  have hx := ws.x_can_grow
  have hz := ws.z_can_grow
  simp only [ExtReg.width, ExtReg.grow, Reg.append, ExtReg.newBits, regSize, Reg.width, Reg.take,
    Gate.PhaseProdWorkspace.xExt, Gate.PhaseProdWorkspace.zExt, ExtReg.withReserve, List.length_append,
    List.length_take] at *
  omega
end

section
variable (Lw : PhaseProductLowerer) (F : PhaseProductLowerer.Facts Lw) (R : PPUnsignedRegs)
  (hws : ∀ n, Lw.GateWorkspaceOK (Gate.PhaseProdUsing R.phi (R.x n) (R.z n) (R.ws n)))
  (p : Params) (ctx : Ctx)
include F

theorem unsigned_walk (h : ppUnsignedWf Lw R p ctx) :
    QubitCount.after (Lw.lowerGate (Gate.PhaseProdUsing R.phi (R.x ctx.n) (R.z ctx.n) (R.ws ctx.n)) (hws ctx.n))
      true ctx.live = ctx.live ∧
    QubitCount.WellFormed (Lw.lowerGate (Gate.PhaseProdUsing R.phi (R.x ctx.n) (R.z ctx.n) (R.ws ctx.n)) (hws ctx.n))
      true ctx.live ∧
    MLowGate.peakQubitsFor Lw.policy.negation
      (.unitary (Lw.lowerGate (Gate.PhaseProdUsing R.phi (R.x ctx.n) (R.z ctx.n) (R.ws ctx.n)) (hws ctx.n)))
      ctx.live
      = ctx.live.card + 2 + F.peak.need ((R.x ctx.n).width + 1) ((R.z ctx.n).width + 1) := by
  obtain ⟨hP, hxL, hzL, hdis⟩ := h
  set ws := R.ws ctx.n with hwsdef
  set L := ctx.live with hL
  have hwsn := hws ctx.n
  have hin : Lw.WorkspaceOK (ws.xExt.grow 1) (ws.zExt.grow 1) := hwsn.2.2.1
  rw [lowerGate_ppUsing_eq_wrap]
  have hxz := ws_reserves_finset_disjoint ws
  have hbx := allocBits_xExt_subset ws
  have hbz := allocBits_zExt_subset ws
  have hLx : _root_.Disjoint L (regQubitSet ws.xReserve) :=
    Finset.disjoint_of_subset_right Finset.subset_union_left hdis
  have hLz : _root_.Disjoint L (regQubitSet ws.zReserve) :=
    Finset.disjoint_of_subset_right Finset.subset_union_right hdis
  have hbxL : _root_.Disjoint (QubitCount.allocBits ws.xExt 1) L :=
    (Finset.disjoint_of_subset_left hbx hLx.symm)
  have hbzL : _root_.Disjoint (QubitCount.allocBits ws.zExt 1) L :=
    (Finset.disjoint_of_subset_left hbz hLz.symm)
  have hbxz : _root_.Disjoint (QubitCount.allocBits ws.xExt 1) (QubitCount.allocBits ws.zExt 1) :=
    Finset.disjoint_of_subset_left hbx (Finset.disjoint_of_subset_right hbz hxz)
  set Ls := L ∪ QubitCount.allocBits ws.xExt 1 ∪ QubitCount.allocBits ws.zExt 1 with hLs
  have hxa : regQubitSet (ws.xExt.grow 1).active ⊆ Ls := by
    intro q hq
    simp only [regQubitSet, ExtReg.grow, Reg.append, List.mem_toFinset, List.mem_append] at hq
    simp only [hLs, Finset.mem_union]
    rcases hq with hq | hq
    · exact Or.inl (Or.inl (hxL (by simpa [regQubitSet, Gate.PhaseProdWorkspace.xExt, ExtReg.withReserve] using hq)))
    · exact Or.inl (Or.inr (by simpa [QubitCount.allocBits, regQubitSet] using hq))
  have hza : regQubitSet (ws.zExt.grow 1).active ⊆ Ls := by
    intro q hq
    simp only [regQubitSet, ExtReg.grow, Reg.append, List.mem_toFinset, List.mem_append] at hq
    simp only [hLs, Finset.mem_union]
    rcases hq with hq | hq
    · exact Or.inl (Or.inl (hzL (by simpa [regQubitSet, Gate.PhaseProdWorkspace.zExt, ExtReg.withReserve] using hq)))
    · exact Or.inr (by simpa [QubitCount.allocBits, regQubitSet] using hq)
  have hres : _root_.Disjoint Ls (regQubitSet (ws.xExt.grow 1).reserve ∪ regQubitSet (ws.zExt.grow 1).reserve) := by
    rw [Finset.disjoint_left]
    intro q hqL hqR
    have hxd : ∀ q, q ∈ regQubitSet (ws.xExt.grow 1).reserve → q ∈ regQubitSet ws.xReserve ∧
        q ∉ QubitCount.allocBits ws.xExt 1 := by
      intro q hq
      simp only [regQubitSet, ExtReg.grow, ExtReg.remainingReserve, Reg.drop, List.mem_toFinset,
        Gate.PhaseProdWorkspace.xExt, ExtReg.withReserve] at hq
      refine ⟨by simpa [regQubitSet] using List.mem_of_mem_drop hq, ?_⟩
      intro hb
      simp only [QubitCount.allocBits, regQubitSet, ExtReg.newBits, Reg.take, List.mem_toFinset,
        Gate.PhaseProdWorkspace.xExt, ExtReg.withReserve] at hb
      exact (List.disjoint_take_drop ws.xReserve.nodup (le_refl 1)) hb hq
    have hzd : ∀ q, q ∈ regQubitSet (ws.zExt.grow 1).reserve → q ∈ regQubitSet ws.zReserve ∧
        q ∉ QubitCount.allocBits ws.zExt 1 := by
      intro q hq
      simp only [regQubitSet, ExtReg.grow, ExtReg.remainingReserve, Reg.drop, List.mem_toFinset,
        Gate.PhaseProdWorkspace.zExt, ExtReg.withReserve] at hq
      refine ⟨by simpa [regQubitSet] using List.mem_of_mem_drop hq, ?_⟩
      intro hb
      simp only [QubitCount.allocBits, regQubitSet, ExtReg.newBits, Reg.take, List.mem_toFinset,
        Gate.PhaseProdWorkspace.zExt, ExtReg.withReserve] at hb
      exact (List.disjoint_take_drop ws.zReserve.nodup (le_refl 1)) hb hq
    simp only [hLs, Finset.mem_union] at hqL
    rcases Finset.mem_union.mp hqR with hr | hr
    · obtain ⟨h1, h2⟩ := hxd q hr
      rcases hqL with (hq | hq) | hq
      · exact Finset.disjoint_left.mp hLx hq h1
      · exact h2 hq
      · exact Finset.disjoint_left.mp hxz h1 (hbz hq)
    · obtain ⟨h1, h2⟩ := hzd q hr
      rcases hqL with (hq | hq) | hq
      · exact Finset.disjoint_left.mp hLz hq h1
      · exact Finset.disjoint_left.mp hxz (hbx hq) h1
      · exact h2 hq
  obtain ⟨hSa, hSp, hSw⟩ := F.peak.walk hP R.phi _ _ hin Ls hxa hza hres
  have hW := QubitCount.wrap_walk (anc := QubitCount.scratchFor Lw.policy.negation)
    (L := L) (X := ws.xExt) (Z := ws.zExt) (S := Lw.lowerSignedPhaseProd R.phi (ws.xExt.grow 1) (ws.zExt.grow 1))
    (E := F.peak.need (ws.xExt.grow 1).width (ws.zExt.grow 1).width)
    (Gate.PhaseProdWorkspace.xExt_canGrow ws) (Gate.PhaseProdWorkspace.zExt_canGrow ws) hbxz hbzL hSa hSp
  have hsd : L \ QubitCount.allocBits ws.xExt 1 = L := Finset.sdiff_eq_self_of_disjoint hbxL.symm
  obtain ⟨hA, hP2, hWF⟩ := hW
  refine ⟨hA.trans hsd, hWF hbxL hSw, ?_⟩
  show QubitCount.peak (QubitCount.scratchFor Lw.policy.negation) _ true L = _
  rw [hP2, hsd, (grow_width ws).1, (grow_width ws).2]

theorem ppUnsignedContract_peak_value (E : CostEnv) (e : List ErrorItem) (hneg : E.negation = Lw.policy.negation)
    (h : ppUnsignedWf Lw R p ctx) :
    (ppUnsignedContract E Lw R hws e p ctx).peak ctx.live =
      ctx.live.card + 2 + F.peak.need ((R.x ctx.n).width + 1) ((R.z ctx.n).width + 1) := by
  show MLowGate.peakQubitsFor E.negation _ _ = _
  rw [hneg]; exact (unsigned_walk Lw F R hws p ctx h).2.2

/-- **The unsigned phase-product node**, with its rotation ledger and its peak value: the
construction borrows one bit per operand, so the peak is the live set plus two plus the
lowerer's own need at the grown widths. -/
theorem node_sound_ppUnsigned (E : CostEnv) (e : List ErrorItem)
    (herr : ∀ n, E.errSound e (.unitary (Lw.lowerGate
      (Gate.PhaseProdUsing R.phi (R.x n) (R.z n) (R.ws n)) (hws n)))) :
    NodeSoundStatement E (ppUnsignedWf Lw R) (ppUnsignedContract E Lw R hws e) ∧
      (E.negation = Lw.policy.negation → ∀ (p : Params) (ctx : Ctx), ppUnsignedWf Lw R p ctx →
        (ppUnsignedContract E Lw R hws e p ctx).peak ctx.live
          = ctx.live.card + 2
            + F.peak.need ((R.x ctx.n).width + 1) ((R.z ctx.n).width + 1)) := by
  constructor
  · intro p ctx h
    obtain ⟨h1, h2, -⟩ := unsigned_walk Lw F R hws p ctx h
    exact honours_unitaryNodeContract E _ e (herr ctx.n) _ h1 h2
  · intro hneg p ctx h
    exact ppUnsignedContract_peak_value (F := F) (hws := hws) (E := E) (e := e) (hneg := hneg) (h := h)
end


theorem prim_ptpLeaf (φ : Angle) (x y z : ExtReg) : Prim (PTP.ptpLeafCCPhase φ x y z) := by
  unfold PTP.ptpLeafCCPhase
  apply Prim_sequence
  intro g hg
  simp only [List.mem_map] at hg
  obtain ⟨t, _, rfl⟩ := hg
  exact Prim_CCPhase _ _ _ _

theorem ptpLeaf_rotations (φ : Angle) (x y z : ExtReg) (h : PTP.LeafDisjoint x y z) :
    Multiset.card (rotationAngles (PTP.ptpLeafCCPhase φ x y z)) =
      5 * (x.width * y.width * z.width) := by
  rw [card_rotationAngles, (PTP.leafCCPhase_census φ x y z h).1]

theorem ptpLeaf_toffoli (m : NegationMethod) (φ : Angle) (x y z : ExtReg)
    (h : PTP.LeafDisjoint x y z) :
    toffoliCount m (.unitary (PTP.ptpLeafCCPhase φ x y z)) =
      2 * (x.width * y.width * z.width) := by
  show (LowGate.resources (shorGateResourceModelFor m) _).toffoli = _
  rw [Prim_toffoli _ (prim_ptpLeaf φ x y z), (PTP.leafCCPhase_census φ x y z h).2.2]

theorem usedQubits_ptpLeaf_subset (φ : Angle) (x y z : ExtReg) (L : Finset ℕ)
    (hx : x.ownedQubits.toFinset ⊆ L) (hy : y.ownedQubits.toFinset ⊆ L)
    (hz : z.ownedQubits.toFinset ⊆ L) :
    (PTP.ptpLeafCCPhase φ x y z).usedQubits ⊆ L := by
  unfold PTP.ptpLeafCCPhase
  apply usedQubits_sequence_subset
  intro g hg
  simp only [List.mem_map] at hg
  obtain ⟨t, ht, rfl⟩ := hg
  obtain ⟨h1, h2, h3⟩ := PTP.mem_triples ht
  refine (usedQubits_CCPhase_subset _ _ _ _).trans ?_
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact hx (List.mem_toFinset.mpr (List.mem_append_left _ (LowerGateClass.signedTerms_fst_mem h1)))
  · exact hy (List.mem_toFinset.mpr (List.mem_append_left _ (LowerGateClass.signedTerms_fst_mem h2)))
  · exact hz (List.mem_toFinset.mpr (List.mem_append_left _ (LowerGateClass.signedTerms_fst_mem h3)))

theorem ptpLeaf_walk (E : CostEnv) (φ : Angle) (x y z : ExtReg) (L : Finset ℕ)
    (hx : x.ownedQubits.toFinset ⊆ L) (hy : y.ownedQubits.toFinset ⊆ L)
    (hz : z.ownedQubits.toFinset ⊆ L) :
    QubitCount.WellFormed (PTP.ptpLeafCCPhase φ x y z) true L ∧
    QubitCount.after (PTP.ptpLeafCCPhase φ x y z) true L = L ∧
    MLowGate.peakQubitsFor E.negation (.unitary (PTP.ptpLeafCCPhase φ x y z)) L = L.card := by
  have hu := usedQubits_ptpLeaf_subset φ x y z L hx hy hz
  have hp := prim_ptpLeaf φ x y z
  refine ⟨Prim_wf hp L hu, by rw [Prim_after hp, Finset.union_eq_left.mpr hu], ?_⟩
  show QubitCount.peak (QubitCount.scratchFor E.negation) _ true L = _
  rw [Prim_peak _ (fun g hg => Prim_scratchFor E.negation hg) hp,
    Finset.union_eq_left.mpr hu]

/-- **The phase-triple-product leaf node**, with its rotation ledger. The leaf is a sequence of
`CCPhase` gates: `5·|x|·|y|·|z|` rotations and `2·|x|·|y|·|z|` Toffolis
(`ptpLeaf_rotations`, `ptpLeaf_toffoli`), all of them charged in the contract's cost. It
allocates nothing, so the peak is the entry live set's size. -/
theorem node_sound_ptpLeaf (E : CostEnv) (R : PTPRegs) (e : List ErrorItem)
    (herr : ∀ n, E.errSound e
      (.unitary (PTP.ptpLeafCCPhase R.phi (R.x n) (R.y n) (R.z n)))) :
    NodeSoundStatement E (ptpLeafWf R) (ptpLeafContract E R e) ∧
      (∀ (p : Params) (ctx : Ctx), ptpLeafWf R p ctx →
        (ptpLeafContract E R e p ctx).peak ctx.live = ctx.live.card) := by
  constructor
  · intro p ctx hwf
    obtain ⟨_, hx, hy, hz⟩ := hwf
    obtain ⟨hw, ha, _⟩ :=
      ptpLeaf_walk E R.phi (R.x ctx.n) (R.y ctx.n) (R.z ctx.n) ctx.live hx hy hz
    exact honours_unitaryNodeContract E _ e (herr ctx.n) ctx.live ha hw
  · intro p ctx hwf
    obtain ⟨_, hx, hy, hz⟩ := hwf
    exact (ptpLeaf_walk E R.phi (R.x ctx.n) (R.y ctx.n) (R.z ctx.n) ctx.live hx hy hz).2.2

theorem node_sound_ptpLeaf_ctrl (E : CostEnv) (R : PTPRegs) (e : List ErrorItem) :
    NodeCtrlSoundStatement E (ptpLeafWf R) (ptpLeafContract E R e) := by
  intro p ctx _ c hc
  simp [ptpLeafContract] at hc

theorem node_ptpLeaf_construction {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    (E : CostEnv) (R : PTPRegs) (e : List ErrorItem) (p : Params) (ctx : Ctx) (b : qs.Basis) :
    (ptpLeafContract E R e p ctx).den =
      .unitary (PTP.ptpLeafCCPhase R.phi (R.x ctx.n) (R.y ctx.n) (R.z ctx.n)) ∧
    LowerGateClass.evalL (qs := qs)
        (PTP.ptpLeafCCPhase R.phi (R.x ctx.n) (R.y ctx.n) (R.z ctx.n)) (qs.ket b) =
      Complex.exp (((Angle.toReal R.phi : ℝ) : ℂ) * Complex.I *
        (((extToInt (R.x ctx.n) b : ℤ) : ℂ) * ((extToInt (R.y ctx.n) b : ℤ) : ℂ) *
          ((extToInt (R.z ctx.n) b : ℤ) : ℂ))) • qs.ket b :=
  ⟨rfl, PTP.evalL_ptpLeafCCPhase_ket _ _ _ _ b⟩



/-! ## The added admissibility predicates are satisfiable

`ppUnsignedWf` and `ptpLeafWf` are the two predicates this file adds on top of the library's
own. Neither is vacuous: each holds at a concrete instance, so the nodes above are not sound
by an empty hypothesis. -/

/-- A concrete instance of `ptpLeafWf`: three one-qubit operands on distinct wires, all live. -/
theorem ptpLeafWf_satisfiable :
    ∃ (R : PTPRegs) (p : Params) (ctx : Ctx), ptpLeafWf R p ctx := by
  refine ⟨{ x := fun _ => ExtReg.ofReg ⟨[0], by decide⟩,
            y := fun _ => ExtReg.ofReg ⟨[1], by decide⟩,
            z := fun _ => ExtReg.ofReg ⟨[2], by decide⟩, phi := 1 / 4 },
    {}, { live := {0, 1, 2}, n := 128, hn := ⟨by norm_num, by norm_num⟩ }, ?_⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [PTP.LeafDisjoint, ExtReg.OwnedDisjoint, ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty,
      List.disjoint_left]

/-- A concrete workspace for the unsigned node: one-qubit operands with one-qubit reserves. -/
def nvUnsignedWs : Gate.PhaseProdWorkspace ⟨[0], by decide⟩ ⟨[1], by decide⟩ where
  xReserve := ⟨[2], by decide⟩
  zReserve := ⟨[3], by decide⟩
  x_can_grow := by decide
  z_can_grow := by decide
  xz_disjoint := by simp [Shor.Disjoint, List.disjoint_left]
  x_reserve_disjoint := by simp [Shor.Disjoint, List.disjoint_left]
  z_reserve_disjoint := by simp [Shor.Disjoint, List.disjoint_left]
  xReserve_not_z := by simp [Shor.Disjoint, List.disjoint_left]
  zReserve_not_x := by simp [Shor.Disjoint, List.disjoint_left]
  reserve_disjoint := by simp [Shor.Disjoint, List.disjoint_left]

/-- A concrete instance of `ppUnsignedWf` at an admissible policy: the operands are live and the
one-bit reserves are not. -/
theorem ppUnsignedWf_satisfiable (Lw : PhaseProductLowerer) (hP : Lw.policy.Admissible) :
    ∃ (R : PPUnsignedRegs) (p : Params) (ctx : Ctx), ppUnsignedWf Lw R p ctx := by
  refine ⟨{ x := fun _ => ⟨[0], by decide⟩, z := fun _ => ⟨[1], by decide⟩,
            ws := fun _ => nvUnsignedWs, phi := 1 / 4 },
    {}, { live := {0, 1}, n := 128, hn := ⟨by norm_num, by norm_num⟩ }, hP, ?_, ?_, ?_⟩
  · simp [regQubitSet]
  · simp [regQubitSet]
  · simp [regQubitSet, nvUnsignedWs, Finset.disjoint_left]

/-! ## The controlled rotation is two uncontrolled words and two CNOTs

Every controlled form here (the controlled phase product, the controlled leaf, and the PP tree's
controlled branch) applies its rotations through `LowGate.CPhase` / `LowGate.CCPhase`. Off the
diagonal, `CPhase a b θ` is a `θ/2` phase on the control followed by the controlled-`Rz(θ)` on
the target, built as TWO UNCONTROLLED rotation words around TWO CNOTs. No rotation word is ever
itself controlled, so the global phase a synthesised word carries stays global and the
up-to-phase item of each word is sound. -/

/-- **`CPhase` construction**: for distinct wires, `Phase a (θ/2)`, then `Phase b (θ/2)`, `CNOT`,
`Phase b (-θ/2)`, `CNOT`. -/
theorem cPhase_construction (a b : ℕ) (θ : Angle) (h : a ≠ b) :
    LowGate.CPhase a b θ =
      LowGate.Phase a (θ / 2) ;; LowGate.Phase b (θ / 2) ;; LowGate.CNOT a b ;;
        LowGate.Phase b (-θ / 2) ;; LowGate.CNOT a b := by
  unfold LowGate.CPhase; rw [if_neg h]

/-- On the diagonal `CPhase` is one uncontrolled phase. -/
theorem cPhase_diag (a : ℕ) (θ : Angle) : LowGate.CPhase a a θ = LowGate.Phase a θ := by
  unfold LowGate.CPhase; rw [if_pos rfl]

/-- Every leaf of a controlled leaf construction is an uncontrolled `Phase`, `CNOT`, `Toffoli`
or `H`/`X` (the primitive class): no controlled rotation leaf exists. -/
theorem naiveC_primitive (ctrl : ℕ) (phi : Angle) (x z : ExtReg) :
    Prim (LowGate.Naive_CSignedPhaseProd ctrl phi x z) :=
  prim_NaiveC ctrl phi x z

/-! ## The rotation ledger at a channel environment

The phase-product constructions are sequences of rotations. Against the IDENTITY ideal they are
their own ideal and the ledger is empty (`exactEnv`); against a SYNTHESISED ideal — the one that
replaces each rotation by what the target gate set actually applies — the node carries an
operator-norm item, and that item is what pays for the rotations. Neither route claims the
rotations are exact. -/

section ledger
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- The phase-product node at a channel environment, with one operator-norm item for the
synthesised construction. -/
theorem node_sound_pp_opNorm (E₀ : CostEnv) (U : LowUnitary qs) (f : LowGate → LowGate)
    (fm : MLowGate → MLowGate) (hf : ∀ l, ExactLow l → f l = l) (name : String) {ε : ℚ}
    (hε : 0 ≤ ε) (Lw : PhaseProductLowerer) (F : PhaseProductLowerer.Facts Lw) (R : PPRegs)
    (hop : ∀ n, OpNormErrUpToPhase qs ε (Lw.lowerSignedPhaseProd R.phi (R.x n) (R.z n))
      (idealLow f (Lw.lowerSignedPhaseProd R.phi (R.x n) (R.z n)))) :
    NodeSoundStatement (channelCostEnv E₀ U f fm hf) (ppWf Lw R)
      (ppContract (channelCostEnv E₀ U f fm hf) Lw R [⟨name, ErrUnit.OperatorNorm, ε⟩]) :=
  (node_sound_pp Lw F R _ _ (fun n => errSound_of_opNorm_phase E₀ U f fm hf name hε (hop n))).1

/-- The naive leaf at a channel environment, with its operator-norm item. -/
theorem node_sound_ppLeaf_opNorm (E₀ : CostEnv) (U : LowUnitary qs) (f : LowGate → LowGate)
    (fm : MLowGate → MLowGate) (hf : ∀ l, ExactLow l → f l = l) (name : String) {ε : ℚ}
    (hε : 0 ≤ ε) (R : PPRegs)
    (hop : ∀ n, OpNormErrUpToPhase qs ε (LowGate.Naive_SignedPhaseProd R.phi (R.x n) (R.z n))
      (idealLow f (LowGate.Naive_SignedPhaseProd R.phi (R.x n) (R.z n)))) :
    NodeSoundStatement (channelCostEnv E₀ U f fm hf) (ppLeafWf R)
      (ppLeafContract (channelCostEnv E₀ U f fm hf) R [⟨name, ErrUnit.OperatorNorm, ε⟩]) :=
  (node_sound_ppLeaf _ R _ (fun n => errSound_of_opNorm_phase E₀ U f fm hf name hε (hop n))).1

/-- The phase-triple-product leaf at a channel environment, with its operator-norm item. -/
theorem node_sound_ptpLeaf_opNorm (E₀ : CostEnv) (U : LowUnitary qs) (f : LowGate → LowGate)
    (fm : MLowGate → MLowGate) (hf : ∀ l, ExactLow l → f l = l) (name : String) {ε : ℚ}
    (hε : 0 ≤ ε) (R : PTPRegs)
    (hop : ∀ n, OpNormErrUpToPhase qs ε (PTP.ptpLeafCCPhase R.phi (R.x n) (R.y n) (R.z n))
      (idealLow f (PTP.ptpLeafCCPhase R.phi (R.x n) (R.y n) (R.z n)))) :
    NodeSoundStatement (channelCostEnv E₀ U f fm hf) (ptpLeafWf R)
      (ptpLeafContract (channelCostEnv E₀ U f fm hf) R [⟨name, ErrUnit.OperatorNorm, ε⟩]) :=
  (node_sound_ptpLeaf _ R _ (fun n => errSound_of_opNorm_phase E₀ U f fm hf name hε (hop n))).1

/-- The controlled leaf at a channel environment, with its up-to-phase item. The controlled
construction is built from uncontrolled rotation words and CNOTs (`cPhase_construction`,
`naiveC_primitive`), so a global phase on its words stays global. -/
theorem node_sound_ppLeaf_ctrl_opNorm (E₀ : CostEnv) (U : LowUnitary qs) (f : LowGate → LowGate)
    (fm : MLowGate → MLowGate) (hf : ∀ l, ExactLow l → f l = l) (name : String) {ε : ℚ}
    (hε : 0 ≤ ε) (R : PPRegs)
    (hop : ∀ n, OpNormErrUpToPhase qs ε
      (LowGate.Naive_CSignedPhaseProd (R.ctrl n) R.phi (R.x n) (R.z n))
      (idealLow f (LowGate.Naive_CSignedPhaseProd (R.ctrl n) R.phi (R.x n) (R.z n)))) :
    NodeCtrlSoundStatement (channelCostEnv E₀ U f fm hf) (ppLeafWf R)
      (ppLeafContract (channelCostEnv E₀ U f fm hf) R [⟨name, ErrUnit.OperatorNorm, ε⟩]) :=
  node_sound_ppLeaf_ctrl _ R _ (fun n => errSound_of_opNorm_phase E₀ U f fm hf name hε (hop n))

/-- The controlled phase product at a channel environment, with its up-to-phase item. -/
theorem node_sound_pp_ctrl_opNorm (E₀ : CostEnv) (U : LowUnitary qs) (f : LowGate → LowGate)
    (fm : MLowGate → MLowGate) (hf : ∀ l, ExactLow l → f l = l) (name : String) {ε : ℚ}
    (hε : 0 ≤ ε) (Lw : PhaseProductLowerer) (F : PhaseProductLowerer.Facts Lw) (R : PPRegs)
    (hop : ∀ n, OpNormErrUpToPhase qs ε
      (Lw.lowerCSignedPhaseProd (R.ctrl n) R.phi (R.x n) (R.z n))
      (idealLow f (Lw.lowerCSignedPhaseProd (R.ctrl n) R.phi (R.x n) (R.z n)))) :
    NodeCtrlSoundStatement (channelCostEnv E₀ U f fm hf) (ppWf Lw R)
      (ppContract (channelCostEnv E₀ U f fm hf) Lw R [⟨name, ErrUnit.OperatorNorm, ε⟩]) :=
  node_sound_pp_ctrl Lw F R _ _ (fun n => errSound_of_opNorm_phase E₀ U f fm hf name hε (hop n))

/-- At the identity ideal the same leaf node holds with an EMPTY ledger. -/
theorem node_sound_ppLeaf_exactEnv (E₀ : CostEnv) (U : LowUnitary qs) (R : PPRegs) :
    NodeSoundStatement (exactEnv E₀ U) (ppLeafWf R) (ppLeafContract (exactEnv E₀ U) R []) :=
  (node_sound_ppLeaf _ R [] (fun _ => exactEnv_errSound_nil E₀ U _)).1

end ledger


end ForShor.Lowering.Tree

namespace ForShor.Lowering.Tree.Neg
open Shor ForShor.Lowering.Tree

def pol2 : ShorLoweringPolicy := standardPolicy 2 (by decide)
def Lw : PhaseProductLowerer := PhaseProductLowerer.ofPolicy pol2

-- (a) leaf with live = ∅
def ctx0 : Ctx := { n := 128, hn := ⟨by norm_num, by norm_num⟩ }
def x1 : ExtReg := ExtReg.ofReg ⟨[0], by decide⟩
def z1 : ExtReg := ExtReg.ofReg ⟨[1], by decide⟩
def Rleaf : PPRegs := { x := fun _ => x1, z := fun _ => z1, ctrl := fun _ => 2, phi := 1/4 }

theorem leaf_not_wf : ¬ ppLeafWf Rleaf {} ctx0 := by
  rintro ⟨-, h, -⟩
  have := @h 0 (by decide)
  simp [ctx0] at this

theorem leaf_not_honours (E : CostEnv) (e : List ErrorItem) :
    ¬ Honours E (ppLeafContract E Rleaf e {} ctx0).toCoreContract := by
  intro h
  have := h.wf_den
  simp [ppLeafContract, unitaryNodeContract, ctx0] at this
  simp [Rleaf, x1, z1, LowGate.Naive_SignedPhaseProd, LowGate.naiveSignedPhaseGates, signedTerms,
    ExtReg.ofReg, ExtReg.width, signedTermsAux, LowGate.sequence, LowGate.CPhase, wfM,
    QubitCount.WellFormed, LowGate.usedQubits] at this


-- (b) pp, empty reserves at width 12: WorkspaceOK fails and the peak value differs
def x12 : ExtReg := ExtReg.ofReg ⟨List.range 12, by decide⟩
def z12 : ExtReg := ExtReg.ofReg ⟨(List.range 12).map (· + 12), by decide⟩

theorem empty_not_workspaceOK : ¬ Lw.WorkspaceOK x12 z12 := by
  unfold PhaseProductLowerer.WorkspaceOK
  intro h
  have h1 := h.x_reserve_sufficient
  have h2 : x12.capacity = 0 := by
    simp [x12, ExtReg.ofReg, ExtReg.capacity]
  have h3 : (Lw.need x12.width z12.width).1 = 10 := by
    decide +kernel
  omega

theorem empty_peak_ne :
    MLowGate.peakQubitsFor Lw.policy.negation (.unitary (Lw.lowerSignedPhaseProd (1/4) x12 z12))
      (Finset.range 24) ≠ (Finset.range 24).card + QubitCount.Rec.peakReserve pol2 12 12 := by
  decide +kernel

-- (c) pp, x reserve overlapping the live set: not wf and not Honours
def ctx34 : Ctx := { live := Finset.range 34, n := 128, hn := ⟨by norm_num, by norm_num⟩ }

def xOv : ExtReg := ExtReg.withReserve ⟨List.range 12, by decide⟩
    ⟨(List.range 10).map (· + 12), by decide⟩
    (by show List.Disjoint _ _; rw [List.disjoint_left]; intro a ha hb; simp at ha hb; omega)
def zOv : ExtReg := ExtReg.withReserve ⟨(List.range 12).map (· + 22), by decide⟩
    ⟨(List.range 10).map (· + 100), by decide⟩
    (by show List.Disjoint _ _; rw [List.disjoint_left]; intro a ha hb; simp at ha hb; omega)
def ROv : PPRegs := { x := fun _ => xOv, z := fun _ => zOv, ctrl := fun _ => 0, phi := 1/4 }

theorem ov_not_wf : ¬ ppWf Lw ROv {} ctx34 := by
  rintro ⟨-, -, -, -, h, -⟩
  have h1 : (12 : ℕ) ∈ regQubitSet (ROv.x ctx34.n).reserve := by
    simp [ROv, xOv, ExtReg.withReserve, regQubitSet, ctx34]
  have h2 : (12 : ℕ) ∈ ctx34.live := by simp [ctx34]
  exact Finset.disjoint_left.mp h h2 (Finset.mem_union_left _ h1)

set_option maxHeartbeats 20000000 in
theorem ov_not_honours (E : CostEnv) (e : List ErrorItem) :
    ¬ Honours E (ppContract E Lw ROv e {} ctx34).toCoreContract := by
  intro h
  have h1 := h.live_out
  simp only [ppContract, unitaryNodeContract] at h1
  have h2 : MLowGate.after (.unitary (Lw.lowerSignedPhaseProd (1/4) xOv zOv)) (Finset.range 34)
      ≠ Finset.range 34 := by
    intro he
    have hc : (MLowGate.after (.unitary (Lw.lowerSignedPhaseProd (1/4) xOv zOv))
        (Finset.range 34)).card ≠ 34 := by
      decide +kernel
    exact hc (by rw [he]; simp)
  exact h2 h1

/-- `ppContract` with its WORKSPACE TERM REMOVED: the same node, construction and every other
field, but a peak of `live.card + 0`, i.e. the operands' reserve charged at nothing. -/
def ppContractNoWorkspace (E : CostEnv) (Lw : PhaseProductLowerer) (R : PPRegs)
    (e : List ErrorItem) (p : Params) (ctx : Ctx) : NodeContract :=
  { ppContract E Lw R e p ctx with peak := fun L => L.card + 0 }

-- (d) an ADMISSIBLE pp node at width 12 with its planned reserves (10 + 10) outside the live set
def xR : ExtReg := ExtReg.withReserve ⟨List.range 12, by decide⟩
    ⟨(List.range 10).map (· + 24), by decide⟩
    (by show List.Disjoint _ _; rw [List.disjoint_left]; intro a ha hb; simp at ha hb; omega)
def zR : ExtReg := ExtReg.withReserve ⟨(List.range 12).map (· + 12), by decide⟩
    ⟨(List.range 10).map (· + 34), by decide⟩
    (by show List.Disjoint _ _; rw [List.disjoint_left]; intro a ha hb; simp at ha hb; omega)
def RR : PPRegs := { x := fun _ => xR, z := fun _ => zR, ctrl := fun _ => 0, phi := 1/4 }
def ctx24 : Ctx := { live := Finset.range 24, n := 128, hn := ⟨by norm_num, by norm_num⟩ }

theorem rr_wf : ppWf Lw RR {} ctx24 := by
  refine ⟨Shor.standardPolicy_admissible 2 (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · unfold PhaseProductLowerer.WorkspaceOK
    refine ⟨?_, by decide +kernel, by decide +kernel⟩
    show List.Disjoint (xR.active.qubits ++ xR.reserve.qubits) (zR.active.qubits ++ zR.reserve.qubits)
    rw [List.disjoint_left]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro h; exact absurd h (by decide)

/-- The construction's own walk peak at this node is `24 + 20`: the workspace is used. -/
theorem rr_peak :
    MLowGate.peakQubitsFor Lw.policy.negation (.unitary (Lw.lowerSignedPhaseProd (1/4) xR zR))
      (Finset.range 24) ≠ (Finset.range 24).card + 0 := by
  decide +kernel

/-- The CLOSED-FORM phase-product contract: `ppContract` with the peak read off the policy's
reserve recurrence, `live.card + need x.width z.width`, in place of the walk. Under `ppWf` the two
agree (part (i) below); without the workspace they do not (part (ii)). -/
def ppContractClosedForm (E : CostEnv) (Lw : PhaseProductLowerer) (F : PhaseProductLowerer.Facts Lw)
    (R : PPRegs) (e : List ErrorItem) (p : Params) (ctx : Ctx) : NodeContract :=
  { ppContract E Lw R e p ctx with
    peak := fun L => L.card + F.peak.need (R.x ctx.n).width (R.z ctx.n).width }

/-- The standard policy's facts (`need` is `QubitCount.Rec.peakReserve pol2`). -/
def F2 : PhaseProductLowerer.Facts Lw := PhaseProductLowerer.ofPolicyFacts pol2

/-- **The negative control: the workspace is what makes the closed-form peak true.** Three parts,
for every `E` whose negation is the policy's:

* (i) under `ppWf`, `ppContract`'s walked peak IS the closed form `live.card + need`;
* (ii) at explicit registers (width 12, NO reserves) where `WorkspaceOK` FAILS, the closed-form
  contract is NOT satisfied: the walk's peak differs from `live.card + need`;
* (iii) at an admissible node (`ppWf` holds), `ppContract` with its workspace term removed (peak
  `live.card + 0`) fails `Sat` and so is not `Honours`.

`ppContract` itself carries the walk as its peak, so its own cost is satisfied by definition;
what `ppWf` buys is (i), and (ii)/(iii) show neither side of it can be dropped. -/
theorem node_pp_not_sound_without_workspace (E : CostEnv) (e : List ErrorItem)
    (hneg : E.negation = Lw.policy.negation) :
    (∀ (R : PPRegs) (p : Params) (ctx : Ctx), ppWf Lw R p ctx →
        (ppContract E Lw R e p ctx).peak ctx.live
          = ctx.live.card + F2.peak.need (R.x ctx.n).width (R.z ctx.n).width) ∧
    (∃ (R : PPRegs) (ctx : Ctx), ¬ Lw.WorkspaceOK (R.x ctx.n) (R.z ctx.n) ∧
        ¬ Sat E ctx.live (ppContractClosedForm E Lw F2 R e {} ctx).cost
          (ppContractClosedForm E Lw F2 R e {} ctx).den) ∧
    (ppWf Lw RR {} ctx24 ∧
      ¬ Sat E ctx24.live (ppContractNoWorkspace E Lw RR e {} ctx24).cost
        (ppContractNoWorkspace E Lw RR e {} ctx24).den ∧
      ¬ Honours E (ppContractNoWorkspace E Lw RR e {} ctx24).toCoreContract) := by
  refine ⟨fun R p ctx h => ppContract_peak_value Lw F2 R E e hneg p ctx h, ?_, ?_⟩
  · refine ⟨{ x := fun _ => x12, z := fun _ => z12, ctrl := fun _ => 0, phi := 1/4 },
      { live := Finset.range 24, n := 128, hn := ⟨by norm_num, by norm_num⟩ },
      empty_not_workspaceOK, ?_⟩
    intro hs
    have hp := hs.peak_eq
    have hx : x12.width = 12 := by decide
    have hz : z12.width = 12 := by decide
    change (Finset.range 24).card + QubitCount.Rec.peakReserve pol2 x12.width z12.width
      = MLowGate.peakQubitsFor E.negation
          (.unitary (Lw.lowerSignedPhaseProd (1/4) x12 z12)) (Finset.range 24) at hp
    rw [hx, hz, hneg] at hp
    exact empty_peak_ne hp.symm
  · have hns : ¬ Sat E ctx24.live (ppContractNoWorkspace E Lw RR e {} ctx24).cost
        (ppContractNoWorkspace E Lw RR e {} ctx24).den := by
      intro hs
      have hp := hs.peak_eq
      change (Finset.range 24).card + 0 = MLowGate.peakQubitsFor E.negation
        (.unitary (Lw.lowerSignedPhaseProd (1/4) xR zR)) (Finset.range 24) at hp
      rw [hneg] at hp
      exact rr_peak hp.symm
    exact ⟨rr_wf, hns, fun h => hns h.cost_exact⟩

end ForShor.Lowering.Tree.Neg
