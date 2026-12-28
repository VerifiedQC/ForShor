import ForShor.Lowering.Tree.Channel
import ForShor.Extensions.VE2.MGateX
import ForShor.Lowering.Construct.Basic

/-!
# Constructions: measured forms over `MLowGateX`

Measurement-based uncomputation (the logical-AND uncompute of Gidney, arXiv:1709.06648, Fig. 3;
the measured unlookup; the measured uncompute of a half-width product) needs a Clifford
correction controlled by the LAST measurement outcome. `Shor.MLowGate` cannot express it:
`ffPhase q j` reads every earlier outcome. The library already has the extension
`Shor.VE2.MLowGateX` (`Extensions/VE2/MGateX.lean`): `MLowGate` plus `ffLow (f : Record → LowGate)`,
with the semantics-preserving embedding `MLowGate.toX` (`evalL_toX`). This file adds, for that
existing type and nothing else:

* `condOnLast g`: the correction `g` applied iff the last outcome is `1`, the only `ffLow` shape a
  construction here uses (`ShapedX`);
* the walks of the contract layer, extended by one clause each: `resourcesX`, `toffoliCountX`,
  `rotationAnglesX`, `measCount`, `afterX`, `peakX`, `wfX`, `coherentX`. A `ffLow f` is walked and
  charged at its firing branch `f [true]`; for the `condOnLast` shape the other branch is the
  identity, so this is exact, never an under-count;
* every walk agrees with the library's own on the image of `MLowGate.toX` (`*_toX`), so nothing
  already priced changes;
* the channel semantics `evalChX`, which is `Tree.evalCh` plus the `ffLow` clause, with
  `evalChX_toX : evalChX g.toX = evalCh g`;
* `CostEnvX`, `CoreContractX`, `SatX`, `HonoursX`: `Sat`/`Honours` over `MLowGateX`, the lift
  `honoursX_ofCore` of every existing validator, and the sequential connector `conn_seqX`.

The emitted verifier input is unchanged: emitting `ffLow` is a separate, later change.
-/

namespace ForShor.Lowering.Construct.X

open Shor Shor.VE2 ForShor.Lowering.Tree

/-! ## The last-outcome-controlled correction -/

/-- `g` iff the last measurement outcome is `1` (the identity on the empty record). -/
def condOnLast (g : LowGate) : MLowGateX :=
  .ffLow (fun r => if r.getLastD false then g else .id)

/-- A Clifford circuit with no allocation: `H`, `X`, `CNOT`, and `Phase` at a multiple of `1/2`
(`S`, `Z`, `S†`), under sequencing and adjoint. It has no Toffoli and no T. -/
def CliffordLow : LowGate → Prop
  | .id => True
  | .seq a b => CliffordLow a ∧ CliffordLow b
  | .adj a => CliffordLow a
  | .H _ => True
  | .X _ => True
  | .CNOT _ _ => True
  | .Phase _ a => ∃ k : ℤ, a = (k : ℚ) / 2
  | _ => False

/-- The `ffLow` reads only the last outcome: `f [true]` on `1`, the identity otherwise. -/
def LastShaped (f : Record → LowGate) : Prop :=
  ∀ r, f r = if r.getLastD false then f [true] else .id

/-- The `ffLow` is a Clifford correction on every record, acting on wires that the charged branch
`f [true]` already names. -/
def RecordClifford (f : Record → LowGate) : Prop :=
  ∀ r, CliffordLow (f r) ∧ LowGate.usedQubits (f r) ⊆ LowGate.usedQubits (f [true])

/-- Every `ffLow` of the construction is a last-outcome-controlled correction (`condOnLast`) or a
record-conditioned Clifford correction (`condOnRecord`). -/
def ShapedX : MLowGateX → Prop
  | .unitary _ => True
  | .seq a b => ShapedX a ∧ ShapedX b
  | .measureReset _ => True
  | .ffPhase _ _ => True
  | .ffLow f => LastShaped f ∨ RecordClifford f

theorem shapedX_condOnLast (g : LowGate) : ShapedX (condOnLast g) := by
  left; intro r; simp

theorem shapedX_toX (g : MLowGate) : ShapedX g.toX := by
  induction g with
  | unitary => trivial
  | seq a b iha ihb => exact ⟨iha, ihb⟩
  | measureReset => trivial
  | ffPhase => trivial

/-! ## Walks -/

/-- `GateResources` walk; `ffLow f` is charged at its firing branch. -/
def resourcesX (M : LowGateResourceModel) : MLowGateX → GateResources
  | .unitary g => LowGate.resources M g
  | .seq a b => GateResources.seq (resourcesX M a) (resourcesX M b)
  | .measureReset _ => {}
  | .ffPhase _ _ => { rz := 1 }
  | .ffLow f => LowGate.resources M (f [true])

/-- Toffoli count under the negation method `m`. -/
def toffoliCountX (m : NegationMethod) (g : MLowGateX) : ℕ :=
  (resourcesX (shorGateResourceModelFor m) g).toffoli

/-- Rotation angles; a feed-forward phase is listed as `0`, as in `rotationAnglesM`. -/
def rotationAnglesX : MLowGateX → Multiset ℚ
  | .unitary g => rotationAngles g
  | .seq a b => rotationAnglesX a + rotationAnglesX b
  | .measureReset _ => 0
  | .ffPhase _ _ => {0}
  | .ffLow f => rotationAngles (f [true])

/-- Number of measurements. -/
def measCount : MLowGateX → ℕ
  | .seq a b => measCount a + measCount b
  | .measureReset _ => 1
  | _ => 0

/-- Live set after the construction. -/
def afterX : MLowGateX → Finset ℕ → Finset ℕ
  | .unitary g, L => MLowGate.after (.unitary g) L
  | .seq a b, L => afterX b (afterX a L)
  | .measureReset q, L => MLowGate.after (.measureReset q) L
  | .ffPhase q j, L => MLowGate.after (.ffPhase q j) L
  | .ffLow f, L => QubitCount.after (f [true]) true L

/-- Peak live qubits, scratch included. -/
def peakX (m : NegationMethod) : MLowGateX → Finset ℕ → ℕ
  | .unitary g, L => MLowGate.peakQubitsFor m (.unitary g) L
  | .seq a b, L => max (peakX m a L) (peakX m b (afterX a L))
  | .measureReset q, L => MLowGate.peakQubitsFor m (.measureReset q) L
  | .ffPhase q j, L => MLowGate.peakQubitsFor m (.ffPhase q j) L
  | .ffLow f, L => LowGate.peakQubitsFor m (f [true]) L

/-- Well-formedness of the forward walk. -/
def wfX : MLowGateX → Finset ℕ → Prop
  | .unitary g, L => QubitCount.WellFormed g true L
  | .seq a b, L => wfX a L ∧ wfX b (afterX a L)
  | .measureReset _, _ => True
  | .ffPhase _ _, _ => True
  | .ffLow f, L => QubitCount.WellFormed (f [true]) true L

/-- Measurement-free. -/
def coherentX : MLowGateX → Bool
  | .unitary _ => true
  | .seq a b => coherentX a && coherentX b
  | .measureReset _ => false
  | .ffPhase _ _ => false
  | .ffLow _ => false

/-! ## The walks agree with the library's on `MLowGate` -/

theorem resourcesX_toX (M : LowGateResourceModel) (g : MLowGate) :
    resourcesX M g.toX = resourcesM M g := by
  induction g with
  | unitary => rfl
  | seq a b iha ihb => simp only [MLowGate.toX, resourcesX, resourcesM, iha, ihb]
  | measureReset => rfl
  | ffPhase => rfl

theorem toffoliCountX_toX (m : NegationMethod) (g : MLowGate) :
    toffoliCountX m g.toX = toffoliCount m g := by
  simp [toffoliCountX, toffoliCount, resourcesX_toX]

theorem rotationAnglesX_toX (g : MLowGate) : rotationAnglesX g.toX = rotationAnglesM g := by
  induction g with
  | unitary => rfl
  | seq a b iha ihb => simp only [MLowGate.toX, rotationAnglesX, rotationAnglesM, iha, ihb]
  | measureReset => rfl
  | ffPhase => rfl

theorem afterX_toX (g : MLowGate) (L : Finset ℕ) : afterX g.toX L = MLowGate.after g L := by
  induction g generalizing L with
  | unitary => rfl
  | seq a b iha ihb => simp only [MLowGate.toX, afterX, MLowGate.after, iha, ihb]
  | measureReset => rfl
  | ffPhase => rfl

theorem peakX_toX (m : NegationMethod) (g : MLowGate) (L : Finset ℕ) :
    peakX m g.toX L = MLowGate.peakQubitsFor m g L := by
  induction g generalizing L with
  | unitary => rfl
  | seq a b iha ihb =>
    simp only [MLowGate.toX, peakX, iha, ihb, afterX_toX]
    rfl
  | measureReset => rfl
  | ffPhase => rfl

theorem wfX_toX (g : MLowGate) (L : Finset ℕ) : wfX g.toX L ↔ wfM g L := by
  induction g generalizing L with
  | unitary => rfl
  | seq a b iha ihb => simp only [MLowGate.toX, wfX, wfM, iha, ihb, afterX_toX]
  | measureReset => rfl
  | ffPhase => rfl

theorem coherentX_toX (g : MLowGate) : coherentX g.toX = coherentM g := by
  induction g with
  | unitary => rfl
  | seq a b iha ihb => simp only [MLowGate.toX, coherentX, coherentM, iha, ihb]
  | measureReset => rfl
  | ffPhase => rfl

/-! ## Walks of `condOnLast` -/

@[simp] theorem toffoliCountX_condOnLast (m : NegationMethod) (g : LowGate) :
    toffoliCountX m (condOnLast g) = (LowGate.resources (shorGateResourceModelFor m) g).toffoli := by
  simp [toffoliCountX, resourcesX, condOnLast]

@[simp] theorem rotationAnglesX_condOnLast (g : LowGate) :
    rotationAnglesX (condOnLast g) = rotationAngles g := by
  simp [rotationAnglesX, condOnLast]

@[simp] theorem measCount_condOnLast (g : LowGate) : measCount (condOnLast g) = 0 := rfl

@[simp] theorem afterX_condOnLast (g : LowGate) (L : Finset ℕ) :
    afterX (condOnLast g) L = QubitCount.after g true L := by
  simp [afterX, condOnLast]

@[simp] theorem peakX_condOnLast (m : NegationMethod) (g : LowGate) (L : Finset ℕ) :
    peakX m (condOnLast g) L = LowGate.peakQubitsFor m g L := by
  simp [peakX, condOnLast]

/-! ## Record-conditioned Clifford corrections

`condOnRecord k g` applies `g t`, where `t` holds the last `k` outcomes (`t 0` is the most recent).
The coherent form of a correction table read off several outcomes, e.g. the phase fixup of a
measured unlookup, is this shape. Its walks charge the branch `g (all ones)`, written `f [true]` in
the general clause. When every branch is Clifford and acts on the charged branch's wires
(`RecordClifford`), that charge is the MAXIMUM over records: every branch has 0 Toffolis and no T, and
it touches no qubit the charged branch does not (`condOnRecord_branch_le`). -/

/-- The last `k` outcomes of a record, most recent first; a missing slot reads `false`. -/
def lastK (k : ℕ) (r : Record) : Fin k → Bool := fun i => r.reverse.getD i.1 false

/-- Apply `g t`, with `t` the last `k` outcomes. -/
def condOnRecord (k : ℕ) (g : (Fin k → Bool) → LowGate) : MLowGateX :=
  .ffLow (fun r => g (lastK k r))

theorem toffoli_of_cliffordLow (M : LowGateResourceModel) {g : LowGate} (h : CliffordLow g) :
    (LowGate.resources M g).toffoli = 0 := by
  induction g with
  | id => rfl
  | seq a b iha ihb =>
    simp [LowGate.resources, GateResources.seq, iha h.1, ihb h.2]
  | adj a ih => exact ih h
  | H => rfl
  | X => rfl
  | CNOT => rfl
  | Phase => rfl
  | _ => exact absurd h id

theorem rotationAngles_of_cliffordLow {g : LowGate} (h : CliffordLow g) :
    ∀ a ∈ rotationAngles g, ∃ k : ℤ, a = (k : ℚ) / 2 := by
  induction g with
  | id => simp [rotationAngles]
  | seq a b iha ihb =>
    intro x hx
    simp only [rotationAngles, Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact iha h.1 x hx
    · exact ihb h.2 x hx
  | adj a ih =>
    intro x hx
    simp only [rotationAngles, Multiset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := ih h y hy
    exact ⟨-k, by push_cast; ring⟩
  | H => simp [rotationAngles]
  | X => simp [rotationAngles]
  | CNOT => simp [rotationAngles]
  | Phase q a =>
    intro x hx
    simp only [rotationAngles, Multiset.mem_singleton] at hx
    subst hx; exact h
  | _ => exact absurd h id

/-- A Clifford circuit allocates nothing: its walk adds its wires to the live set. -/
theorem after_of_cliffordLow {g : LowGate} (h : CliffordLow g) (d : Bool) (L : Finset ℕ) :
    QubitCount.after g d L = L ∪ LowGate.usedQubits g := by
  induction g generalizing d L with
  | id => simp [QubitCount.after, LowGate.usedQubits]
  | seq a b iha ihb =>
    cases d
    · simp only [QubitCount.after, LowGate.usedQubits]
      rw [ihb h.2, iha h.1]
      ext x; simp [Finset.mem_union]; tauto
    · simp only [QubitCount.after, LowGate.usedQubits]
      rw [iha h.1, ihb h.2, Finset.union_assoc]
  | adj a ih => simp only [QubitCount.after, LowGate.usedQubits]; exact ih h _ _
  | H => rfl
  | X => rfl
  | CNOT => rfl
  | Phase => rfl
  | _ => exact absurd h id

/-- A Clifford circuit charges no scratch, so its peak is the live set with its wires added. -/
theorem peak_of_cliffordLow (m : NegationMethod) {g : LowGate} (h : CliffordLow g) (d : Bool)
    (L : Finset ℕ) :
    QubitCount.peak (QubitCount.scratchFor m) g d L = (L ∪ LowGate.usedQubits g).card := by
  induction g generalizing d L with
  | id => simp [QubitCount.peak, LowGate.usedQubits]
  | seq a b iha ihb =>
    cases d
    · simp only [QubitCount.peak, LowGate.usedQubits]
      rw [ihb h.2, iha h.1, after_of_cliffordLow h.2,
        max_eq_right (Finset.card_le_card Finset.subset_union_left)]
      congr 1
      ext x; simp [Finset.mem_union]; tauto
    · simp only [QubitCount.peak, LowGate.usedQubits]
      rw [iha h.1, ihb h.2, after_of_cliffordLow h.1, Finset.union_assoc]
      exact max_eq_right (Finset.card_le_card (Finset.union_subset_union_right
        Finset.subset_union_left))
  | adj a ih => simp only [QubitCount.peak, LowGate.usedQubits]; exact ih h _ _
  | H => simp [QubitCount.peak]
  | X => simp [QubitCount.peak]
  | CNOT => simp [QubitCount.peak]
  | Phase => simp [QubitCount.peak]
  | _ => exact absurd h id

/-- **The charge of a record-conditioned Clifford correction is the maximum over records.** On
every record: 0 Toffolis (as charged), every angle a multiple of `1/2` (no T), and a peak no larger
than the charged branch's peak. -/
theorem condOnRecord_branch_le (m : NegationMethod) {f : Record → LowGate} (hf : RecordClifford f)
    (r : Record) (L : Finset ℕ) :
    (LowGate.resources (shorGateResourceModelFor m) (f r)).toffoli = 0 ∧
    (∀ a ∈ rotationAngles (f r), ∃ k : ℤ, a = (k : ℚ) / 2) ∧
    LowGate.peakQubitsFor m (f r) L ≤ LowGate.peakQubitsFor m (f [true]) L := by
  obtain ⟨hc, hw⟩ := hf r
  obtain ⟨hc1, -⟩ := hf [true]
  refine ⟨toffoli_of_cliffordLow _ hc, rotationAngles_of_cliffordLow hc, ?_⟩
  unfold LowGate.peakQubitsFor
  rw [peak_of_cliffordLow m hc, peak_of_cliffordLow m hc1]
  exact Finset.card_le_card (Finset.union_subset_union_right hw)

/-- A record-conditioned Clifford correction has the `ShapedX` shape. -/
theorem shapedX_condOnRecord (k : ℕ) (g : (Fin k → Bool) → LowGate)
    (hg : ∀ t, CliffordLow (g t) ∧
      LowGate.usedQubits (g t) ⊆ LowGate.usedQubits (g (lastK k [true]))) :
    ShapedX (condOnRecord k g) := Or.inr (fun r => hg (lastK k r))

/-! ## Channel semantics -/

section Channel

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- `Tree.evalCh` plus the `ffLow` clause: each leaf applies `f` at its own record. -/
noncomputable def evalChX : MLowGateX → Branch qs → Branch qs
  | .unitary u, b => b.map fun l => { l with st := LowerGateClass.evalL u l.st }
  | .seq a c, b => evalChX c (evalChX a b)
  | .measureReset q, b => b.flatMap fun l =>
      [⟨l.w, l.rcd ++ [false], measureResetBranchL q false l.st⟩,
       ⟨l.w, l.rcd ++ [true], measureResetBranchL q true l.st⟩]
  | .ffPhase q j, b => b.map fun l =>
      { l with st := LowerGateClass.evalL (LowGate.Phase q (ffAngle j l.rcd)) l.st }
  | .ffLow f, b => b.map fun l => { l with st := LowerGateClass.evalL (f l.rcd) l.st }

/-- **The channel semantics of the extension agrees with the library's on `MLowGate`.** -/
theorem evalChX_toX (g : MLowGate) (b : Branch qs) : evalChX g.toX b = evalCh g b := by
  induction g generalizing b with
  | unitary => rfl
  | seq a c iha ihc =>
    show evalChX c.toX (evalChX a.toX b) = evalCh c (evalCh a b)
    rw [iha, ihc]
  | measureReset => rfl
  | ffPhase => rfl

/-- `condOnLast g` applies `g` on exactly the leaves whose last outcome is `1`. -/
theorem evalChX_condOnLast (g : LowGate) (b : Branch qs) :
    evalChX (condOnLast g) b =
      b.map fun l => { l with st := if l.rcd.getLastD false
        then LowerGateClass.evalL g l.st else l.st } := by
  simp only [evalChX, condOnLast]
  congr 1
  funext l
  congr 1
  split_ifs <;> simp [LowerGateClass.evalL_id]

/-- `condOnRecord k g` applies, on each leaf, the correction its last `k` outcomes select. -/
theorem evalChX_condOnRecord (k : ℕ) (g : (Fin k → Bool) → LowGate) (b : Branch qs) :
    evalChX (condOnRecord k g) b =
      b.map fun l => { l with st := LowerGateClass.evalL (g (lastK k l.rcd)) l.st } := rfl

end Channel

/-! ## Contracts over `MLowGateX` -/

/-- A cost environment with an error judgement for the extension, agreeing with the base one on
`MLowGate` and obeying the same staging law. -/
structure CostEnvX extends CostEnv where
  errSoundX : List ErrorItem → MLowGateX → Prop
  errSoundX_toX : ∀ e g, errSoundX e g.toX ↔ errSound e g
  errSoundX_seq : ∀ {e f : List ErrorItem} {a b : MLowGateX},
    errSoundX e a → errSoundX f b → errSoundX (e ++ f) (.seq a b)

/-- `Sat` over the extension. -/
structure SatX (E : CostEnvX) (L : Finset ℕ) (c : Cost) (g : MLowGateX) : Prop where
  peak_eq : c.peakQubits = peakX E.negation g L
  toffoli_eq : c.toffoli = toffoliCountX E.negation g
  texact_eq :
    c.tExact = E.tOfToffoli * (c.toffoli : ℚ) + ((rotationAnglesX g).map E.tOfAngle).sum
  err_sound : E.errSoundX c.errorItems g

/-- The contract of a node whose construction is in the extension. -/
structure CoreContractX where
  den : MLowGateX
  inLive : Finset ℕ
  outLive : Finset ℕ
  clean : Bool := true
  coherent : Bool := false
  peak : Finset ℕ → ℕ
  toffoli : ℕ := 0
  measurements : ℕ := 0
  tExact : ℚ := 0
  err : List ErrorItem := []

namespace CoreContractX

def cost (c : CoreContractX) : Cost where
  tExact := c.tExact
  toffoli := c.toffoli
  peakQubits := c.peak c.inLive
  errorItems := c.err

/-- The extension contract of a base contract. -/
def ofCore (c : CoreContract) : CoreContractX where
  den := c.den.toX
  inLive := c.inLive
  outLive := c.outLive
  clean := c.clean
  coherent := c.coherent
  peak := c.peak
  toffoli := c.toffoli
  measurements := measCount c.den.toX
  tExact := c.tExact
  err := c.err

end CoreContractX

/-- `Honours` over the extension: exact cost, exact peak walk, exact measurement count, live sets,
coherence, cleanliness, well-formedness, and the `condOnLast` shape. -/
structure HonoursX (E : CostEnvX) (c : CoreContractX) : Prop where
  cost_exact : SatX E c.inLive c.cost c.den
  peak_def : ∀ L, c.peak L = peakX E.negation c.den L
  meas_eq : c.measurements = measCount c.den
  live_out : afterX c.den c.inLive = c.outLive
  coherent_spec : c.coherent = true → coherentX c.den = true
  clean_spec : c.clean = true → c.outLive = c.inLive
  wf_den : wfX c.den c.inLive
  shaped : ShapedX c.den

/-- **Every existing validator lifts to the extension unchanged.** -/
theorem honoursX_ofCore (E : CostEnvX) (c : CoreContract) (h : Honours E.toCostEnv c) :
    HonoursX E (CoreContractX.ofCore c) where
  cost_exact :=
    { peak_eq := by
        show c.peak c.inLive = peakX E.negation c.den.toX c.inLive
        rw [peakX_toX]; exact h.peak_def _
      toffoli_eq := by
        show c.toffoli = toffoliCountX E.negation c.den.toX
        rw [toffoliCountX_toX]; exact h.cost_exact.toffoli_eq
      texact_eq := by
        show c.tExact = E.tOfToffoli * (c.toffoli : ℚ) +
          ((rotationAnglesX c.den.toX).map E.tOfAngle).sum
        rw [rotationAnglesX_toX]; exact h.cost_exact.texact_eq
      err_sound := (E.errSoundX_toX _ _).mpr h.cost_exact.err_sound }
  peak_def := fun L => by
    show c.peak L = peakX E.negation c.den.toX L
    rw [peakX_toX]; exact h.peak_def L
  meas_eq := rfl
  live_out := by
    show afterX c.den.toX c.inLive = c.outLive
    rw [afterX_toX]; exact h.live_out
  coherent_spec := fun hc => by
    show coherentX c.den.toX = true
    rw [coherentX_toX]; exact h.coherent_spec hc
  clean_spec := h.clean_spec
  wf_den := (wfX_toX c.den c.inLive).mpr h.wf_den
  shaped := shapedX_toX _

/-- Sequential composition of two extension contracts. -/
def seqContract (a b : CoreContractX) : CoreContractX where
  den := .seq a.den b.den
  inLive := a.inLive
  outLive := b.outLive
  clean := a.clean && b.clean
  coherent := a.coherent && b.coherent
  peak := fun L => max (a.peak L) (b.peak (afterX a.den L))
  toffoli := a.toffoli + b.toffoli
  measurements := a.measurements + b.measurements
  tExact := a.tExact + b.tExact
  err := a.err ++ b.err

/-- **`conn_seq` over the extension.** -/
theorem conn_seqX (E : CostEnvX) (a b : CoreContractX) (ha : HonoursX E a) (hb : HonoursX E b)
    (hlive : b.inLive = a.outLive) : HonoursX E (seqContract a b) where
  cost_exact :=
    { peak_eq := by
        show max (a.peak a.inLive) (b.peak (afterX a.den a.inLive)) = _
        rw [ha.peak_def, hb.peak_def]; rfl
      toffoli_eq := by
        have h1 : a.toffoli = toffoliCountX E.negation a.den := ha.cost_exact.toffoli_eq
        have h2 : b.toffoli = toffoliCountX E.negation b.den := hb.cost_exact.toffoli_eq
        show a.toffoli + b.toffoli = toffoliCountX E.negation (.seq a.den b.den)
        rw [h1, h2]
        simp [toffoliCountX, resourcesX, GateResources.seq]
      texact_eq := by
        have h1 : a.tExact = E.tOfToffoli * (a.toffoli : ℚ) +
            ((rotationAnglesX a.den).map E.tOfAngle).sum := ha.cost_exact.texact_eq
        have h2 : b.tExact = E.tOfToffoli * (b.toffoli : ℚ) +
            ((rotationAnglesX b.den).map E.tOfAngle).sum := hb.cost_exact.texact_eq
        show a.tExact + b.tExact = E.tOfToffoli * ((a.toffoli + b.toffoli : ℕ) : ℚ) +
            ((rotationAnglesX (.seq a.den b.den)).map E.tOfAngle).sum
        rw [h1, h2]
        simp only [rotationAnglesX, Multiset.map_add, Multiset.sum_add]
        push_cast
        ring
      err_sound := E.errSoundX_seq ha.cost_exact.err_sound hb.cost_exact.err_sound }
  peak_def := fun L => by
    show max (a.peak L) (b.peak (afterX a.den L)) = _
    rw [ha.peak_def, hb.peak_def]; rfl
  meas_eq := by show a.measurements + b.measurements = _; rw [ha.meas_eq, hb.meas_eq]; rfl
  live_out := by
    show afterX b.den (afterX a.den a.inLive) = b.outLive
    rw [ha.live_out, ← hlive, hb.live_out]
  coherent_spec := fun hc => by
    simp only [seqContract, Bool.and_eq_true] at hc
    show (coherentX a.den && coherentX b.den) = true
    rw [ha.coherent_spec hc.1, hb.coherent_spec hc.2]; rfl
  clean_spec := fun hc => by
    simp only [seqContract, Bool.and_eq_true] at hc
    show b.outLive = a.inLive
    rw [hb.clean_spec hc.2, hlive, ha.clean_spec hc.1]
  wf_den := by
    refine ⟨ha.wf_den, ?_⟩
    show wfX b.den (afterX a.den a.inLive)
    rw [ha.live_out, ← hlive]; exact hb.wf_den
  shaped := ⟨ha.shaped, hb.shaped⟩

end ForShor.Lowering.Construct.X
