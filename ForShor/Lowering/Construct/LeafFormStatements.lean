import ForShor.Lowering.Construct.LeafForm
import ForShor.Lowering.Construct.MeasuredX
import ForShor.Lowering.Construct.LoadFree
import ForShor.Lowering.Tree.Connector.Statements

/-!
# Statement layer of the phase-product leaf forms `hwp`, `load_free`, `cma`, `uniform`

Definitions and `Prop`s only: no proof, no `sorry`, no axiom. What `LeafForm.lean` proves by hand
(the phase rows and their contract, the `hwp` sums, the `-i` fixup by `S`, the kick-form selection
and the `cma` row law) and what the library proves about the kick gadgets themselves
(`Implementation/AF/Proofs/`) is not restated here; these are the targets that need a run.

The four forms are four circuits for the same leaf unitary `exp(i π φ · val(x) · val(z))`
(`Shor.LowerGateClass.evalL_naive_signedPhaseProd_ket`):

* `uniform` — `Shor.AF.KickForm.Form.b2u`: every leaf site kicked bit by bit into the phase-gradient
  catalyst by `Shor.AF.Kick.siteKickOps` (at most `W - 3` ANDs per site);
* `cma` — `Form.b2r maxLeafBits`: a partner register at least `maxLeafBits` wide is kicked whole by
  the CMA-row register kick `Shor.AF.Kick.regKickOps` (at most `Kick.andsStar W G = cmaRows W G`
  ANDs);
* `hwp` — Hamming-weight phasing (Gidney, arXiv:1709.06648; Kivlichan et al., arXiv:1902.10673):
  the equal-angle sites of one antidiagonal chunk are replaced by a weight register and
  `hwpChunkRot` graded rotations. The weight circuit priced by `hwpChunkToffoli` is the
  **destructive** compute: it consumes its sites and leaves the weight in its own wires. A chunk
  that gives the sites back pays that price twice (coherent, Bennett uncompute) or once plus one
  measurement per AND (measured uncompute, which makes the node a channel, `MLowGateX`);
* `load_free` — the catalyst is kicked without being loaded; the controlled form acquires the
  global `-i` that `LeafForm.sFix` cancels.

Exactness is never assumed gate by gate: each node statement takes `E.errSound`/`E.errSoundX` for
**its own** construction as a hypothesis, exactly as `honours_phaseRowContract` and
`Basic.honours_classicalContract` do.
-/

namespace ForShor.Lowering.Construct.LeafForm

open Shor ForShor.Lowering.Tree Shor.AF Shor.AF.KickForm

/-! ## The `hwp` chunking law (PRICING ONLY)

`hwpChunks`, `hwpLeafCost` and `hwpLeafToffoli` are arithmetic on widths: they name what a leaf is
charged, never a circuit. No construction is claimed from them; the constructions are
`hwpChunkDen` / `hwpChunkDenX` below. -/

/-- The chunks of the `lx × lz` cell grid: each antidiagonal, split into pieces of at most `cap`
equal-angle sites. -/
def hwpChunks (lx lz cap : ℕ) : List ℕ :=
  (List.range (lx + lz - 1)).flatMap fun s =>
    let m := min (min (s + 1) lx) (min lz (lx + lz - 1 - s))
    let cap := max cap 1
    (List.range ((m + cap - 1) / cap)).map fun i =>
      if (i + 1) * cap ≤ m then cap else m - i * cap

/-- **Pricing only.** The leaf's cost under `hwp`: cell ANDs, weight-tree Toffolis (one compute), rotations, peak
scratch. The cell ANDs and the weight tree are each computed once and undone once: a leaf that
restores its operands pays `hwpLeafToffoli` Toffolis, not this field. -/
def hwpLeafCost (lx lz : ℕ) (rcap : Option ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if lx = 0 ∨ lz = 0 then (0, 0, 0, 0) else
  let cap := max (rcap.getD (min lx lz)) 1
  let cs := hwpChunks lx lz cap
  (lx * lz,
    (cs.map hwpChunkToffoli).sum,
    (cs.map hwpChunkRot).sum,
    cs.foldl (fun acc m => max acc (hwpChunkScratch m)) 1)

/-- **Pricing only. The Toffolis of a leaf that restores its operands.** The cell ANDs and the weight tree are
charged once when their uncompute is measured (`measured = true`, no Toffoli and one measurement
per AND) and twice when it is coherent (`measured = false`, the reversed list). -/
def hwpLeafToffoli (lx lz : ℕ) (rcap : Option ℕ) (measured : Bool) : ℕ :=
  (if measured then 1 else 2) * ((hwpLeafCost lx lz rcap).1 + (hwpLeafCost lx lz rcap).2.1)

/-! ## The `hwp` weight tree

Gidney's `m - popCount m` (arXiv:1709.06648) is the AND count of the **destructive** weight
compute: `m` site wires and `m - popCount m` fresh ancillas carry, after the compute, the binary
weight on `Nat.size m` of those wires, and the site wires are consumed. `WeightTree` is that
contract; nothing here claims the sites are restored. -/

/-- Every `Toffoli` of a classical list names three distinct wires. -/
def TofDistinct (ops : List Shor.AF.Quotient.QOp) : Prop :=
  ∀ a b t, Shor.AF.Quotient.QOp.tof a b t ∈ ops → a ≠ b ∧ a ≠ t ∧ b ≠ t

/-- **The destructive weight compute of one chunk.** `ops` runs on the chunk's `m` sites `Q` and
`m - popCount m` ancillas `A` that start at `0`, touches no other wire, costs exactly
`hwpChunkToffoli m` Toffolis, and leaves the Hamming weight of the sites, in binary, on the
`hwpChunkRot m = Nat.size m` wires `Wout` (which lie in `Q ++ A`). The sites are consumed: no
clause says `Q` is restored, and none may be added. -/
def WeightTree (ops : List Shor.AF.Quotient.QOp) (Q A Wout : List ℕ) : Prop :=
  A.length = hwpChunkToffoli Q.length ∧
  Wout.length = hwpChunkRot Q.length ∧
  Wout.Nodup ∧ (∀ w ∈ Wout, w ∈ Q ++ A) ∧
  ops.countP Shor.AF.Quotient.QOp.isTof = hwpChunkToffoli Q.length ∧
  ForShor.Lowering.Construct.wiresOf ops ⊆ (Q ++ A).toFinset ∧
  TofDistinct ops ∧
  (∀ s : ℕ → Bool, (∀ a ∈ A, s a = false) →
    regValue Wout (Shor.AF.Quotient.run ops s) = hammingWeight Q s)

/-- **The weight tree exists at every chunk size.** One construction serves every chunk: on `m`
distinct sites and `hwpChunkToffoli m` distinct fresh ancillas it is a `WeightTree`, and the wires
it occupies are exactly the kernel's scratch budget `hwpChunkScratch m` (`m = 0` has no wire and no
budget). Degenerate chunks are included: `m ≤ 1` needs no ancilla and no Toffoli. -/
def HwpWeightTreeStmt : Prop :=
  ∃ tree : List ℕ → List ℕ → List Shor.AF.Quotient.QOp,
  ∃ wout : List ℕ → List ℕ → List ℕ,
    ∀ Q A : List ℕ, Q.Nodup → A.Nodup → (∀ q ∈ Q, q ∉ A) →
      A.length = hwpChunkToffoli Q.length →
      WeightTree (tree Q A) Q A (wout Q A) ∧
        (1 ≤ Q.length → (Q ++ A).toFinset.card = hwpChunkScratch Q.length)

/-! ## The two uncomputes

A chunk that returns its sites undoes the tree: either by the reversed list (coherent, a second
`hwpChunkToffoli m` Toffolis) or by measuring each AND's target in the `X` basis and repairing the
phase with a `CZ` on its controls when the outcome is `1` (Gidney, arXiv:1709.06648, Fig. 3: no
Toffoli, one measurement per AND, and the node becomes a channel). -/

/-- The measured uncompute of one AND. -/
def andUncompute (a b t : ℕ) : Shor.VE2.MLowGateX :=
  .seq (.unitary (.H t))
    (.seq (.measureReset t) (ForShor.Lowering.Construct.X.condOnLast (LowGate.CPhase a b 1)))

/-- One step of the measured uncompute: an AND is measured away, an `X` or `CNOT` is its own
inverse. -/
def uncomputeStep : Shor.AF.Quotient.QOp → Shor.VE2.MLowGateX
  | .tof a b t => andUncompute a b t
  | o => .unitary o.low

/-- The measured uncompute of a classical list: the list backwards, each AND measured away. -/
def measuredUncompute : List Shor.AF.Quotient.QOp → Shor.VE2.MLowGateX
  | [] => .unitary .id
  | o :: r => .seq (measuredUncompute r) (uncomputeStep o)

/-! ## The two `hwp` chunk constructions -/

/-- **The coherent `hwp` chunk**: the destructive weight tree, the graded phase row on the weight
wires, the reversed tree. -/
def hwpChunkLow (ops : List Shor.AF.Quotient.QOp) (Wout : List ℕ) (θ : ℚ) : LowGate :=
  Shor.AF.Quotient.toLow ops ;; phaseRow (hwpWeightRow Wout θ) ;;
    Shor.AF.Quotient.toLow (Shor.AF.Quotient.inv ops)

def hwpChunkDen (ops : List Shor.AF.Quotient.QOp) (Wout : List ℕ) (θ : ℚ) : MLowGate :=
  .unitary (hwpChunkLow ops Wout θ)

/-- **The measured `hwp` chunk**: the same tree and row, with the tree's ANDs measured away. -/
def hwpChunkDenX (ops : List Shor.AF.Quotient.QOp) (Wout : List ℕ) (θ : ℚ) : Shor.VE2.MLowGateX :=
  .seq (.unitary (Shor.AF.Quotient.toLow ops ;; phaseRow (hwpWeightRow Wout θ)))
    (measuredUncompute ops)

/-- The angles the graded row charges, in order. -/
def hwpRowAngles (Wout : List ℕ) (θ : ℚ) : Multiset ℚ :=
  (((hwpWeightRow Wout θ).map Prod.snd : List ℚ) : Multiset ℚ)

/-- The contract of the coherent chunk: both halves of the tree are charged. -/
def hwpChunkContract (E : CostEnv) (ops : List Shor.AF.Quotient.QOp) (A Wout : List ℕ) (θ : ℚ)
    (L : Finset ℕ) : CoreContract where
  den := hwpChunkDen ops Wout θ
  inLive := L
  outLive := L
  cleanBorrow := A.length
  peak := fun L' => MLowGate.peakQubitsFor E.negation (hwpChunkDen ops Wout θ) L'
  toffoli := 2 * ops.countP Shor.AF.Quotient.QOp.isTof
  rotations := hwpRowAngles Wout θ
  tExact := E.tOfToffoli * ((2 * ops.countP Shor.AF.Quotient.QOp.isTof : ℕ) : ℚ)
    + ((hwpRowAngles Wout θ).map E.tOfAngle).sum
  err := []

/-- The contract of the measured chunk: one AND per tree Toffoli, one measurement each, and the
three Clifford angles of the `CZ` repair (`1/2, 1/2, -1/2`) per AND. It is not coherent. -/
def hwpChunkContractX (E : ForShor.Lowering.Construct.X.CostEnvX)
    (ops : List Shor.AF.Quotient.QOp) (Wout : List ℕ) (θ : ℚ) (L : Finset ℕ) :
    ForShor.Lowering.Construct.X.CoreContractX where
  den := hwpChunkDenX ops Wout θ
  inLive := L
  outLive := L
  clean := true
  coherent := false
  peak := fun L' =>
    ForShor.Lowering.Construct.X.peakX E.negation (hwpChunkDenX ops Wout θ) L'
  toffoli := ops.countP Shor.AF.Quotient.QOp.isTof
  measurements := ops.countP Shor.AF.Quotient.QOp.isTof
  tExact := E.tOfToffoli * ((ops.countP Shor.AF.Quotient.QOp.isTof : ℕ) : ℚ)
    + ((hwpRowAngles Wout θ).map E.tOfAngle).sum
    + ((ops.countP Shor.AF.Quotient.QOp.isTof : ℕ) : ℚ) * (3 * E.tOfAngle (1 / 2))
  err := []

/-! ## Targets: `hwp` -/

/-- **The price of giving the sites back.** For any weight tree of a chunk of `m` sites: the
coherent (Bennett) uncompute doubles the Toffolis to `2 * hwpChunkToffoli m`, while the measured
uncompute adds no Toffoli and exactly one measurement per AND. This is the law a `hwp` leaf that
restores its operands is charged by, at every negation method. -/
def HwpRestoringPriceStmt : Prop :=
  ∀ (nm : NegationMethod) (ops : List Shor.AF.Quotient.QOp) (Q A Wout : List ℕ),
    WeightTree ops Q A Wout →
      (ops ++ Shor.AF.Quotient.inv ops).countP Shor.AF.Quotient.QOp.isTof
          = 2 * hwpChunkToffoli Q.length ∧
      ForShor.Lowering.Construct.X.measCount (measuredUncompute ops) = hwpChunkToffoli Q.length ∧
      ForShor.Lowering.Construct.X.toffoliCountX nm (measuredUncompute ops) = 0

/-- **The coherent `hwp` chunk node.** With the sites and ancillas live and the ledger accepting the
empty error list for this construction, the contract of `hwpChunkDen` is honoured: its Toffolis are
both halves of the tree, its rotation multiset is the construction's own (`hwpChunkRot m` graded
angles), its peak is the live set, and it is measurement-free, so `conn_ctrl` can control it. -/
def NodeSoundHwpChunkCoherentStmt : Prop :=
  ∀ (E : CostEnv) (ops : List Shor.AF.Quotient.QOp) (Q A Wout : List ℕ) (θ : ℚ) (L : Finset ℕ),
    WeightTree ops Q A Wout → (Q ++ A).toFinset ⊆ L →
    E.errSound [] (hwpChunkDen ops Wout θ) →
      Honours E (hwpChunkContract E ops A Wout θ L) ∧
      (hwpChunkContract E ops A Wout θ L).toffoli = 2 * hwpChunkToffoli Q.length ∧
      (hwpChunkContract E ops A Wout θ L).rotations = rotationAnglesM (hwpChunkDen ops Wout θ) ∧
      Multiset.card (hwpChunkContract E ops A Wout θ L).rotations = hwpChunkRot Q.length ∧
      (hwpChunkContract E ops A Wout θ L).peak L = L.card ∧
      (hwpChunkContract E ops A Wout θ L).cleanBorrow = A.length ∧
      coherentM (hwpChunkDen ops Wout θ) = true

/-- **The measured `hwp` chunk node.** The same tree and row with the ANDs measured away: the
`HonoursX` contract of `hwpChunkDenX` holds, one Toffoli and one measurement per AND, the peak is
still the live set, and the node is not coherent — it carries no controlled form. -/
def NodeSoundHwpChunkMeasuredStmt : Prop :=
  ∀ (E : ForShor.Lowering.Construct.X.CostEnvX) (ops : List Shor.AF.Quotient.QOp)
    (Q A Wout : List ℕ) (θ : ℚ) (L : Finset ℕ),
    WeightTree ops Q A Wout → (Q ++ A).toFinset ⊆ L →
    E.errSoundX [] (hwpChunkDenX ops Wout θ) →
      ForShor.Lowering.Construct.X.HonoursX E (hwpChunkContractX E ops Wout θ L) ∧
      (hwpChunkContractX E ops Wout θ L).toffoli = hwpChunkToffoli Q.length ∧
      (hwpChunkContractX E ops Wout θ L).measurements = hwpChunkToffoli Q.length ∧
      (hwpChunkContractX E ops Wout θ L).coherent = false ∧
      (hwpChunkContractX E ops Wout θ L).peak L = L.card

/-- **The `hwp` chunk applies the row it replaces.** On a basis state whose ancillas are `0`, the
coherent chunk acts exactly as the equal-angle row `θ` on the chunk's sites (`hwp_rows_agree` at the
weight the tree computes), so a leaf built of chunks applies the naive signed leaf's unitary. -/
def HwpChunkPhaseStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (ops : List Shor.AF.Quotient.QOp) (Q A Wout : List ℕ) (θ : ℚ) (b : qs.Basis),
    WeightTree ops Q A Wout → (∀ a ∈ A, RegEncoding.bit a b = false) →
      LowerGateClass.evalL (qs := qs) (hwpChunkLow ops Wout θ) (qs.ket b)
        = LowerGateClass.evalL (qs := qs) (phaseRow (hwpRow Q θ)) (qs.ket b)

/-- **The mandatory negative control of the `hwp` leaf.** The measured chunk is a refuted witness for
a controlled `hwp`: its own walks say it is not coherent and measures once per AND, so every
`HonoursX` contract over it is forced to declare `coherent = false`, and `conn_ctrl` refuses it
(`measure_under_control`). -/
def HwpMeasuredNotCoherentStmt : Prop :=
  ∀ (ops : List Shor.AF.Quotient.QOp) (Q A Wout : List ℕ) (θ : ℚ),
    WeightTree ops Q A Wout → 0 < hwpChunkToffoli Q.length →
      ForShor.Lowering.Construct.X.coherentX (hwpChunkDenX ops Wout θ) = false ∧
      ForShor.Lowering.Construct.X.measCount (hwpChunkDenX ops Wout θ)
          = hwpChunkToffoli Q.length ∧
      ∀ (E : ForShor.Lowering.Construct.X.CostEnvX)
        (c : ForShor.Lowering.Construct.X.CoreContractX),
        c.den = hwpChunkDenX ops Wout θ → ForShor.Lowering.Construct.X.HonoursX E c →
          c.coherent = false

/-! ## The kick constructions: `uniform`, `cma`, `load_free`

Every construction here is the gate the LOWERING emits, window and all: a site kick is
`LoadFree.siteLow` (`= KickLower.lowKick` at `Realisation.gadget`, so the clean carries are
allocated by `KickLower.inWindow` and released again), a register kick is
`KickLower.lowKreg`, and a whole leaf is `KickLower.opsLow`, which keeps the stream's CNOTs.
The carries are therefore CLEAN borrows (`cleanBorrow = lay.car.width`), not dirty ones, and the
peak is the live set plus the window. -/

/-- The sites a `uniform` / `load_free` leaf kicks: every `KOp.kick` of the library's own leaf
stream, with the turn it kicks by. -/
def leafSites (ops : List KOp) : List (ℕ × ℚ) :=
  ops.filterMap fun o =>
    match o with
    | .kick q θ => some (q, θ)
    | _ => none

/-- The kick constant the lowering rounds a site's turn to (`Kick.kConst`, guard `0`). -/
def siteConst (W : ℕ) (θ : ℚ) : ℕ := Shor.AF.Kick.kConst (θ / 2) W 0

/-- **The `uniform` / `load_free` leaf's construction**: the site kicks the lowering emits, each
inside its own carry window (`LoadFree.siteLow`). -/
def siteKickLow (p : KickLower.KParams) (lay : KickLower.KLayout) (sites : List (ℕ × ℚ)) :
    LowGate :=
  LowGate.sequence (sites.map fun s => LoadFree.siteLow p lay s.1 s.2)

/-- The site kicks' gate list (used for the library's `Kick.andCount`). -/
def siteKickOpsOf (p : KickLower.KParams) (lay : KickLower.KLayout) (sites : List (ℕ × ℚ)) :
    List Shor.AF.Kick.KG :=
  sites.flatMap fun s => LoadFree.siteOps p lay s.1 s.2

/-- **The `cma` leaf's construction**: the CMA-row register kick the lowering emits, in its own
carry window (`KickLower.lowKreg` at `Realisation.gadget`). -/
def cmaLow (p : KickLower.KParams) (lay : KickLower.KLayout) (Q : List ℕ) (s : Bool) (coef : ℚ) :
    LowGate :=
  KickLower.lowKreg (.gadget p lay) Q s coef

/-- The register kick's gate list. -/
def cmaOpsOf (p : KickLower.KParams) (lay : KickLower.KLayout) (Q : List ℕ) (s : Bool)
    (coef : ℚ) : List Shor.AF.Kick.KG :=
  Shor.AF.Kick.regKickOps Q s
    (Shor.AF.Kick.rowsOfK (Shor.AF.Kick.kConst (coef / 2) p.W (p.G Q.length s)) p.W
      (p.G Q.length s)) p.W (p.G Q.length s) (qAt lay.cat.qubits)
    (fun i => qAt lay.car.qubits (i - 1))

/-- The closed-form Toffoli count of a list of site kicks: two per AND (compute and mirror), the
ANDs of one site being `LoadFree.siteAnds` of its kick constant. -/
def siteKickToffoli (W : ℕ) (sites : List (ℕ × ℚ)) : ℕ :=
  2 * (sites.map fun s => LoadFree.siteAnds (siteConst W s.2) W).sum

/-! ### The controlled kick

A kick is diagonal: the ladder computes carries and the mirror half gives them back, and every
phase the gadget applies comes from its phase gates. Its controlled form is therefore the SAME
ladder with those phase gates controlled — no `-i`, no fixup, no extra Toffoli and no extra
qubit beyond the control. `ctrlKGLow` is that substitution; site kicks emit only `cnot`, `tof`
and `ph`, which `KickPhaseOnly` records. -/

/-- A kick gate, with its phases controlled on `ctrl`. -/
def ctrlKGLow (W ctrl : ℕ) : Shor.AF.Kick.KG → LowGate
  | .ph q num => LowGate.CPhase ctrl q (2 * (num : ℚ) / 2 ^ W)
  | o => Shor.AF.Kick.KG.low W o

/-- A kick gate list with its phases controlled. -/
def ctrlLower (W ctrl : ℕ) (ops : List Shor.AF.Kick.KG) : LowGate :=
  LowGate.sequence (ops.map (ctrlKGLow W ctrl))

/-- The stream names no `z` and no `cz`: on such a stream `ctrlKGLow` controls every phase the
gadget applies. Site kicks satisfy it. -/
def KickPhaseOnly (ops : List Shor.AF.Kick.KG) : Prop :=
  ∀ o ∈ ops, match o with
    | .z _ => False
    | .cz _ _ => False
    | _ => True

/-- **The controlled `load_free` leaf's construction**: the same site kicks, in the same windows,
with every phase gate controlled on `ctrl`. -/
def ctrlSiteKickLow (p : KickLower.KParams) (lay : KickLower.KLayout) (ctrl : ℕ)
    (sites : List (ℕ × ℚ)) : LowGate :=
  LowGate.sequence (sites.map fun s =>
    KickLower.inWindow lay.car (ctrlLower p.W ctrl (LoadFree.siteOps p lay s.1 s.2)))

/-! ### The contracts -/

/-- The contract of a kick leaf: the construction is the lowered gate (window and all), the
rotation multiset is the construction's own, the Toffoli field is the count the claim then pins to
the construction, the ANDs are the library's `Kick.andCount` of the construction's gate list, the
carries are CLEAN borrows returned by the window, and the phase is NOT claimed exact — the
catalyst's rounding is an item of `e`. -/
def kickContract (E : CostEnv) (gate : LowGate) (lay : KickLower.KLayout) (L : Finset ℕ)
    (tof ands : ℕ) (e : List ErrorItem) : CoreContract where
  den := .unitary gate
  inLive := L
  outLive := L
  cleanBorrow := lay.car.width
  dirtyBorrow := 0
  phaseExact := false
  peak := fun L' => MLowGate.peakQubitsFor E.negation (.unitary gate) L'
  toffoli := tof
  andCount := ands
  rotations := rotationAngles gate
  tExact := E.tOfToffoli * (tof : ℚ) + ((rotationAngles gate).map E.tOfAngle).sum
  err := e

/-- The `uniform` leaf's contract: the Toffoli field is the CLOSED FORM `siteKickToffoli`, which
the claim pins to the construction's own count. -/
def uniformContract (E : CostEnv) (p : KickLower.KParams) (lay : KickLower.KLayout)
    (sites : List (ℕ × ℚ)) (isCarry : ℕ → Bool) (L : Finset ℕ) (e : List ErrorItem) :
    CoreContract :=
  kickContract E (siteKickLow p lay sites) lay L (siteKickToffoli p.W sites)
    (Shor.AF.Kick.andCount isCarry (siteKickOpsOf p lay sites)) e

/-- The `cma` leaf's contract: one register kick; its AND count is the row law. -/
def cmaContract (E : CostEnv) (p : KickLower.KParams) (lay : KickLower.KLayout) (Q : List ℕ)
    (s : Bool) (coef : ℚ) (isCarry : ℕ → Bool) (L : Finset ℕ) (e : List ErrorItem) :
    CoreContract :=
  kickContract E (cmaLow p lay Q s coef) lay L
    ((cmaOpsOf p lay Q s coef).countP LoadFree.kgTof)
    (Shor.AF.Kick.andCount isCarry (cmaOpsOf p lay Q s coef)) e

/-- The controlled `load_free` contract: the phase-controlled ladder, on the body's live set with
the control added. The same Toffolis, the same carries, one more wire. -/
def loadFreeCtrlContract (E : CostEnv) (p : KickLower.KParams) (lay : KickLower.KLayout)
    (ctrl : ℕ) (sites : List (ℕ × ℚ)) (isCarry : ℕ → Bool) (L : Finset ℕ) (e : List ErrorItem) :
    CoreContract :=
  { kickContract E (ctrlSiteKickLow p lay ctrl sites) lay (insert ctrl L)
      (siteKickToffoli p.W sites)
      (Shor.AF.Kick.andCount isCarry (siteKickOpsOf p lay sites)) e with
    controlled := true }

/-- The `load_free` node contract: the uncontrolled kick, offering the controlled ladder. -/
def loadFreeContract (E : CostEnv) (p : KickLower.KParams) (lay : KickLower.KLayout) (ctrl : ℕ)
    (sites : List (ℕ × ℚ)) (isCarry : ℕ → Bool) (L : Finset ℕ) (e : List ErrorItem) :
    NodeContract :=
  { uniformContract E p lay sites isCarry L e with
    ctrl? := some (loadFreeCtrlContract E p lay ctrl sites isCarry L e) }

/-! ### The frame of a kick leaf

The construction's wires are the leaf's own wires and the catalyst, which are live, and the
carries, which are NOT: the window allocates them, so a live set that already held them would make
the allocation ill formed (`QubitCount.MoveOK`). `KickFrame` is that frame. -/

/-- The live set holds every wire of `gate` except the carries, and holds no carry. -/
def KickFrame (lay : KickLower.KLayout) (gate : LowGate) (L : Finset ℕ) : Prop :=
  (∀ q ∈ gate.usedQubits, q ∈ L ∨ q ∈ lay.car.qubits) ∧ (∀ q ∈ lay.car.qubits, q ∉ L) ∧
    lay.car.qubits.Nodup

/-- The carries of the layout are exactly the wires `isCarry` accepts: without this an adversarial
`isCarry` counts wires the construction never borrows. -/
def CarriesAre (lay : KickLower.KLayout) (isCarry : ℕ → Bool) : Prop :=
  ∀ q, isCarry q = true ↔ q ∈ lay.car.qubits

/-! ## Targets: the kick forms -/

/-- **The `uniform` leaf node.** On the kick frame, with the ledger accepting `e` for THIS
construction, the contract of the lowered site kicks is honoured: its Toffoli field is the closed
form `2 Σ siteAnds` AND the construction's own count, its AND count is at most `W - 3` per site
(`Kick.SiteKickAndsStmt`), its rotation multiset is the construction's own, the carries are clean
borrows returned by the window, and its peak is the live set plus the window. The form ranks today
with no validator; this is it. -/
def NodeSoundLeafFormUniformStmt : Prop :=
  ∀ (E : CostEnv) (p : KickLower.KParams) (lay : KickLower.KLayout) (sites : List (ℕ × ℚ))
    (isCarry : ℕ → Bool) (L : Finset ℕ) (e : List ErrorItem), 4 ≤ p.W →
    CarriesAre lay isCarry → KickFrame lay (siteKickLow p lay sites) L →
    E.errSound e (.unitary (siteKickLow p lay sites)) →
      Honours E (uniformContract E p lay sites isCarry L e) ∧
      (uniformContract E p lay sites isCarry L e).toffoli
          = toffoliCount E.negation (.unitary (siteKickLow p lay sites)) ∧
      (uniformContract E p lay sites isCarry L e).toffoli = siteKickToffoli p.W sites ∧
      (uniformContract E p lay sites isCarry L e).andCount ≤ sites.length * (p.W - 3) ∧
      (uniformContract E p lay sites isCarry L e).rotations
          = rotationAnglesM (.unitary (siteKickLow p lay sites)) ∧
      (uniformContract E p lay sites isCarry L e).cleanBorrow = lay.car.width ∧
      (uniformContract E p lay sites isCarry L e).dirtyBorrow = 0 ∧
      (uniformContract E p lay sites isCarry L e).peak L = L.card + lay.car.width

/-- **The `cma` leaf node.** The construction is the one register kick the lowering emits on the
NAF rows of the rounded constant; its AND count is at most `cmaRows W G`, the kernel's `cma_rows`
and the library's `Kick.andsStar` being the same law from `W = 4` (`cmaRows_eq_andsStar`), and the
contract is honoured on the same frame. The three-operand (PTP) shape is the same law on three
widths: no second row law. -/
def NodeSoundLeafFormCmaStmt : Prop :=
  ∀ (E : CostEnv) (p : KickLower.KParams) (lay : KickLower.KLayout) (Q : List ℕ) (s : Bool)
    (coef : ℚ) (isCarry : ℕ → Bool) (L : Finset ℕ) (e : List ErrorItem), 4 ≤ p.W →
    CarriesAre lay isCarry → KickFrame lay (cmaLow p lay Q s coef) L →
    E.errSound e (.unitary (cmaLow p lay Q s coef)) →
      Honours E (cmaContract E p lay Q s coef isCarry L e) ∧
      (cmaContract E p lay Q s coef isCarry L e).toffoli
          = toffoliCount E.negation (.unitary (cmaLow p lay Q s coef)) ∧
      (cmaContract E p lay Q s coef isCarry L e).andCount ≤ cmaRows p.W (p.G Q.length s) ∧
      (cmaContract E p lay Q s coef isCarry L e).rotations
          = rotationAnglesM (.unitary (cmaLow p lay Q s coef)) ∧
      (cmaContract E p lay Q s coef isCarry L e).cleanBorrow = lay.car.width ∧
      (cmaContract E p lay Q s coef isCarry L e).peak L = L.card + lay.car.width

/-- **The `load_free` leaf node.** The construction is the site kicks on a catalyst that is never
loaded. The contract is honoured; it OFFERS a controlled form (`ctrl?.isSome`, and the claim
quantifies over that form, so `none` cannot satisfy it); that form is the same ladder with its
phases controlled, is honoured too, is `controlled = true`, has the SAME Toffolis and the SAME
rotation count — a controlled kick costs one wire, not a fixup; the carries are clean borrows of
the window, at most `W - 3` of them are named per site; and the phase is not claimed exact
(`phaseExact = false`), the catalyst's rounding being an item of `e`. -/
def NodeSoundLeafFormLoadFreeStmt : Prop :=
  ∀ (E : CostEnv) (p : KickLower.KParams) (lay : KickLower.KLayout) (ctrl : ℕ)
    (sites : List (ℕ × ℚ)) (isCarry : ℕ → Bool) (L : Finset ℕ) (e : List ErrorItem), 4 ≤ p.W →
    CarriesAre lay isCarry → KickFrame lay (siteKickLow p lay sites) L →
    ctrl ∈ L → ctrl ∉ lay.car.qubits → ctrl ∉ lay.cat.qubits →
    E.errSound e (.unitary (siteKickLow p lay sites)) →
    E.errSound e (.unitary (ctrlSiteKickLow p lay ctrl sites)) →
      Honours E (loadFreeContract E p lay ctrl sites isCarry L e).toCoreContract ∧
      (loadFreeContract E p lay ctrl sites isCarry L e).ctrl?.isSome = true ∧
      (loadFreeContract E p lay ctrl sites isCarry L e).cleanBorrow = lay.car.width ∧
      (loadFreeContract E p lay ctrl sites isCarry L e).dirtyBorrow = 0 ∧
      (loadFreeContract E p lay ctrl sites isCarry L e).andCount ≤ sites.length * (p.W - 3) ∧
      (loadFreeContract E p lay ctrl sites isCarry L e).phaseExact = false ∧
      ∀ cc ∈ (loadFreeContract E p lay ctrl sites isCarry L e).ctrl?,
        Honours E cc ∧ cc.controlled = true ∧
        cc.toffoli = (loadFreeContract E p lay ctrl sites isCarry L e).toffoli ∧
        Multiset.card cc.rotations
          = Multiset.card (loadFreeContract E p lay ctrl sites isCarry L e).rotations ∧
        cc.peak (insert ctrl L) = (insert ctrl L).card + lay.car.width

/-- **The controlled `load_free` leaf really is controlled.** The offered form meets the
validator's own obligation `CtrlSpec` at a control qubit: it is honoured, flagged controlled,
entered and left with the control added to the body's live sets, the control is fresh for the
body, and its construction is SEMANTICALLY the controlled body (`CtrlSem`) — the identity on the
control-`0` subspace and the kick on the control-`1` subspace. This is what an uncontrolled kick
followed by a phase on the control cannot give: that word is not the identity when the control is
`0`. -/
def NodeCtrlSpecLeafFormLoadFreeStmt : Prop :=
  ∀ (E : CostEnv) (p : KickLower.KParams) (lay : KickLower.KLayout) (ctrl : ℕ)
    (sites : List (ℕ × ℚ)) (isCarry : ℕ → Bool) (L : Finset ℕ) (e : List ErrorItem), 4 ≤ p.W →
    CarriesAre lay isCarry → KickFrame lay (siteKickLow p lay sites) L →
    KickPhaseOnly (siteKickOpsOf p lay sites) →
    ctrl ∉ MLowGate.reach (.unitary (siteKickLow p lay sites)) → ctrl ∉ L →
    E.errSound e (.unitary (ctrlSiteKickLow p lay ctrl sites)) →
      ∀ cc ∈ (loadFreeContract E p lay ctrl sites isCarry L e).ctrl?,
        ∃ q, CtrlSpec E q (loadFreeContract E p lay ctrl sites isCarry L e).toCoreContract cc

/-- **The re-anchor.** The leaf's OWN construction — the WHOLE realised stream the lowering emits,
`KickLower.opsLow` at `Realisation.gadget`, with its CNOTs kept, so no fan-out is dropped — acts
on the phase-gradient catalyst as a rational phase `α`, and `α` is within the catalyst's rounding
allowance (one `2^-W` turn per site) of the naive signed leaf's phase `φ · val(x) · val(z)`, whose
unitary is `evalL_naive_signedPhaseProd_ket`. The leaf phase law is CONCLUDED for the
construction, never assumed; the two value hypotheses are the library's `sval`-to-`extToInt`
bridge at this basis state. -/
def LeafFormPhaseAnchorStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (cfg : Cfg) (p : KickLower.KParams) (lay : KickLower.KLayout) (X Z : Reg) (sx sz : Bool)
    (phi : Angle) (x z : ExtReg) (b : qs.Basis),
    4 ≤ p.W → lay.cat.width = p.W → Disjoint lay.cat lay.car → p.W - 3 ≤ lay.car.width →
    Disjoint X Z → X.width < cfg.mstar → Z.width < cfg.mstar →
    (∀ q ∈ lay.car.qubits, RegEncoding.bit q b = false) →
    (∀ q ∈ X.qubits ++ Z.qubits, q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits) →
    ((List.range X.width).map fun i =>
        if RegEncoding.bit (qAt X.qubits i) b then ((wts X.width sx).getD i 0 : ℚ) else 0).sum
      = ((extToInt x b : ℤ) : ℚ) →
    ((List.range Z.width).map fun i =>
        if RegEncoding.bit (qAt Z.qubits i) b then ((wts Z.width sz).getD i 0 : ℚ) else 0).sum
      = ((extToInt z b : ℤ) : ℚ) →
      ∃ α : ℚ,
        LowerGateClass.evalL (qs := qs)
            (KickLower.opsLow (.gadget p lay) (realise cfg none (leafK phi X Z sx sz)))
            (Shor.AF.Kick.gradient qs p.W lay.cat b)
          = Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) •
              Shor.AF.Kick.gradient qs p.W lay.cat b ∧
        circDist α (phi * ((extToInt x b : ℤ) : ℚ) * ((extToInt z b : ℤ) : ℚ))
          ≤ ((leafSites (realise cfg none (leafK phi X Z sx sz))).length : ℚ) / 2 ^ p.W

/-- **A mandatory negative control of the `cma` row law.** The kernel's `cmaRows` is the library's
`Kick.andsStar` only from `W = 4`: at `W = 2`, `G = 1` they disagree (`1` against `0`), so the
width side condition of `cmaRows_eq_andsStar` is load bearing and not decoration. (They agree at
`W = 3`: the witness is `W = 2`.) -/
def CmaRowsNotAndsStarStmt : Prop :=
  cmaRows 2 1 = 1 ∧ Shor.AF.Kick.andsStar 2 1 = 0 ∧ cmaRows 2 1 ≠ Shor.AF.Kick.andsStar 2 1

/-- **A mandatory negative control of the controlled form.** The `-i` story of the loaded form is
cancelled by `S`, never by `S†`: on the fired branch the `S†` word leaves `-z`, not `z`
(`ctrl_minus_i_then_sdag_ne_ctrl`). The statement is SEMANTIC — a cost contract cannot see it, the
two words having the same cost — which is why the controlled `load_free` form offered above
controls the kick's phases instead of appending a fixup. -/
def CtrlMinusIThenSdagStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (ctrl : ℕ) (g : LowGate) (b : qs.Basis) (z : ℂ), RegEncoding.bit ctrl b = true →
    LowerGateClass.evalL (qs := qs) g (qs.ket b)
      = (if RegEncoding.bit ctrl b then (-Complex.I) * z else z) • qs.ket b →
      LowerGateClass.evalL (qs := qs) (g ;; sFixAdj ctrl) (qs.ket b) = (-z) • qs.ket b

end ForShor.Lowering.Construct.LeafForm
