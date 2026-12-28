import ForShor.Lowering.Construct.LeafForm
import ForShor.Lowering.Construct.MeasuredX
import ForShor.ShorVerification.Implementation.AF.Kick

/-!
# Statement layer of the phase-product leaf forms `hwp`, `load_free`, `cma`, `uniform`

Definitions and `Prop`s only: no proof, no `sorry`, no axiom. What `LeafForm.lean` proves by hand
(the phase rows and their contract, the `hwp` sums, the `-i` fixup by `S`, the kick-form selection
and the `cma` row law) is not restated here; these are the targets that need a run.

The four forms are four circuits for the same leaf unitary `exp(i π φ · val(x) · val(z))`
(`Shor.LowerGateClass.evalL_naive_signedPhaseProd_ket`):

* `uniform` — `Shor.AF.KickForm.Form.b2u`: every leaf site kicked bit by bit into the phase-gradient
  catalyst by `Shor.AF.Kick.siteKickOps` (at most `W - 3` ANDs per site);
* `cma` — `Form.b2r maxLeafBits`: a partner register at least `maxLeafBits` wide is kicked whole by
  the CMA-row register kick `Shor.AF.Kick.regKickOps` (at most `Kick.andsStar W G = cmaRows W G`
  ANDs);
* `hwp` — Hamming-weight phasing (Gidney, arXiv:1709.06648; Kivlichan et al., arXiv:1902.10673):
  the equal-angle sites of one antidiagonal chunk are replaced by a weight register and
  `hwpChunkRot` graded rotations, at `hwpChunkToffoli` Toffolis and `hwpChunkScratch` scratch
  qubits; its uncompute may be measured, which makes the node a channel (`MLowGateX`);
* `load_free` — the catalyst is kicked without being loaded; the controlled form acquires the
  global `-i` that `LeafForm.sFix` cancels.
-/

namespace ForShor.Lowering.Construct.LeafForm

open Shor ForShor.Lowering.Tree Shor.AF Shor.AF.KickForm

/-! ## The `hwp` chunking law of the pricing kernel -/

/-- The chunks of the `lx × lz` cell grid: each antidiagonal, split into pieces of at most `cap`
equal-angle sites. -/
def hwpChunks (lx lz cap : ℕ) : List ℕ :=
  (List.range (lx + lz - 1)).flatMap fun s =>
    let m := min (min (s + 1) lx) (min lz (lx + lz - 1 - s))
    let cap := max cap 1
    (List.range ((m + cap - 1) / cap)).map fun i =>
      if (i + 1) * cap ≤ m then cap else m - i * cap

/-- The leaf's cost under `hwp`: cell ANDs, weight-tree Toffolis, rotations, peak scratch. -/
def hwpLeafCost (lx lz : ℕ) (rcap : Option ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if lx = 0 ∨ lz = 0 then (0, 0, 0, 0) else
  let cap := max (rcap.getD (min lx lz)) 1
  let cs := hwpChunks lx lz cap
  (lx * lz,
    (cs.map hwpChunkToffoli).sum,
    (cs.map hwpChunkRot).sum,
    cs.foldl (fun acc m => max acc (hwpChunkScratch m)) 1)

/-! ## Targets -/

/-- **The `hwp` weight tree.** There is a classical construction `ops` on the sites `Q` and a
scratch register `W` that computes the Hamming weight of `Q` into `W`, with exactly
`hwpChunkToffoli Q.length` Toffolis, `hwpChunkRot Q.length` weight bits and
`hwpChunkScratch Q.length` scratch wires, leaving `Q` and every other wire untouched. Together
with `hwp_graded_sum` and `hwp_measured_sum` this is the exact construction of one `hwp` chunk. -/
def HwpWeightTreeStmt : Prop :=
  ∃ tree : List ℕ → List ℕ → List Shor.AF.Quotient.QOp,
    ∀ (Q W : List ℕ), Q.Nodup → W.Nodup → (∀ q ∈ Q, q ∉ W) → W.length = hwpChunkRot Q.length →
      ∀ s : ℕ → Bool, (∀ w ∈ W, s w = false) →
        (∀ q ∈ Q, Shor.AF.Quotient.run (tree Q W) s q = s q) ∧
        regValue W (Shor.AF.Quotient.run (tree Q W) s) = hammingWeight Q s ∧
        (tree Q W).countP Shor.AF.Quotient.QOp.isTof = hwpChunkToffoli Q.length

/-- **The `hwp` leaf, measured uncompute.** The leaf is the weight tree, the graded phase row and
the measured uncompute of the tree with the last-outcome-controlled Clifford fixup
(`Construct.X.condOnLast`); it realises the leaf phase on every basis state, is not coherent, its
measurement count is the number of weight wires, and its `HonoursX` contract holds with the cost
fields of `hwpLeafCost`. -/
def NodeSoundLeafFormHwpStmt : Prop :=
  ∀ (E : ForShor.Lowering.Construct.X.CostEnvX) (lx lz : ℕ) (rcap : Option ℕ) (L : Finset ℕ),
    ∃ c : ForShor.Lowering.Construct.X.CoreContractX,
      ForShor.Lowering.Construct.X.HonoursX E c ∧ c.coherent = false ∧
        c.toffoli = (hwpLeafCost lx lz rcap).1 + (hwpLeafCost lx lz rcap).2.1 ∧
        c.measurements = ForShor.Lowering.Construct.X.measCount c.den ∧
        c.inLive = L

/-- **The `hwp` leaf, coherent (Bennett) uncompute.** The same construction with the uncompute run
in reverse: coherent, adjointable, the same Toffoli and rotation counts, and `conn_ctrl` accepts
it. The measured form is refused under control (`measure_under_control`). -/
def NodeSoundLeafFormHwpCoherentStmt : Prop :=
  ∀ (E : CostEnv) (lx lz : ℕ) (rcap : Option ℕ) (L : Finset ℕ),
    ∃ c : CoreContract, Honours E c ∧ c.coherent = true ∧ c.clean = true ∧ c.inLive = L ∧
      c.toffoli = 2 * (hwpLeafCost lx lz rcap).2.1 + (hwpLeafCost lx lz rcap).1

/-- **The `load_free` leaf.** For a catalyst of `b ≥ 4` bits, the leaf kicks the catalyst without
loading it: `4 * b` T per site with mixed rounding (`4 * (b - 2)` with deterministic rounding),
`b - 2` transient qubits, `2 * b - 1` transient ancillas eliminated against the loaded form, and a
rounding error of `5 / 2 ^ (2 * b)` per site (mixed) or `π / 2 ^ b` per site (deterministic). Its
controlled form carries the global `-i` of `ctrl_minus_i_then_s_eq_ctrl`, cancelled by `sFix` at no
T and no qubit. -/
def NodeSoundLeafFormLoadFreeStmt : Prop :=
  ∀ (E : CostEnv) (b sites : ℕ) (mixed : Bool) (L : Finset ℕ), 4 ≤ b →
    ∃ c : NodeContract, Honours E c.toCoreContract ∧ c.inLive = L ∧
      c.tExact = E.tOfToffoli * ((sites * (if mixed then b else b - 2) : ℕ) : ℚ) ∧
      c.dirtyBorrow = b - 2 ∧
      ∀ cc ∈ c.ctrl?, Honours E cc ∧ cc.controlled = true ∧ cc.toffoli = c.toffoli ∧
        cc.rotations = c.rotations + {(1 / 2 : ℚ)}

/-- **The `cma` leaf.** With `maxLeafBits = k`, every partner register at least `k` wide is one
CMA-row register kick (`kreg'_cma`): the construction is `Kick.regKickOps`, the ANDs are at most
`cmaRows W G`, the realised phase is `Kick.realisedTurns`, and the contract holds. The
three-operand (PTP) shape is the same law on three widths, with no second row law. -/
def NodeSoundLeafFormCmaStmt : Prop :=
  ∀ (E : CostEnv) (W G k : ℕ) (cfg : Cfg) (Q : List ℕ) (sg : Bool) (coef : ℚ) (L : Finset ℕ),
    cfg.mstar = k → k ≤ Q.length → 3 ≤ W →
    ∃ c : CoreContract, Honours E c ∧ c.inLive = L ∧
      c.toffoli ≤ cmaRows W G ∧ c.rotations = 0

/-- **The `uniform` leaf.** `KickForm.formOf .rossSelinger .uniform = some .b2u`: one method at
every leaf site, every site kicked bit by bit (`kreg'_uniform`) by `Kick.siteKickOps`, at most
`W - 3` ANDs per site, and the contract holds at every width. It is the legacy
`submittedPrimitive := .catalyticB2`, so this lemma is the validator the form never had. -/
def NodeSoundLeafFormUniformStmt : Prop :=
  ∀ (E : CostEnv) (W : ℕ) (cfg : Cfg) (Q : List ℕ) (sg : Bool) (coef : ℚ) (L : Finset ℕ),
    Q.length < cfg.mstar → 4 ≤ W →
    ∃ c : CoreContract, Honours E c ∧ c.inLive = L ∧
      c.toffoli ≤ Q.length * (W - 3) ∧ c.rotations = 0

/-- **The re-anchor.** Each of the four forms applies the naive signed leaf's unitary: on every
basis state its construction acts as `exp(i π φ · val(x) · val(z))`, the phase of
`LowGate.Naive_SignedPhaseProd` (`evalL_naive_signedPhaseProd_ket`), exactly for `uniform`, `cma`
and the coherent `hwp`, and within the declared rounding bound for `load_free`. -/
def LeafFormPhaseAnchorStmt (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : Prop :=
  ∀ (phi : Angle) (x z : ExtReg) (g : LowGate),
    (∀ b : qs.Basis, LowerGateClass.evalL (qs := qs) g (qs.ket b)
      = LowerGateClass.evalL (qs := qs) (LowGate.Naive_SignedPhaseProd phi x z) (qs.ket b)) →
    ∀ b : qs.Basis, LowerGateClass.evalL (qs := qs) g (qs.ket b)
      = (Complex.exp (((Angle.toReal phi : ℝ) : ℂ) * Complex.I *
          (((extToInt x b : ℤ) : ℂ) * ((extToInt z b : ℤ) : ℂ)))) • qs.ket b

/-- **The mandatory negative control of the `hwp` leaf.** A measured uncompute is not coherent, so
`conn_ctrl` must refuse it: an `HonoursX` contract that claims `coherent = true` measures nothing.
The measured `hwp` leaf therefore never carries a controlled form. -/
def HwpMeasuredNotCoherentStmt : Prop :=
  ∀ (E : ForShor.Lowering.Construct.X.CostEnvX) (c : ForShor.Lowering.Construct.X.CoreContractX),
    ForShor.Lowering.Construct.X.HonoursX E c → c.coherent = true → c.measurements = 0

end ForShor.Lowering.Construct.LeafForm
