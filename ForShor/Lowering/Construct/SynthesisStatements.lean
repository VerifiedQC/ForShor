import ForShor.Lowering.Construct.SynthesisSites

/-!
# Rotation synthesis: the targets that are not proved by hand

`Construct/Synthesis.lean` builds the Clifford+T word language, its exact matrix over
`ℤ[1/√2, i]`, the exact costs of a word (T count, Toffoli count, peak), the semantic bridge
(the lowered word acts on a one-qubit superposition as its exact matrix, up to the tracked
global phase), the contracts of a synthesised site, the sampled panel as a data hypothesis with
its row rule, and the coarse-row negative control.
`Construct/SynthesisSites.lean` composes sites (`synthesis_seq`, `synthesis_priced`), builds the
measured fallback contract (`honoursX_fallbackContract`) and the controlled site
(`honoursX_controlledSiteContract`), all proved.

What is NOT proved by hand is the transfer of the synthesiser's 2x2 certificate to the whole
abstract state space. It is stated here as `Prop`-valued targets with no `sorry` and no axiom:

* `wordErrStmt` — from the certificate `CertifiedWord a ε w` (the EXACT entries of `wordMat w`
  within `ε` of `diag(1, e^{iπa})` at SOME unit phase) to `Tree.OpNormErrUpToPhase` on every
  `ψ : qs.State`. The statement is phase-invariant: a Clifford+T word has determinant a power
  of `ω`, so for an angle that is not a multiple of `π/4` NO word is close to the ideal
  rotation at a fixed phase, and the fixed-phase form of this target is false. (A
  Ross–Selinger word for `a = 1/8` at `ε = 10⁻⁴` sits `6.2 · 10⁻⁵` from the ideal in Frobenius
  norm at its own phase, and `2.7` away with the phase fixed to `1`.)
* `wordKetErrStmt` — the same bound on computational basis kets, with ONE phase shared by every
  ket (the intermediate step; the kets of the pair are orthonormal, so this one is a 2x2
  computation).

The transfer needs no tensor-product structure: `evalL_lowerWord_ketComb` is linear in the
two-ket pair, every state is a finite combination of kets (`state_induction`), and those kets
are orthonormal, so the bound extends through the orthogonal decomposition into the pairs
`wr q 0 b`, `wr q 1 b`. What the proof must carry is that the SAME phase serves every pair: a
per-pair bound with a per-pair phase does not compose.

The other methods need no target here: `mixedSite_mixClose` (proved) gives the certified
per-site mixture bound with exact-dyadic weights under a fixed-phase per-word hypothesis, and
the library's `Tree.channel_mixture_fresh` composes those into the whole-run bound under
`IndepPerSite` (one fresh uniform draw per site).

Out of scope (future work, no data): the panel extension below `ε = 1e-15`. Sites finer than
the panel are not `inPanel`, so no `PricesAtRow` hypothesis can be met for them; they are
priced by the caller at the constructive upper estimate and are not rankable. Per-angle
certified pricing (`E.tOfAngle a = tCount w` for the word actually built,
`priced_eq_exact_iff`) is the other open task; neither is claimed here.
-/

namespace ForShor.Lowering.Construct.Synthesis

open Shor Shor.VE2 ForShor.Lowering.Tree

/-- **T1 (operator-norm transfer, up to a global phase).** A certified word is `ε`-close, up to
one global phase, to the rotation it approximates, at every semantics — the bound the channel
layer's `Tree.uni_claim_phase` / `Tree.uni_step_phase` consume (they take an arbitrary ideal `û`).
`errSound_of_opNorm_phase` compares a word against its ideal substitution, which for an exact
word is the word itself, so it does not certify closeness to the rotation. -/
def wordErrStmt : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
    (q : ℕ) (a ε : ℚ) (w : Word), 0 ≤ ε → CertifiedWord a ε w →
    OpNormErrUpToPhase qs ε (lowerWord q w) (LowGate.Phase q a)

/-- **T2 (the basis-ket bound, up to a global phase).** The same bound on the computational
basis, with one phase for every ket, where the two kets of the qubit's pair are orthonormal. -/
def wordKetErrStmt : Prop :=
  ∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (q : ℕ) (a ε : ℚ) (w : Word), 0 ≤ ε → CertifiedWord a ε w →
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ b : qs.Basis,
      ‖LowerGateClass.evalL (lowerWord q w) (qs.ket b)
        - z • LowerGateClass.evalL (LowGate.Phase q a) (qs.ket b)‖ ≤ (ε : ℝ)

end ForShor.Lowering.Construct.Synthesis
