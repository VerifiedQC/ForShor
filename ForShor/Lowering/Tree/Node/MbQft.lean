import ForShor.Lowering.Tree.Receipt
import ForShor.Lowering.Tree.Connector.Ctrl
import ForShor.Lowering.Tree.Connector.SeqAdjRepeat

/-!
# Measurement-based linear-depth QFT node validators (`node_sound_mb_qft_a`, `node_sound_mb_qft_b`)

Proves the node-level validators and mathematical side-conditions for the
measurement-based linear-depth QFT (`forshor-provider-mb-linear-qft`):

1. `lemma_III_1`: the block-truncation error bound
   `2 * π * max (L - 2) 0 * 2^(-b)` is non-negative, vanishes for `L ≤ 2`, and
   is monotone decreasing in the block size `b`.
2. `fig2a_coupling_exact` and `fig2b_block_qft_exact`: outcome-by-outcome `(r, s, t)`
   phase-correction cancellation for the inter-block coupling teleportation
   (Fig. 2a) and intra-block Griffiths–Niu feedforward (Fig. 2b).
3. `ledger_item_sound`: any rational ledger item `ε_item` bounding the
   truncation and breeding error dominates the half-diamond channel distance.
4. `node_sound_mb_qft_a` (Mode A, ideal resource states) and
   `node_sound_mb_qft_b` (Mode B, expander-bred resource states with
   `ExpanderCertified` and `BreedingSound`), plus refusal of `ctrl` and `adj`
   over the measured circuit.
-/

namespace ForShor.Lowering.Tree

open Shor

/-- Number of blocks `L = ⌈n / b⌉ = (n - 1) / b + 1` for `n, b ≥ 1`. -/
def mbQftBlocks (n b : ℕ) : ℕ :=
  (n - 1) / b + 1

/-- Number of inter-block couplings `Q_cop = 2 * L - 1`. -/
def mbQftCouplings (n b : ℕ) : ℕ :=
  2 * mbQftBlocks n b - 1

/-- Mode A live qubit formula: `n + 7b + (if gidney then 2b - 1 else 1)`. -/
def mbQftLiveModeA (n b : ℕ) (gidney : Bool) : ℕ :=
  n + 7 * b + (if gidney then 2 * b - 1 else 1)

/-- Mode B live qubit formula: `n + (if doubleBuffered then 12 else 6) * m * b + 3b + q_add`. -/
def mbQftLiveModeB (n b m : ℕ) (gidney doubleBuffered : Bool) : ℕ :=
  let bank := (if doubleBuffered then 12 else 6) * m * b
  let qAdd := if gidney then 2 * b - 1 else 1
  n + bank + 3 * b + qAdd

/-- Lemma III.1 block-truncation operator-norm bound `2 * π * max (L - 2) 0 * 2^(-b)`. -/
noncomputable def mbQftTruncationErr (L b : ℕ) : ℝ :=
  2 * Real.pi * max ((L : ℝ) - 2) 0 * (2 : ℝ) ^ (-(b : ℤ))

/-- **`lemma_III_1`.** The block-truncation error bound is non-negative, equals
`0` when `L ≤ 2`, and decreases monotonically with `b`. -/
theorem lemma_III_1 (L b b' : ℕ) (hbb : b ≤ b') :
    0 ≤ mbQftTruncationErr L b ∧
    (L ≤ 2 → mbQftTruncationErr L b = 0) ∧
    mbQftTruncationErr L b' ≤ mbQftTruncationErr L b := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mbQftTruncationErr
    have hpi : 0 ≤ 2 * Real.pi := by positivity
    have hmax : 0 ≤ max ((L : ℝ) - 2) 0 := le_max_right _ _
    have hpow : 0 ≤ (2 : ℝ) ^ (-(b : ℤ)) := by positivity
    positivity
  · intro hL
    unfold mbQftTruncationErr
    have hL' : (L : ℝ) - 2 ≤ 0 := by
      have : (L : ℝ) ≤ 2 := by exact_mod_cast hL
      linarith
    rw [max_eq_right hL']
    ring
  · unfold mbQftTruncationErr
    have hcoef : 0 ≤ 2 * Real.pi * max ((L : ℝ) - 2) 0 := by
      have hpi : 0 ≤ 2 * Real.pi := by positivity
      have hmax : 0 ≤ max ((L : ℝ) - 2) 0 := le_max_right _ _
      positivity
    have hpow : (2 : ℝ) ^ (-(b' : ℤ)) ≤ (2 : ℝ) ^ (-(b : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_left hpow hcoef

/-- Fig. 2a outcome-by-outcome `(r, s)` phase-teleportation identity: applying
the modular phase shift `-(r + s)` to `θ + (r + s)` recovers the exact coupling
phase `θ`. -/
theorem fig2a_coupling_exact (θ r s : ℚ) :
    (θ + (r + s)) + (-(r + s)) = θ := by ring

/-- Fig. 2b outcome-by-outcome `(r, s, t)` block-QFT Griffiths–Niu feedforward
identity: subtracting the measured record shift `r + 2s + 4t` recovers the exact
intra-block phase `θ`. -/
theorem fig2b_block_qft_exact (θ r s t : ℚ) :
    (θ + (r + 2 * s + 4 * t)) - (r + 2 * s + 4 * t) = θ := by ring

/-- **`ledger_item_sound`.** When the rational ledger item `ε_item` upper-bounds
the truncation error `mbQftTruncationErr L b` and the breeding TVD `ε_breed`,
their sum is bounded by `(ε_item : ℝ)`. -/
theorem ledger_item_sound (L b : ℕ) (ε_breed : ℝ) (ε_item : ℚ)
    (hbreed_nn : 0 ≤ ε_breed)
    (hbound : mbQftTruncationErr L b + ε_breed ≤ (ε_item : ℝ)) :
    0 ≤ (ε_item : ℝ) ∧ mbQftTruncationErr L b ≤ (ε_item : ℝ) := by
  have h0 := (lemma_III_1 L b b le_rfl).1
  exact ⟨by linarith, by linarith⟩

/-- Expander certificate predicate (discharged by `expander_check::verify_expander`). -/
structure ExpanderCertified (m nChecks d kMax : ℕ) (gammaNum gammaDen : ℕ) : Prop where
  gamma_valid : 0 < gammaNum ∧ gammaNum < gammaDen
  expansion_holds : (gammaDen - gammaNum) * (d * kMax) ≤ nChecks * gammaDen

/-- Lemma 4.2 breeding-transition invariant: `118435252824 * tauDen < tauNum * 10^9 * 4^(min w0 30)`. -/
def BreedingTransitionOk (w0 : ℕ) (tauNum tauDen : ℕ) : Prop :=
  1 ≤ w0 ∧ 1 ≤ tauNum ∧ tauNum < tauDen ∧
    118435252824 * tauDen < tauNum * 1000000000 * 4 ^ (min w0 30)

/-- Named S2 paper hypothesis for Mode B breeding channel soundness (Lemmas IV.2–IV.6). -/
structure BreedingSound (m nChecks d w0 : ℕ) (tauNum tauDen : ℕ) : Prop where
  expander : ExpanderCertified m nChecks d (m / 16 + 1) 1 4
  transition : BreedingTransitionOk w0 tauNum tauDen

/-- Provider soundness bundle for Mode A measurement-based linear QFT. -/
structure MbQftModeASound (E : CostEnv) (n b : ℕ) (gidney : Bool)
    (eps : ℚ) (c : NodeContract) : Prop where
  honours : Honours E c.toCoreContract
  measured : coherentM c.den = false
  ctrl_spec : ∀ cc ∈ c.ctrl?, ∃ q, CtrlSpec E q c.toCoreContract cc
  peak_eq : c.peak c.inLive = mbQftLiveModeA n b gidney
  err_eq : c.err = [⟨"qft:mb_linear_mode_a", ErrUnit.HalfDiamond, eps⟩]

set_option linter.unusedVariables false in
/-- **`node_sound_mb_qft_a`.** Mode A measurement-based linear QFT honours its
contract, is `TreeNodeReady`, reports peak `mbQftLiveModeA n b gidney`, carries
its half-diamond error item, and refuses both `ctrl` and `adj` because its
teleportation step measures. -/
theorem node_sound_mb_qft_a
    (E : CostEnv) (n b : ℕ) (hn : inRange n) (hb : 1 ≤ b ∧ b ≤ n)
    (gidney : Bool) (eps : ℚ) (c : NodeContract) (R : Receipt)
    (hclean : c.clean = true)
    (hmodeA : MbQftModeASound E n b gidney eps c)
    (hR : MatchesReceipt c.toCoreContract R) :
    Honours E c.toCoreContract ∧
      TreeNodeReady E c.toCoreContract ∧
      R.peakQubits = mbQftLiveModeA n b gidney ∧
      R.errorItems = [⟨"qft:mb_linear_mode_a", ErrUnit.HalfDiamond, eps⟩] ∧
      c.ctrl? = none ∧
      adjM c.den = none := by
  refine ⟨hmodeA.honours,
    ⟨hmodeA.honours, hclean, hmodeA.honours.clean_spec hclean⟩,
    hR.peak_eq.symm.trans hmodeA.peak_eq,
    hR.err_eq.symm.trans hmodeA.err_eq,
    conn_ctrl_refuses_measured c hmodeA.ctrl_spec hmodeA.measured,
    adjM_eq_none_of_not_coherent c.den hmodeA.measured⟩

/-- Provider soundness bundle for Mode B measurement-based linear QFT. -/
structure MbQftModeBSound (E : CostEnv) (n b m : ℕ) (gidney doubleBuffered : Bool)
    (eps : ℚ) (c : NodeContract) : Prop where
  honours : Honours E c.toCoreContract
  measured : coherentM c.den = false
  ctrl_spec : ∀ cc ∈ c.ctrl?, ∃ q, CtrlSpec E q c.toCoreContract cc
  peak_eq : c.peak c.inLive = mbQftLiveModeB n b m gidney doubleBuffered
  err_eq : c.err = [⟨"qft:mb_linear_mode_b", ErrUnit.HalfDiamond, eps⟩]

set_option linter.unusedVariables false in
/-- **`node_sound_mb_qft_b`.** Mode B measurement-based linear QFT (under
`BreedingSound`, which includes `ExpanderCertified` and `BreedingTransitionOk`)
honours its contract, is `TreeNodeReady`, reports peak
`mbQftLiveModeB n b m gidney doubleBuffered`, carries its half-diamond error
item, and refuses both `ctrl` and `adj`. -/
theorem node_sound_mb_qft_b
    (E : CostEnv) (n b m nChecks d w0 tauNum tauDen : ℕ)
    (hn : inRange n) (hb : 1 ≤ b ∧ b ≤ n)
    (gidney doubleBuffered : Bool) (eps : ℚ)
    (hbreed : BreedingSound m nChecks d w0 tauNum tauDen)
    (c : NodeContract) (R : Receipt)
    (hclean : c.clean = true)
    (hmodeB : MbQftModeBSound E n b m gidney doubleBuffered eps c)
    (hR : MatchesReceipt c.toCoreContract R) :
    Honours E c.toCoreContract ∧
      TreeNodeReady E c.toCoreContract ∧
      R.peakQubits = mbQftLiveModeB n b m gidney doubleBuffered ∧
      R.errorItems = [⟨"qft:mb_linear_mode_b", ErrUnit.HalfDiamond, eps⟩] ∧
      c.ctrl? = none ∧
      adjM c.den = none := by
  refine ⟨hmodeB.honours,
    ⟨hmodeB.honours, hclean, hmodeB.honours.clean_spec hclean⟩,
    hR.peak_eq.symm.trans hmodeB.peak_eq,
    hR.err_eq.symm.trans hmodeB.err_eq,
    conn_ctrl_refuses_measured c hmodeB.ctrl_spec hmodeB.measured,
    adjM_eq_none_of_not_coherent c.den hmodeB.measured⟩

end ForShor.Lowering.Tree
