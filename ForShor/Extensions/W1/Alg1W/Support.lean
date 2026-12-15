/-
Provenance (W1 Alg-1 fork, free window). New: the fork's precision predicate, environment and configuration
(ForShor `ModularExponentiation/{Statement,Proofs/Support}.lean` with `Algorithm1Precision` weakened).
-/
import ForShor.ShorVerification.Implementation.ModularExponentiation.Proofs.Support

/-!
# The Algorithm-1 fork: a free analysis window

ForShor's `Algorithm1Precision η` fixes `|work| = |data| + ⌈2 log₂(2 + 1/(2η))⌉`, so the analysis window `η`
(good labels within `η / 2^|data|` of the target fraction) is pinned by the circuit's width. The circuit itself
does not depend on `η`. Here `η` is a free window: `0 < η < 1/2` and the tail grid `L = 2^|work| · η / 2^|data|`
exceeds `1`. `Algorithm1Env` and `ModMulConfig` are ForShor's with this predicate; their gates are ForShor's.
-/

namespace Shor.W1.Alg1W

/-- The free-window precision: `0 < η < 1/2` and `1 < 2^|work| · (η / 2^|data|)`. -/
def Algorithm1Precision (η : ℝ) (data work : Reg) : Prop :=
  0 < η ∧ η < (1 / 2 : ℝ) ∧ 1 < (ASize work : ℝ) * (η / (ASize data : ℝ))

/-- ForShor's `Algorithm1Env` with the free-window precision. -/
structure Algorithm1Env (η : ℝ) where
  N : ℕ
  data : ExtReg
  work : ExtReg
  scratch : ExtReg
  modulus_gt_one : 1 < N
  data_capacity : N ≤ ASize data.active
  precision : Algorithm1Precision η data.active work.active
  circuit_workspace : ModMulCircuitWorkspaceOK data work

/-- ForShor's `ModMulConfig` over the free-window environment. -/
structure ModMulConfig (η : ℝ) where
  env : Algorithm1Env η
  c : ℕ
  flag : ℕ
  ctrl : ℕ
  coprime  : Nat.Coprime c env.N
  layout   : ModMulCoreLayout env.data env.work flag ctrl
  step4_workspace : CmpLtNWWorkspace env.N (env.data.grow 1) env.work env.scratch flag

namespace ModMulConfig

/-- ForShor's five-step approximate gate (`CmodMulInPlaceCore`). -/
def approxGate {η : ℝ} (cfg : ModMulConfig η) : Gate :=
  CmodMulInPlaceCore cfg.c cfg.env.N
    cfg.ctrl cfg.env.data cfg.env.work cfg.env.scratch cfg.flag
    cfg.env.circuit_workspace cfg.step4_workspace

/-- The ideal controlled modular multiplication. -/
def idealGate {η : ℝ} (cfg : ModMulConfig η) : Gate :=
  Gate.idealCtrlModMul cfg.c cfg.env.N cfg.env.data.active cfg.ctrl

def ValidState
    (qs : QSemantics) [RegEncoding qs.Basis] {η : ℝ} (cfg : ModMulConfig η) (ψ : qs.State) : Prop :=
  ψ ∈ ValidAlgorithm1State qs cfg.env.N cfg.env.data cfg.env.work cfg.env.scratch cfg.flag

def ValidUnitState
    (qs : QSemantics) [RegEncoding qs.Basis] {η : ℝ} (cfg : ModMulConfig η) (ψ : qs.State) : Prop :=
  cfg.ValidState qs ψ ∧ ‖ψ‖ = 1

end ModMulConfig

/-- The sharp Step-1/Step-5 bad-mass bound `1 / (2(L − 1))` at the tail grid `L`. -/
noncomputable def alg1Beta {η : ℝ} (cfg : ModMulConfig η) : ℝ :=
  1 / (2 * ((ASize cfg.env.work.active : ℝ) * (η / (ASize cfg.env.data.active : ℝ)) - 1))

end Shor.W1.Alg1W
