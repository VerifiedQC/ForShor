/-
Provenance (VE-2, V0 window proof decomposition: statement layer; by hand). IF source: SPEC §2 "Window error"
(DV:19–22: the bound only uses U4's action on good t; bad t is charged 2√p_bad for any isometric U4).
W1: `Sharp.window_bound_sharp`, `Alg1W.modMul_approx_valid_dist_sharp` (whose proof uses step 3–4 only on the
good-t reference `alg1_step34_reference_exact`).
-/
import ForShor.Extensions.W1.Sharp
import ForShor.Extensions.W1.WindowGate

/-!
# Window proof parts (VE-P21 target)

* `WG4 s G4'`: W1's window gate `WG` with step 4 replaced by `G4'`.
* `GoodK s ε b`: the kets on which step 4 acts in the good-t reference. Workspace clean and fresh as ForShor's
  `cmpLtNW` ket law needs, and `dc = (x + β) mod N` with `x, β < N`, the label within `ε` of `β`
  (`|N t/2^m − β| ≤ ε`), and `x ≥ 1` or `t = 0`.
* `Step4SwapClaim` (VE-P21): any `G4'` (with its own clean workspace `R`) that agrees with W1's step 4 on `GoodK`
  and keeps the block structure
  (`KeepsBlocks`: a basis permutation fixing address, joint word, lookup ancillas, sign-qubit freshness) keeps W1's sharp window bound
  `winErr ε`. This is the generalisation of `window_bound_sharp`.
-/

open Shor Shor.W1

namespace Shor.W1.Setup

variable {η : ℝ} (s : Setup η)

/-- W1's window gate with step 4 replaced. -/
def WG4 (G4' : Gate) : Gate :=
  s.LKJ ;; s.GH ;; s.U1g ;; s.GQ1 ;; s.G2 ;; s.G3 ;; G4' ;; s.GQ5 ;; s.U5g ;; Gate.adj s.GH ;; s.LKJ

theorem WG4_G4 : s.WG4 s.G4 = s.WG := rfl

/-- The good step-4 kets at threshold `ε`. -/
def GoodK {Basis : Type*} [RegEncoding Basis] (ε : ℝ) (b : Basis) : Prop :=
  (s.env.data.grow 1).FreshFor 1 b ∧ s.env.work.FreshFor 1 b ∧
    RegEncoding.toNat s.env.scratch.active b = 0 ∧ s.env.scratch.FreshFor 1 b ∧
    ∃ x β : ℕ, x < s.env.N ∧ β < s.env.N ∧
      RegEncoding.toNat (s.env.data.grow 1).active b = (x + β) % s.env.N ∧
      (1 ≤ x ∨ RegEncoding.toNat s.env.work.active b = 0) ∧
      |(s.env.N : ℝ) * (RegEncoding.toNat s.env.work.active b : ℝ) / 2 ^ (regSize s.env.work.active) - β| ≤ ε

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- `G'` permutes basis kets and keeps the window's block structure: the address, the joint word, the lookup
ancillas and the freshness of the sign qubits (so W1's per-block decomposition and its orthogonality survive). -/
def KeepsBlocks (G' : Gate) : Prop :=
  ∀ b : qs.Basis, ∃ b' : qs.Basis, qs.eval G' (qs.ket b) = qs.ket b' ∧
    RegEncoding.toNat s.A b' = RegEncoding.toNat s.A b ∧ RegEncoding.toNat s.Lj b' = RegEncoding.toNat s.Lj b ∧
    RegEncoding.toNat s.anc b' = RegEncoding.toNat s.anc b ∧ (s.Fresh b' ↔ s.Fresh b)

/-- **VE-P21: the step-4 swap.** `G4'` may use an extra workspace register `R`, outside everything W1's window
touches, that is clean on the inputs. `G4'` must agree with W1's step 4 on the good kets with `R` clean and keep the
block structure. -/
def Step4SwapClaim : Prop :=
  ∀ (ε : ℝ), Sharp.WinOK ε s.env.data.active s.env.work.active →
  ∀ (R : Reg), (∀ q ∈ R.qubits, ¬ s.own q ∧ q ∉ s.A.qubits ∧ q ∉ s.Lj.qubits ∧ q ∉ s.anc.qubits) →
  ∀ (G4' : Gate),
    (∀ b : qs.Basis, s.GoodK ε b → RegEncoding.toNat R b = 0 → qs.eval G4' (qs.ket b) = qs.eval s.G4 (qs.ket b)) →
    s.KeepsBlocks qs G4' →
    ∀ ψ ∈ Submodule.span ℂ {φ | ∃ b, (s.Valid qs b ∧ RegEncoding.toNat R b = 0) ∧ φ = qs.ket b},
      ‖qs.eval (s.WG4 G4') ψ - qs.eval s.idealWindow ψ‖ ≤
        Sharp.winErr ε s.env.data.active s.env.work.active * ‖ψ‖

end Shor.W1.Setup
