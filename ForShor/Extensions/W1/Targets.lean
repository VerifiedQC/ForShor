/-
Provenance (W1 package targets, round 2). New (drafted in the campaign's `lean/drafts/`).
-/
import ForShor.Extensions.W1.WindowGate
import ForShor.Extensions.W1.Statement

/-!
# W1: corrected package targets (VE-P1 subspace form, VE-P3 composition)

Two corrections to `W1/Statement.lean`, found while drafting the packages:

* **`SCWindowEqIQFT` asks for block diagonality on EVERY state.** The W1 window is block diagonal in its
  address only on states with clean lookup ancillas: the lookup's AND chain misbehaves on a dirty ancilla. So the
  global form does not apply to W1. `SCWindowEqIQFTOn` assumes block diagonality on the clean closure of a basis
  predicate `S`, which the blocks preserve and which does not constrain the exponent and pool qubits.
  `SCWindowEqIQFT` is its case `S = True` (`scWindowEqIQFT_of_on`). **VE-P1 should target
  `SCWindowEqIQFTOn`.**
* **`W1FamilyE`'s Gate-agreement hypothesis is too weak.** It constrains the semiclassical gates only on the
  coherent chain's valid span, which the semiclassical run never visits, and it gives no block structure. So that
  statement is not provable as written. Its coherent hypothesis `W1CoherentDist` also has the windows in
  least-significant-first order, while the semiclassical readout applies the most significant window first.
  `W1FamilyE2` composes from the concrete objects:
  - two chains over one base, both most significant first: `wm` (addresses = slices of `x`, coherent) and `ws`
    (addresses = pools, semiclassical), with the same constants;
  - the Gate realisation `Setup.WG` of every window;
  - N3, `SCWindowEqIQFTOn`, `W1CoherentDistMSB`, and the input kets.

  **VE-P3 should target `W1FamilyE2`.**
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Step Shor.W1.Setup Shor.W1.Chain

namespace Shor.W1

section On

variable (qs : QSemantics) [RegEncoding qs.Basis]

/-- `U` is block diagonal in `R` with blocks `V v` on the clean closure of `S`. -/
def BlockDiagOn [GateSemanticsCore qs] [MeasureClass qs] (S : qs.Basis → Prop) (R : Reg) (U : Gate)
    (V : ℕ → Gate) : Prop :=
  ∀ φ : qs.State, CleanClosure S φ → qs.eval U φ =
    ∑ v ∈ Finset.range (2 ^ R.width), qs.eval (V v) (MeasureClass.measProj (qs := qs) R v φ)

/-- `S` does not constrain the qubits of `Q`: flipping one of them keeps `S`. -/
def Unconstrained (S : qs.Basis → Prop) (Q : List ℕ) : Prop :=
  ∀ q ∈ Q, ∀ b, S b → S (Frame.flipB q b)

/-- **VE-P1 target, subspace form.** `SCWindowEqIQFT` with block diagonality only on the clean closure of a basis
predicate `S` that holds at `b₀`, is preserved by every block, and does not constrain the qubits of `x` or of
the pools. -/
def SCWindowEqIQFTOn [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] : Prop :=
  ∀ (M : ℕ) (A X : ℕ → Reg) (U U' : ℕ → Gate) (V : ℕ → ℕ → Gate) (x : ExtReg) (b₀ : qs.Basis)
    (S : qs.Basis → Prop),
    regSize x.active = windowOffset A M →
    (∀ i < M, (X i).width = (A i).width) →
    (∀ i < M, ∀ t < (A i).width,
      Lookup.qAt (X i) t = Lookup.qAt x.active (windowOffset A M - windowOffset A i - (A i).width + t)) →
    (∀ i < M, BlockDiagOn qs S (A i) (U i) (V i)) →
    (∀ i < M, BlockDiagOn qs S (X i) (U' i) (V i)) →
    (∀ i < M, ∀ v, ActsOff qs (V i v) (x.active.qubits ++ ((List.range M).flatMap fun i => (A i).qubits))) →
    (∀ i < M, ∀ v φ, CleanClosure S φ → CleanClosure S (qs.eval (V i v) φ)) →
    Unconstrained qs S (x.active.qubits ++ ((List.range M).flatMap fun i => (A i).qubits)) →
    S b₀ →
    (∀ i < M, (A i).qubits.Disjoint x.active.qubits) →
    RegEncoding.toNat x.active b₀ = 0 → (∀ i < M, RegEncoding.toNat (A i) b₀ = 0) →
    ∀ o : ℕ, scLaw qs A U M b₀ o =
      MeasureClass.probMeas (qs := qs) x.active o (qs.eval (coherentWindows x U' M) (qs.ket b₀))

theorem cc_true (ψ : qs.State) : CleanClosure (fun _ : qs.Basis => True) ψ :=
  qs.state_induction _ CleanClosure.zero (fun _ _ h1 h2 => CleanClosure.add h1 h2)
    (fun a _ h => CleanClosure.smul a h) (fun b => CleanClosure.ket b trivial) ψ

/-- The subspace form implies the global form (`S = True`). -/
theorem scWindowEqIQFT_of_on [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (h : SCWindowEqIQFTOn qs) : SCWindowEqIQFT qs := by
  intro M A X U U' V x b₀ hL hw hX hU hU' hV hdisj hx0 hA0 o
  exact h M A X U U' V x b₀ (fun _ => True) hL hw hX (fun i hi φ _ => hU i hi φ)
    (fun i hi φ _ => hU' i hi φ) hV (fun _ _ _ φ _ => cc_true qs _) (fun _ _ _ _ => trivial) trivial
    hdisj hx0 hA0 o

end On

/-! ## VE-P3 target: the composition from the concrete W1 objects -/

section Compose

variable {η : ℝ}
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- The address register and the window Gate of window `j` of a list of windows (defaults past the end). -/
def addrOf {η : ℝ} {B : ChainBase η} (l : List (Win B)) (j : ℕ) : Reg :=
  if h : j < l.length then (l.get ⟨j, h⟩).A else Reg.empty

def gateOf {η : ℝ} {B : ChainBase η} (l : List (Win B)) (j : ℕ) : Gate :=
  if h : j < l.length then (l.get ⟨j, h⟩).setup.WG else Gate.id

/-- **The coherent distance, most-significant window first (engineering, stated).** The coherent run of the
window Gates of `wm` (applied in list order, window `0` first) from `b1`, followed by the IQFT, is within
`M · stepErr 1600 η` of ForShor's ideal order finding from `b0`. (`W1CoherentDist` is the same bound for the chain
in least-significant-first order; the two differ by the order of non-commuting approximate windows, so neither
implies the other directly.) -/
def W1CoherentDistMSB (B : ChainBase η) (wm : List (Win B)) (inst : ShorOrderFindingInstance) (x : ExtReg)
    (b0 b1 : qs.Basis) : Prop :=
  ‖qs.eval (coherentWindows x (gateOf wm) wm.length) (qs.ket b1) -
      qs.eval (orderFindingIdeal (qs := qs) inst.a inst.N x B.env.data) (qs.ket b0)‖ ≤
    wm.length * stepErr 1600 η

/-- **VE-P3 target (corrected `W1FamilyE`).** A base `B` and two chains over it with the same number of
windows, the same widths and the same constants, window `0` first = the most significant exponent bits:
- `wm`, coherent, whose addresses are the slices of `x`, `wm[i][t] = x[L − P_i − w_i + t]`;
- `ws`, semiclassical, whose addresses are pool registers disjoint from `x`.

`b0` is the coherent input of ForShor's ideal order finding, and `b1 = initY1 b0` is the windows' input (data
`= 1`, valid for the chain, pools zero).

Given N3, `SCWindowEqIQFTOn` and `W1CoherentDistMSB`, there is a W1 run record with
`Ewin = 2 · M · stepErr 1600 η` whose physical law is the semiclassical record law of the W1 window Gates
`Setup.WG` on the pools. -/
def W1FamilyE2 (B : ChainBase η) (wm ws : List (Win B)) (inst : ShorOrderFindingInstance) (x : ExtReg)
    (b0 b1 : qs.Basis) : Prop :=
  IdealLawAnyLength qs → SCWindowEqIQFTOn qs → W1CoherentDistMSB qs B wm inst x b0 b1 →
    ws.length = wm.length →
    (∀ j (hj : j < ws.length) (hj' : j < wm.length),
      (ws.get ⟨j, hj⟩).A.width = (wm.get ⟨j, hj'⟩).A.width ∧ (ws.get ⟨j, hj⟩).k = (wm.get ⟨j, hj'⟩).k) →
    regSize x.active = windowOffset (addrOf wm) wm.length →
    (∀ i < wm.length, ∀ t < (addrOf wm i).width,
      Lookup.qAt (addrOf wm i) t =
        Lookup.qAt x.active (windowOffset (addrOf wm) wm.length - windowOffset (addrOf wm) i -
          (addrOf wm i).width + t)) →
    (∀ w ∈ ws, w.A.qubits.Disjoint x.active.qubits) →
    qs.eval (initY1 B.env.data.active) (qs.ket b0) = qs.ket b1 →
    BasicSettingAnyM inst.a (ord inst.a inst.N inst.coprime) inst.N (regSize x.active)
      (regSize B.env.data.active) →
    IdealOrderFindingInput qs x B.env.data b0 →
    B.Valid qs [] b1 → (∀ w ∈ ws, RegEncoding.toNat w.A b1 = 0) →
    ∃ H : W1RunHyps qs x.active (ASize x.active) (ord inst.a inst.N inst.coprime)
        (2 * (wm.length * stepErr 1600 η)),
      ∀ o, H.pPhys o = scLaw qs (addrOf ws) (gateOf ws) ws.length b1 o

end Compose

end Shor.W1

/-- info: 'Shor.W1.scWindowEqIQFT_of_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.scWindowEqIQFT_of_on
