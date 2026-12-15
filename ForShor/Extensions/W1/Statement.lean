/-
Provenance (W1 E-D5 readout, E-D6 claims). New. `W1RunHyps` and `w1_run` mirror the shape of F0's `FamilyEHyps` and
`familyE_run` (`W1/F0.lean`, port of the Benchmark repository's `lean/sc23/KMYSuccess/F0.lean`) with W1-specific
fields (HG7 R4-b): no field is named after IntegerFactorization's error terms.
-/
import ForShor.Extensions.W1.Chain
import ForShor.Extensions.W1.F0
import ForShor.ShorVerification.Implementation.Readout.Statement

/-!
# W1: the windowed semiclassical readout (E-D5) and the claims (E-D6)

**What W1 is.** The stepping-stone circuit "windowed ForShor Algorithm 1 on variant (e)'s schedule with the joint
`A1 | A5` lookup" (`W1/Setup.lean`). It is not IntegerFactorization's variant (e); every statement here is about
W1 with ForShor's constants (`stepErr 1600 η` per window, factor-2 transfer).

## Proved here (from the ported modules)

* `windowExact_holds` (= `Setup.block_agree`), `windowBound_holds` (= `Setup.window_bound`),
  `chainBound_holds` (= `ChainSetup.chain_bound`), `chainModExp_holds` (= `ChainSetup.chain_modExp_bound`).
* `event_bound_of_dist`: a norm distance `ε` between unit states moves every outcome event by at most `2ε`
  (ForShor's `probMeas_weighted_dist` at indicator weights).
* `w1_run`: one W1 run with Ekerå's post-processing succeeds with probability at least
  `ekeraThm3Bound − Ewin`, under `EkeraThm3` and the record `W1RunHyps`; `w1RunHyps_of_dist` builds the record's
  event field from a norm distance and the ideal law.

## Stated only (`Prop`), for sketch-first packages

* `SCWindowEqIQFT` (**VE-P1**, HG7 R6): the windowed semiclassical readout of ANY address-block-diagonal gates has
  the outcome law of the coherent circuit (Hadamards, the same blocks on a coherent exponent register, IQFT).
  Its distance form `scDist` is proved here from `event_bound_of_dist`.
* `IdealLawAnyLength` (**N3**, VE-P2) and `CFAnyLength` (**N3b**, HG7 R2): ForShor's ideal outcome law, and its
  continued-fraction success bound, at any exponent length `m` with `N² < 2^m` (ForShor pins `2^m ≤ 2N²`, i.e.
  `m = 4095` at the 2048-bit fixture, while variant (e)'s chain has `4096` bits).
* `LoweredWindowEq` (T6, engineering, not yet proved): the lowered window `Wlow` equals `W` on reserve-clean
  valid states.
* `W1CoherentDist` (engineering, not yet proved): W1's coherent order-finding state is within `M · stepErr 1600 η`
  of ForShor's ideal order-finding state.
* `W1FamilyE` (**VE-P3**): the composition: a W1 chain, its semiclassical readout, N3 and `SCWindowEqIQFT` give
  `W1RunHyps` with `Ewin = 2 · M · stepErr 1600 η`.

**The windows are not `Gate`s.** W1's U1/U5 are `LowGate`s (`PTP.ptpU`) and the window is a linear map
(`Setup.W`), while `MGate.unitary` takes a `Gate`. `windowReadout` is therefore stated for `Gate` windows, and
`W1FamilyE` asks for `Gate` windows `Ug` that agree with `Setup.W` on the valid span (a `Gate` realisation of the
uncontrolled PTP, e.g. as `n` controlled `CSignedPhaseProd`s on the table bits, is an engineering item); the
alternative is a `LowGate` arm of `MGate`, which is the MGate extension of the report, not code.
-/

open Shor Shor.PTP
open Shor.W1.Frame Shor.W1.Step Shor.W1.Setup Shor.W1.Chain Shor.W1.F0

namespace Shor.W1

/-! ## E-D5: the windowed semiclassical readout -/

/-- The bit-sequential readout of one window register `A` whose first record slot is `P`: for `j = 0, …, n-1` the
qubit `A[|A| - 1 - j]` (most significant first) gets the feed-forward phase of slot `P + j`, a Hadamard, and is
measured and reset. -/
def windowBits (A : Reg) (P : ℕ) : ℕ → MGate
  | 0 => .unitary Gate.id
  | j + 1 =>
      let q := Lookup.qAt A (A.width - 1 - j)
      .seq (windowBits A P j) (.seq (.ffPhase q (P + j)) (.seq (.unitary (Gate.H q)) (.measureReset q)))

/-- One window round: Hadamards on the window register, the window gate, then its bit-sequential readout. -/
def windowRound (A : Reg) (U : Gate) (P : ℕ) : MGate :=
  .seq (.unitary (H_reg A)) (.seq (.unitary U) (windowBits A P A.width))

/-- The first record slot of window `i`: the widths of the windows before it. -/
def windowOffset (A : ℕ → Reg) (i : ℕ) : ℕ := ∑ i' ∈ Finset.range i, (A i').width

/-- **E-D5. The windowed semiclassical readout** of `M` windows, window `0` first (most significant exponent bits
first); window `i` uses register `A i` (a recycled pool may give every window the same register) and gate `U i`. -/
def windowReadout (A : ℕ → Reg) (U : ℕ → Gate) : ℕ → MGate
  | 0 => .unitary Gate.id
  | i + 1 => .seq (windowReadout A U i) (windowRound (A i) (U i) (windowOffset A i))

section Claims

variable (qs : QSemantics) [RegEncoding qs.Basis]

/-- `U` is block diagonal in the register `R` with blocks `V v`: `U = Σ_v V v · P_R(v)`. -/
def BlockDiag [GateSemanticsCore qs] [MeasureClass qs] (R : Reg) (U : Gate) (V : ℕ → Gate) : Prop :=
  ∀ φ : qs.State, qs.eval U φ =
    ∑ v ∈ Finset.range (2 ^ R.width), qs.eval (V v) (MeasureClass.measProj (qs := qs) R v φ)

/-- `V` acts away from every qubit of `S`: it commutes with that qubit's Born projectors, `X` and `H`. -/
def ActsOff [GateSemanticsCore qs] [MeasureClass qs] (V : Gate) (S : List ℕ) : Prop :=
  ∀ q ∈ S, ∀ φ : qs.State,
    (∀ o, MeasureClass.measProj (qs := qs) (qubitReg q) o (qs.eval V φ) =
      qs.eval V (MeasureClass.measProj (qs := qs) (qubitReg q) o φ)) ∧
    qs.eval (Gate.X q) (qs.eval V φ) = qs.eval V (qs.eval (Gate.X q) φ) ∧
    qs.eval (Gate.H q) (qs.eval V φ) = qs.eval V (qs.eval (Gate.H q) φ)

/-- The coherent counterpart of `windowReadout`: Hadamards on the exponent register `x`, the window gates `U' i`
in order, the IQFT on `x`. -/
def coherentWindows (x : ExtReg) (U' : ℕ → Gate) (M : ℕ) : Gate :=
  H_reg x.active ;; Lookup.seqList ((List.range M).map U') ;; IQFT x

/-- The semiclassical record law of `windowReadout`: the probability that the record has length `L = P_M` and
reads `o` (little-endian). -/
noncomputable def scLaw [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs] (A : ℕ → Reg)
    (U : ℕ → Gate) (M : ℕ) (b₀ : qs.Basis) (o : ℕ) : ℝ :=
  ∑' r : Record, if r.length = windowOffset A M ∧ readoutOfRecord r = o then
    recordProb ((windowReadout A U M).eval (MState.init (qs.ket b₀))) r else 0

/-- **VE-P1 target (HG7 R6): window deferred measurement for address-block-diagonal gates.**
Windows `i < M` of widths `w_i`, record offsets `P_i = windowOffset A i`, `L = P_M`. In the semiclassical run
window `i` acts by `U i`, block diagonal in its pool register `A i` with blocks `V i v`; in the coherent run by
`U' i`, block diagonal with the SAME blocks in the slice `X i` of a coherent exponent register `x`, where
`X i[t] = x[L − P_i − w_i + t]` (window `0` holds the most significant bits). The blocks act away from the pools
and from `x`; pools and `x` are disjoint and start at zero. Then for every outcome `o` the semiclassical record law
(records of length `L` read little-endian, `readoutOfRecord`) equals the coherent law of `x`.
For `U i = U' i` ideal multipliers and `w_i = 1` this is ForShor's `semiclassical_eq_iqft`. -/
def SCWindowEqIQFT [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] : Prop :=
  ∀ (M : ℕ) (A X : ℕ → Reg) (U U' : ℕ → Gate) (V : ℕ → ℕ → Gate) (x : ExtReg) (b₀ : qs.Basis),
    regSize x.active = windowOffset A M →
    (∀ i < M, (X i).width = (A i).width) →
    (∀ i < M, ∀ t < (A i).width,
      Lookup.qAt (X i) t = Lookup.qAt x.active (windowOffset A M - windowOffset A i - (A i).width + t)) →
    (∀ i < M, BlockDiag qs (A i) (U i) (V i)) →
    (∀ i < M, BlockDiag qs (X i) (U' i) (V i)) →
    (∀ i < M, ∀ v, ActsOff qs (V i v) (x.active.qubits ++ ((List.range M).flatMap fun i => (A i).qubits))) →
    (∀ i < M, (A i).qubits.Disjoint x.active.qubits) →
    RegEncoding.toNat x.active b₀ = 0 → (∀ i < M, RegEncoding.toNat (A i) b₀ = 0) →
    ∀ o : ℕ, scLaw qs A U M b₀ o =
      MeasureClass.probMeas (qs := qs) x.active o (qs.eval (coherentWindows x U' M) (qs.ket b₀))

/-- The relaxed `BasicSetting`: ForShor's, without the upper bound `2^m ≤ 2N²`. -/
def BasicSettingAnyM (a r N m n : ℕ) : Prop :=
  0 < a ∧ a < N ∧ Order a N r ∧ N ^ 2 < 2 ^ m ∧ N < 2 ^ n ∧ 2 ^ n ≤ 2 * N

/-- **N3 (VE-P2): ForShor's ideal outcome law at any exponent length** with `N² < 2^m`
(`measProbAfter_orderFindingIdeal_eq_paper_formula` without `2^m ≤ 2N²`). -/
def IdealLawAnyLength [GateSemanticsFacts qs] [MeasureClass qs] : Prop :=
  ∀ (inst : ShorOrderFindingInstance) (x y : ExtReg) (b0 : qs.Basis),
    BasicSettingAnyM inst.a (ord inst.a inst.N inst.coprime) inst.N (regSize x.active) (regSize y.active) →
    IdealOrderFindingInput qs x y b0 →
    ∀ o : Fin (ASize x.active),
      MeasureClass.probMeas (qs := qs) x.active o.1
          (qs.eval (orderFindingIdeal (qs := qs) inst.a inst.N x y) (qs.ket b0)) =
        shorPaperOutcomeProb (ASize x.active) (ord inst.a inst.N inst.coprime) o.1

/-- **N3b (HG7 R2): ForShor's continued-fraction success bound at any exponent length** with `N² < 2^m`
(`ShorCorrect` with `regSize x = log₂(2N²)` replaced by `N² < 2^|x|`). -/
def CFAnyLength [GateSemanticsFacts qs] [MeasureClass qs] : Prop :=
  ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
  ∀ (inst : ShorOrderFindingInstance) (x y : ExtReg) (b0 : qs.Basis),
    inst.N ^ 2 < 2 ^ regSize x.active → regSize y.active = Nat.log2 (2 * inst.N) →
    IdealOrderFindingInput qs x y b0 →
    probability_of_success (qs := qs) (T := T)
        (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
        (x := x.active) (r := ord inst.a inst.N inst.coprime) (Q := ASize x.active)
        (evalC := qs.eval) (C := orderFindingIdeal (qs := qs) inst.a inst.N x y) (ψ := qs.ket b0)
      ≥ κ / Real.log ((Nat.log2 inst.N : ℝ) + 1)

end Claims

/-! ## E-D6: the proved claims -/

section Proved

variable {η : ℝ}
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- **WindowExact.** On every address block, the W1 window is ForShor's `CmodMulInPlaceCore`. -/
def WindowExact (s : Setup η) : Prop :=
  ∀ (v : ℕ) (ψ : qs.State), CleanClosure (s.Sec v 0) ψ → s.W qs ψ = qs.eval (s.cfg v).approxGate ψ

/-- **WindowBound.** -/
def WindowBound (s : Setup η) : Prop :=
  ∀ ψ : qs.State, ψ ∈ Submodule.span ℂ {φ | ∃ b, s.Valid qs b ∧ φ = qs.ket b} →
    ‖s.W qs ψ - qs.eval s.idealWindow ψ‖ ≤ stepErr 1600 η * ‖ψ‖

/-- **ChainBound.** -/
def ChainBound (c : ChainSetup η) : Prop :=
  ∀ ψ : qs.State, ψ ∈ Submodule.span ℂ {φ | ∃ b, c.base.Valid qs [] b ∧ φ = qs.ket b} →
    ‖c.Wchain qs ψ - qs.eval c.Ichain ψ‖ ≤ c.M * stepErr 1600 η * ‖ψ‖

theorem windowExact_holds (s : Setup η) : WindowExact qs s := fun v _ h => s.block_agree v h

theorem windowBound_holds (s : Setup η) : WindowBound qs s := fun _ h => s.window_bound h

theorem chainBound_holds (c : ChainSetup η) : ChainBound qs c := fun _ h => c.chain_bound h

/-- The chain against ForShor's exact modular exponentiation (`ChainSetup.chain_modExp_bound`). -/
theorem chainModExp_holds (c : ChainSetup η) (a : ℕ) (x : Reg)
    (hx : c.windows.flatMap (fun w => w.A.qubits) = x.qubits) (hk : ConstsFrom a 0 c.windows)
    {ψ : qs.State} (hψ : ψ ∈ Submodule.span ℂ {φ | ∃ b, c.base.Valid qs [] b ∧ φ = qs.ket b}) :
    ‖c.Wchain qs ψ - qs.eval (modExpIdeal' qs a c.base.env.N x c.base.env.data.active) ψ‖ ≤
      c.M * stepErr 1600 η * ‖ψ‖ :=
  c.chain_modExp_bound a x hx hk hψ

/-- **W1CoherentDist (engineering, stated).** W1's coherent order finding (`H_reg x`, `initY1 y`, the W1 chain,
`IQFT x`) is within `M · stepErr 1600 η` of ForShor's ideal order finding, for windows tiling `x` with the
constants of base `a` and an input with the chain's joint word and lookup ancillas zero. -/
def W1CoherentDist (c : ChainSetup η) (inst : ShorOrderFindingInstance) (x : ExtReg)
    (b0 : qs.Basis) : Prop :=
  c.windows.flatMap (fun w => w.A.qubits) = x.active.qubits → ConstsFrom inst.a 0 c.windows →
    inst.N = c.base.env.N →
    ‖qs.eval (IQFT x) (c.Wchain qs (qs.eval (initY1 c.base.env.data.active) (qs.eval (H_reg x.active)
        (qs.ket b0)))) -
      qs.eval (orderFindingIdeal (qs := qs) inst.a inst.N x c.base.env.data) (qs.ket b0)‖ ≤
      c.M * stepErr 1600 η

/-- The lowering workspace conditions of the non-PTP pieces of a W1 window under the ancilla-free lowerer. -/
structure LowWS (s : Setup η) : Prop where
  hLKJ : (PhaseProductLowerer.ofPolicyShaved s.P).GateWorkspaceOK s.LKJ
  hGH : (PhaseProductLowerer.ofPolicyShaved s.P).GateWorkspaceOK s.GH
  hGQ1 : (PhaseProductLowerer.ofPolicyShaved s.P).GateWorkspaceOK s.GQ1
  hG2 : (PhaseProductLowerer.ofPolicyShaved s.P).GateWorkspaceOK s.G2
  hG3 : (PhaseProductLowerer.ofPolicyShaved s.P).GateWorkspaceOK s.G3
  hG4 : (PhaseProductLowerer.ofPolicyShaved s.P).GateWorkspaceOK s.G4
  hGQ5 : (PhaseProductLowerer.ofPolicyShaved s.P).GateWorkspaceOK s.GQ5
  hGHa : (PhaseProductLowerer.ofPolicyShaved s.P).GateWorkspaceOK (Gate.adj s.GH)

/-- **The lowered W1 window** (`LowGate`): every non-PTP piece lowered by ForShor's compiler over the ancilla-free
lowerer `ofPolicyShaved s.P`, the two PTPs as `PTP.ptpU`. -/
noncomputable def Wlow (s : Setup η) (h : LowWS s) : LowGate :=
  let L := PhaseProductLowerer.ofPolicyShaved s.P
  L.lowerGate s.LKJ h.hLKJ ;; L.lowerGate s.GH h.hGH ;;
    PTP.ptpU s.Pt s.P s.φ s.L1 s.env.data.active s.env.work.active ;;
    L.lowerGate s.GQ1 h.hGQ1 ;; L.lowerGate s.G2 h.hG2 ;; L.lowerGate s.G3 h.hG3 ;;
    L.lowerGate s.G4 h.hG4 ;; L.lowerGate s.GQ5 h.hGQ5 ;;
    PTP.ptpU s.Pt s.P (-s.φ) (s.env.data.grow 1).active s.L5 s.env.work.active ;;
    L.lowerGate (Gate.adj s.GH) h.hGHa ;; L.lowerGate s.LKJ h.hLKJ

/-- **T6 (stated; HG7 R5: to be ported against ForShor's L-generic readiness modules
`Lowerer/Shor/Readiness/{Primitives,IQFT,Step2,Step5,Sequencing}`, not QW's `LoweredAlg1*`/`BalancedCopy`).**
On the span of the valid kets whose data, work and scratch reserves are entirely zero, the lowered W1 window equals
the W1 window. -/
def LoweredWindowEq (s : Setup η) : Prop :=
  ∀ (h : LowWS s) (ψ : qs.State),
    ψ ∈ Submodule.span ℂ {φ | ∃ b, (s.Valid qs b ∧ s.env.data.FreshFor s.env.data.capacity b ∧
      s.env.work.FreshFor s.env.work.capacity b ∧ s.env.scratch.FreshFor s.env.scratch.capacity b) ∧
      φ = qs.ket b} →
    LowerGateClass.evalL (qs := qs) (Wlow s h) ψ = s.W qs ψ

end Proved

/-! ## The W1 run record (HG7 R4-b) and the run theorem -/

section Run

variable {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]

/-- A norm distance `ε` between unit states moves every outcome event by at most `2ε`. -/
theorem event_bound_of_dist (x : Reg) (Q : ℕ) (ψ φ : qs.State) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {ε : ℝ}
    (h : ‖ψ - φ‖ ≤ ε) (S : Finset (Fin Q)) :
    |∑ o ∈ S, MeasureClass.probMeas (qs := qs) x o.1 ψ - ∑ o ∈ S, MeasureClass.probMeas (qs := qs) x o.1 φ|
      ≤ 2 * ε := by
  classical
  have hmain := probMeas_weighted_dist (qs := qs) x Q (fun o => if o ∈ S then 1 else 0) ψ φ
    (fun o => by split_ifs <;> norm_num) hψ hφ
  simp only [ite_mul, one_mul, zero_mul] at hmain
  rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter] at hmain
  linarith

variable (qs) in
/-- **The record of one W1 run** (W1-specific; replaces F0's IF-named `FamilyEHyps` fields). `ψW1` is the
coherent output of the W1 order-finding circuit (exact rotations: W1 has no synthesized words in the Lean model);
`H_W1` bounds the event mass of its exponent-register law against Shor's ideal law by `Ewin` (for W1 with
ForShor's constants, `Ewin = 2 · M · stepErr 1600 η`, `w1RunHyps_of_dist`); `H_sc` says the physical
(semiclassical) record law is the coherent law (from `SCWindowEqIQFT`). -/
structure W1RunHyps (x : Reg) (Q r : ℕ) (Ewin : ℝ) where
  pPhys : ℕ → ℝ
  ψW1 : qs.State
  unit_W1 : ‖ψW1‖ = 1
  H_W1 : ∀ S : Finset (Fin Q),
    |∑ o ∈ S, MeasureClass.probMeas (qs := qs) x o.1 ψW1 - ∑ o ∈ S, shorPaperOutcomeProb Q r o.1| ≤ Ewin
  H_sc : ∀ o, o < Q → pPhys o = MeasureClass.probMeas (qs := qs) x o ψW1

/-- **One W1 run (proved, conditional on `EkeraThm3` and the record).**
`p_run ≥ ekeraThm3Bound − Ewin`. -/
theorem w1_run (x : Reg) (Q m ℓ B : ℕ) (c : ℝ) (r : ℕ)
    (post : ℕ → ℕ → ℕ → ℝ → ℕ → ℕ) (H_Thm3 : EkeraThm3 r post)
    (hQ : Q = 2 ^ (m + ℓ)) (hm0 : 0 < m) (hℓ0 : 0 < ℓ)
    (H_Carm : r < 2 ^ m) (hr2 : r ^ 2 < 2 ^ (m + ℓ)) (hB : 1 ≤ B)
    (hBmax : (2 * B + 1) * r < 2 ^ (m + ℓ)) (hc : 1 ≤ c) {Ewin : ℝ}
    (H : W1RunHyps qs x Q r Ewin) :
    weightedSuccess Q (hitWeight (post m ℓ B c) r) H.pPhys ≥ ekeraThm3Bound m ℓ B c r - Ewin := by
  have hThm3 := H_Thm3 Q m ℓ B c hQ hm0 hℓ0 H_Carm hr2 hB hBmax hc
  rw [weightedSuccess_congr _ _ H.pPhys (fun o => MeasureClass.probMeas (qs := qs) x o H.ψW1) H.H_sc]
  have hev := H.H_W1 (Finset.univ.filter (fun o : Fin Q => post m ℓ B c o.1 = r))
  have e1 : weightedSuccess Q (hitWeight (post m ℓ B c) r)
      (fun o => MeasureClass.probMeas (qs := qs) x o H.ψW1)
      = ∑ o ∈ Finset.univ.filter (fun o : Fin Q => post m ℓ B c o.1 = r),
          MeasureClass.probMeas (qs := qs) x o.1 H.ψW1 :=
    weightedSuccess_hit_eq_event Q _ r _
  have e2 : weightedSuccess Q (hitWeight (post m ℓ B c) r) (fun o => shorPaperOutcomeProb Q r o)
      = ∑ o ∈ Finset.univ.filter (fun o : Fin Q => post m ℓ B c o.1 = r), shorPaperOutcomeProb Q r o.1 :=
    weightedSuccess_hit_eq_event Q _ r _
  have hlow := (abs_le.mp hev).1
  linarith

/-- **The event field from a norm distance.** If the coherent W1 state is within `ε` of a unit state whose
exponent-register law is Shor's ideal law (N3), the event field holds with `Ewin = 2ε`. -/
theorem w1RunHyps_of_dist (x : Reg) (Q r : ℕ) (ψW1 ψid : qs.State) (hW : ‖ψW1‖ = 1) (hid : ‖ψid‖ = 1)
    {ε : ℝ} (hdist : ‖ψW1 - ψid‖ ≤ ε)
    (hlaw : ∀ o : Fin Q, MeasureClass.probMeas (qs := qs) x o.1 ψid = shorPaperOutcomeProb Q r o.1)
    (S : Finset (Fin Q)) :
    |∑ o ∈ S, MeasureClass.probMeas (qs := qs) x o.1 ψW1 - ∑ o ∈ S, shorPaperOutcomeProb Q r o.1| ≤ 2 * ε := by
  have h := event_bound_of_dist x Q ψW1 ψid hW hid hdist S
  have e : ∑ o ∈ S, MeasureClass.probMeas (qs := qs) x o.1 ψid = ∑ o ∈ S, shorPaperOutcomeProb Q r o.1 :=
    Finset.sum_congr rfl (fun o _ => hlaw o)
  rwa [e] at h

/-- **SCDist (the distance form of VE-P1, proved).** If the semiclassical laws of two window families are the
coherent laws of two unit states within `ε` (each an instance of `SCWindowEqIQFT`), the laws differ by at most `2ε`
on every set of outcomes. -/
theorem scDist [GateSemanticsCore qs] [LowerGateClass qs] (A : ℕ → Reg) (U Ui : ℕ → Gate) (M : ℕ)
    (b₀ : qs.Basis) (x : Reg) (Q : ℕ) (ψ ψi : qs.State) (hψ : ‖ψ‖ = 1) (hψi : ‖ψi‖ = 1) {ε : ℝ}
    (hdist : ‖ψ - ψi‖ ≤ ε)
    (h1 : ∀ o, scLaw qs A U M b₀ o = MeasureClass.probMeas (qs := qs) x o ψ)
    (h2 : ∀ o, scLaw qs A Ui M b₀ o = MeasureClass.probMeas (qs := qs) x o ψi) (S : Finset (Fin Q)) :
    |∑ o ∈ S, scLaw qs A U M b₀ o.1 - ∑ o ∈ S, scLaw qs A Ui M b₀ o.1| ≤ 2 * ε := by
  simp only [h1, h2]
  exact event_bound_of_dist x Q ψ ψi hψ hψi hdist S

end Run

/-! ## VE-P3: the composition target -/

section Compose

variable {η : ℝ}
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- **W1FamilyE (VE-P3 target).** For a W1 chain whose windows tile the exponent register `x` with the constants of
the instance's base, `Gate` windows `Ug` agreeing with the W1 windows on their valid spans, and a semiclassical
run of those gates on the pool registers `Apool`: N3, `SCWindowEqIQFT` and `W1CoherentDist` give a W1 run record
with `Ewin = 2 · M · stepErr 1600 η` whose `pPhys` is the semiclassical record law. -/
def W1FamilyE (c : ChainSetup η) (inst : ShorOrderFindingInstance) (x : ExtReg) (b0 : qs.Basis)
    (Apool : ℕ → Reg) (Ug : ℕ → Gate) : Prop :=
  IdealLawAnyLength qs → SCWindowEqIQFT qs → W1CoherentDist qs c inst x b0 →
    (∀ (j : ℕ) (hj : j < c.M) (ψ : qs.State),
      ψ ∈ Submodule.span ℂ {φ | ∃ b, (c.window ⟨j, hj⟩).Valid qs b ∧ φ = qs.ket b} →
      qs.eval (Ug j) ψ = (c.window ⟨j, hj⟩).W qs ψ) →
    ∃ H : W1RunHyps qs x.active (ASize x.active) (ord inst.a inst.N inst.coprime)
        (2 * (c.M * stepErr 1600 η)),
      ∀ o, H.pPhys o = scLaw qs Apool Ug c.M b0 o

end Compose

end Shor.W1

/-! ## Axioms (pinned) -/

/-- info: 'Shor.W1.w1_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.w1_run

/-- info: 'Shor.W1.w1RunHyps_of_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.w1RunHyps_of_dist

/-- info: 'Shor.W1.scDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.scDist

/-- info: 'Shor.W1.chainModExp_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.W1.chainModExp_holds
