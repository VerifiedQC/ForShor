import Hybrid.CoreFrame
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Balanced

/-!
# A balanced-aware policy middle and policy roots (components)

ForShor's measured route runs `--balanced`: exact widths **and** the balanced-split pass
`PhaseProductLowerer.Balanced.balance Lw defaultRule` before `Lw.lowerGate` (`Readout/Lowering.lean:108-110`,
`Policy.lowerMBalanced`). This file gives the hybrid the same pass at the component level.

## What the pass does to one phase-product site (ForShor `47835ca`)

`Implementation/Reference/Balanced/Statement.lean`:

* `PhaseProductLowerer.Balanced.balance Lw R` (`:196-201`) replaces every `SignedPhaseProd φ x z` by `siteGate Lw R .none φ x z`
  and every `CSignedPhaseProd q φ x z` by `siteGate Lw R (.ctrl q) φ x z`; every other gate,
  in particular `QFT r`, `CmpGeConst`, `CSubConst`, is left as it is ("QFTs are left alone",
  `:193-195`: the QFT twiddles are lowered inside `Policy.lowerQFT`).
* `siteGate` (`:182-191`): on unequal widths it asks the rule for a plan for the wider operand
  (`R.plan L s`) and runs `splitGate` iff the decidable guard `fitsB` (`:169-178`, the operands'
  **existing** spare capacities hold every block's extension bits plus
  `Lw.need t t`) passes; otherwise, and on equal widths, the site is unchanged.
* `splitGate` (`:133-136`): the low block of `w` bits is zero-extended to `t`, the narrow operand
  sign-extended to `t`, one product at `t × t`, both undone (`lowGate`, `:116-121`); the rest
  recursively at angle `φ · 2^w`; the last block is `topGate` (`:124-129`, sign-extend both to
  `t`). `φ·x·z = Σ_b (φ·2^{off_b})·x_b·z`.
* `defaultRule = ⟨defaultPlan⟩` (`:98-108`): `none` if `s < 2 ∨ L ≤ s`; **pad** (`⟨[], L⟩`, one
  `topGate` at `L × L`) if `2L ≤ 3s`; otherwise `B = ⌈L/s⌉` blocks, `B-1` lower blocks of width
  `s-1`, all at `t = max s top`.

Facts used here (all prebuilt in this package's ForShor closure, via `QubitCount/Statement.lean`
and `Readout/Proofs/LowerPeak.lean`):

* correctness: `Balanced.PhaseProductLowerer.lowerGate_balance_correctness` (`Proofs/Correctness.lean:409`):
  `Lw.lowerGate (PhaseProductLowerer.Balanced.balance Lw R G) (balance_ok …)` implements `G` under `G`'s own static
  (`GateWorkspaceOK`) and dynamic (`GateWorkspaceCleanState`) preconditions, **no extra premise**;
  workspace: `balance_ok` (`:170`); one site: `siteGate_correct` (`:325`), `splitGate_ket`
  (`Proofs/Semantics.lean:378`);
* split taken: `siteGateU_eq`, `balanceU_eq` (`Proofs/Fits.lean:21,33`),
  `defaultRuleFits`/`siteFits_of_siteNeed` (`Main.lean:40`, `Fits.lean:236`);
* peak: `QubitCount.SFact.site` (`QubitCount/Proofs/Balanced.lean:228`, the site peaks
  `sitePeakL F R wx cx wz cz`, `Proofs/Budgets.lean:127`), `balance_walk` (`:258`), with
  `lower_walk` (`QubitCount/Proofs/Lowering.lean:370`); the order-finding peak
  `orderFindingPeakFormulaBalancedRec` (`:304`).

## Which hybrid sites ForShor would balance

ForShor's modular multiplication (`ModularExponentiation/Statement.lean:212-266`) has exactly four
phase-product sites, the ones `balanceDoc` retargets (`Emit/Balanced/Templates.lean:122-131`):
Step 1 `CPhaseProdUsing data × work` (`:216`), Step 2 `PhaseProdUsing work × dataCarry` (`:224`),
Step 4 `PhaseProdUsing work × scratch` inside `fastConstMulInto` (`:175`), Step 5
`CPhaseProdUsing dataCarry × work` (`:244`). Step 3 is `CmpGeConst ;; CSubConst` (`:228-230`): no
phase-product site, left alone by `balance`. The QFTs are left alone.

Hybrid counterparts:

* Roots R1 / R2 / R5 (`PolicyPhases.load/subtract/unload`, `integration/PolicyHybridCore.lean:10-15`)
  are literally ForShor's Step 1/2/5 macros lowered by `PhaseProductLowerer.lowerGate` (`PolicyRoot.circuit`).
  **Balanced**: `PolicyRoot.balancedCircuit R` below is ForShor's `lowerMBalanced` unitary on the
  same macro.
* Step-4 products (`splitTransferWithHigh`: `middle lowWork accum` twice and `middle high accum`,
  `Hybrid/SplitTransfer.lean:160-224`) play the role of ForShor's Step-4 site (multiply into the
  Fourier accumulator). **Balanced** (`balancedPolicyMiddle`).
* Step 3 `P3 = middle (qubitReg flag) dataCarry` (`Hybrid/ScaledFourier.lean:247-249` via
  `Step3.step3`): ForShor has no counterpart site. **Recommended unbalanced**: besides having no
  counterpart, the default rule is pathological there (`defaultPlan_P3_2048`: at `2 × 2050` it
  asks for 1025 products at `1026 × 1026` instead of one `2 × 2050` product).
* CT middles (`scaledCT middle a r`, every `leftReg r × rightReg r`): ForShor's QFT twiddles,
  **untouched**. They must stay on `policyMiddle`: their widths differ by at most one bit, so the
  default rule would *pad* them (`defaultPlan_pad`), changing the transform lemma 10 identifies
  with `lowerQFTPlan` (`Hybrid/PolicyQFT.lean:104`).

So the core needs two middles: `policyMiddle Lw pl` for CT nodes (and P3) and
`balancedPolicyMiddle Lw R pl` for the Step-4 products; see the plan at the end.

## What is proved here

* `PolicyRoot.balancedCircuit R r` and `balancedPolicyMiddle Lw R pl` (`.id` off `PoolFit`, as
  `policyMiddle`).
* Exactness on the pool code: `PolicyRoot.balancedCircuit_eval` (the macro),
  `balancedCircuit_codeEq` (**equal to the unbalanced root on every code inside the pool code**, so
  every eval theorem stated with `r.circuit` on such a code transfers), `balancedCircuit_ket`,
  `balancedPolicyMiddle_exact` (`MiddleExactFit … (PoolFit Lw pl)`, the same law as
  `policyMiddle_exact`).
* Pools preserved: `balancedCircuit_preserves`, `balancedCircuit_adj_preserves`,
  `balancedPolicyMiddle_preserves`.
* Footprint: `balancedCircuit_ownedFoot`/`_footprint`, `balancedPolicyMiddle_ownedFootIn`
  (`MiddleOwnedFootIn pl.wires`, the frame-lemma input), `balancedPolicyMiddle_footprintIn`.
* Fit: **no new fit condition**: the balanced site is built and correct under `PoolFit` alone
  (width-only, lemma 14). `SplitFit Lw R pl x z` (width-only too: `Balanced.siteNeed` at the grown
  widths against `|pool| - 1`) is the condition under which, for `defaultRule`, ForShor's guard
  passes and the site *is* split exactly as `balanceU` splits it (`balancedCircuit_eq_balanceU`).
  Without it the pass falls back to the unsplit product; with equal widths it is the unbalanced
  root (`balancedCircuit_eq_circuit_of_width`).
* Peak: `PolicyRoot.balancedCircuit_fact`, `balancedPolicyMiddle_fact`: `WalkFact` term
  `2 + sitePeakL F R (|x|+1) (|pl.X|-1) (|z|+1) (|pl.Z|-1)`, ForShor's balanced site budget at
  the grown widths and the pool capacities (`modMulPhasePeaksWith`'s `2 + pp …` shape with
  `pp = sitePeakL F R`); it is `2 + F.peak.need …` when the widths agree
  (`sitePeak_of_width_eq`).

No premise is added beyond those of the unbalanced components (`Lw.policy.Admissible`, `PoolFit`, the
pool code, live operands / dead pools for the walk).

## Plan for the core-level theorem (with the per-family QFT choice)

The existing core theorems take ONE `Middle` that serves both the CT nodes and the direct
products. The cleanest generalisation is a site provider with two slots:

```
structure SiteProvider where
  ct   : Middle          -- every scaledCT node (C4a/C4b, Step 1/2/5 transforms, Step 3/4 CTs)
  site : Middle          -- direct products P3, P4a, P4b (high digit)
  roots : …              -- R1, R2, R5 as `LowGate`s with the PolicyRoot API
```

with the obligations every proof actually uses, stated once:
`MiddleExactFit Model.qs pl.code fit` and `Preserves` for both slots, `MiddleOwnedFootIn pl.wires`
and `MiddleFootprintIn pl.wires` for both slots, a `WalkFact` term function for each slot, and for
roots the `codeEq`/`preserves`/`adj_preserves`/`WalkFact` quadruple. `policyMiddle` gives both slots
(today's core is `⟨policyMiddle, policyMiddle, PolicyRoot.circuit⟩`); the balanced route is
`⟨policyMiddle, balancedPolicyMiddle Lw defaultRule, PolicyRoot.balancedCircuit defaultRule⟩`; the
QFT choice only changes `ct` (e.g. the approximate CT of `Hybrid/ApproxPolicyCT.lean`).

The Fourier constructions must take the two slots separately: `splitTransfer`,
`splitTransferRegion`, `splitTransferWithHigh`, `streamBody`, `streamedComparator`,
`scaledTranslation`, `Step3.step3` currently pass the same `middle` to `scaledCT` and to the direct
calls. A two-argument copy (`ct site`) with `… middle = …₂ middle middle` by `rfl` keeps every
existing theorem valid as the diagonal instance.

Theorems to re-instantiate over the provider (re-proved once, then the old statements are the
diagonal corollaries):

* eval / error: `integration/PolicyEval.lean`, `PolicyReducedEval.lean`, `PolicyCore.lean`
  (`hybridCoreFor` substitution at fitting calls, `:327-345`), `ApproxPolicyCore.lean`;
  the step lemmas `policyStep1/2/5_eval_on` (`Hybrid/PolicyRoot.lean:434+`) need only
  `codeEq` of the root (`balancedCircuit_codeEq` gives it), `Step3`/`streamedComparator` basis
  lemmas need only `MiddleExact` of each slot on the code;
* peak: `Hybrid/PolicyPeak.lean` shells (`policyStep1/2/5_fact`, `streamBody_fact`,
  `streamedComparator_fact`, `Step3.step3_fact`) and `integration/PolicyPeakCore.lean`: the
  product terms `2 + pp(|x|+1,|z|+1)` become `2 + sitePeak …` at the balanced slots, CT terms stay
  `Rec.qftPeak`;
* support / frame: `Hybrid/PolicyRootSupport.lean` (`*_support_in`, `policyStep*_support`),
  `Hybrid/CoreFrame.lean` (`*_ownedFoot_in`): only need `MiddleFootprintIn`/`MiddleOwnedFootIn`
  per slot and the root footprints proved here;
* fit-iff-widths: `integration/PolicyWidths.lean` / `PolicyReach.lean`: the build condition is
  unchanged (`PoolFit` at every call); add `SplitFit` at the balanced calls as the separate,
  width-only *pricing* condition (whether the guard passes), not a build condition;
* 2048 instances: `integration/PolicyNumerals.lean`, `Premises2048.lean`, `HybridLayout.lean`:
  the pool sizes must be re-derived if the 2048 instance is to take the split (padding Step 1
  `2049 × 2348` needs `(2348-2049) + reserveNeed(2348,2348).1` on the data-side pool), and the
  peak numeral re-evaluated with `sitePeak`.
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

/-! ## One site: what `balance` does to the macro -/

section Site

open Shor.Balanced

/-- The balanced-pass control kind of a policy macro. -/
def macroCtl : Option ℕ → Ctl
  | none => .none
  | some c => .ctrl c

/-- The policy macro is its kind's product between the one-bit extensions. -/
theorem policyMacro_eq (ctrl : Option ℕ) (φ : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z) :
    policyMacro ctrl φ x z ws = (Gate.zeroExtend ws.xExt 1 ;; Gate.zeroExtend ws.zExt 1 ;;
      (macroCtl ctrl).gate φ (ws.xExt.grow 1) (ws.zExt.grow 1) ;;
      Gate.zeroDealloc ws.zExt 1 ;; Gate.zeroDealloc ws.xExt 1) := by
  cases ctrl <;> rfl

/-- **The pass on one macro**: only the product site changes, into its `siteGate`. -/
theorem balance_policyMacro (Lw : PhaseProductLowerer) (R : Rule) (ctrl : Option ℕ) (φ : Angle)
    {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    PhaseProductLowerer.Balanced.balance Lw R (policyMacro ctrl φ x z ws) = (Gate.zeroExtend ws.xExt 1 ;; Gate.zeroExtend ws.zExt 1 ;;
      PhaseProductLowerer.Balanced.siteGate Lw R (macroCtl ctrl) φ (ws.xExt.grow 1) (ws.zExt.grow 1) ;;
      Gate.zeroDealloc ws.zExt 1 ;; Gate.zeroDealloc ws.xExt 1) := by
  cases ctrl <;> rfl

/-- On equal widths a site is never split. -/
theorem siteGate_of_width_eq (Lw : PhaseProductLowerer) (R : Rule) (c : Ctl) (φ : Angle)
    {x z : ExtReg} (h : x.width = z.width) :
    PhaseProductLowerer.Balanced.siteGate Lw R c φ x z = c.gate φ x z := by
  have h' : regSize x.active = regSize z.active := h
  unfold PhaseProductLowerer.Balanced.siteGate
  simp [h']

/-- The default rule pads (one `topGate` at `L × L`) when `s ≥ 2`, `s < L` and `2L ≤ 3s`. -/
theorem defaultPlan_pad {L s : ℕ} (hs : 2 ≤ s) (hsL : s < L) (h : 2 * L ≤ 3 * s) :
    defaultPlan L s = some ⟨[], L⟩ := by
  unfold defaultPlan
  split_ifs with h1
  · exfalso
    omega
  · rfl

/-- Evaluated numeral (field-draft widths at `n = 2048`): Step 1, `2049`-bit grown data against
`2348`-bit grown work, is padded. -/
theorem defaultPlan_step1_2048 : defaultPlan 2348 2049 = some ⟨[], 2348⟩ :=
  defaultPlan_pad (by norm_num) (by norm_num) (by norm_num)

/-- Evaluated numeral: the default plan at the hybrid's P3 widths `2 × 2050` at `n = 2048`:
1024 lower blocks of one bit and a top block, every product at `1026 × 1026`. -/
theorem defaultPlan_P3_2048 :
    defaultPlan 2050 2 = some ⟨List.replicate 1024 ⟨1, 1026⟩, 1026⟩ := by
  have e1 : (2050 + 2 - 1) / 2 - 1 = 1024 := by norm_num
  have e2 : max 2 (2050 - 1024 * (2 - 1)) = 1026 := by norm_num
  unfold defaultPlan
  split_ifs with h1 h2
  · exfalso
    omega
  · exfalso
    omega
  · dsimp only
    rw [e1, e2, show (2 : ℕ) - 1 = 1 from rfl]

end Site

/-! ## Gates of the phase-product fragment -/

/-- Gates built from phase products, extensions, deallocations, sequences and adjoints: the
macros and everything `Balanced.balance` turns them into. -/
def PPFragment : Gate → Prop
  | .id => True
  | .seq U V => PPFragment U ∧ PPFragment V
  | .adj U => PPFragment U
  | .SignedPhaseProd _ _ _ => True
  | .CSignedPhaseProd _ _ _ _ => True
  | .zeroExtend _ _ => True
  | .signExtend _ _ => True
  | .zeroDealloc _ _ => True
  | .signDealloc _ _ => True
  | _ => False

namespace PPFragment

open Shor.Balanced

theorem ctlGate (c : Ctl) (φ : Angle) (x z : ExtReg) : PPFragment (c.gate φ x z) := by
  cases c <;> trivial

theorem splitGate (c : Ctl) :
    ∀ (bs : List Block) (φ : Angle) (t : ℕ) (x z : ExtReg),
      PPFragment (Balanced.splitGate c φ bs t x z)
  | [], _, _, _, _ => ⟨trivial, trivial, ctlGate c _ _ _, trivial, trivial⟩
  | _ :: bs, _, t, _, z =>
      ⟨⟨trivial, trivial, ctlGate c _ _ _, trivial, trivial⟩, splitGate c bs _ t _ z⟩

theorem siteGate (Lw : PhaseProductLowerer) (R : Rule) (c : Ctl) (φ : Angle) (x z : ExtReg) :
    PPFragment (PhaseProductLowerer.Balanced.siteGate Lw R c φ x z) := by
  unfold PhaseProductLowerer.Balanced.siteGate
  split_ifs
  · split
    · split_ifs
      · exact splitGate c _ _ _ _ _
      · exact ctlGate c _ _ _
    · exact ctlGate c _ _ _
  · split
    · split_ifs
      · exact splitGate c _ _ _ _ _
      · exact ctlGate c _ _ _
    · exact ctlGate c _ _ _
  · exact ctlGate c _ _ _

theorem policyMacro (ctrl : Option ℕ) (φ : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    PPFragment (Hybrid.policyMacro ctrl φ x z ws) := by
  rw [policyMacro_eq]
  exact ⟨trivial, trivial, ctlGate _ _ _ _, trivial, trivial⟩

theorem balance_policyMacro (Lw : PhaseProductLowerer) (R : Rule) (ctrl : Option ℕ) (φ : Angle)
    {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    PPFragment (PhaseProductLowerer.Balanced.balance Lw R (Hybrid.policyMacro ctrl φ x z ws)) := by
  rw [Hybrid.balance_policyMacro]
  exact ⟨trivial, trivial, siteGate Lw R _ _ _ _, trivial, trivial⟩

end PPFragment

section Fragment

variable {Lw : PhaseProductLowerer}

/-- On the phase-product fragment, ForShor's lowering is well formed wherever the opaque-block
walk is ready (`sGood`); ForShor's `lower_walk` gives the live set and the peak but not this. -/
theorem lowerGate_wellFormed (hP : Lw.policy.Admissible) (F : PhaseProductLowerer.Facts Lw) :
    ∀ (G : Gate), PPFragment G → ∀ (hws : Lw.GateWorkspaceOK G) (d : Bool) (L : Finset ℕ),
      sGoodL Lw G d L → WellFormed (Lw.lowerGate G hws) d L := by
  intro G
  induction G with
  | id => intro _ _ d L _; cases d <;> trivial
  | seq U V ihU ihV =>
    intro hf hws d L h
    cases d
    · obtain ⟨hV, hU⟩ := h
      have ha := (lower_walkL Lw F.peak.need F.peak.walk F.peak.cwalk hP V hws.2 false L hV).1
      show WellFormed (Lw.lowerGate V hws.2) false L ∧
        WellFormed (Lw.lowerGate U hws.1) false (after (Lw.lowerGate V hws.2) false L)
      rw [ha]
      exact ⟨ihV hf.2 hws.2 false L hV, ihU hf.1 hws.1 false _ hU⟩
    · obtain ⟨hU, hV⟩ := h
      have ha := (lower_walkL Lw F.peak.need F.peak.walk F.peak.cwalk hP U hws.1 true L hU).1
      show WellFormed (Lw.lowerGate U hws.1) true L ∧
        WellFormed (Lw.lowerGate V hws.2) true (after (Lw.lowerGate U hws.1) true L)
      rw [ha]
      exact ⟨ihU hf.1 hws.1 true L hU, ihV hf.2 hws.2 true _ hV⟩
  | adj U ih =>
    intro hf hws d L h
    exact ih hf hws (!d) L h
  | SignedPhaseProd φ x z =>
    intro _ hws d L h
    obtain ⟨a, p, w⟩ := F.peak.walk hP φ x z hws L h.1 h.2.1 h.2.2
    exact (WalkFact.of_forward (anc := scratchFor Lw.policy.negation) a p w d).2.2
  | CSignedPhaseProd c φ x z =>
    intro _ hws d L h
    obtain ⟨a, p, w⟩ := F.peak.cwalk hP c φ x z hws L h.1 h.2.1 h.2.2.1 h.2.2.2
    exact (WalkFact.of_forward (anc := scratchFor Lw.policy.negation) a p w d).2.2
  | zeroExtend r n | signExtend r n | zeroDealloc r n | signDealloc r n =>
    intro _ _ _ _ h
    exact h
  | H _ | X _ | CNOT _ _ | Toffoli _ _ _ | QFT _ | RadixReverse _ _ | CmpGeConst _ _ _ _
  | CSubConst _ _ _ _ | ShiftL _ _ | ShiftR _ _ | Negate _ | AddScaled _ _ _ _
  | idealCtrlModMul _ _ _ _ =>
    intro hf
    exact False.elim hf

/-- On the phase-product fragment, the lowering's `ownedFoot` is inside the gate's named qubits. -/
theorem lowerGate_ownedFoot (F : PhaseProductLowerer.Facts Lw) :
    ∀ (G : Gate), PPFragment G → ∀ (hws : Lw.GateWorkspaceOK G),
      ∀ p ∈ (Lw.lowerGate G hws).ownedFoot, p ∈ G.qubitSupport := by
  intro G
  induction G with
  | id => intro _ _ p hp; simp [PhaseProductLowerer.lowerGate, LowGate.ownedFoot] at hp
  | seq U V ihU ihV =>
    intro hf hws p hp
    simp only [PhaseProductLowerer.lowerGate, LowGate.ownedFoot, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact Or.inl (ihU hf.1 hws.1 p hp)
    · exact Or.inr (ihV hf.2 hws.2 p hp)
  | adj U ih =>
    intro hf hws p hp
    exact ih hf hws p hp
  | SignedPhaseProd φ x z =>
    intro _ hws p hp
    exact F.footprint.owned φ x z hws p hp
  | CSignedPhaseProd c φ x z =>
    intro _ hws p hp
    exact F.footprint.cowned c φ x z hws p hp
  | zeroExtend r n | signExtend r n | zeroDealloc r n | signDealloc r n =>
    intro _ _ p hp
    exact PolicyFootprint.mem_owned_of_grow hp
  | H _ | X _ | CNOT _ _ | Toffoli _ _ _ | QFT _ | RadixReverse _ _ | CmpGeConst _ _ _ _
  | CSubConst _ _ _ _ | ShiftL _ _ | ShiftR _ _ | Negate _ | AddScaled _ _ _ _
  | idealCtrlModMul _ _ _ _ =>
    intro hf
    exact False.elim hf

end Fragment

/-! ## The pass names no new qubits -/

section Support

open Shor.Balanced

/-- The named qubits of a product of kind `c`. -/
def ctlFoot : Ctl → ExtReg → ExtReg → Set ℕ
  | .none, x, z => {q | q ∈ x.ownedQubits ∨ q ∈ z.ownedQubits}
  | .ctrl c, x, z => {q | q = c ∨ q ∈ x.ownedQubits ∨ q ∈ z.ownedQubits}

theorem qubitSupport_ctlGate (c : Ctl) (φ : Angle) (x z : ExtReg) :
    (c.gate φ x z).qubitSupport = ctlFoot c x z := by
  cases c <;> rfl

theorem ctlFoot_mono (c : Ctl) {x x' z z' : ExtReg} (hx : x.ownedQubits ⊆ x'.ownedQubits)
    (hz : z.ownedQubits ⊆ z'.ownedQubits) : ctlFoot c x z ⊆ ctlFoot c x' z' := by
  intro q hq
  cases c with
  | none =>
    rcases hq with h | h
    · exact Or.inl (hx h)
    · exact Or.inr (hz h)
  | ctrl c =>
    rcases hq with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hx h))
    · exact Or.inr (Or.inr (hz h))

theorem ctlFoot_swap (c : Ctl) (x z : ExtReg) : ctlFoot c z x ⊆ ctlFoot c x z := by
  intro q hq
  cases c with
  | none =>
    rcases hq with h | h
    · exact Or.inr h
    · exact Or.inl h
  | ctrl c =>
    rcases hq with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

theorem mem_ctlFoot_left (c : Ctl) {x z : ExtReg} {q : ℕ} (h : q ∈ x.ownedQubits) :
    q ∈ ctlFoot c x z := by
  cases c with
  | none => exact Or.inl h
  | ctrl c => exact Or.inr (Or.inl h)

theorem mem_ctlFoot_right (c : Ctl) {x z : ExtReg} {q : ℕ} (h : q ∈ z.ownedQubits) :
    q ∈ ctlFoot c x z := by
  cases c with
  | none => exact Or.inr h
  | ctrl c => exact Or.inr (Or.inr h)

theorem qubitSupport_splitGate (c : Ctl) :
    ∀ (bs : List Block) (φ : Angle) (t : ℕ) (x z : ExtReg),
      (Balanced.splitGate c φ bs t x z).qubitSupport ⊆ ctlFoot c x z
  | [], φ, t, x, z => by
    intro q hq
    simp only [Balanced.splitGate, topGate, Gate.qubitSupport, Set.mem_union, Set.mem_ofPred_eq,
      qubitSupport_ctlGate] at hq
    rcases hq with h | h | h | h | h
    · exact mem_ctlFoot_left c h
    · exact mem_ctlFoot_right c h
    · exact ctlFoot_mono c (by rw [Gate.ExtReg.ownedQubits_grow])
        (by rw [Gate.ExtReg.ownedQubits_grow]) h
    · exact mem_ctlFoot_right c h
    · exact mem_ctlFoot_left c h
  | b :: bs, φ, t, x, z => by
    intro q hq
    simp only [Balanced.splitGate, Balanced.lowGate, Gate.qubitSupport, Set.mem_union,
      Set.mem_ofPred_eq, qubitSupport_ctlGate] at hq
    rcases hq with (h | h | h | h | h) | h
    · exact mem_ctlFoot_left c (lowBlock_owned_sub x b.w h)
    · exact mem_ctlFoot_right c h
    · exact ctlFoot_mono c (by rw [Gate.ExtReg.ownedQubits_grow]; exact lowBlock_owned_sub x b.w)
        (by rw [Gate.ExtReg.ownedQubits_grow]) h
    · exact mem_ctlFoot_right c h
    · exact mem_ctlFoot_left c (lowBlock_owned_sub x b.w h)
    · exact ctlFoot_mono c (highPart_owned_sub x b.w) (fun _ h => h)
        (qubitSupport_splitGate c bs _ t _ z h)

theorem qubitSupport_siteGate (Lw : PhaseProductLowerer) (R : Rule) (c : Ctl) (φ : Angle)
    (x z : ExtReg) : (PhaseProductLowerer.Balanced.siteGate Lw R c φ x z).qubitSupport ⊆ ctlFoot c x z := by
  have hg : (c.gate φ x z).qubitSupport ⊆ ctlFoot c x z := (qubitSupport_ctlGate c φ x z).le
  unfold PhaseProductLowerer.Balanced.siteGate
  split_ifs
  · split
    · split_ifs
      · exact qubitSupport_splitGate c _ _ _ _ _
      · exact hg
    · exact hg
  · split
    · split_ifs
      · exact (qubitSupport_splitGate c _ _ _ _ _).trans (ctlFoot_swap c x z)
      · exact hg
    · exact hg
  · exact hg

/-- `Balanced.balance` names no qubit its source does not name. -/
theorem qubitSupport_balance (Lw : PhaseProductLowerer) (R : Rule) :
    ∀ G : Gate, (PhaseProductLowerer.Balanced.balance Lw R G).qubitSupport ⊆ G.qubitSupport := by
  intro G
  induction G with
  | seq U V ihU ihV => exact Set.union_subset_union ihU ihV
  | adj U ih => exact ih
  | SignedPhaseProd φ x z => exact qubitSupport_siteGate Lw R .none φ x z
  | CSignedPhaseProd q φ x z => exact qubitSupport_siteGate Lw R (.ctrl q) φ x z
  | id | H _ | X _ | CNOT _ _ | Toffoli _ _ _ | QFT _ | RadixReverse _ _ | CmpGeConst _ _ _ _
  | CSubConst _ _ _ _ | ShiftL _ _ | ShiftR _ _ | Negate _ | AddScaled _ _ _ _ | zeroExtend _ _
  | signExtend _ _ | zeroDealloc _ _ | signDealloc _ _ | idealCtrlModMul _ _ _ _ =>
    exact fun _ h => h

end Support

/-! ## Balanced policy roots -/

namespace PolicyRoot

variable {Lw : PhaseProductLowerer} {x z : Reg} {ctrl : Option ℕ} {φ : Angle} {pl : PolicyPools}

/-- **The balanced root**: ForShor's `--balanced` lowering (`Policy.lowerMBalanced`'s unitary
case, `Readout/Lowering.lean:110`) of the root macro on the pools. -/
def balancedCircuit (R : Balanced.Rule) (r : PolicyRoot Lw x z ctrl φ pl) : LowGate :=
  Lw.lowerGate (PhaseProductLowerer.Balanced.balance Lw R (policyMacro ctrl φ x z r.ws))
    (PhaseProductLowerer.Balanced.balance_ok Lw R _ r.hws)

/-- Correctness on the pool code, from ForShor's `lowerGate_balance_correctness`. -/
theorem balancedCircuit_eval (hP : Lw.policy.Admissible) (R : Balanced.Rule) (r : PolicyRoot Lw x z ctrl φ pl)
    {ψ : Model.State} (hψ : ψ ∈ retainedCode pl.code) :
    evalLowCLM (r.balancedCircuit R) ψ = evalHighCLM (policyMacro ctrl φ x z r.ws) ψ :=
  PhaseProductLowerer.Balanced.lowerGate_balance_correctness Model.qs Lw hP R _ r.hws ψ
    (gateWorkspaceCleanState_policyMacro ctrl φ r.ws r.hws ψ (r.recursiveClean hψ))

/-- On the pool code the balanced root is the unbalanced root. -/
theorem balancedCircuit_eval_eq (hP : Lw.policy.Admissible) (R : Balanced.Rule)
    (r : PolicyRoot Lw x z ctrl φ pl) {ψ : Model.State} (hψ : ψ ∈ retainedCode pl.code) :
    evalLowCLM (r.balancedCircuit R) ψ = evalLowCLM r.circuit ψ := by
  rw [r.balancedCircuit_eval hP R hψ, r.eval hP hψ]

/-- **Drop-in.** On every code inside the pool code the balanced root and the root agree, so any
eval theorem that uses `r.circuit` only there transfers. -/
theorem balancedCircuit_codeEq (hP : Lw.policy.Admissible) (R : Balanced.Rule)
    (r : PolicyRoot Lw x z ctrl φ pl) {Q : Model.ModelBasis → Prop} (hQ : ∀ b, Q b → pl.code b) :
    CodeEq (evalLowCLM (r.balancedCircuit R)) (evalLowCLM r.circuit) Q :=
  fun _ hψ => r.balancedCircuit_eval_eq hP R (PolicyRoot.retainedCode_mono hQ hψ)

/-- The diagonal phase law on clean basis states. -/
theorem balancedCircuit_ket (hP : Lw.policy.Admissible) (R : Balanced.Rule)
    (r : PolicyRoot Lw x z ctrl φ pl) {b : Model.ModelBasis} (hb : pl.code b) :
    evalLowCLM (r.balancedCircuit R) (Model.ket b) = rootPhase ctrl φ x z b • Model.ket b := by
  rw [r.balancedCircuit_eval_eq hP R (Submodule.subset_span ⟨b, hb, rfl⟩), r.ket hP hb]

theorem balancedCircuit_preserves (hP : Lw.policy.Admissible) (R : Balanced.Rule)
    (r : PolicyRoot Lw x z ctrl φ pl) {Q : Model.ModelBasis → Prop} (hQ : ∀ b, Q b → pl.code b) :
    Preserves (evalLowCLM (r.balancedCircuit R)) Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  change evalLowCLM _ (Model.ket b) ∈ retainedCode Q
  rw [r.balancedCircuit_ket hP R (hQ b hb)]
  exact (retainedCode Q).smul_mem _ (Submodule.subset_span ⟨b, hb, rfl⟩)

theorem balancedCircuit_adj_preserves (hP : Lw.policy.Admissible) (R : Balanced.Rule)
    (r : PolicyRoot Lw x z ctrl φ pl) {Q : Model.ModelBasis → Prop} (hQ : ∀ b, Q b → pl.code b) :
    Preserves (evalLowCLM (r.balancedCircuit R).adj) Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  change evalLowCLM _ (Model.ket b) ∈ retainedCode Q
  let θ := rootPhase ctrl φ x z b
  have hz : θ ≠ 0 := rootPhase_ne_zero ctrl φ x z b
  have he := evalLow_adj_left (r.balancedCircuit R) (Model.ket b)
  rw [r.balancedCircuit_ket hP R (hQ b hb), map_smul] at he
  change θ • evalLowCLM (r.balancedCircuit R).adj (Model.ket b) = _ at he
  have h := congrArg (fun ψ : Model.State => θ⁻¹ • ψ) he
  simp only [smul_smul, inv_mul_cancel₀ hz, one_smul] at h
  rw [h]
  exact (retainedCode Q).smul_mem _ (Submodule.subset_span ⟨b, hb, rfl⟩)

private theorem xExt_owned' (r : PolicyRoot Lw x z ctrl φ pl) (p : ℕ)
    (h : p ∈ r.ws.xExt.ownedQubits) : p ∈ x.qubits ∨ p ∈ pl.X.qubits := by
  rw [← r.xReserve_eq]
  simpa [Gate.PhaseProdWorkspace.xExt, ExtReg.ownedQubits] using h

private theorem zExt_owned' (r : PolicyRoot Lw x z ctrl φ pl) (p : ℕ)
    (h : p ∈ r.ws.zExt.ownedQubits) : p ∈ z.qubits ∨ p ∈ pl.Z.qubits := by
  rw [← r.zReserve_eq]
  simpa [Gate.PhaseProdWorkspace.zExt, ExtReg.ownedQubits] using h

/-- The macro names only its operands, the pools and its control. -/
theorem qubitSupport_policyMacro (r : PolicyRoot Lw x z ctrl φ pl) {p : ℕ}
    (hp : p ∈ (policyMacro ctrl φ x z r.ws).qubitSupport) :
    p ∈ x.qubits.toFinset ∪ z.qubits.toFinset ∪ pl.X.qubits.toFinset ∪ pl.Z.qubits.toFinset ∪
      ctrl.toFinset := by
  have hx := r.xExt_owned' p
  have hz := r.zExt_owned' p
  rw [policyMacro_eq] at hp
  simp only [Gate.qubitSupport, Set.mem_union, Set.mem_ofPred_eq, qubitSupport_ctlGate] at hp
  simp only [Finset.mem_union, List.mem_toFinset]
  have hc : p ∈ ctlFoot (macroCtl ctrl) (r.ws.xExt.grow 1) (r.ws.zExt.grow 1) →
      p ∈ r.ws.xExt.ownedQubits ∨ p ∈ r.ws.zExt.ownedQubits ∨ p ∈ ctrl.toFinset := by
    intro h
    cases ctrl with
    | none =>
      rcases h with h | h
      · rw [Gate.ExtReg.ownedQubits_grow] at h; exact Or.inl h
      · rw [Gate.ExtReg.ownedQubits_grow] at h; exact Or.inr (Or.inl h)
    | some c =>
      rcases h with h | h | h
      · exact Or.inr (Or.inr (by simp [h]))
      · rw [Gate.ExtReg.ownedQubits_grow] at h; exact Or.inl h
      · rw [Gate.ExtReg.ownedQubits_grow] at h; exact Or.inr (Or.inl h)
  rcases hp with h | h | h | h | h
  · rcases hx h with h' | h' <;> tauto
  · rcases hz h with h' | h' <;> tauto
  · rcases hc h with h' | h' | h'
    · rcases hx h' with h'' | h'' <;> tauto
    · rcases hz h' with h'' | h'' <;> tauto
    · tauto
  · rcases hz h with h' | h' <;> tauto
  · rcases hx h with h' | h' <;> tauto

/-- **Owned footprint** of the balanced root (hence its walk reach): operands, pools, control. -/
theorem balancedCircuit_ownedFoot (F : PhaseProductLowerer.Facts Lw) (R : Balanced.Rule) (r : PolicyRoot Lw x z ctrl φ pl) :
    (r.balancedCircuit R).ownedFoot ⊆ x.qubits.toFinset ∪ z.qubits.toFinset ∪
      pl.X.qubits.toFinset ∪ pl.Z.qubits.toFinset ∪ ctrl.toFinset := by
  intro p hp
  have h1 := lowerGate_ownedFoot F _ (PPFragment.balance_policyMacro Lw R ctrl φ r.ws) _ p hp
  exact r.qubitSupport_policyMacro (qubitSupport_balance Lw R _ h1)

/-- **Footprint** (`usedQubits`) of the balanced root. -/
theorem balancedCircuit_footprint (F : PhaseProductLowerer.Facts Lw) (R : Balanced.Rule) (r : PolicyRoot Lw x z ctrl φ pl) :
    (r.balancedCircuit R).usedQubits ⊆ x.qubits.toFinset ∪ z.qubits.toFinset ∪
      pl.X.qubits.toFinset ∪ pl.Z.qubits.toFinset ∪ ctrl.toFinset :=
  ((LowGate.usedQubits_subset_lowFootprint _).trans (LowGate.lowFootprint_subset_ownedFoot _)).trans
    (r.balancedCircuit_ownedFoot F R)

/-- **Peak.** With its operands (and control) live and its pools not, the balanced root returns to
`L` and peaks `2 + sitePeakL F R (|x|+1) (|pl.X|-1) (|z|+1) (|pl.Z|-1)` above it, in either
direction: ForShor's balanced site budget at the macro's grown widths and the pools' capacities. -/
theorem balancedCircuit_fact (hP : Lw.policy.Admissible) (F : PhaseProductLowerer.Facts Lw) (R : Balanced.Rule)
    (r : PolicyRoot Lw x z ctrl φ pl) {L : Finset ℕ}
    (hc : ∀ c, ctrl = some c → c ∈ L) (hx : regQubitSet x ⊆ L) (hz : regQubitSet z ⊆ L)
    (hpool : _root_.Disjoint L (regQubitSet pl.X ∪ regQubitSet pl.Z)) :
    WalkFact (scratchFor Lw.policy.negation) L (r.balancedCircuit R)
      (2 + sitePeakL F R (regSize x + 1) (regSize pl.X - 1) (regSize z + 1)
        (regSize pl.Z - 1)) := by
  have hres : _root_.Disjoint L (regQubitSet r.ws.xReserve ∪ regQubitSet r.ws.zReserve) := by
    rw [r.xReserve_eq, r.zReserve_eq]; exact hpool
  have hsf : ∀ d, SFactL Lw F.peak.need (sitePeakL F R) (policyMacro ctrl φ x z r.ws) d L L
      (L.card + (2 + sitePeakL F R (regSize x + 1) (regSize r.ws.xReserve - 1) (regSize z + 1)
        (regSize r.ws.zReserve - 1))) := by
    intro d
    cases ctrl with
    | none => exact SFactL.ppUsing (Lw := Lw) (need := F.peak.need) (pc := sitePeakL F R) r.ws φ hx hz hres d
    | some c => exact SFactL.cppUsing (Lw := Lw) (need := F.peak.need) (pc := sitePeakL F R) r.ws c φ (hc c rfl) hx hz hres d
  rw [r.xReserve_eq, r.zReserve_eq] at hsf
  intro d
  obtain ⟨g, a, p⟩ := hsf d
  obtain ⟨gb, ab, pb⟩ := balance_walkL (Lw := Lw) (need := F.peak.need) R _ r.hws d L g
  obtain ⟨la, lp⟩ := lower_walkL Lw F.peak.need F.peak.walk F.peak.cwalk hP _
    (PhaseProductLowerer.Balanced.balance_ok Lw R _ r.hws) d L gb
  exact ⟨la.trans (ab.trans a), lp.trans (pb.trans p),
    lowerGate_wellFormed hP F _ (PPFragment.balance_policyMacro Lw R ctrl φ r.ws) _ d L gb⟩

/-- On equal operand widths the pass is the identity: the balanced root is the root. -/
theorem balancedCircuit_eq_circuit_of_width (R : Balanced.Rule) (r : PolicyRoot Lw x z ctrl φ pl)
    (h : regSize x = regSize z) : r.balancedCircuit R = r.circuit := by
  have hw : (r.ws.xExt.grow 1).width = (r.ws.zExt.grow 1).width := by
    rw [grow_width_x r.ws, grow_width_z r.ws, h]
  unfold balancedCircuit circuit
  apply PhaseProductLowerer.lowerGate_congr
  rw [balance_policyMacro, siteGate_of_width_eq Lw R _ φ hw, ← policyMacro_eq]

end PolicyRoot

/-! ## When the split is taken -/

/-- The pools hold the rule's whole split at the macro's grown widths (`Balanced.siteNeed`: the
extension bits plus the block products' `reserveNeed`, on each side), on top of the one
sign-extension bit each pool lends the macro. Width-only, decidable. -/
def SplitFit (Lw : PhaseProductLowerer) (R : Balanced.Rule) (pl : PolicyPools) (x z : Reg) : Prop :=
  (PhaseProductLowerer.Balanced.siteNeed Lw R (regSize x + 1) (regSize z + 1)).1 ≤ regSize pl.X - 1 ∧
    (PhaseProductLowerer.Balanced.siteNeed Lw R (regSize x + 1) (regSize z + 1)).2 ≤ regSize pl.Z - 1

instance SplitFit.decidable (Lw : PhaseProductLowerer) (R : Balanced.Rule) (pl : PolicyPools)
    (x z : Reg) : Decidable (SplitFit Lw R pl x z) := by
  unfold SplitFit
  infer_instance

namespace PolicyRoot

variable {Lw : PhaseProductLowerer} {x z : Reg} {ctrl : Option ℕ} {φ : Angle} {pl : PolicyPools}

theorem capacity_x (r : PolicyRoot Lw x z ctrl φ pl) :
    (r.ws.xExt.grow 1).capacity = regSize pl.X - 1 := by
  rw [ExtReg.capacity_grow _ 1 r.ws.xExt_canGrow, ← r.xReserve_eq]
  rfl

theorem capacity_z (r : PolicyRoot Lw x z ctrl φ pl) :
    (r.ws.zExt.grow 1).capacity = regSize pl.Z - 1 := by
  rw [ExtReg.capacity_grow _ 1 r.ws.zExt_canGrow, ← r.zReserve_eq]
  rfl

/-- **Split taken.** Under `SplitFit` with the default rule, ForShor's guard `fitsB` passes at the
root's site: the balanced root is the unconditional pass `balanceU`, i.e. the site is split by the
default plan, as in ForShor's `balanceU` route. (The peak identity with ForShor's width-only
`sitePeakU` is not proved here.) -/
theorem balancedCircuit_eq_balanceU (r : PolicyRoot Lw x z ctrl φ pl)
    (h : SplitFit Lw Balanced.defaultRule pl x z) :
    ∃ hU : Lw.GateWorkspaceOK (Balanced.balanceU Balanced.defaultRule (policyMacro ctrl φ x z r.ws)),
      r.balancedCircuit Balanced.defaultRule =
        Lw.lowerGate (Balanced.balanceU Balanced.defaultRule (policyMacro ctrl φ x z r.ws)) hU := by
  have hsite : PhaseProductLowerer.Balanced.SiteFits Lw Balanced.defaultRule (r.ws.xExt.grow 1) (r.ws.zExt.grow 1) := by
    apply PhaseProductLowerer.Balanced.siteFits_of_siteNeed Lw
    · rw [grow_width_x r.ws, grow_width_z r.ws, r.capacity_x]; exact h.1
    · rw [grow_width_x r.ws, grow_width_z r.ws, r.capacity_z]; exact h.2
  have hfits : PhaseProductLowerer.Balanced.Fits Lw Balanced.defaultRule (policyMacro ctrl φ x z r.ws) := by
    cases ctrl <;> exact ⟨trivial, trivial, hsite, trivial, trivial⟩
  have e := PhaseProductLowerer.Balanced.balanceU_eq _ hfits
  exact ⟨PhaseProductLowerer.Balanced.balanceU_ok Lw _ _ r.hws hfits,
    PhaseProductLowerer.lowerGate_congr Lw e.symm _ _⟩

end PolicyRoot

/-- The site budget is the product budget on equal widths. -/
theorem sitePeak_of_width_eq (Lw : PhaseProductLowerer) (F : PhaseProductLowerer.Facts Lw) (R : Balanced.Rule) {w cx cz : ℕ} :
    sitePeakL F R w cx w cz = F.peak.need w w := by
  simp [sitePeakL, sitePeakOf]

/-! ## The balanced middle -/

/-- The balanced policy product on the fixed pools: the balanced uncontrolled root built from
`PoolFit`. -/
def balancedProduct (Lw : PhaseProductLowerer) (R : Balanced.Rule) (pl : PolicyPools) {x z : Reg}
    (h : PoolFit Lw pl x z) (θ : Angle) : LowGate :=
  (PolicyRoot.ofFit (φ := θ) h none (fun _ hc => by simp at hc)).balancedCircuit R

/-- **Balanced policy middle** with fixed pools: ForShor's `--balanced` lowering of the unsigned
macro `x × z`; `.id` when the pair does not fit (as `policyMiddle`). -/
def balancedPolicyMiddle (Lw : PhaseProductLowerer) (R : Balanced.Rule) (pl : PolicyPools) : Middle :=
  fun x z θ => if h : PoolFit Lw pl x z then balancedProduct Lw R pl h θ else .id

section Middle

variable (Lw : PhaseProductLowerer) (R : Balanced.Rule) (pl : PolicyPools)

theorem balancedPolicyMiddle_of_fit {x z : Reg} (h : PoolFit Lw pl x z) (θ : Angle) :
    balancedPolicyMiddle Lw R pl x z θ = balancedProduct Lw R pl h θ := by
  simp only [balancedPolicyMiddle, h, dite_true]

theorem balancedPolicyMiddle_of_not_fit {x z : Reg} (h : ¬ PoolFit Lw pl x z) (θ : Angle) :
    balancedPolicyMiddle Lw R pl x z θ = .id := by
  simp only [balancedPolicyMiddle, h, dite_false]

/-- **Exactness.** For an admissible policy, on basis states with both pools zero and on every
fitting pair, the balanced middle is the hybrid's diagonal phase law (`policyMiddle_exact`'s law). -/
theorem balancedPolicyMiddle_exact (hP : Lw.policy.Admissible) :
    MiddleExactFit Model.qs pl.code (PoolFit Lw pl) (balancedPolicyMiddle Lw R pl) := by
  intro x z h θ b hb
  rw [balancedPolicyMiddle_of_fit Lw R pl h]
  refine (PolicyRoot.balancedCircuit_ket hP R
    (PolicyRoot.ofFit (φ := θ) h none (fun _ hc => by simp at hc)) hb).trans ?_
  rw [← macroPhase_eq_turnPhase]
  rfl

/-- At a fitting pair, the balanced product agrees with the unbalanced policy root on the pool
code. -/
theorem balancedProduct_eval_eq (hP : Lw.policy.Admissible) {x z : Reg} (h : PoolFit Lw pl x z) (θ : Angle)
    {ψ : Model.State} (hψ : ψ ∈ retainedCode pl.code) :
    evalLowCLM (balancedProduct Lw R pl h θ) ψ =
      evalLowCLM (PolicyRoot.ofFit (φ := θ) h none (fun _ hc => by simp at hc)).circuit ψ :=
  PolicyRoot.balancedCircuit_eval_eq hP R _ hψ

theorem balancedPolicyMiddle_ket (hP : Lw.policy.Admissible) (x z : Reg) (θ : Angle) (b : Model.ModelBasis)
    (hb : pl.code b) :
    ∃ c : ℂ, LowerGateClass.evalL (qs := Model.qs) (balancedPolicyMiddle Lw R pl x z θ)
      (Model.qs.ket b) = c • Model.qs.ket b := by
  by_cases h : PoolFit Lw pl x z
  · exact ⟨_, balancedPolicyMiddle_exact Lw R pl hP x z h θ b hb⟩
  · refine ⟨1, ?_⟩
    rw [balancedPolicyMiddle_of_not_fit Lw R pl h, one_smul]
    exact LowerGateClass.evalL_id (qs := Model.qs) _

/-- **Clean-out on the code space.** The balanced middle preserves the pool code. -/
theorem balancedPolicyMiddle_preserves (hP : Lw.policy.Admissible) (x z : Reg) (θ : Angle) :
    Preserves (evalLowCLM (balancedPolicyMiddle Lw R pl x z θ)) pl.code := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨c, hc⟩ := balancedPolicyMiddle_ket Lw R pl hP x z θ b hb
  change evalLowCLM _ (Model.ket b) ∈ retainedCode pl.code
  rw [evalLowCLM_apply]
  change LowerGateClass.evalL (qs := Model.qs) _ (Model.qs.ket b) ∈ _
  rw [hc]
  exact (retainedCode pl.code).smul_mem c (Submodule.subset_span ⟨b, hb, rfl⟩)

/-- **Owned footprint** (frame-lemma input): operands and the two pools. -/
theorem balancedPolicyMiddle_ownedFootIn (F : PhaseProductLowerer.Facts Lw) :
    MiddleOwnedFootIn pl.wires (balancedPolicyMiddle Lw R pl) := by
  intro x z θ p hp
  by_cases h : PoolFit Lw pl x z
  · rw [balancedPolicyMiddle_of_fit Lw R pl h] at hp
    have hm := PolicyRoot.balancedCircuit_ownedFoot F R
      (PolicyRoot.ofFit (φ := θ) h none (fun _ hc => by simp at hc)) hp
    simp only [Finset.mem_union, List.mem_toFinset, Option.toFinset_none, Finset.notMem_empty,
      or_false] at hm
    simp only [Finset.mem_union, List.mem_toFinset, PolicyPools.mem_wires]
    tauto
  · rw [balancedPolicyMiddle_of_not_fit Lw R pl h] at hp
    simp [LowGate.ownedFoot] at hp

/-- **Footprint.** The balanced middle uses only its operands and the two pools. -/
theorem balancedPolicyMiddle_footprint (F : PhaseProductLowerer.Facts Lw) (x z : Reg) (θ : Angle) :
    (balancedPolicyMiddle Lw R pl x z θ).usedQubits ⊆
      x.qubits.toFinset ∪ z.qubits.toFinset ∪ pl.X.qubits.toFinset ∪ pl.Z.qubits.toFinset := by
  intro p hp
  have hm := balancedPolicyMiddle_ownedFootIn Lw R pl F x z θ
    (LowGate.lowFootprint_subset_ownedFoot _ (LowGate.usedQubits_subset_lowFootprint _ hp))
  simp only [Finset.mem_union, List.mem_toFinset, PolicyPools.mem_wires] at hm ⊢
  tauto

theorem balancedPolicyMiddle_footprintIn (F : PhaseProductLowerer.Facts Lw) :
    MiddleFootprintIn pl.wires (balancedPolicyMiddle Lw R pl) := by
  intro x z θ q hq
  have h := balancedPolicyMiddle_footprint Lw R pl F x z θ hq
  simp only [Finset.mem_union, List.mem_toFinset, PolicyPools.mem_wires] at h ⊢
  tauto

/-- **Peak.** At a fitting pair whose operands are live and whose pools are not, the balanced
middle returns to `L` and peaks `2 + sitePeakL F R (|x|+1) (|pl.X|-1) (|z|+1) (|pl.Z|-1)`. -/
theorem balancedPolicyMiddle_fact (hP : Lw.policy.Admissible) (F : PhaseProductLowerer.Facts Lw) {x z : Reg} (h : PoolFit Lw pl x z)
    (θ : Angle) {L : Finset ℕ} (hx : regQubitSet x ⊆ L) (hz : regQubitSet z ⊆ L)
    (hpool : _root_.Disjoint L (regQubitSet pl.X ∪ regQubitSet pl.Z)) :
    WalkFact (scratchFor Lw.policy.negation) L (balancedPolicyMiddle Lw R pl x z θ)
      (2 + sitePeakL F R (regSize x + 1) (regSize pl.X - 1) (regSize z + 1)
        (regSize pl.Z - 1)) := by
  rw [balancedPolicyMiddle_of_fit Lw R pl h]
  exact PolicyRoot.balancedCircuit_fact hP F R _ (fun _ hc => by simp at hc) hx hz hpool

/-- Under `SplitFit` with the default rule the middle's site is split exactly as `balanceU`
splits it (ForShor's guard passes). -/
theorem balancedProduct_eq_balanceU {x z : Reg} (h : PoolFit Lw pl x z) (θ : Angle)
    (hs : SplitFit Lw Balanced.defaultRule pl x z) :
    ∃ hU : Lw.GateWorkspaceOK (Balanced.balanceU Balanced.defaultRule
        (Gate.PhaseProdUsing θ x z h.workspace)),
      balancedProduct Lw Balanced.defaultRule pl h θ =
        Lw.lowerGate (Balanced.balanceU Balanced.defaultRule
          (Gate.PhaseProdUsing θ x z h.workspace)) hU :=
  PolicyRoot.balancedCircuit_eq_balanceU
    (PolicyRoot.ofFit (φ := θ) h none (fun _ hc => by simp at hc)) hs

end Middle

#print axioms balance_policyMacro
#print axioms defaultPlan_step1_2048
#print axioms defaultPlan_P3_2048
#print axioms lowerGate_wellFormed
#print axioms lowerGate_ownedFoot
#print axioms qubitSupport_balance
#print axioms PolicyRoot.balancedCircuit_eval
#print axioms PolicyRoot.balancedCircuit_codeEq
#print axioms PolicyRoot.balancedCircuit_ket
#print axioms PolicyRoot.balancedCircuit_preserves
#print axioms PolicyRoot.balancedCircuit_adj_preserves
#print axioms PolicyRoot.balancedCircuit_ownedFoot
#print axioms PolicyRoot.balancedCircuit_footprint
#print axioms PolicyRoot.balancedCircuit_fact
#print axioms PolicyRoot.balancedCircuit_eq_circuit_of_width
#print axioms PolicyRoot.balancedCircuit_eq_balanceU
#print axioms sitePeak_of_width_eq
#print axioms balancedPolicyMiddle_exact
#print axioms balancedPolicyMiddle_preserves
#print axioms balancedPolicyMiddle_ownedFootIn
#print axioms balancedPolicyMiddle_footprint
#print axioms balancedPolicyMiddle_footprintIn
#print axioms balancedPolicyMiddle_fact
#print axioms balancedProduct_eq_balanceU

end Hybrid
