import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.KickPeak
import ForShor.ShorVerification.Implementation.AF.Proofs.KickPeakHand
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.AFReferenceBoard

/-!
# The J5 kick board peaks at 2048: walk predicates, node statements and the assembly (lane K, P-AF17p)

The two J5 board peaks (`KickCert.J5SemiclassicalKickPeak2048Stmt`, `J5CoherentKickPeak2048Stmt`) are proved here from
node statements, each a `Prop` `X_Stmt`:

* `site_Stmt`: a kicked macro site walks `carries` above a live set holding its operands, control, transient and the
  catalyst (both forms; any tree and lowerer).
* `qft_Stmt`, `qftPre_Stmt`: a kicked QFT walks `2 + carries` above a live set holding its register (`qftPre`: with
  the first reserve qubit already live, as Step 3 leaves the scratch's).
* `step3_Stmt`, `diff_Stmt`: the printed Step 3 and the comparator's difference block, through `lowerGateK`.
* `round_Stmt`: one multiplication on the J5 run, from a live set satisfying `J5Ctx`: returns it, peaks
  `max (step3Peak) (2 + carries)` above it, and reaches that.
* `setupSC_Stmt`, `setupCoh_Stmt`: the 2048-bit layouts satisfy `J5Ctx` at the printed base sets plus the catalyst,
  with the base set's size.

Walks are lane Q's `sf_LW` (well formed, returns `L`, bound) where an adjoint needs them, else `kW` (forward walk
`Lin → Lout`, absolute bound).
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open Shor.AF.Quotient.PQ5 (sf_LW sf_rounds sf_roundsAux sf_C2_N11b sf_C2_N12lb)

/-! ## Walk predicates -/

/-- `g` walked forwards from `Lin` ends at `Lout` and peaks at most `B`. -/
def kW (m : NegationMethod) (g : LowGate) (Lin Lout : Finset ℕ) (B : ℕ) : Prop :=
  after g true Lin = Lout ∧ peak (scratchFor m) g true Lin ≤ B

theorem kW_seq {m : NegationMethod} {a b : LowGate} {L1 L2 L3 : Finset ℕ} {B1 B2 : ℕ}
    (ha : kW m a L1 L2 B1) (hb : kW m b L2 L3 B2) : kW m (.seq a b) L1 L3 (max B1 B2) := by
  obtain ⟨a1, p1⟩ := ha
  obtain ⟨a2, p2⟩ := hb
  refine ⟨?_, ?_⟩
  · simp only [after, a1, a2]
  · simp only [peak, a1]; exact max_le_max p1 p2

theorem kW_mono {m : NegationMethod} {g : LowGate} {L1 L2 : Finset ℕ} {B B' : ℕ} (h : kW m g L1 L2 B)
    (hB : B ≤ B') : kW m g L1 L2 B' := ⟨h.1, h.2.trans hB⟩

theorem kW_of_LW {m : NegationMethod} {g : LowGate} {L : Finset ℕ} {e : ℕ} (h : sf_LW m g L e) :
    kW m g L L (L.card + e) := ⟨h.2.1, h.2.2⟩

/-- The `r` rounds of a lowered readout, each a `kW` walk returning `L`, with a live control and a `+0`
preparation (lane Q's `sf_C2_N12` for `kW`). -/
theorem kW_rounds (m : NegationMethod) (I Z H : LowGate) (U : ℕ → LowGate) (c : ℕ) (L : Finset ℕ) (e r : ℕ)
    (hc : c ∈ L) (hZ : Z = LowGate.id) (hH : H = LowGate.H c) (hI : kW m I L L L.card)
    (hU : ∀ j, kW m (U j) L L (L.card + e)) :
    MLowGate.after (sf_rounds I Z H U c r) L = L ∧
      MLowGate.peak (scratchFor m) (sf_rounds I Z H U c r) L ≤ L.card + e := by
  have hHa : after H true L = L := by subst hH; simp [after, LowGate.usedQubits, hc]
  have hHp : peak (scratchFor m) H true L = L.card := by
    subst hH; simp [peak, LowGate.usedQubits, hc]
  have hroundA : ∀ j, MLowGate.after (.seq (.unitary H) (.seq (.unitary (U j)) (.seq (.ffPhase c j)
      (.seq (.unitary H) (.measureReset c))))) L = L := by
    intro j
    simp [MLowGate.after, hHa, (hU j).1, Finset.insert_eq_of_mem hc]
  have hA : ∀ r, MLowGate.after (sf_roundsAux H U c Z r) L = L := by
    intro r
    induction r with
    | zero => simp [sf_roundsAux, MLowGate.after, hZ, after]
    | succ k ih => simp only [sf_roundsAux, MLowGate.after]; rw [ih]; exact hroundA k
  have key : ∀ r, MLowGate.peak (scratchFor m) (sf_roundsAux H U c Z r) L ≤ L.card + e := by
    intro r
    induction r with
    | zero => subst hZ; simp [sf_roundsAux, MLowGate.peak, peak]
    | succ k ih =>
        have hff : peak (scratchFor m) (LowGate.Phase c 0) true L = L.card := by
          simp [peak, LowGate.usedQubits, hc]
        have hp : MLowGate.peak (scratchFor m) (.seq (.unitary H) (.seq (.unitary (U k))
            (.seq (.ffPhase c k) (.seq (.unitary H) (.measureReset c))))) L ≤ L.card + e := by
          have h2 := (hU k).2
          simp only [MLowGate.peak, MLowGate.after, hHa, hHp, hff, (hU k).1, Finset.insert_eq_of_mem hc]
          simp only [max_le_iff]
          omega
        simp only [sf_roundsAux, MLowGate.peak]
        rw [hA k]
        exact max_le ih hp
  refine ⟨?_, ?_⟩
  · simp only [sf_rounds, MLowGate.after]; rw [hI.1]; exact hA r
  · simp only [sf_rounds, MLowGate.peak, MLowGate.after]; rw [hI.1]
    exact max_le (hI.2.trans (by omega)) (key r)

/-! ## The context of a J5 multiplication -/

/-- What one kick-form multiplication on the J5 run of `RL` needs of the live set `L` and its control `c`: the
multiplication's registers (`MulSpace`), every scope kicked in the form `f`, the run's catalyst inside `L`, its carries
outside `L` and the three reserves, the hosted transient live, register widths below the AF-B2u threshold. -/
structure J5Ctx (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (f : Form)
    (c : ℕ) (L : Finset ℕ) : Prop where
  adm : P.Admissible
  form : ∀ s, σ s = some f
  nb3 : f ≠ .b3
  mul : MulSpace RL.data RL.work RL.scratch RL.flag c L
  fits : LayoutFits f p (j5Run σ p RL).lay
  hosted : (j5Run σ p RL).lay.tFresh = false
  t_mem : (j5Run σ p RL).lay.t ∈ L
  cat_sub : regQubitSet (j5Run σ p RL).lay.cat ⊆ L
  car_apart : _root_.Disjoint (L ∪ regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve ∪
    regQubitSet RL.scratch.reserve) (regQubitSet (j5Run σ p RL).lay.car)
  dataW : (RL.data.grow 1).width < bigMstar
  workW : 2 ≤ RL.work.width ∧ RL.work.width < bigMstar
  scrW : 2 ≤ RL.scratch.width ∧ RL.scratch.width < bigMstar

/-! ## Node statements -/

/-- **site.** A kicked macro site (any tree `t`, lowerer `Lw`; scope `s` in form `f`, gadgets, hosted transient)
from a live set holding its operands, control and transient and the catalyst, the carries outside: well formed,
returns `L`, peaks at most `carries` above it. -/
abbrev site_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_ : P.Admissible) (t : ShorLoweringTree) (Lw : PhaseProductLowerer) (k : KRun)
    (s : KScope) (f : Form), k.σ s = some f → k.mode = .gadget → f ≠ .b3 → LayoutFits f k.p k.lay →
    k.lay.tFresh = false →
    ∀ (ctrl : Option ℕ) (phi : Angle) (x z : Reg) (L : Finset ℕ),
      regQubitSet x ⊆ L → regQubitSet z ⊆ L → (∀ c, ctrl = some c → c ∈ L ∧ k.lay.t ∈ L) →
      regQubitSet k.lay.cat ⊆ L → _root_.Disjoint L (regQubitSet k.lay.car) → B2uWidthsOK f x.width z.width →
        sf_LW P.negation (siteS P t Lw k 1 s ctrl phi x z) L k.lay.car.width

/-- **qft.** A kicked QFT (policy board) of a register whose active part is live and whose reserve is not, the
catalyst live, the carries apart from both: well formed, returns `L`, peaks exactly `2 + carries` above it from two
qubits. -/
abbrev qft_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_ : P.Admissible) (k : KRun) (s : KScope) (f : Form), k.σ s = some f →
    k.mode = .gadget → f ≠ .b3 → LayoutFits f k.p k.lay →
    ∀ (r : ExtReg) (h : (ofPolicyShaved P).QFTReserveOK r) (L : Finset ℕ),
      regQubitSet r.active ⊆ L → _root_.Disjoint L (regQubitSet r.reserve) → regQubitSet k.lay.cat ⊆ L →
      _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet k.lay.car) → r.width < bigMstar →
        WellFormed (lowerQFTK P .bands (ofPolicyShaved P) k s r h) true L ∧
        after (lowerQFTK P .bands (ofPolicyShaved P) k s r h) true L = L ∧
        peak (scratchFor P.negation) (lowerQFTK P .bands (ofPolicyShaved P) k s r h) true L =
          L.card + (if 2 ≤ r.width then 2 + k.lay.car.width else 0)

/-- **qftPre.** The same QFT with its first reserve qubit already live (Step 4's scratch QFT after Step 3): ends at
`L` (the qubit released), peaks `2 + carries` above `L`. -/
abbrev qftPre_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_ : P.Admissible) (k : KRun) (s : KScope) (f : Form), k.σ s = some f →
    k.mode = .gadget → f ≠ .b3 → LayoutFits f k.p k.lay →
    ∀ (r : ExtReg) (h : (ofPolicyShaved P).QFTReserveOK r) (L : Finset ℕ), 2 ≤ r.width →
      regQubitSet r.active ⊆ L → _root_.Disjoint L (regQubitSet r.reserve) → regQubitSet k.lay.cat ⊆ L →
      _root_.Disjoint (L ∪ regQubitSet r.reserve) (regQubitSet k.lay.car) → r.width < bigMstar →
        kW P.negation (lowerQFTK P .bands (ofPolicyShaved P) k s r h) (L ∪ allocBits r 1) L
          (L.card + (2 + k.lay.car.width))

/-- **step3.** The printed Step 3 through `lowerGateK` (no site, QFT or bare product in it): from a multiplication's
live set, ends with the scratch's first reserve qubit live, peaks `step3Peak` above `L`. -/
abbrev step3_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_ : P.Admissible) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)
    (N : ℕ) (D W S : ExtReg) (flag c : ℕ) (L : Finset ℕ) (_hs4 : CmpLtNWWorkspace N (D.grow 1) W S flag),
    MulSpace D W S flag c L →
    ∀ h : (ofPolicyShaved P).GateWorkspaceOK (_root_.Shor.step3 N (D.grow 1) S flag),
      after (lowerGateK P t (ofPolicyShaved P) k rho cls (_root_.Shor.step3 N (D.grow 1) S flag) h) true L =
          L ∪ allocBits S 1 ∧
        peak (scratchFor P.negation)
          (lowerGateK P t (ofPolicyShaved P) k rho cls (_root_.Shor.step3 N (D.grow 1) S flag) h) true L =
          L.card + step3Peak P.negation S.width

/-- **diff.** The comparator's printed difference block through `lowerGateK`, forwards and backwards: returns `L`,
peaks `1 + negationScratch` above it. -/
abbrev diff_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (_ : P.Admissible) (t : ShorLoweringTree) (k : KRun) (rho : ℚ) (cls : Classifier)
    (D W S : ExtReg) (hcap : D.CanGrow 1) (L : Finset ℕ), regQubitSet D.active ⊆ L → regQubitSet S.active ⊆ L →
    _root_.Disjoint L (regQubitSet D.reserve) →
    ∀ (d : Bool) (h : (ofPolicyShaved P).GateWorkspaceOK (cmpLtNWDifference D W S hcap)),
      after (lowerGateK P t (ofPolicyShaved P) k rho cls (cmpLtNWDifference D W S hcap) h) d L = L ∧
        peak (scratchFor P.negation) (lowerGateK P t (ofPolicyShaved P) k rho cls (cmpLtNWDifference D W S hcap) h)
          d L = L.card + (1 + negationScratch P.negation S.width)

/-- **round.** One multiplication on the J5 run of `RL` from a live set satisfying `J5Ctx`: returns `L`, peaks
`max (step3Peak) (2 + carries)` above it, and reaches that. -/
abbrev round_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (f : Form) (c : ℕ)
    (L : Finset ℕ), J5Ctx P σ p RL f c L →
    ∀ (a N : ℕ) (hw : ModMulCircuitWorkspaceOK RL.data RL.work)
      (hs4 : CmpLtNWWorkspace N (RL.data.grow 1) RL.work RL.scratch RL.flag)
      (h : (ofPolicyShaved P).GateWorkspaceOK (CmodMulInPlaceCore a N c RL.data RL.work RL.scratch RL.flag hw hs4)),
      kW P.negation (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
          (CmodMulInPlaceCore a N c RL.data RL.work RL.scratch RL.flag hw hs4) h) L L
        (L.card + max (step3Peak P.negation RL.scratch.width) (2 + (j5Run σ p RL).lay.car.width)) ∧
      L.card + max (step3Peak P.negation RL.scratch.width) (2 + (j5Run σ p RL).lay.car.width) ≤
        peak (scratchFor P.negation) (lowerGateK P .bands (ofPolicyShaved P) (j5Run σ p RL) 1 (j5Classifier RL)
          (CmodMulInPlaceCore a N c RL.data RL.work RL.scratch RL.flag hw hs4) h) true L

/-- **setupSC.** The semiclassical 2048-bit layout, any scopes: the multiplication's registers at the printed base
set plus the run's catalyst, the hosted transient and the catalyst live, the carries apart from the live set and the
three reserves, the register widths, the size of the live set, nonempty exponent and data registers. -/
abbrev setupSC_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams), 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
      let RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048
      let c := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048
      let k := j5Run σ p RL
      let L0 := orderFindingBaseSetSC c RL.data RL.work RL.scratch RL.flag ∪ regQubitSet k.lay.cat
      MulSpace RL.data RL.work RL.scratch RL.flag c L0 ∧ k.lay.t ∈ L0 ∧
        _root_.Disjoint (L0 ∪ regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve ∪
          regQubitSet RL.scratch.reserve) (regQubitSet k.lay.car) ∧
        (RL.data.grow 1).width < bigMstar ∧ (2 ≤ RL.work.width ∧ RL.work.width < bigMstar) ∧
        (2 ≤ RL.scratch.width ∧ RL.scratch.width < bigMstar) ∧
        L0.card = 8796 + regSize k.lay.cat ∧ 0 < regSize RL.x.active ∧ 0 < regSize RL.data.active

/-- **setupCoh.** The coherent 2048-bit layout (`ReferenceAF.allocateLayout`), any scopes: the same at `baseSet` plus
the catalyst for every exponent qubit as control, the exponent register live with its reserve apart from the live set
and the carries, its width, the size of the live set. -/
abbrev setupCoh_Stmt : Prop :=
  ∀ (P : ShorLoweringPolicy), P.Admissible →
    ∀ (σ : KScopes) (p : KParams), 4 ≤ p.W → p.W ≤ 64 →
    ∀ inst : ShorOrderFindingInstance, Is2048Bit inst.N →
      let RL := ReferenceAF.allocateLayout (ofPolicyShaved P) inst Reference.m2048
      let k := j5Run σ p RL
      let L0 := ReferenceAF.baseSet (ofPolicyShaved P) inst Reference.m2048 ∪ regQubitSet k.lay.cat
      (∀ c ∈ RL.x.active.qubits, MulSpace RL.data RL.work RL.scratch RL.flag c L0) ∧ k.lay.t ∈ L0 ∧
        _root_.Disjoint (L0 ∪ regQubitSet RL.x.reserve ∪ regQubitSet (RL.data.grow 1).reserve ∪
          regQubitSet RL.work.reserve ∪ regQubitSet RL.scratch.reserve) (regQubitSet k.lay.car) ∧
        (RL.data.grow 1).width < bigMstar ∧ (2 ≤ RL.work.width ∧ RL.work.width < bigMstar) ∧
        (2 ≤ RL.scratch.width ∧ RL.scratch.width < bigMstar) ∧
        regQubitSet RL.x.active ⊆ L0 ∧ _root_.Disjoint L0 (regQubitSet RL.x.reserve) ∧
        (2 ≤ RL.x.width ∧ RL.x.width < bigMstar) ∧ RL.x.width = Reference.referenceXWidth inst ∧
        L0.card = Reference.referenceXWidth inst + 8795 + regSize k.lay.cat

/-- The J5 board-peak nodes. -/
structure J5PeakNodes : Prop where
  site : site_Stmt
  qft : qft_Stmt
  qftPre : qftPre_Stmt
  step3 : step3_Stmt
  diff : diff_Stmt
  round : round_Stmt
  setupSC : setupSC_Stmt
  setupCoh : setupCoh_Stmt

theorem sf_width_interval_lk (lo n : ℕ) : (Reg.interval lo n).width = n := regSize_interval lo n

/-! ## Leaf scopes and the run layout -/

theorem leafScopes_form {l : PhaseLeaf} {f : Form} (h : LeafForm l f) :
    (∀ s, leafScopes l s = some f) ∧ f ≠ .b3 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨c, k, r, rfl, rfl⟩
  · exact ⟨fun s => by cases s <;> rfl, fun h => by cases h⟩
  · refine ⟨fun s => ?_, fun h => by cases h⟩
    cases k <;> cases s <;> rfl

theorem j5Run_lay (σ : KScopes) (p : KParams) (RL : Reference.ReferenceShorLayout) (f : Form)
    (hσ : ∀ s, σ s = some f) (hf : f ≠ .b3) (hW : 4 ≤ p.W) (mode : KMode) :
    LayoutFits f p (j5Run σ p RL mode).lay ∧ (j5Run σ p RL mode).lay.tFresh = false ∧
      regSize (j5Run σ p RL mode).lay.cat = catW f p.W ∧ (j5Run σ p RL mode).lay.car.width = carW f p.W := by
  have e : σ = fun _ => some f := funext hσ
  subst e
  cases f with
  | b3 => exact absurd rfl hf
  | b2u =>
    simp only [j5Run, runLayout, KScopes.anyB2r, KScope.all, KLayout.above, List.any_cons, List.any_nil]
    simp only [Bool.or_false, Bool.or_self, Bool.not_true, Bool.false_eq_true, ite_false,
      Option.isNone_some, LayoutFits, catW, carW, regSize_interval, sf_width_interval_lk]
    exact ⟨⟨hW, Reference.interval_disjoint_of_end_le (le_refl _), by simp, by simp⟩, by simp, by simp, by simp⟩
  | b2r j =>
    simp only [j5Run, runLayout, KScopes.anyB2r, KScope.all, KLayout.above, List.any_cons, List.any_nil]
    simp only [Bool.or_false, Bool.or_self, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, Option.isNone_some, LayoutFits, catW, carW, regSize_interval,
      sf_width_interval_lk]
    exact ⟨⟨hW, Reference.interval_disjoint_of_end_le (le_refl _), by simp, by simp⟩, by simp, by simp, by simp⟩

/-- `J5Ctx` from the setup facts. -/
theorem J5Ctx.mk' {P : ShorLoweringPolicy} {σ : KScopes} {p : KParams} {RL : Reference.ReferenceShorLayout}
    {f : Form} {c : ℕ} {L : Finset ℕ} (hAdm : P.Admissible) (hσ : ∀ s, σ s = some f) (hf : f ≠ .b3)
    (hW : 4 ≤ p.W) (hmul : MulSpace RL.data RL.work RL.scratch RL.flag c L) (ht : (j5Run σ p RL).lay.t ∈ L)
    (hcat : regQubitSet (j5Run σ p RL).lay.cat ⊆ L)
    (hcar : _root_.Disjoint (L ∪ regQubitSet (RL.data.grow 1).reserve ∪ regQubitSet RL.work.reserve ∪
      regQubitSet RL.scratch.reserve) (regQubitSet (j5Run σ p RL).lay.car))
    (hd : (RL.data.grow 1).width < bigMstar) (hw : 2 ≤ RL.work.width ∧ RL.work.width < bigMstar)
    (hs : 2 ≤ RL.scratch.width ∧ RL.scratch.width < bigMstar) : J5Ctx P σ p RL f c L :=
  ⟨hAdm, hσ, hf, hmul, (j5Run_lay σ p RL f hσ hf hW .gadget).1, (j5Run_lay σ p RL f hσ hf hW .gadget).2.1, ht,
    hcat, hcar, hd, hw, hs⟩

/-! ## The semiclassical assembly -/

theorem step3Peak_oneQubit (w : ℕ) : step3Peak .oneQubit w = 3 := rfl

/-- **The semiclassical J5 kick board peak** from the round and setup nodes. -/
theorem j5_semiclassical_peak_of (hR : round_Stmt) (hS : setupSC_Stmt) (P : ShorLoweringPolicy) :
    J5SemiclassicalKickPeak2048Stmt P := by
  intro hAdm hNeg l f p hLF hW4 hW64 inst hN
  dsimp only
  obtain ⟨hσ, hf⟩ := leafScopes_form hLF
  obtain ⟨-, -, hcatW, hcarW⟩ := j5Run_lay (leafScopes l) p
    (PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048) f hσ hf hW4 .gadget
  obtain ⟨hmul, ht, hcar, hd, hw, hs, hcard, hx0, hd0⟩ := hS P hAdm (leafScopes l) p hW4 hW64 inst hN
  set RL := PhaseProductLowerer.Reference.allocateReferenceLayout (ofPolicyShaved P) inst Reference.m2048 with hRL
  set c := PhaseProductLowerer.Reference.referenceControl (ofPolicyShaved P) inst Reference.m2048 with hc
  set L0 := orderFindingBaseSetSC c RL.data RL.work RL.scratch RL.flag ∪
    regQubitSet (j5Run (leafScopes l) p RL).lay.cat with hL0
  have hctx : J5Ctx P (leafScopes l) p RL f c L0 :=
    J5Ctx.mk' hAdm hσ hf hW4 hmul ht Finset.subset_union_right hcar hd hw hs
  obtain ⟨I, Z, U, hM, hZ, ⟨q, hq, hI⟩, hU⟩ :=
    sf_C2_N11b P (leafScopes l) p inst Reference.m2048 .gadget hd0
  have hcL : c ∈ L0 := hctx.mul.ctrl_mem
  have hE : ∀ j, kW P.negation (U j) L0 L0 (L0.card + max 3 (2 + carW f p.W)) ∧
      L0.card + max 3 (2 + carW f p.W) ≤ peak (scratchFor P.negation) (U j) true L0 := by
    intro j
    obtain ⟨hj, hUj⟩ := hU j
    rw [hUj]
    have := hR P (leafScopes l) p RL f c L0 hctx _ _ _ _ hj
    rw [hNeg, step3Peak_oneQubit, hcarW] at this
    rw [hNeg]
    exact this
  have hqI : kW P.negation I L0 L0 L0.card := by
    rw [hI]
    have hqL : q ∈ L0 := hctx.mul.data_active_live (by simp only [regQubitSet, List.mem_toFinset]; exact hq)
    exact ⟨by simp [after, LowGate.usedQubits, hqL], by simp [peak, LowGate.usedQubits, hqL]⟩
  have hup := kW_rounds P.negation I Z _ U c L0 (max 3 (2 + carW f p.W)) (regSize RL.x.active) hcL hZ rfl hqI
    (fun j => (hE j).1)
  have hdn := sf_C2_N12lb P.negation I Z _ U c L0 (regSize RL.x.active) hcL hZ rfl hqI.1
    (fun j => (hE j).1.1) 0 hx0
  unfold MLowGate.peakQubitsFor
  rw [hM, ← hcatW, ← hcard]
  exact le_antisymm hup.2 (le_trans (hE 0).2 hdn)

end Shor.AF.SF17p
