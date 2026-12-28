import ForShor.Lowering.Tree.Node.Arith
import ForShor.Lowering.Tree.ChannelPhase
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Lowering
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Peak
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.LowererQFT
import ForShor.ShorVerification.Implementation.Compiler.Proofs.ConstArithmetic

/-!
# Node lemmas for the Fourier family, the one-bit readout and the constant comparator

The `node_sound_*` validators of the coherent QFT, the semiclassical (one-bit) order-finding
readout, the constant comparator and the flag-controlled constant subtraction, each
instantiating `Node/Template.lean`'s `NodeSoundStatement` at every width in `inRange`.

Each contract's `den` is the library's own lowering and its cost fields are the library's walks.

* the QFT applies SYNTHESISED rotations, so it is not an exact construction: its node carries
  its error ledger as a parameter, and `node_sound_qft_opNorm` discharges the obligation at a
  channel cost environment from an operator-norm bound against the ideal UP TO A GLOBAL PHASE
  (`OpNormErrUpToPhase`: a synthesised word fixes its determinant, so only that form is
  attainable at a non-quarter angle). Its gate-count bound
  is an asymptotic bound and never a cost (`node_qft_count_not_exact`);
* the readout is the one construction here that contains MEASUREMENT: its contract is
  `coherent = false`, `adjointable = false`, `conn_ctrl` and `conn_adj` refuse it, and the
  one-bit property (a single recycled control qubit, measured `m` times, no other qubit
  measured) is `node_readout_one_bit`. Its live-set return and peak are the library's
  (`semiclassical_peak_eq`);
* the comparator and the controlled subtraction are rotation-free, hence EXACT (`ExactLow`), so
  their nodes need no error hypothesis at all: `CostEnv.errSound_exact` gives them the empty
  ledger, for every `CostEnv`.
-/

namespace ForShor.Lowering.Tree

open Shor

/-! ## The coherent QFT -/

/-- The QFT register at each width. -/
structure QFTRegs where
  r : ℕ → ExtReg

/-- Admissibility of a QFT node: the lowerer's policy is admissible, the reserve fits, the
active register is live and the reserve is not. -/
def qftWf (Lw : PhaseProductLowerer) (R : QFTRegs) (_p : Params) (ctx : Ctx) : Prop :=
  Lw.policy.Admissible ∧ Nonempty (Lw.QFTReserveOK (R.r ctx.n)) ∧
    regQubitSet (R.r ctx.n).active ⊆ ctx.live ∧
    _root_.Disjoint ctx.live (regQubitSet (R.r ctx.n).reserve)

/-- The QFT node: `PhaseProductLowerer.lowerQFT`, carrying the error ledger `e` its rotations
owe. The QFT is NOT a rotation-free construction: its controlled phases are synthesised, so the
node is stated with the ledger as a parameter and the provider's obligation is that the ledger
accounts for the construction (`CostEnv.errSound`). `e = []` is the special case of an exactly
realised phase (the ideal substitution fixes the construction), never an assumption that every
unitary is exact. No controlled form is offered. -/
def qftContract (E : CostEnv) (Lw : PhaseProductLowerer) (R : QFTRegs)
    (hws : ∀ n, Lw.QFTReserveOK (R.r n)) (e : List ErrorItem) (_p : Params) (ctx : Ctx) :
    NodeContract :=
  { unitaryNodeContract E (.unitary (Lw.lowerQFT (R.r ctx.n) (hws ctx.n))) ctx.live with
    err := e
    ctrl? := none }

/-! ## The semiclassical (one-bit) readout -/

/-- The registers of one semiclassical order-finding readout at each width. -/
structure ReadoutRegs where
  a : ℕ
  N : ℕ
  c : ℕ
  m : ℕ → ℕ
  y : ℕ → ExtReg
  work : ℕ → ExtReg
  scratch : ℕ → ExtReg
  flag : ℕ → ℕ

/-- The readout node: `PhaseProductLowerer.orderFindingSemiclassicalLow`, an `MLowGate` with
`m` measurements and `m` record-controlled phases. It is NOT coherent: `clean` and `coherent`
are the fields the contract declares, and the node lemma must prove `coherent = false` and the
`measureReset` steps really present. -/
def readoutContract (E : CostEnv) (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n)))
    (_p : Params) (ctx : Ctx) : NodeContract :=
  { unitaryNodeContract E
      (Lw.orderFindingSemiclassicalLow R.a R.N R.c (R.m ctx.n) (R.y ctx.n) (R.work ctx.n)
        (R.scratch ctx.n) (R.flag ctx.n) (hw ctx.n) (hs4 ctx.n) (hws ctx.n)) ctx.live with
    coherent := false
    adjointable := false
    ctrl? := none }

/-! ## The constant comparator and the controlled constant subtraction -/

/-- The registers of a constant comparator at each width. -/
structure CmpRegs where
  N : ℕ
  data : ℕ → ExtReg
  scratch : ℕ → ExtReg
  flag : ℕ → ℕ

/-- The comparator node: `lowerCmpGeConst`. Its controlled form is not offered here (the
`flag` already carries the control role); `conn_ctrl` compatibility is the `ctrl? = none`
refusal, which the node lemma states. -/
def cmpContract (E : CostEnv) (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n))
    (_p : Params) (ctx : Ctx) : NodeContract :=
  { unitaryNodeContract E
      (.unitary (lowerCmpGeConst R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n)
        (h ctx.n))) ctx.live with
    ctrl? := none }

/-- The controlled constant subtraction node: `lowerCSubConst`, flag-controlled. -/
def csubContract (E : CostEnv) (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n))
    (_p : Params) (ctx : Ctx) : NodeContract :=
  { unitaryNodeContract E
      (.unitary (lowerCSubConst R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n)
        (h ctx.n))) ctx.live with
    controlled := true
    ctrl? := none }




/-- Active qubits `0..w-1`, reserve qubits `w..w+R-1`. -/
def qftReg (w R : ℕ) : ExtReg :=
  ⟨⟨List.range w, List.nodup_range⟩, ⟨List.range' w R, List.nodup_range'⟩, by
    intro x hx hy
    simp only [List.mem_range, List.mem_range'_1] at hx hy
    omega⟩

theorem qftReg_width (w R : ℕ) : (qftReg w R).width = w := by
  simp [qftReg, ExtReg.width, regSize, Reg.width]
theorem qftReg_cap (w R : ℕ) : (qftReg w R).capacity = R := by
  simp [qftReg, ExtReg.capacity, regSize, Reg.width]
theorem qftReg_ok (need : ℕ → ℕ × ℕ) (w : ℕ) :
    QFTReserveOKOf need (qftReg w ((need w).1 + (need w).2)) := by
  constructor; rw [qftReg_width, qftReg_cap]
theorem qftReg_active (w R : ℕ) : regQubitSet (qftReg w R).active = Finset.range w := by
  ext x; simp [qftReg, regQubitSet]
theorem qftReg_reserve (w R : ℕ) : regQubitSet (qftReg w R).reserve = Finset.Ico w (w + R) := by
  ext x; simp [qftReg, regQubitSet, List.mem_range'_1]


section identityChannel
variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

theorem idealLow_identity (u : LowGate) : idealLow (fun l => l) u = u := by
  induction u <;> simp [idealLow, *]
theorem idealM_identity (g : MLowGate) : idealM (fun l => l) (fun m => m) g = g := by
  induction g <;> simp [idealM, idealLow_identity, *]

/-- The error item `[]` is sound for EVERY denotation in the channel environment with identity
rewrites (uninformative: this is why `err = []` carries no exactness evidence, only soundness). -/
theorem channel_errSound_nil_of_id (E₀ : CostEnv) (U : LowUnitary qs) (g : MLowGate) :
    (channelCostEnv E₀ U (fun l => l) (fun m => m) (fun _ _ => rfl)).errSound [] g := by
  show Close qs (ledgerTV []) g (idealM _ _ g)
  rw [idealM_identity]
  intro b c _
  simp [ledgerTV, sf_tvB_self]
end identityChannel

/-! ## The coherent QFT node -/

open QubitCount in
theorem qft_peak_half (E : CostEnv) (Lw : PhaseProductLowerer)
    (need : ℕ → ℕ → ℕ) (hW : PhaseProductLowerer.PlanWalk Lw need) (R : QFTRegs)
    (hws : ∀ n, Lw.QFTReserveOK (R.r n)) (e : List ErrorItem)
    (hneg : E.negation = Lw.policy.negation)
    (p : Params) (ctx : Ctx) (hwf : qftWf Lw R p ctx) :
    (qftContract E Lw R hws e p ctx).peak ctx.live
      = ctx.live.card + Rec.qftPeakOf need (R.r ctx.n).width := by
  obtain ⟨hP, _, hact, hres⟩ := hwf
  obtain ⟨ha, hp, hwfd⟩ := qftPeak_claimL Lw need hW hP (R.r ctx.n) (hws ctx.n) ctx.live hact hres
  show MLowGate.peakQubitsFor E.negation _ _ = _
  rw [hneg]; exact hp


open QubitCount in
/-- **The QFT node, for every `CostEnv`, with its error ledger as a parameter.** The lowered QFT
applies synthesised controlled rotations, so it is not an exact construction and the node is
NOT stated with an empty ledger: the provider delivers the ledger `e` and the obligation
`E.errSound e den`, exactly what `CostEnv` means by a sound ledger. `node_sound_qft_opNorm`
discharges it at the channel environment from an operator-norm bound on the lowered QFT against
its ideal; `node_sound_qft_exact_ideal` is the special case where the ideal substitution fixes
the construction, where the ledger is empty.

The second half is the peak link: under `E.negation = Lw.policy.negation` the contract's peak is
the library's `ctx.live.card + Rec.qftPeakOf need (R.r ctx.n).width` (`qftPeak_claimL`). -/
theorem node_sound_qft (E : CostEnv) (Lw : PhaseProductLowerer)
    (need : ℕ → ℕ → ℕ) (hW : PhaseProductLowerer.PlanWalk Lw need) (R : QFTRegs)
    (hws : ∀ n, Lw.QFTReserveOK (R.r n)) (e : List ErrorItem)
    (herr : ∀ n, E.errSound e (.unitary (Lw.lowerQFT (R.r n) (hws n)))) :
    NodeSoundStatement E (qftWf Lw R) (qftContract E Lw R hws e) ∧
      (E.negation = Lw.policy.negation → ∀ (p : Params) (ctx : Ctx), qftWf Lw R p ctx →
        (qftContract E Lw R hws e p ctx).peak ctx.live
          = ctx.live.card + Rec.qftPeakOf need (R.r ctx.n).width) := by
  refine ⟨?_, ?_⟩
  · intro p ctx hwf
    obtain ⟨hP, _, hact, hres⟩ := hwf
    obtain ⟨ha, _, hwfd⟩ := qftPeak_claimL Lw need hW hP (R.r ctx.n) (hws ctx.n) ctx.live hact hres
    exact honours_unitaryNodeContract E _ e (herr ctx.n) ctx.live ha hwfd
  · intro hneg p ctx hwf
    exact qft_peak_half E Lw need hW R hws e hneg p ctx hwf

/-- **The QFT node at the channel environment, with the rotations' error item.** When the
lowered QFT is within `ε` in operator norm of its ideal up to a global phase (the ideal substitution `f` replacing
each synthesised leaf by the angle it approximates), the node is sound with the one-item ledger
`[⟨name, OperatorNorm, ε⟩]`. This is the route by which the QFT's rotations are PAID FOR, not
assumed away. -/
theorem node_sound_qft_opNorm {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] (E₀ : CostEnv) (U : LowUnitary qs) (f : LowGate → LowGate)
    (fm : MLowGate → MLowGate) (hf : ∀ l, ExactLow l → f l = l) (name : String) {ε : ℚ}
    (hε : 0 ≤ ε) (Lw : PhaseProductLowerer)
    (need : ℕ → ℕ → ℕ) (hW : PhaseProductLowerer.PlanWalk Lw need) (R : QFTRegs)
    (hws : ∀ n, Lw.QFTReserveOK (R.r n))
    (hop : ∀ n, OpNormErrUpToPhase qs ε (Lw.lowerQFT (R.r n) (hws n))
      (idealLow f (Lw.lowerQFT (R.r n) (hws n)))) :
    NodeSoundStatement (channelCostEnv E₀ U f fm hf) (qftWf Lw R)
      (qftContract (channelCostEnv E₀ U f fm hf) Lw R hws
        [⟨name, ErrUnit.OperatorNorm, ε⟩]) :=
  (node_sound_qft _ Lw need hW R hws _
    (fun n => errSound_of_opNorm_phase E₀ U f fm hf name hε (hop n))).1

/-- The special case where the ideal substitution fixes the lowered QFT itself (its phases are
realised exactly): then, and only then, the ledger is empty. -/
theorem node_sound_qft_exact_ideal {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] (E₀ : CostEnv) (U : LowUnitary qs) (f : LowGate → LowGate)
    (fm : MLowGate → MLowGate) (hf : ∀ l, ExactLow l → f l = l) (Lw : PhaseProductLowerer)
    (need : ℕ → ℕ → ℕ) (hW : PhaseProductLowerer.PlanWalk Lw need) (R : QFTRegs)
    (hws : ∀ n, Lw.QFTReserveOK (R.r n))
    (hid : ∀ n, idealLow f (Lw.lowerQFT (R.r n) (hws n)) = Lw.lowerQFT (R.r n) (hws n)) :
    NodeSoundStatement (channelCostEnv E₀ U f fm hf) (qftWf Lw R)
      (qftContract (channelCostEnv E₀ U f fm hf) Lw R hws []) :=
  (node_sound_qft _ Lw need hW R hws []
    (fun n => by
      show Close qs (ledgerTV []) (.unitary (Lw.lowerQFT (R.r n) (hws n)))
        (idealM f fm (.unitary (Lw.lowerQFT (R.r n) (hws n))))
      rw [sf_ledgerTV_nil]
      intro x c _
      simp [idealM, hid n, sf_tvB_self])).1


theorem qftContract_den (E : CostEnv) (Lw : PhaseProductLowerer) (R : QFTRegs)
    (hws : ∀ n, Lw.QFTReserveOK (R.r n)) (e : List ErrorItem) (p : Params) (ctx : Ctx) :
    (qftContract E Lw R hws e p ctx).den = .unitary (Lw.lowerQFT (R.r ctx.n) (hws ctx.n)) := rfl

theorem qftContract_tExact (E : CostEnv) (Lw : PhaseProductLowerer) (R : QFTRegs)
    (hws : ∀ n, Lw.QFTReserveOK (R.r n)) (e : List ErrorItem) (p : Params) (ctx : Ctx) :
    (qftContract E Lw R hws e p ctx).tExact =
      E.tOfToffoli * (toffoliCount E.negation (qftContract E Lw R hws e p ctx).den : ℚ)
        + ((rotationAnglesM (qftContract E Lw R hws e p ctx).den).map E.tOfAngle).sum := rfl

theorem qftContract_ctrl_none (E : CostEnv) (Lw : PhaseProductLowerer) (R : QFTRegs)
    (hws : ∀ n, Lw.QFTReserveOK (R.r n)) (e : List ErrorItem) (p : Params) (ctx : Ctx) :
    (qftContract E Lw R hws e p ctx).ctrl? = none := rfl


theorem qft_reserve_satisfiable (Lw : PhaseProductLowerer) (hP : Lw.policy.Admissible) :
    ∃ R : QFTRegs, (∀ n, Lw.QFTReserveOK (R.r n)) ∧
      ∀ (p : Params) (ctx : Ctx), ctx.live = Finset.range ctx.n → qftWf Lw R p ctx := by
  refine ⟨⟨fun n => qftReg n ((Lw.qftWorkspaceNeed n).1 + (Lw.qftWorkspaceNeed n).2)⟩,
    fun n => qftReg_ok _ n, ?_⟩
  intro p ctx hl
  refine ⟨hP, ⟨qftReg_ok _ ctx.n⟩, ?_, ?_⟩
  · show regQubitSet (qftReg _ _).active ⊆ ctx.live
    rw [qftReg_active, hl]
  · show _root_.Disjoint ctx.live (regQubitSet (qftReg _ _).reserve)
    rw [qftReg_reserve, hl, Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_range, Finset.mem_Ico] at hx hy
    omega

/-- The node's hypotheses are jointly satisfiable at a policy instance: a register whose active
part is the live set and whose reserve is fresh, with the provider's ledger `e`. -/
theorem qft_node_instance (P : ShorLoweringPolicy) (hP : P.Admissible) (E : CostEnv)
    (e : List ErrorItem) (herr : ∀ g : LowGate, E.errSound e (.unitary g)) :
    ∃ (R : QFTRegs) (hws : ∀ n, (PhaseProductLowerer.ofPolicy P).QFTReserveOK (R.r n)),
      NodeSoundStatement E (qftWf (PhaseProductLowerer.ofPolicy P) R)
        (qftContract E (PhaseProductLowerer.ofPolicy P) R hws e) ∧
      ∀ (p : Params) (ctx : Ctx), ctx.live = Finset.range ctx.n →
        qftWf (PhaseProductLowerer.ofPolicy P) R p ctx := by
  obtain ⟨R, hws, hwf⟩ := qft_reserve_satisfiable (PhaseProductLowerer.ofPolicy P) hP
  exact ⟨R, hws, (node_sound_qft E _ _ (PhaseProductLowerer.ofPolicy_walk P) R hws e
    (fun _ => herr _)).1, hwf⟩


theorem node_qft_construction (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (E : CostEnv) (Lw : PhaseProductLowerer) (R : QFTRegs)
    (hws : ∀ n, Lw.QFTReserveOK (R.r n)) (e : List ErrorItem) (p : Params) (ctx : Ctx) :
    (qftContract E Lw R hws e p ctx).den = .unitary (Lw.lowerQFT (R.r ctx.n) (hws ctx.n)) ∧
      Lw.LowerQFTCorrect qs (R.r ctx.n) :=
  ⟨rfl, PhaseProductLowerer.lowerQFT_correct qs Lw (R.r ctx.n)⟩

/-! ## The gate-count bound is not an exact count -/

/-- The standard `k = 2` policy, the instance of the honesty control below. -/
def qftP2 : ShorLoweringPolicy := standardPolicy 2 (by decide)

theorem qftP2_admissible : qftP2.Admissible := standardPolicy_admissible 2 (by decide)

/-- The policy's register for a QFT of width `w`, with the reserve its lowering needs. -/
def qftP2Reg (w : ℕ) : ExtReg :=
  qftReg w ((Policy.qftWorkspaceNeed qftP2 w).1 + (Policy.qftWorkspaceNeed qftP2 w).2)

theorem qftP2Reg_ok (w : ℕ) : Policy.QFTReserveOK qftP2 (qftP2Reg w) := qftReg_ok _ w

/-- The lowered QFT on one qubit costs `1` under the policy's own cost model. -/
theorem qftP2_gateCount_one :
    LowGate.gateCount qftP2.resourceModel.toCostModel
      (Policy.lowerQFT qftP2 (qftP2Reg 1) (qftP2Reg_ok 1)) = 1 := by
  decide +kernel

/-- The lowered QFT on two qubits costs `22` under the policy's own cost model. -/
theorem qftP2_gateCount_two :
    LowGate.gateCount qftP2.resourceModel.toCostModel
      (Policy.lowerQFT qftP2 (qftP2Reg 2) (qftP2Reg_ok 2)) = 22 := by
  decide +kernel

/-- The policy's gate exponent is `log 3 / log 2` (`k = 2`, `2k - 1 = 3`). -/
theorem qftP2_gateExponent : qftP2.gateExponent = Real.log 3 / Real.log 2 := by
  have h : qftP2.bands.head?.map (fun b => b.table.k) = some 2 := by rfl
  unfold ShorLoweringPolicy.gateExponent
  rcases hb : qftP2.bands.head? with _ | b
  · rw [hb] at h; simp at h
  · rw [hb] at h
    simp only [Option.map_some, Option.some.injEq] at h
    simp only [h]
    norm_num

/-- `2 ^ (log 3 / log 2) = 3`. -/
theorem two_rpow_qftP2_gateExponent : Real.rpow (2 : ℝ) qftP2.gateExponent = 3 := by
  rw [qftP2_gateExponent]
  have h2 : Real.log 2 ≠ 0 := by positivity
  show (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ h2,
    Real.exp_log (by norm_num : (0 : ℝ) < 3)]

/-- **Honesty control.** The library's `Policy.qftGateCountBound` is an ASYMPTOTIC BOUND, not a
count. At the standard `k = 2` policy:

* the library supplies a constant `C > 0` with `gateCount ≤ C · w ^ gateExponent` at every width
  `w ≥ 1` (the bound as `Policy.lowerQFT_gateCountFor_bound` proves it, threshold `1`);
* for EVERY constant `C` with that property, the bound's value at width `1` STRICTLY EXCEEDS the
  lowering's gate count there: width `2` forces `22 ≤ 3·C`, so `C·1 ≥ 22/3 > 1`.

So the node cannot take the bound as a cost; `qftContract_tExact` shows the node's `tExact` is
the walk's own Toffoli and rotation charge, with the bound nowhere in it. -/
theorem node_qft_count_not_exact :
    (∃ C : ℝ, 0 < C ∧ ∀ (r : ExtReg) (hws : Policy.QFTReserveOK qftP2 r), 1 ≤ r.width →
        (LowGate.gateCount qftP2.resourceModel.toCostModel (Policy.lowerQFT qftP2 r hws) : ℝ)
          ≤ C * Real.rpow r.width qftP2.gateExponent) ∧
    ∀ C : ℝ, (∀ (r : ExtReg) (hws : Policy.QFTReserveOK qftP2 r), 1 ≤ r.width →
        (LowGate.gateCount qftP2.resourceModel.toCostModel (Policy.lowerQFT qftP2 r hws) : ℝ)
          ≤ C * Real.rpow r.width qftP2.gateExponent) →
      (qftP2Reg 1).width = 1 ∧
      (LowGate.gateCount qftP2.resourceModel.toCostModel
          (Policy.lowerQFT qftP2 (qftP2Reg 1) (qftP2Reg_ok 1)) : ℝ)
        < C * Real.rpow (qftP2Reg 1).width qftP2.gateExponent := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC, hbound⟩ := Policy.qftPlanGateCountFor_bound qftP2.negation qftP2
      qftP2.gateExponent qftP2.one_lt_gateExponent
      (Policy.signedPhaseProductGateCountFor_gateExponent_bound qftP2.negation qftP2
        qftP2_admissible)
    exact ⟨C, hC, fun r hws hn =>
      hbound r.active (Policy.qftXWork qftP2 r) (Policy.qftZWork qftP2 r)
        hws.explicitWorkspace hn⟩
  · intro C hC
    have hw1 : (qftP2Reg 1).width = 1 := qftReg_width _ _
    have hw2 : (qftP2Reg 2).width = 2 := qftReg_width _ _
    have h2 := hC (qftP2Reg 2) (qftP2Reg_ok 2) (by rw [hw2]; norm_num)
    rw [qftP2_gateCount_two, hw2] at h2
    have h2' : ((22 : ℕ) : ℝ) ≤ C * 3 := by
      rw [← two_rpow_qftP2_gateExponent]; exact_mod_cast h2
    refine ⟨hw1, ?_⟩
    rw [qftP2_gateCount_one, hw1]
    have h1 : Real.rpow ((1 : ℕ) : ℝ) qftP2.gateExponent = 1 := by
      show ((1 : ℕ) : ℝ) ^ qftP2.gateExponent = 1
      rw [Nat.cast_one, Real.one_rpow]
    rw [h1]
    push_cast at h2' ⊢
    linarith

/-- The qubits measured (and reset), in order. -/
def measQubits : MLowGate → List ℕ
  | .unitary _ => []
  | .seq a b => measQubits a ++ measQubits b
  | .measureReset q => [q]
  | .ffPhase _ _ => []

/-- `measQubits` on the source language. -/
def measQubitsG : MGate → List ℕ
  | .unitary _ => []
  | .seq a b => measQubitsG a ++ measQubitsG b
  | .measureReset q => [q]
  | .ffPhase _ _ => []

/-- The lowered den of the readout node at width `n` (the very term of `readoutContract`). -/
def readoutDen (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n)))
    (n : ℕ) : MLowGate :=
  Lw.orderFindingSemiclassicalLow R.a R.N R.c (R.m n) (R.y n) (R.work n)
    (R.scratch n) (R.flag n) (hw n) (hs4 n) (hws n)

theorem readoutContract_den (E : CostEnv) (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n)))
    (p : Params) (ctx : Ctx) :
    (readoutContract E Lw R hw hs4 hws p ctx).den = readoutDen Lw R hw hs4 hws ctx.n := rfl

theorem readoutDen_eq_lowerM (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n))) (n : ℕ) :
    readoutDen Lw R hw hs4 hws n =
      PhaseProductLowerer.lowerM Lw
        (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
          (R.flag n) (hw n) (hs4 n)) (hws n) := rfl

theorem lowerM_measQubits (L : PhaseProductLowerer) (g : MGate)
    (h : PhaseProductLowerer.MWorkspaceOK L g) :
    measQubits (PhaseProductLowerer.lowerM L g h) = measQubitsG g := by
  induction g with
  | unitary u => rfl
  | seq a b iha ihb =>
      show measQubits (PhaseProductLowerer.lowerM L a h.1) ++
          measQubits (PhaseProductLowerer.lowerM L b h.2) = _
      rw [iha h.1, ihb h.2]; rfl
  | measureReset q => rfl
  | ffPhase q j => rfl

theorem readoutRounds_measQubits (U : ℕ → Gate) (c m : ℕ) :
    measQubitsG (readoutRounds U c m) = List.replicate m c := by
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [readoutRounds, measQubitsG, ih, List.nil_append,
        List.replicate_succ']

/-- helper: the measured qubits of the readout den, for any proof term. -/
theorem readout_measQubits_of (Lw : PhaseProductLowerer) (a N c m : ℕ)
    (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) :
    measQubits (PhaseProductLowerer.lowerM Lw
      (orderFindingSemiclassical a N c m y work scratch flag hw hs4) hws) =
      List.replicate m c := by
  rw [lowerM_measQubits]
  show [] ++ measQubitsG (readoutRounds _ c m) = _
  rw [readoutRounds_measQubits]; rfl

theorem readoutDen_measQubits (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n))) (n : ℕ) :
    measQubits (readoutDen Lw R hw hs4 hws n) = List.replicate (R.m n) R.c :=
  readout_measQubits_of Lw _ _ _ _ _ _ _ _ _ _ (hws n)

theorem hasMeas_of_mem_measQubits (g : MLowGate) (q : ℕ) (h : q ∈ measQubits g) :
    hasMeas g = true := by
  induction g with
  | unitary u => simp [measQubits] at h
  | seq a b iha ihb =>
      simp only [measQubits, List.mem_append] at h
      simp only [hasMeas, Bool.or_eq_true]
      rcases h with h | h
      · exact Or.inl (iha h)
      · exact Or.inr (ihb h)
  | measureReset q => rfl
  | ffPhase q j => rfl

theorem reach_of_mem_measQubits (g : MLowGate) (q : ℕ) (h : q ∈ measQubits g) :
    q ∈ MLowGate.reach g := by
  induction g with
  | unitary u => simp [measQubits] at h
  | seq a b iha ihb =>
      simp only [measQubits, List.mem_append] at h
      simp only [MLowGate.reach, Finset.mem_union]
      rcases h with h | h
      · exact Or.inl (iha h)
      · exact Or.inr (ihb h)
  | measureReset q' =>
      simp only [measQubits, List.mem_singleton] at h
      subst h; simp [MLowGate.reach]
  | ffPhase q j => simp [measQubits] at h

/-- The named lemma of C2 (iii): the construction really contains a `measureReset` (needs `0 < m`;
at `m = 0` the den is `unitary ;; unitary`, so `0 < m` is necessary). -/
theorem readout_has_measure (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n))) (n : ℕ) (h : 0 < R.m n) :
    hasMeas (readoutDen Lw R hw hs4 hws n) = true := by
  apply hasMeas_of_mem_measQubits _ R.c
  rw [readoutDen_measQubits]
  exact List.mem_replicate.2 ⟨by omega, rfl⟩

/-- helper: the readout den at `m = 0`. -/
theorem readout_den_zero (Lw : PhaseProductLowerer) (a N c m : ℕ)
    (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) (h0 : m = 0) :
    ∃ h1, PhaseProductLowerer.lowerM Lw
      (orderFindingSemiclassical a N c m y work scratch flag hw hs4) hws =
      .seq (.unitary (Lw.lowerGate (initY1 y.active) h1)) (.unitary .id) := by
  subst h0
  exact ⟨hws.1, rfl⟩

theorem readout_no_measure_at_zero (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n))) (n : ℕ) (h : R.m n = 0) :
    hasMeas (readoutDen Lw R hw hs4 hws n) = false := by
  obtain ⟨h1, e⟩ := readout_den_zero Lw _ _ _ _ _ _ _ _ _ _ (hws n) h
  rw [readoutDen_eq_lowerM, e]; rfl

/-- **The one-bit (semiclassical) readout property.** The construction uses a SINGLE recycled
control qubit: `R.c` is measured and reset exactly `R.m n` times, in order, and NO other qubit is
ever measured — the measured-qubit list of the lowered den is `List.replicate (R.m n) R.c`, so
there is no second exponent qubit among the measurements, and each measurement is followed by the
reset that recycles `R.c` (`measureReset`). With `0 < R.m n` the recycled qubit is in the
construction's `reach`. (`reach` itself holds the work and scratch registers too; it is not
claimed to be `{R.c}`.) -/
theorem node_readout_one_bit (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n))) (n : ℕ) :
    measQubits (readoutDen Lw R hw hs4 hws n) = List.replicate (R.m n) R.c ∧
      (∀ q ∈ measQubits (readoutDen Lw R hw hs4 hws n),
        q ∈ MLowGate.reach (readoutDen Lw R hw hs4 hws n) ∧ q = R.c) ∧
      (measQubits (readoutDen Lw R hw hs4 hws n)).length = R.m n ∧
      (0 < R.m n → R.c ∈ MLowGate.reach (readoutDen Lw R hw hs4 hws n)) ∧
      (∀ q, q ≠ R.c → q ∉ measQubits (readoutDen Lw R hw hs4 hws n)) ∧
      (measQubits (readoutDen Lw R hw hs4 hws n)).toFinset ⊆ {R.c} := by
  have hm := readoutDen_measQubits Lw R hw hs4 hws n
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    refine ⟨reach_of_mem_measQubits _ q hq, ?_⟩
    rw [hm] at hq
    exact (List.mem_replicate.1 hq).2
  · rw [hm, List.length_replicate]
  · intro h
    apply reach_of_mem_measQubits
    rw [hm]
    exact List.mem_replicate.2 ⟨by omega, rfl⟩
  · intro q hq hmem
    rw [hm] at hmem
    exact hq (List.mem_replicate.1 hmem).2
  · intro q hq
    rw [List.mem_toFinset, hm] at hq
    simp [(List.mem_replicate.1 hq).2]

theorem readoutRounds_numMeas (U : ℕ → Gate) (c m : ℕ) :
    (readoutRounds U c m).numMeas = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [readoutRounds, MGate.numMeas, ih]

/-- Counts cross-check: `m` measurements on the source program, equal to the lowered
`measureReset` count, plus the library's `readoutRounds_counts` values. -/
theorem readout_counts_crosscheck (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n))) (n : ℕ) :
    (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n)).numMeas = R.m n ∧
      (measQubits (readoutDen Lw R hw hs4 hws n)).length = R.m n ∧
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n)).counts.2 = R.m n := by
  refine ⟨?_, ?_, ?_⟩
  · show 0 + (readoutRounds _ R.c (R.m n)).numMeas = _
    rw [readoutRounds_numMeas]; omega
  · rw [readoutDen_measQubits, List.length_replicate]
  · rw [Readout.orderFindingSemiclassical_counts]


/-- **Admissibility of the readout node.** The policy is admissible, the live set is the
construction's own base set (`orderFindingBaseSetSC`, the set the library's walk theorem
`semiclassical_peak_eq` is stated at), the layout holds, and the construction's qubit walk is
well formed. The live-set return (`after den live = live`) is NOT assumed: it is derived from
`semiclassical_peak_eq`, together with the peak. `wfM` has no library counterpart at the pin
(the readout walk theorems are set walks, not `WellFormed` walks), so it stays an explicit
obligation of the provider; everything else is proved. -/
def readoutWf (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n)))
    (_p : Params) (ctx : Ctx) : Prop :=
  Lw.policy.Admissible ∧
    ctx.live = orderFindingBaseSetSC R.c (R.y ctx.n) (R.work ctx.n) (R.scratch ctx.n)
      (R.flag ctx.n) ∧
    SemiclassicalLayout R.c (R.y ctx.n) (R.work ctx.n) (R.scratch ctx.n) (R.flag ctx.n) ∧
    wfM (readoutDen Lw R hw hs4 hws ctx.n) ctx.live

theorem lowerGate_eq_X (Lw : PhaseProductLowerer) (q0 : ℕ) :
    ∀ (G : Gate) (h : Lw.GateWorkspaceOK G), G = Gate.X q0 → Lw.lowerGate G h = LowGate.X q0 := by
  rintro G h rfl; rfl

/-- The walk facts at `m = 0`: the den is `X q0 ;; id`, so both walk facts
hold exactly when the first qubit `q0` of `y.active` is live. -/
theorem readout_walk_at_zero (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n))) (n : ℕ) (h0 : R.m n = 0) (q0 : ℕ) (qs : List ℕ)
    (hq : (R.y n).active.qubits = q0 :: qs) (L : Finset ℕ) :
    (MLowGate.after (readoutDen Lw R hw hs4 hws n) L = L ∧
        wfM (readoutDen Lw R hw hs4 hws n) L) ↔ q0 ∈ L := by
  obtain ⟨h1, e⟩ := readout_den_zero Lw _ _ _ _ _ _ _ _ _ _ (hws n) h0
  have hX : initY1 (R.y n).active = Gate.X q0 := by simp [initY1, hq]
  rw [readoutDen_eq_lowerM, e, lowerGate_eq_X Lw q0 _ h1 hX]
  simp [MLowGate.after, wfM, QubitCount.after, QubitCount.WellFormed, LowGate.usedQubits]


/-- The node core for the measured readout contract (`coherent = false`, `adjointable = false`),
for any `E`, from the ledger obligation and the two walk facts. -/
theorem readout_honours_of_walk (E : CostEnv) (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n)))
    (p : Params) (ctx : Ctx) (hex : E.errSound [] (readoutDen Lw R hw hs4 hws ctx.n))
    (hA : MLowGate.after (readoutDen Lw R hw hs4 hws ctx.n) ctx.live = ctx.live)
    (hW : wfM (readoutDen Lw R hw hs4 hws ctx.n) ctx.live) :
    Honours E (readoutContract E Lw R hw hs4 hws p ctx).toCoreContract :=
  { cost_exact := ⟨rfl, rfl, rfl, hex⟩
    peak_def := fun _ => rfl
    live_out := hA
    coherent_spec := fun h => Bool.noConfusion h
    adjointable_spec := fun h => Bool.noConfusion h
    clean_spec := fun _ => rfl
    wf_den := hW }

/-- **The semiclassical readout node at the channel cost environment.** The live-set return is
the library's own (`semiclassical_peak_eq`), not an assumption; so is the peak, which is the base
set's size plus one modular multiplication's peak for `m ≥ 1` (second half). The construction
contains measurement, so the contract is `coherent = false`, `adjointable = false` and
`ctrl? = none`, and `conn_ctrl`/`conn_adj` refuse it (`node_readout_not_ctrl_sound`). The error
ledger is `[]` under the identity ideal substitution, where the construction is its own ideal. -/
theorem node_sound_readout {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] (E₀ : CostEnv) (U : LowUnitary qs) (Lw : PhaseProductLowerer)
    (need : ℕ → ℕ → ℕ) (hW : PhaseProductLowerer.PlanWalk Lw need)
    (hC : PhaseProductLowerer.CPlanWalk Lw need) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n)))
    (hneg : (channelCostEnv E₀ U (fun l => l) (fun m => m) 
      (fun _ _ => rfl)).negation = Lw.policy.negation) :
    NodeSoundStatement (channelCostEnv E₀ U (fun l => l) (fun m => m) (fun _ _ => rfl))
      (readoutWf Lw R hw hs4 hws)
      (readoutContract (channelCostEnv E₀ U (fun l => l) (fun m => m) (fun _ _ => rfl))
        Lw R hw hs4 hws) ∧
      (∀ (p : Params) (ctx : Ctx), readoutWf Lw R hw hs4 hws p ctx →
        (readoutContract (channelCostEnv E₀ U (fun l => l) (fun m => m) (fun _ _ => rfl))
            Lw R hw hs4 hws p ctx).peak ctx.live
          = ctx.live.card + if R.m ctx.n = 0 then 0 else
              orderFindingPeakSCWith Lw.policy.negation (fun wx _ wz _ => need wx wz)
                (QubitCount.Rec.qftPeakOf need) (R.y ctx.n).width 0 (R.work ctx.n).width 0
                (R.scratch ctx.n).width 0) := by
  have key : ∀ (p : Params) (ctx : Ctx), readoutWf Lw R hw hs4 hws p ctx →
      MLowGate.after (readoutDen Lw R hw hs4 hws ctx.n) ctx.live = ctx.live ∧
      MLowGate.peakQubitsFor Lw.policy.negation (readoutDen Lw R hw hs4 hws ctx.n) ctx.live
        = ctx.live.card + if R.m ctx.n = 0 then 0 else
            orderFindingPeakSCWith Lw.policy.negation (fun wx _ wz _ => need wx wz)
              (QubitCount.Rec.qftPeakOf need) (R.y ctx.n).width 0 (R.work ctx.n).width 0
              (R.scratch ctx.n).width 0 := by
    intro p ctx hwf
    obtain ⟨hP, hlive, hlay, _⟩ := hwf
    have h := PhaseProductLowerer.semiclassical_peak_eq Lw need hW hC hP R.a R.N R.c (R.m ctx.n)
      (R.y ctx.n) (R.work ctx.n) (R.scratch ctx.n) (R.flag ctx.n) (hw ctx.n) (hs4 ctx.n)
      (hws ctx.n) hlay
    rw [hlive]
    exact h
  refine ⟨?_, ?_⟩
  · intro p ctx hwf
    exact readout_honours_of_walk _ Lw R hw hs4 hws p ctx (channel_errSound_nil_of_id E₀ U _)
      (key p ctx hwf).1 hwf.2.2.2
  · intro p ctx hwf
    show MLowGate.peakQubitsFor _ _ _ = _
    rw [hneg]
    exact (key p ctx hwf).2

/-- No walk assumption: the cost fields of the readout contract are `Sat`. -/
theorem readout_sat (E : CostEnv) (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n)))
    (p : Params) (ctx : Ctx) (hex : E.errSound [] (readoutDen Lw R hw hs4 hws ctx.n)) :
    Sat E ctx.live (readoutContract E Lw R hw hs4 hws p ctx).cost
      (readoutContract E Lw R hw hs4 hws p ctx).den := ⟨rfl, rfl, rfl, hex⟩


theorem readout_not_coherent (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n))) (n : ℕ) (h : 0 < R.m n) :
    coherentM (readoutDen Lw R hw hs4 hws n) = false :=
  measured_not_coherent _ (readout_has_measure Lw R hw hs4 hws n h)

theorem readout_adjM_none (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n))) (n : ℕ) (h : 0 < R.m n) :
    adjM (readoutDen Lw R hw hs4 hws n) = none :=
  adjM_eq_none_of_not_coherent _ (readout_not_coherent Lw R hw hs4 hws n h)

/-- (iii) bundle: the contract's interface fields are as declared, and (with `0 < m`) they agree
with the construction. -/
theorem node_readout_interface (E : CostEnv) (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n)))
    (p : Params) (ctx : Ctx) (h : 0 < R.m ctx.n) :
    (readoutContract E Lw R hw hs4 hws p ctx).coherent = false ∧
      (readoutContract E Lw R hw hs4 hws p ctx).adjointable = false ∧
      (readoutContract E Lw R hw hs4 hws p ctx).ctrl? = none ∧
      adjM (readoutDen Lw R hw hs4 hws ctx.n) = none ∧
      coherentM (readoutDen Lw R hw hs4 hws ctx.n) = false ∧
      hasMeas (readoutDen Lw R hw hs4 hws ctx.n) = true :=
  ⟨rfl, rfl, rfl, readout_adjM_none Lw R hw hs4 hws ctx.n h,
    readout_not_coherent Lw R hw hs4 hws ctx.n h, readout_has_measure Lw R hw hs4 hws ctx.n h⟩

theorem readout_ctrl_none (E : CostEnv) (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n)))
    (p : Params) (ctx : Ctx) :
    (readoutContract E Lw R hw hs4 hws p ctx).ctrl? = none := rfl

/-- `conn_ctrl` refusal: any `NodeContract` whose den is the readout den and whose `ctrl?` is
`CtrlSpec`-justified has `ctrl? = none`. -/
theorem readout_conn_ctrl_refuses (E : CostEnv) (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n))) (n : ℕ) (h : 0 < R.m n) (c : NodeContract)
    (hden : c.den = readoutDen Lw R hw hs4 hws n)
    (hspec : ∀ cc ∈ c.ctrl?, ∃ q, CtrlSpec E q c.toCoreContract cc) : c.ctrl? = none :=
  conn_ctrl_refuses_measured c hspec (by rw [hden]; exact readout_not_coherent Lw R hw hs4 hws n h)

theorem readout_ctrl_sound_vacuous (E : CostEnv) (Lw : PhaseProductLowerer) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n))) (wf : Params → Ctx → Prop) :
    NodeCtrlSoundStatement E wf (readoutContract E Lw R hw hs4 hws) := by
  intro p ctx _ c hc
  exact absurd hc (by simp [readoutContract])

/-- Negative control: no contract with a measured den can be `Honours E` with `coherent = true`. -/
theorem node_readout_not_ctrl_sound (E : CostEnv) (c : CoreContract)
    (hm : hasMeas c.den = true) (hc : c.coherent = true) : ¬ Honours E c := by
  intro H
  have h1 := H.coherent_spec hc
  have h2 := measured_not_coherent c.den hm
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- Readout instance of the negative control (`0 < m` is necessary: at `m = 0` the den is coherent). -/
theorem node_readout_not_ctrl_sound_instance (E : CostEnv) (Lw : PhaseProductLowerer)
    (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n))) (n : ℕ) (h : 0 < R.m n) (c : CoreContract)
    (hden : c.den = readoutDen Lw R hw hs4 hws n) (hc : c.coherent = true) :
    ¬ Honours E c :=
  node_readout_not_ctrl_sound E c (by rw [hden]; exact readout_has_measure Lw R hw hs4 hws n h) hc

theorem node_readout_not_adj_sound_instance (E : CostEnv) (Lw : PhaseProductLowerer)
    (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n))) (n : ℕ) (h : 0 < R.m n) (c : CoreContract)
    (hden : c.den = readoutDen Lw R hw hs4 hws n) (ha : c.adjointable = true) :
    ¬ Honours E c := fun H =>
  node_readout_not_ctrl_sound_instance E Lw R hw hs4 hws n h c hden
    (H.adjointable_spec ha).1 H


/-- Readout construction link: the lowered semiclassical run evaluates as the circuit (library
`semiclassical_lowerM_eval`, cleanliness `semiclassical_clean`), at the node's den. -/
theorem node_readout_construction {qs : QSemantics} [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]
    (Lw : PhaseProductLowerer) (hP : Lw.policy.Admissible) (R : ReadoutRegs)
    (hw : ∀ n, ModMulCircuitWorkspaceOK (R.y n) (R.work n))
    (hs4 : ∀ n, CmpLtNWWorkspace R.N ((R.y n).grow 1) (R.work n) (R.scratch n) (R.flag n))
    (hws : ∀ n, PhaseProductLowerer.MWorkspaceOK Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n))) (n : ℕ)
    (hl : SemiclassicalLayout R.c (R.y n) (R.work n) (R.scratch n) (R.flag n)) (b0 : qs.Basis)
    (hzero : Readout.SemiclassicalWorkspaceCleanInput (R.y n) (R.work n) (R.scratch n) b0)
    (hscratch : RegEncoding.toNat (R.scratch n).active b0 = 0) :
    (readoutDen Lw R hw hs4 hws n).eval (MState.init (qs.ket b0)) =
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n)).eval (MState.init (qs.ket b0)) ∧
    PhaseProductLowerer.MWorkspaceCleanState qs Lw
      (orderFindingSemiclassical R.a R.N R.c (R.m n) (R.y n) (R.work n) (R.scratch n)
        (R.flag n) (hw n) (hs4 n)) (hws n) (MState.init (qs.ket b0)) :=
  ⟨PhaseProductLowerer.semiclassical_lowerM_eval hP _ _ _ _ _ _ _ _ _ _ (hws n) hl b0 hzero hscratch,
    PhaseProductLowerer.semiclassical_clean hP _ _ _ _ _ _ _ _ _ _ (hws n) hl b0 hzero hscratch⟩


open QubitCount in
theorem wellFormed_of_touchIn {L : Finset ℕ} : ∀ (g : LowGate), TouchIn L g → ∀ d, WellFormed g d L := by
  intro g
  induction g with
  | id => intro _ d; trivial
  | seq U V ihU ihV =>
    intro h d
    have hU := ihU h.1; have hV := ihV h.2
    cases d
    · exact ⟨hV false, by rw [(touch_walk_anc (fun _ => 0) L V h.2 false).1]; exact hU false⟩
    · exact ⟨hU true, by rw [(touch_walk_anc (fun _ => 0) L U h.1 true).1]; exact hV true⟩
  | adj U ih => intro h d; exact ih h _
  | zeroExtend _ _ | signExtend _ _ | zeroDealloc _ _ | signDealloc _ _ => intro h; exact h.elim
  | _ => intro h d; exact h

open QubitCount in
theorem wellFormed_chain5 (P D F : LowGate) (L : Finset ℕ) (h1 : WellFormed P true L) (a1 : after P true L = L)
    (h2 : WellFormed D true L) (a2 : after D true L = L) (h3 : WellFormed F true L)
    (a3 : after F true L = L) (h4 : WellFormed D false L) (a4 : after D false L = L)
    (h5 : WellFormed P false L) :
    WellFormed (P ;; D ;; F ;; †D ;; †P) true L := by
  simp only [WellFormed, after, a1, a2, a3, Bool.not_true, a4]
  exact ⟨h1, h2, h3, h4, h5⟩


/-- Admissibility of the comparator node. Clause 4 (the unit reserve qubit of the scratch is live) holds because `cmpGe_block` returns `L ∪ allocBits s 1`; clause 5 is the data grow-bit freshness. -/
def cmpWf (R : CmpRegs) (_p : Params) (ctx : Ctx) : Prop :=
  regQubitSet (R.data ctx.n).active ⊆ ctx.live ∧ regQubitSet (R.scratch ctx.n).active ⊆ ctx.live ∧
    R.flag ctx.n ∈ ctx.live ∧ QubitCount.allocBits (R.scratch ctx.n) 1 ⊆ ctx.live ∧
    _root_.Disjoint (QubitCount.allocBits (R.data ctx.n) 1) ctx.live

theorem cmp_after (N : ℕ) (data s : ExtReg) (flag : ℕ)
    (hws : ConstArithmeticWorkspace N data s flag)
    (L : Finset ℕ) (hd : regQubitSet data.active ⊆ L) (hs : regQubitSet s.active ⊆ L) (hf : flag ∈ L)
    (hfresh : _root_.Disjoint (QubitCount.allocBits data 1) (L ∪ QubitCount.allocBits s 1)) :
    MLowGate.after (.unitary (lowerCmpGeConst N data s flag hws)) L = L ∪ QubitCount.allocBits s 1 :=
  (QubitCount.cmpGe_block ⟨[], by simp, .scan, .oneQubit⟩ N data s flag hws L ⟨hd, hs, hf, hfresh⟩).1

theorem cmp_after_of_live (N : ℕ) (data s : ExtReg) (flag : ℕ)
    (hws : ConstArithmeticWorkspace N data s flag)
    (L : Finset ℕ) (hd : regQubitSet data.active ⊆ L) (hs : regQubitSet s.active ⊆ L) (hf : flag ∈ L)
    (hq : QubitCount.allocBits s 1 ⊆ L) (hfresh : _root_.Disjoint (QubitCount.allocBits data 1) L) :
    MLowGate.after (.unitary (lowerCmpGeConst N data s flag hws)) L = L := by
  rw [cmp_after N data s flag hws L hd hs hf (by rwa [Finset.union_eq_left.mpr hq])]
  exact Finset.union_eq_left.mpr hq

open QubitCount in
theorem cmp_wellFormed (N : ℕ) (data s : ExtReg) (flag : ℕ) (hws : ConstArithmeticWorkspace N data s flag)
    (L : Finset ℕ) (hd : regQubitSet data.active ⊆ L) (hs : regQubitSet s.active ⊆ L) (hf : flag ∈ L)
    (hq : QubitCount.allocBits s 1 ⊆ L) (hfresh : _root_.Disjoint (QubitCount.allocBits data 1) L) :
    QubitCount.WellFormed (lowerCmpGeConst N data s flag hws) true L := by
  have hbits : allocBits s 1 = {constArithmeticUnitQubit s hws.scratch_can_grow} :=
    allocBits_one_eq s hws.scratch_can_grow
  set q := constArithmeticUnitQubit s hws.scratch_can_grow with hqdef
  have hqL : q ∈ L := hq (by rw [hbits]; simp)
  have hrest : TouchIn L (lowerCopyConstFromUnit N s q ;; LowGate.Negate s) :=
    ⟨touchIn_copyBitPowers s hqL hs _, hs⟩
  have hprep : TouchIn L (lowerPrepareNegConst N s hws.scratch_can_grow) :=
    ⟨by show {q} ⊆ L; exact Finset.singleton_subset_iff.mpr hqL, hrest⟩
  set b := allocBits data 1 with hb
  have hdiff_add : LowGate.usedQubits (LowGate.AddScaled s (data.grow 1) false 0) ⊆ L ∪ b := by
    show regQubitSet s.active ∪ regQubitSet (data.grow 1).active ⊆ L ∪ b
    rw [grow_active]
    exact Finset.union_subset (hs.trans Finset.subset_union_left)
      (Finset.union_subset_union hd le_rfl)
  have hdw : WellFormed (LowGate.zeroExtend data 1 ;; LowGate.AddScaled s (data.grow 1) false 0 ;;
      LowGate.zeroDealloc data 1) true L := by
    simp only [WellFormed, after, move_true, moveOK_true, moveOK_false, Bool.not_true]
    rw [← hb, Finset.union_eq_left.mpr hdiff_add]
    exact ⟨hfresh, hdiff_add, Finset.subset_union_right⟩
  have hdiffA : after (LowGate.zeroExtend data 1 ;; LowGate.AddScaled s (data.grow 1) false 0 ;;
      LowGate.zeroDealloc data 1) true L = L := by
    simp only [after, move_true]
    rw [← hb, Finset.union_eq_left.mpr hdiff_add]
    simp only [Bool.not_true, move_false]
    rw [Finset.union_sdiff_cancel_right hfresh.symm]
  have hdw' := (reverse (fun _ => 0) _ true L hdw)
  rw [hdiffA] at hdw'
  have hflag : TouchIn L (LowGate.X flag ;; LowGate.CNOT (s.active.get ⟨s.width - 1, Nat.sub_lt hws.scratch_positive Nat.one_pos⟩) flag) :=
    ⟨by simp [TouchIn, LowGate.usedQubits, hf],
     by simp [TouchIn, LowGate.usedQubits, Finset.insert_subset_iff, hf]
        apply hs; rw [mem_regQubitSet]; exact List.get_mem _ _⟩
  exact wellFormed_chain5 _ _ _ L (wellFormed_of_touchIn _ hprep true) (touch_walk_anc (fun _ => 0) L _ hprep true).1
    hdw hdiffA (wellFormed_of_touchIn _ hflag true) (touch_walk_anc (fun _ => 0) L _ hflag true).1
    (by simpa using hdw'.1) (by simpa using hdw'.2.1) (wellFormed_of_touchIn _ hprep false)

/-- The controlled constant write is CNOTs only. -/
theorem exactLow_lowerCopyBitPowers (dst : ExtReg) (ctrl : ℕ) :
    ∀ bits : List ℕ, ExactLow (lowerCopyBitPowers dst ctrl bits)
  | [] => trivial
  | i :: bits => by
    unfold lowerCopyBitPowers
    split
    · exact ⟨trivial, exactLow_lowerCopyBitPowers dst ctrl bits⟩
    · exact exactLow_lowerCopyBitPowers dst ctrl bits

theorem exactLow_lowerCopyConstFromUnit (N : ℕ) (dst : ExtReg) (ctrl : ℕ) :
    ExactLow (lowerCopyConstFromUnit N dst ctrl) :=
  exactLow_lowerCopyBitPowers dst ctrl _

/-- The comparator's lowering is EXACT: it is built from `X`, `CNOT`, `Negate`, `AddScaled` and
the zero extension/deallocation, and applies no `Phase` at all. -/
theorem exactLow_lowerCmpGeConst (N : ℕ) (data s : ExtReg) (flag : ℕ)
    (hws : ConstArithmeticWorkspace N data s flag) :
    ExactLow (lowerCmpGeConst N data s flag hws) := by
  have hc := exactLow_lowerCopyConstFromUnit N s
    (constArithmeticUnitQubit s hws.scratch_can_grow)
  simp only [lowerCmpGeConst, lowerPrepareNegConst]
  repeat' (first | exact hc | exact trivial | refine exactLow_seq.mpr ⟨?_, ?_⟩ |
    refine exactLow_adj.mpr ?_)

/-- **The constant comparator node, for every `CostEnv`.** No exactness hypothesis: the
construction is rotation-free, so `CostEnv.errSound_exact` gives the empty ledger. -/
theorem node_sound_comparator (E : CostEnv) (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n)) :
    NodeSoundStatement E (cmpWf R) (cmpContract E R h) := by
  intro p ctx ⟨hd, hs, hf, hq, hfr⟩
  exact honours_unitaryNodeContract_exact E (exactLow_lowerCmpGeConst _ _ _ _ (h ctx.n)) ctx.live
    (cmp_after_of_live _ _ _ _ (h ctx.n) ctx.live hd hs hf hq hfr)
    (cmp_wellFormed _ _ _ _ (h ctx.n) ctx.live hd hs hf hq hfr)

/-- The same at a channel cost environment, where `errSound` is real half-diamond closeness. -/
theorem node_sound_comparator_channel {qs : QSemantics} [RegEncoding qs.Basis]
    [LowerGateClass qs] [MeasureClass qs] (E₀ : CostEnv) (U : LowUnitary qs)
    (f : LowGate → LowGate) (fm : MLowGate → MLowGate) (hf : ∀ l, ExactLow l → f l = l)
    (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n)) :
    NodeSoundStatement (channelCostEnv E₀ U f fm hf) (cmpWf R)
      (cmpContract (channelCostEnv E₀ U f fm hf) R h) :=
  node_sound_comparator _ R h

theorem cmpContract_ctrl_none (E : CostEnv) (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n))
    (p : Params) (ctx : Ctx) : (cmpContract E R h p ctx).ctrl? = none := rfl

theorem cmpContract_den (E : CostEnv) (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n))
    (p : Params) (ctx : Ctx) :
    (cmpContract E R h p ctx).den =
      .unitary (lowerCmpGeConst R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n) (h ctx.n)) :=
  rfl

theorem cmpContract_tExact (E : CostEnv) (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n))
    (p : Params) (ctx : Ctx) :
    (cmpContract E R h p ctx).tExact =
      E.tOfToffoli * (toffoliCount E.negation (cmpContract E R h p ctx).den : ℚ)
        + ((rotationAnglesM (cmpContract E R h p ctx).den).map E.tOfAngle).sum := rfl


/-- As `cmpWf`, without the data-freshness clause. -/
def csubWf (R : CmpRegs) (_p : Params) (ctx : Ctx) : Prop :=
  regQubitSet (R.data ctx.n).active ⊆ ctx.live ∧ regQubitSet (R.scratch ctx.n).active ⊆ ctx.live ∧
    R.flag ctx.n ∈ ctx.live ∧ QubitCount.allocBits (R.scratch ctx.n) 1 ⊆ ctx.live

open QubitCount in
theorem csub_wellFormed (N : ℕ) (data s : ExtReg) (flag : ℕ) (hws : ConstArithmeticWorkspace N data s flag)
    (L : Finset ℕ) (hd : regQubitSet data.active ⊆ L) (hs : regQubitSet s.active ⊆ L) (hf : flag ∈ L)
    (hq : QubitCount.allocBits s 1 ⊆ L) :
    QubitCount.WellFormed (lowerCSubConst N data s flag hws) true L := by
  have hbits : allocBits s 1 = {constArithmeticUnitQubit s hws.scratch_can_grow} :=
    allocBits_one_eq s hws.scratch_can_grow
  set q := constArithmeticUnitQubit s hws.scratch_can_grow with hqdef
  have hqL : q ∈ L := hq (by rw [hbits]; simp)
  have hrest : TouchIn L (lowerCopyConstFromUnit N s q ;; LowGate.Negate s) :=
    ⟨touchIn_copyBitPowers s hqL hs _, hs⟩
  have hprep : TouchIn L (LowGate.CNOT flag q ;; lowerCopyConstFromUnit N s q ;; LowGate.Negate s) :=
    ⟨by simp [TouchIn, LowGate.usedQubits, Finset.insert_subset_iff, hqL, hf], hrest⟩
  have hadd : TouchIn L (LowGate.AddScaled data s false 0) := Finset.union_subset hd hs
  have hall : TouchIn L (lowerCSubConst N data s flag hws) := ⟨hprep, hadd, hprep⟩
  exact wellFormed_of_touchIn _ hall true

theorem csub_after (N : ℕ) (data s : ExtReg) (flag : ℕ) (hws : ConstArithmeticWorkspace N data s flag)
    (L : Finset ℕ) (hd : regQubitSet data.active ⊆ L) (hs : regQubitSet s.active ⊆ L) (hf : flag ∈ L)
    (hq : QubitCount.allocBits s 1 ⊆ L) :
    MLowGate.after (.unitary (lowerCSubConst N data s flag hws)) L = L := by
  have := (QubitCount.cSub_block ⟨[], by simp, .scan, .oneQubit⟩ N data s flag hws L ⟨hd, hs, hf⟩).1
  show QubitCount.after _ true L = L
  rw [this]; exact Finset.union_eq_left.mpr hq

/-- `Honours` mentions no `controlled` field (so `controlled := true` is not checked by it). -/
theorem honours_set_controlled (E : CostEnv) (c : CoreContract) (b : Bool) (H : Honours E c) :
    Honours E { c with controlled := b } :=
  { cost_exact := H.cost_exact, peak_def := H.peak_def, live_out := H.live_out,
    coherent_spec := H.coherent_spec, adjointable_spec := H.adjointable_spec,
    clean_spec := H.clean_spec, wf_den := H.wf_den }

/-- The controlled subtraction's lowering is EXACT: `CNOT`, the constant copy, `Negate` and
`AddScaled`, with no `Phase`. -/
theorem exactLow_lowerCSubConst (N : ℕ) (data s : ExtReg) (flag : ℕ)
    (hws : ConstArithmeticWorkspace N data s flag) :
    ExactLow (lowerCSubConst N data s flag hws) := by
  have hc := exactLow_lowerCopyConstFromUnit N s
    (constArithmeticUnitQubit s hws.scratch_can_grow)
  simp only [lowerCSubConst]
  repeat' (first | exact hc | exact trivial | refine exactLow_seq.mpr ⟨?_, ?_⟩ |
    refine exactLow_adj.mpr ?_)

theorem csub_flag_zero {B : Type} [RegEncoding B] (N : ℕ) (data : Reg) (flag : ℕ) (b : B)
    (h0 : RegEncoding.bit flag b = false) : csubConstBasis N data flag b = b := by
  unfold csubConstBasis
  split_ifs with h h1
  · rfl
  · rw [h0] at h1; exact absurd h1 (by decide)
  · exact RegEncoding.writeNat_toNat data b

theorem csub_flag_preserved {B : Type} [RegEncoding B] (N : ℕ) (data : Reg) (flag : ℕ) (b : B) :
    RegEncoding.bit flag (csubConstBasis N data flag b) = RegEncoding.bit flag b := by
  unfold csubConstBasis
  by_cases h : flag ∈ data.qubits
  · rw [if_pos h]
  · rw [if_neg h]
    exact RegEncoding.bit_writeNat_out _ _ _ _ h

/-- **The flag-controlled constant subtraction node, for every `CostEnv`.** No exactness
hypothesis (the construction is rotation-free). The contract declares `controlled := true`, and
the node lemma carries that agreement with the construction: the lowering is the identity when
the flag bit is `0` and preserves the flag bit, so `controlled` is the construction's own
property and not a free declaration. -/
theorem node_sound_csub (E : CostEnv) (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n)) :
    NodeSoundStatement E (csubWf R) (csubContract E R h) ∧
      (∀ (p : Params) (ctx : Ctx), (csubContract E R h p ctx).controlled = true) ∧
      (∀ (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] (ctx : Ctx)
          (b : qs.Basis),
        CSubConstCleanBasis R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n) b →
        LowerGateClass.evalL (qs := qs)
            (lowerCSubConst R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n) (h ctx.n))
            (qs.ket b)
          = qs.ket (csubConstBasis R.N (R.data ctx.n).active (R.flag ctx.n) b) ∧
        (RegEncoding.bit (R.flag ctx.n) b = false →
          csubConstBasis R.N (R.data ctx.n).active (R.flag ctx.n) b = b) ∧
        RegEncoding.bit (R.flag ctx.n) (csubConstBasis R.N (R.data ctx.n).active (R.flag ctx.n) b)
          = RegEncoding.bit (R.flag ctx.n) b) := by
  refine ⟨?_, fun _ _ => rfl, ?_⟩
  · intro p ctx ⟨hd, hs, hf, hq⟩
    exact honours_set_controlled E _ true
      (honours_unitaryNodeContract_exact E (exactLow_lowerCSubConst _ _ _ _ (h ctx.n)) ctx.live
        (csub_after _ _ _ _ (h ctx.n) ctx.live hd hs hf hq)
        (csub_wellFormed _ _ _ _ (h ctx.n) ctx.live hd hs hf hq))
  · intro qs _ _ ctx b hclean
    exact ⟨evalL_lowerCSubConst_ket _ _ _ _ (h ctx.n) b hclean,
      csub_flag_zero _ _ _ b, csub_flag_preserved _ _ _ b⟩

theorem node_sound_csub_channel {qs : QSemantics} [RegEncoding qs.Basis]
    [LowerGateClass qs] [MeasureClass qs] (E₀ : CostEnv) (U : LowUnitary qs)
    (f : LowGate → LowGate) (fm : MLowGate → MLowGate) (hf : ∀ l, ExactLow l → f l = l)
    (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n)) :
    NodeSoundStatement (channelCostEnv E₀ U f fm hf) (csubWf R)
      (csubContract (channelCostEnv E₀ U f fm hf) R h) :=
  (node_sound_csub _ R h).1

theorem csubContract_den (E : CostEnv) (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n))
    (p : Params) (ctx : Ctx) :
    (csubContract E R h p ctx).den =
      .unitary (lowerCSubConst R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n) (h ctx.n)) :=
  rfl

theorem csubContract_ctrl_none (E : CostEnv) (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n))
    (p : Params) (ctx : Ctx) : (csubContract E R h p ctx).ctrl? = none := rfl

theorem csubContract_controlled (E : CostEnv) (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n))
    (p : Params) (ctx : Ctx) : (csubContract E R h p ctx).controlled = true := rfl

/-- The basis-level agreement of `controlled := true` with the construction, as a standalone
lemma (`node_sound_csub` carries it too). -/
theorem csub_controlled_by_flag (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (E : CostEnv) (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n))
    (p : Params) (ctx : Ctx) (b : qs.Basis)
    (hclean : CSubConstCleanBasis R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n) b) :
    (csubContract E R h p ctx).controlled = true ∧
    LowerGateClass.evalL (qs := qs)
        (lowerCSubConst R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n) (h ctx.n)) (qs.ket b) =
      qs.ket (csubConstBasis R.N (R.data ctx.n).active (R.flag ctx.n) b) ∧
    (RegEncoding.bit (R.flag ctx.n) b = false →
      csubConstBasis R.N (R.data ctx.n).active (R.flag ctx.n) b = b) ∧
    RegEncoding.bit (R.flag ctx.n) (csubConstBasis R.N (R.data ctx.n).active (R.flag ctx.n) b)
      = RegEncoding.bit (R.flag ctx.n) b :=
  ⟨rfl, evalL_lowerCSubConst_ket _ _ _ _ (h ctx.n) b hclean,
    csub_flag_zero _ _ _ b, csub_flag_preserved _ _ _ b⟩


theorem cmp_live_out_fails (N : ℕ) (data s : ExtReg) (flag : ℕ)
    (hws : ConstArithmeticWorkspace N data s flag)
    (L : Finset ℕ) (hd : regQubitSet data.active ⊆ L) (hs : regQubitSet s.active ⊆ L) (hf : flag ∈ L)
    (hfresh : _root_.Disjoint (QubitCount.allocBits data 1) (L ∪ QubitCount.allocBits s 1))
    (hq : ¬ QubitCount.allocBits s 1 ⊆ L) :
    MLowGate.after (.unitary (lowerCmpGeConst N data s flag hws)) L ≠ L := by
  rw [cmp_after N data s flag hws L hd hs hf hfresh]
  intro h; apply hq; rw [← h]; exact Finset.subset_union_right

/-- `cmpWf` minus the scratch-unit-live clause. -/
def cmpWfNoScratch (R : CmpRegs) (_p : Params) (ctx : Ctx) : Prop :=
  regQubitSet (R.data ctx.n).active ⊆ ctx.live ∧ regQubitSet (R.scratch ctx.n).active ⊆ ctx.live ∧
    R.flag ctx.n ∈ ctx.live ∧
    _root_.Disjoint (QubitCount.allocBits (R.data ctx.n) 1)
      (ctx.live ∪ QubitCount.allocBits (R.scratch ctx.n) 1)

/-- With the scratch unit qubit not live, the comparator contract is not `Honours` (any `E`):
the failing field is `live_out`. -/
theorem cmp_honours_needs_scratch (E : CostEnv) (N : ℕ) (data s : ExtReg) (flag : ℕ)
    (hws : ConstArithmeticWorkspace N data s flag)
    (L : Finset ℕ) (hd : regQubitSet data.active ⊆ L) (hs : regQubitSet s.active ⊆ L) (hf : flag ∈ L)
    (hfresh : _root_.Disjoint (QubitCount.allocBits data 1) (L ∪ QubitCount.allocBits s 1))
    (hq : ¬ QubitCount.allocBits s 1 ⊆ L) :
    ¬ Honours E (unitaryNodeContract E (.unitary (lowerCmpGeConst N data s flag hws)) L) :=
  fun H => cmp_live_out_fails N data s flag hws L hd hs hf hfresh hq H.live_out

theorem csub_honours_needs_scratch (E : CostEnv) (N : ℕ) (data s : ExtReg) (flag : ℕ)
    (hws : ConstArithmeticWorkspace N data s flag)
    (L : Finset ℕ) (hd : regQubitSet data.active ⊆ L) (hs : regQubitSet s.active ⊆ L) (hf : flag ∈ L)
    (hq : ¬ QubitCount.allocBits s 1 ⊆ L) :
    ¬ Honours E (unitaryNodeContract E (.unitary (lowerCSubConst N data s flag hws)) L) := by
  intro H
  have h1 := H.live_out
  have h2 := (QubitCount.cSub_block ⟨[], by simp, .scan, .oneQubit⟩ N data s flag hws L ⟨hd, hs, hf⟩).1
  apply hq
  have h3 : QubitCount.after (lowerCSubConst N data s flag hws) true L = L := h1
  rw [h2] at h3
  rw [← h3]; exact Finset.subset_union_right

/-- Ground registers for the explicit instance. -/
def mkExtReg (act res : List ℕ) (h : act.Nodup) (h2 : res.Nodup) (h3 : List.Disjoint act res) :
    ExtReg := ⟨⟨act, h⟩, ⟨res, h2⟩, h3⟩

def dataReg0 : ExtReg := mkExtReg [0] [1] (by decide) (by decide) (by simp [List.Disjoint])
def scratchReg0 : ExtReg := mkExtReg [2, 3, 4] [5] (by decide) (by decide) (by simp [List.Disjoint])
def live0 : Finset ℕ := {0, 2, 3, 4, 6}

theorem workspace0 : ConstArithmeticWorkspace 1 dataReg0 scratchReg0 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [ExtReg.CanGrow, ExtReg.capacity, dataReg0, scratchReg0, mkExtReg, ExtReg.OwnedDisjoint,
    ExtReg.ownedQubits, ExtReg.width, regSize, Reg.width]

theorem cmp_instance_hyps :
    regQubitSet dataReg0.active ⊆ live0 ∧ regQubitSet scratchReg0.active ⊆ live0 ∧ 6 ∈ live0 ∧
    _root_.Disjoint (QubitCount.allocBits dataReg0 1) (live0 ∪ QubitCount.allocBits scratchReg0 1) ∧
    ¬ QubitCount.allocBits scratchReg0 1 ⊆ live0 := by
  have h1 : QubitCount.allocBits scratchReg0 1 = {5} := by
    simp [QubitCount.allocBits, scratchReg0, mkExtReg, ExtReg.newBits, regQubitSet, Reg.take]
  have h2 : QubitCount.allocBits dataReg0 1 = {1} := by
    simp [QubitCount.allocBits, dataReg0, mkExtReg, ExtReg.newBits, regQubitSet, Reg.take]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [regQubitSet, dataReg0, mkExtReg, live0]
  · intro x hx; simp [regQubitSet, scratchReg0, mkExtReg, live0] at hx ⊢; omega
  · simp [live0]
  · rw [h1, h2]; simp [live0]
  · rw [h1]; simp [live0]

/-- The ground instance (N = 1, flag 6). -/
def cmpRegs0 : CmpRegs := ⟨1, fun _ => dataReg0, fun _ => scratchReg0, fun _ => 6⟩

theorem cmpRegs0_ws : ∀ n, ConstArithmeticWorkspace cmpRegs0.N (cmpRegs0.data n) (cmpRegs0.scratch n)
    (cmpRegs0.flag n) := fun _ => workspace0

def ctx0 (live : Finset ℕ) : Ctx := { live := live, n := 128, hn := by decide }

/-- The cost a provider publishes when it does NOT charge the comparator's scratch workspace:
the entry live set's own size, with no allocation for the constant-arithmetic unit qubit. -/
def cmpCostNoWorkspace (E : CostEnv) (N : ℕ) (data s : ExtReg) (flag : ℕ)
    (hws : ConstArithmeticWorkspace N data s flag) (L : Finset ℕ) : Cost where
  tExact := E.tOfToffoli * (toffoliCount E.negation (.unitary (lowerCmpGeConst N data s flag hws)) : ℚ)
    + ((rotationAnglesM (.unitary (lowerCmpGeConst N data s flag hws))).map E.tOfAngle).sum
  toffoli := toffoliCount E.negation (.unitary (lowerCmpGeConst N data s flag hws))
  peakQubits := L.card
  errorItems := []

/-- **The negative control: dropping the constant-arithmetic workspace breaks `Sat`.** At an
explicit instance (`N = 1`, data `[0]`, scratch `[2,3,4]` with reserve `[5]`, flag `6`), the
comparator really allocates the workspace unit qubit, so the walk's peak is the live set's size
plus the allocated qubit plus the negation's scratch charge — STRICTLY more than the `L.card` a
provider that ignores `ConstArithmeticWorkspace` would publish. Hence `Sat` fails on that cost,
and with the unit qubit off the live set the contract is not `Honours` either. -/
theorem node_cmp_not_sound_without_scratch (E : CostEnv) :
    (¬ Sat E live0 (cmpCostNoWorkspace E 1 dataReg0 scratchReg0 6 workspace0 live0)
      (.unitary (lowerCmpGeConst 1 dataReg0 scratchReg0 6 workspace0))) ∧
    ∃ (R : CmpRegs) (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n)),
      (∃ (p : Params) (ctx : Ctx), cmpWfNoScratch R p ctx ∧
        ¬ Honours E (cmpContract E R h p ctx).toCoreContract) ∧
      ¬ NodeSoundStatement E (cmpWfNoScratch R) (cmpContract E R h) := by
  have hpk : MLowGate.peakQubitsFor E.negation
      (.unitary (lowerCmpGeConst 1 dataReg0 scratchReg0 6 workspace0)) live0
      = (live0 ∪ QubitCount.allocBits scratchReg0 1).card
        + max 2 (negationScratch E.negation scratchReg0.width) := by
    obtain ⟨h1, h2, h3, h4, _⟩ := cmp_instance_hyps
    exact (QubitCount.cmpGe_block ⟨[], by simp, .scan, E.negation⟩ 1 dataReg0 scratchReg0 6
      workspace0 live0 ⟨h1, h2, h3, h4⟩).2
  have hlt : live0.card < (live0 ∪ QubitCount.allocBits scratchReg0 1).card
      + max 2 (negationScratch E.negation scratchReg0.width) := by
    have h5 : QubitCount.allocBits scratchReg0 1 = {5} := by
      simp [QubitCount.allocBits, scratchReg0, mkExtReg, ExtReg.newBits, regQubitSet, Reg.take]
    have : live0.card ≤ (live0 ∪ QubitCount.allocBits scratchReg0 1).card :=
      Finset.card_le_card Finset.subset_union_left
    have h1 := le_max_left 2 (negationScratch E.negation scratchReg0.width)
    omega
  have hsat : ¬ Sat E live0 (cmpCostNoWorkspace E 1 dataReg0 scratchReg0 6 workspace0 live0)
      (.unitary (lowerCmpGeConst 1 dataReg0 scratchReg0 6 workspace0)) := by
    intro h
    have := h.peak_eq
    rw [show (cmpCostNoWorkspace E 1 dataReg0 scratchReg0 6 workspace0 live0).peakQubits
      = live0.card from rfl, hpk] at this
    omega
  have key : ∃ (p : Params) (ctx : Ctx), cmpWfNoScratch cmpRegs0 p ctx ∧
      ¬ Honours E (cmpContract E cmpRegs0 cmpRegs0_ws p ctx).toCoreContract := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := cmp_instance_hyps
    refine ⟨default, ctx0 live0, ⟨h1, h2, h3, h4⟩, ?_⟩
    exact cmp_honours_needs_scratch E _ _ _ _ workspace0 live0 h1 h2 h3 h4 h5
  obtain ⟨p, ctx, hw, hn⟩ := key
  exact ⟨hsat, cmpRegs0, cmpRegs0_ws, ⟨p, ctx, hw, hn⟩, fun H => hn (H p ctx hw)⟩

/-- Positive twin: with the unit qubit `5` live, the instance is `Honours`. -/
theorem cmp_instance_sound (E : CostEnv) :
    Honours E (cmpContract E cmpRegs0 cmpRegs0_ws default (ctx0 (live0 ∪ {5}))).toCoreContract :=
  by
  refine node_sound_comparator E cmpRegs0 cmpRegs0_ws default (ctx0 (live0 ∪ {5})) ?_
  have h1 : QubitCount.allocBits scratchReg0 1 = {5} := by
    simp [QubitCount.allocBits, scratchReg0, mkExtReg, ExtReg.newBits, regQubitSet, Reg.take]
  have h2 : QubitCount.allocBits dataReg0 1 = {1} := by
    simp [QubitCount.allocBits, dataReg0, mkExtReg, ExtReg.newBits, regQubitSet, Reg.take]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show regQubitSet dataReg0.active ⊆ live0 ∪ {5}
    simp [regQubitSet, dataReg0, mkExtReg, live0]
  · show regQubitSet scratchReg0.active ⊆ live0 ∪ {5}
    intro x hx; simp [regQubitSet, scratchReg0, mkExtReg, live0] at hx ⊢; omega
  · show 6 ∈ live0 ∪ {5}
    simp [live0]
  · show QubitCount.allocBits scratchReg0 1 ⊆ live0 ∪ {5}
    rw [h1]; simp [live0]
  · show _root_.Disjoint (QubitCount.allocBits dataReg0 1) (live0 ∪ {5})
    rw [h2]; simp [live0]


theorem node_cmp_construction (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs]
    [ModularArithmeticSemantics qs] [LowerGateClass qs] (E : CostEnv) (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n))
    (p : Params) (ctx : Ctx) (ψ : qs.State)
    (hclean : CmpGeConstCleanState qs (R.data ctx.n) (R.scratch ctx.n) ψ) :
    (cmpContract E R h p ctx).den =
      .unitary (lowerCmpGeConst R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n) (h ctx.n)) ∧
    LowerGateClass.evalL (qs := qs)
        (lowerCmpGeConst R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n) (h ctx.n)) ψ =
      qs.eval (Gate.CmpGeConst R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n)) ψ ∧
    CmpGeConstCleanState qs (R.data ctx.n) (R.scratch ctx.n)
      (LowerGateClass.evalL (qs := qs)
        (lowerCmpGeConst R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n) (h ctx.n)) ψ) :=
  ⟨rfl, evalL_lowerCmpGeConst qs _ _ _ _ (h ctx.n) ψ hclean,
    evalL_lowerCmpGeConst_preserves_clean _ _ _ _ (h ctx.n) ψ hclean⟩

theorem node_csub_construction (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsCore qs]
    [ModularArithmeticSemantics qs] [LowerGateClass qs] (E : CostEnv) (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n))
    (p : Params) (ctx : Ctx) (ψ : qs.State)
    (hclean : CSubConstCleanState qs R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n) ψ) :
    (csubContract E R h p ctx).den =
      .unitary (lowerCSubConst R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n) (h ctx.n)) ∧
    (csubContract E R h p ctx).controlled = true ∧
    LowerGateClass.evalL (qs := qs)
        (lowerCSubConst R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n) (h ctx.n)) ψ =
      qs.eval (Gate.CSubConst R.N (R.data ctx.n) (R.scratch ctx.n) (R.flag ctx.n)) ψ :=
  ⟨rfl, rfl, evalL_lowerCSubConst qs _ _ _ _ (h ctx.n) ψ hclean⟩


/-! ## Registration

The comparator and the controlled subtraction are packaged as providers with their validators
attached (they need no hypothesis beyond their own admissibility). The QFT and the readout take
further arguments — the lowerer's plan walk, the error ledger, the layout — so they are
registered by the design that supplies them, through `qftProviderOf` / the node lemmas above. -/

/-- The constant-comparator provider. -/
def comparatorProvider (E : CostEnv) (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n)) :
    NodeProvider E where
  kind := .comparator
  wf := cmpWf R
  lower := cmpContract E R h
  sound := node_sound_comparator E R h
  csound := by
    intro p ctx _ c hc
    exact absurd hc (by simp [cmpContract])

/-- The flag-controlled constant-subtraction provider. -/
def csubProvider (E : CostEnv) (R : CmpRegs)
    (h : ∀ n, ConstArithmeticWorkspace R.N (R.data n) (R.scratch n) (R.flag n)) :
    NodeProvider E where
  kind := .provider "csub"
  wf := csubWf R
  lower := csubContract E R h
  sound := (node_sound_csub E R h).1
  csound := by
    intro p ctx _ c hc
    exact absurd hc (by simp [csubContract])

/-- The QFT provider at a fixed plan walk and error ledger. -/
def qftProviderOf (E : CostEnv) (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ)
    (hW : PhaseProductLowerer.PlanWalk Lw need) (R : QFTRegs)
    (hws : ∀ n, Lw.QFTReserveOK (R.r n)) (e : List ErrorItem)
    (herr : ∀ n, E.errSound e (.unitary (Lw.lowerQFT (R.r n) (hws n)))) : NodeProvider E where
  kind := .qft
  wf := qftWf Lw R
  lower := qftContract E Lw R hws e
  sound := (node_sound_qft E Lw need hW R hws e herr).1
  csound := by
    intro p ctx _ c hc
    exact absurd hc (by simp [qftContract])

end ForShor.Lowering.Tree
