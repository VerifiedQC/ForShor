import ForShor.ShorVerification.Implementation.Readout.Proofs.LowerClean
import ForShor.ShorVerification.Implementation.Readout.Proofs.SemiclassicalHyps
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Instances
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.Primitives
import ForShor.ShorVerification.Implementation.Lowerer.Shor.Readiness.ModMul

/-!
# The semiclassical readout's lowering over an abstract phase-product lowerer

The policy-parameterised part of the semiclassical readout's lowering, with
`L : PhaseProductLowerer` in place of the policy: `Readout/Lowering.lean` (the workspace condition
and `lowerM`), `Readout/Proofs/LowerEval.lean` (`lowerM` evaluates as the program),
`Readout/Proofs/LowerClean.lean` (the lowered semiclassical run is clean) and
`Readout/Proofs/SemiclassicalHyps.lean` (the semiclassical hypotheses from the coherent ones).
Declarations of those files that do not mention the policy are used as they are; the gate lowering,
its correctness and the coherent multiplier's clean lemma are the lowerer's
(`Lowerer/Compiler.lean`, `Lowerer/Shor/Readiness/`).

The upstream names are unchanged; at the policy instance the lowering is upstream's
(`ofPolicy_mWorkspaceOK_iff`, `ofPolicy_lowerM`).
-/

namespace Shor

namespace PhaseProductLowerer

open QubitCount

/-! ## The lowering -/

/-- Every unitary part of a measurement-language program has the workspace its lowering needs under
`L`; `measureReset` and `ffPhase` need none. -/
def MWorkspaceOK (L : PhaseProductLowerer) : MGate → Prop
  | .unitary g => L.GateWorkspaceOK g
  | .seq a b => MWorkspaceOK L a ∧ MWorkspaceOK L b
  | .measureReset _ => True
  | .ffPhase _ _ => True

/-- `L.lowerGate` on every unitary part, `seq` kept, `measureReset` and `ffPhase` copied. -/
def lowerM (L : PhaseProductLowerer) : (g : MGate) → MWorkspaceOK L g → MLowGate
  | .unitary g, h => .unitary (L.lowerGate g h)
  | .seq a b, h => .seq (lowerM L a h.1) (lowerM L b h.2)
  | .measureReset q, _ => .measureReset q
  | .ffPhase q j, _ => .ffPhase q j

/-- The lowered semiclassical order-finding circuit through `L`. -/
def orderFindingSemiclassicalLow (L : PhaseProductLowerer) (a N c m : ℕ)
    (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK L (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) :
    MLowGate :=
  lowerM L (orderFindingSemiclassical a N c m y work scratch flag hw hs4) hws

/-- At the policy instance the workspace condition is upstream's. -/
theorem ofPolicy_mWorkspaceOK_iff (P : ShorLoweringPolicy) :
    ∀ g : MGate, MWorkspaceOK (ofPolicy P) g ↔ MGate.WorkspaceOK P g := by
  intro g
  induction g with
  | unitary u => exact ofPolicy_gateWorkspaceOK_iff P u
  | seq a b iha ihb =>
      simp only [MWorkspaceOK, MGate.WorkspaceOK]
      rw [iha, ihb]
  | measureReset q => exact Iff.rfl
  | ffPhase q j => exact Iff.rfl

/-- At the policy instance the lowered program is upstream's `Policy.lowerM`. -/
theorem ofPolicy_lowerM (P : ShorLoweringPolicy) :
    ∀ (g : MGate) (h : MWorkspaceOK (ofPolicy P) g) (h' : MGate.WorkspaceOK P g),
      lowerM (ofPolicy P) g h = Policy.lowerM P g h' := by
  intro g
  induction g with
  | unitary u =>
      intro h h'
      simp only [lowerM, Policy.lowerM, Policy.lowerMWith]
      rw [ofPolicy_lowerGate P u h h']
  | seq a b iha ihb =>
      intro h h'
      simp only [lowerM, Policy.lowerM, Policy.lowerMWith]
      rw [iha h.1 h'.1, ihb h.2 h'.2]
      all_goals rfl
  | measureReset q => intro _ _; rfl
  | ffPhase q j => intro _ _; rfl

/-! ## The lowering evaluates as the program -/

section Semantics

variable {qs : QSemantics} [RegEncoding qs.Basis]

/-- The workspace of every lowered block is clean where it runs (`MGate.WorkspaceCleanState`
through `L`). -/
noncomputable def MWorkspaceCleanState (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs] (L : PhaseProductLowerer) :
    (g : MGate) → MWorkspaceOK L g → MState qs → Prop
  | .unitary u, h, ψ => ∀ r, L.GateWorkspaceCleanState qs u h (ψ r)
  | .seq a b, h, ψ =>
      MWorkspaceCleanState qs L a h.1 ψ ∧
      MWorkspaceCleanState qs L b h.2 ((lowerM L a h.1).eval ψ)
  | .measureReset _, _, _ => True
  | .ffPhase _ _, _, _ => True

variable [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

/-- The low-level reset branch is the high-level one (via the lowering of `Gate.X q`). -/
theorem measureResetBranchL_eq {L : PhaseProductLowerer} (hP : L.policy.Admissible) (q : ℕ)
    (b : Bool) (φ : qs.State) : measureResetBranchL q b φ = measureResetBranch q b φ := by
  cases b
  · rfl
  · simp only [measureResetBranchL, measureResetBranch, ite_true]
    exact lowerGate_correct qs L hP (Gate.X q) trivial _ trivial

/-- **The lowering of the measurement language through `L` is correct**: for an admissible
policy, the lowered program of a program with enough workspace acts on a branching state that is
clean for it exactly as the program does. -/
theorem lowerM_eval {L : PhaseProductLowerer} (hP : L.policy.Admissible) :
    ∀ (G : MGate) (hws : MWorkspaceOK L G) (ψ : MState qs),
      MWorkspaceCleanState qs L G hws ψ → (lowerM L G hws).eval ψ = G.eval ψ := by
  intro G
  induction G with
  | unitary u =>
      intro h ψ hc
      funext r
      exact lowerGate_correct qs L hP u h (ψ r) (hc r)
  | seq a b iha ihb =>
      intro h ψ hc
      show (lowerM L b h.2).eval ((lowerM L a h.1).eval ψ) = b.eval (a.eval ψ)
      rw [ihb h.2 _ hc.2, iha h.1 ψ hc.1]
  | measureReset q =>
      intro _ ψ _
      funext r
      show (if h : r = [] then 0 else measureResetBranchL q (r.getLast h) (ψ r.dropLast))
        = (if h : r = [] then 0 else measureResetBranch q (r.getLast h) (ψ r.dropLast))
      split
      · rfl
      · exact measureResetBranchL_eq hP _ _ _
  | ffPhase q j => intro _ _ _; rfl

/-! ## The lowered semiclassical run is clean -/

/-- Every lowered block of `G` starts with clean workspace in the lowered run from `ψ`, and every
branch of the lowered output satisfies `Inv`. -/
def MLoweredCleanResult (L : PhaseProductLowerer) (Inv : qs.State → Prop) (G : MGate)
    (hws : MWorkspaceOK L G) (ψ : MState qs) : Prop :=
  MWorkspaceCleanState qs L G hws ψ ∧ ∀ r, Inv ((lowerM L G hws).eval ψ r)

/-- `G` keeps `Inv`: from every branching state with `Inv` on every branch, the lowered run of `G`
is clean. -/
def MCleanPreserving (L : PhaseProductLowerer) (Inv : qs.State → Prop) (G : MGate)
    (hws : MWorkspaceOK L G) : Prop :=
  ∀ ψ : MState qs, (∀ r, Inv (ψ r)) → MLoweredCleanResult L Inv G hws ψ

variable {L : PhaseProductLowerer} {Inv : qs.State → Prop}

theorem MCleanPreserving.seq {a b : MGate} (hws : MWorkspaceOK L (.seq a b))
    (ha : MCleanPreserving L Inv a hws.1) (hb : MCleanPreserving L Inv b hws.2) :
    MCleanPreserving L Inv (.seq a b) hws := by
  intro ψ hψ
  have h1 := ha ψ hψ
  have h2 := hb _ h1.2
  exact ⟨⟨h1.1, h2.1⟩, h2.2⟩

theorem MCleanPreserving.unitary {u : Gate} (hws : L.GateWorkspaceOK u)
    (h : ∀ φ, Inv φ → LoweredCleanResult qs L Inv u hws φ) :
    MCleanPreserving L Inv (.unitary u) hws :=
  fun ψ hψ => ⟨fun r => (h (ψ r) (hψ r)).1, fun r => (h (ψ r) (hψ r)).2⟩

theorem MCleanPreserving.free (hP : L.policy.Admissible) {u : Gate} (hfree : WorkspaceFree u)
    (hws : L.GateWorkspaceOK u) (hpres : ∀ φ, Inv φ → Inv (qs.eval u φ)) :
    MCleanPreserving L Inv (.unitary u) hws := by
  refine MCleanPreserving.unitary hws fun φ hφ =>
    ⟨PhaseProductLowerer.WorkspaceFree.clean hfree hws φ, ?_⟩
  rw [lowerGate_correct qs L hP u hws φ (PhaseProductLowerer.WorkspaceFree.clean hfree hws φ)]
  exact hpres φ hφ

theorem MCleanPreserving.ffPhase {q j : ℕ} (hws : MWorkspaceOK L (.ffPhase q j))
    (hpres : ∀ θ φ, Inv φ → Inv (LowerGateClass.evalL (LowGate.Phase q θ) φ)) :
    MCleanPreserving L Inv (.ffPhase q j) hws :=
  fun _ hψ => ⟨trivial, fun r => hpres _ _ (hψ r)⟩

theorem MCleanPreserving.measureReset (hP : L.policy.Admissible) {q : ℕ}
    (hws : MWorkspaceOK L (.measureReset q)) (h0 : Inv 0)
    (hpres : ∀ b φ, Inv φ → Inv (measureResetBranch q b φ)) :
    MCleanPreserving L Inv (.measureReset q) hws := by
  intro ψ hψ
  refine ⟨trivial, fun r => ?_⟩
  show Inv (if h : r = [] then 0 else measureResetBranchL q (r.getLast h) (ψ r.dropLast))
  split
  · exact h0
  · rw [measureResetBranchL_eq hP]
    exact hpres _ _ (hψ _)

/-- **The rounds keep the invariant** (`Readout.readoutRounds_cleanPreserving` through `L`). -/
theorem readoutRounds_cleanPreserving (hP : L.policy.Admissible)
    (f : ℕ → ℕ) (N c : ℕ) (y work scratch : ExtReg) (flag : ℕ)
    (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hl : SemiclassicalLayout c y work scratch flag) (m : ℕ)
    (hws : MWorkspaceOK L
      (readoutRounds (fun j => CmodMulInPlaceCore (f j) N c y work scratch flag hw hs4) c m)) :
    MCleanPreserving L (Readout.SemiclassicalCleanState qs y work scratch)
      (readoutRounds (fun j => CmodMulInPlaceCore (f j) N c y work scratch flag hw hs4) c m)
      hws := by
  have hc := Readout.offClean_of_layout hl
  have hlayout : ModMulCoreLayout y work flag c :=
    ⟨hw.2.2, by simpa [Gate.ExtReg.ownedQubits_grow] using hs4.flag_not_data,
      hs4.flag_not_work, hl.c_not_mem_data, hl.c_not_mem_work, hl.c_ne_flag⟩
  have hH : ∀ h : L.GateWorkspaceOK (Gate.H c),
      MCleanPreserving L (Readout.SemiclassicalCleanState qs y work scratch) (.unitary (Gate.H c)) h :=
    fun h => MCleanPreserving.free hP (WorkspaceFree.H c) h fun _ hφ => Readout.cleanState_H hc hφ
  induction m with
  | zero =>
      exact MCleanPreserving.free hP WorkspaceFree.id hws fun φ hφ => by rw [qs.eval_id]; exact hφ
  | succ k ih =>
      refine MCleanPreserving.seq hws (ih hws.1) ?_
      refine MCleanPreserving.seq _ (hH _) ?_
      refine MCleanPreserving.seq _ ?_ ?_
      · exact MCleanPreserving.unitary _ fun φ hφ =>
          lowered_CmodMulInPlaceCore_ready_and_clean L hP Readout.emptyExtReg y work scratch (f k) N c flag
            (Readout.emptyExtReg_ownedDisjoint _) (Readout.emptyExtReg_ownedDisjoint _)
            (Readout.emptyExtReg_ownedDisjoint _) hw (by simp) hlayout hs4 _ φ hφ
      refine MCleanPreserving.seq _ (MCleanPreserving.ffPhase _ fun θ _ hφ => Readout.cleanState_Phase θ hφ) ?_
      refine MCleanPreserving.seq _ (hH _) ?_
      exact MCleanPreserving.measureReset hP _ ThreeRegsCleanState.zero
        fun b _ hφ => Readout.cleanState_measureResetBranch hc b hφ

/-- **The lowered semiclassical run through `L` is clean** (`semiclassical_clean` through `L`). -/
theorem semiclassical_clean (hP : L.policy.Admissible) (a N c m : ℕ)
    (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK L (orderFindingSemiclassical a N c m y work scratch flag hw hs4))
    (hl : SemiclassicalLayout c y work scratch flag) (b0 : qs.Basis)
    (hzero : Readout.SemiclassicalWorkspaceCleanInput y work scratch b0)
    (hscratch : RegEncoding.toNat scratch.active b0 = 0) :
    MWorkspaceCleanState qs L (orderFindingSemiclassical a N c m y work scratch flag hw hs4)
      hws (MState.init (qs.ket b0)) := by
  have hempty : FreshZero Readout.emptyExtReg.reserve b0 := by
    have := RegEncoding.toNat_lt_ASize Reg.empty b0
    simp only [ASize, regSize, Reg.width, Reg.empty, List.length_nil, pow_zero,
      Nat.lt_one_iff] at this
    exact this
  have hstart : Readout.SemiclassicalCleanState qs y work scratch (qs.ket b0) :=
    shorConcreteCleanState_ket ⟨hempty, hzero.1, hzero.2.1, hzero.2.2⟩ hscratch
  have hinit : ∀ r, Readout.SemiclassicalCleanState qs y work scratch (MState.init (qs.ket b0) r) := by
    intro r
    unfold MState.init
    split
    · exact hstart
    · exact ThreeRegsCleanState.zero
  have hall : MCleanPreserving L (Readout.SemiclassicalCleanState qs y work scratch)
      (orderFindingSemiclassical a N c m y work scratch flag hw hs4) hws :=
    MCleanPreserving.seq hws
      (MCleanPreserving.free hP (workspaceFree_initY1 y.active) hws.1
        fun _ hφ => Readout.cleanState_initY1 hw hs4 hφ)
      (readoutRounds_cleanPreserving hP (fun j => (a ^ (2 ^ (m - 1 - j))) % N) N c y work scratch
        flag hw hs4 hl m hws.2)
  exact (hall _ hinit).1

/-- **The lowered semiclassical circuit through `L` evaluates as the circuit.** -/
theorem semiclassical_lowerM_eval (hP : L.policy.Admissible) (a N c m : ℕ)
    (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK L (orderFindingSemiclassical a N c m y work scratch flag hw hs4))
    (hl : SemiclassicalLayout c y work scratch flag) (b0 : qs.Basis)
    (hzero : Readout.SemiclassicalWorkspaceCleanInput y work scratch b0)
    (hscratch : RegEncoding.toNat scratch.active b0 = 0) :
    (lowerM L (orderFindingSemiclassical a N c m y work scratch flag hw hs4) hws).eval
        (MState.init (qs.ket b0))
      = (orderFindingSemiclassical a N c m y work scratch flag hw hs4).eval
        (MState.init (qs.ket b0)) :=
  lowerM_eval hP _ hws _ (semiclassical_clean hP a N c m y work scratch flag hw hs4 hws hl b0
    hzero hscratch)

end Semantics

/-- The measured clean-state condition at the policy instance is upstream's, for any proofs of the
two (equivalent) workspace conditions. -/
theorem ofPolicy_mWorkspaceCleanState_iff (qs : QSemantics) [RegEncoding qs.Basis]
    [GateSemanticsCore qs] [LowerGateClass qs] [MeasureClass qs] (P : ShorLoweringPolicy) :
    ∀ (g : MGate) (h : MWorkspaceOK (ofPolicy P) g) (h' : MGate.WorkspaceOK P g) (ψ : MState qs),
      MWorkspaceCleanState qs (ofPolicy P) g h ψ ↔ MGate.WorkspaceCleanState qs P g h' ψ := by
  intro g
  induction g with
  | unitary u =>
      intro h h' ψ
      simp only [MWorkspaceCleanState, MGate.WorkspaceCleanState]
      exact forall_congr' fun r => ofPolicy_gateWorkspaceCleanState_iff qs P u h h' (ψ r)
  | seq a b iha ihb =>
      intro h h' ψ
      simp only [MWorkspaceCleanState, MGate.WorkspaceCleanState]
      rw [iha h.1 h'.1 ψ, ofPolicy_lowerM P a h.1 h'.1,
        ihb h.2 h'.2 ((Policy.lowerM P a h'.1).eval ψ)]
  | measureReset q => intro _ _ _; exact Iff.rfl
  | ffPhase q j => intro _ _ _; exact Iff.rfl

/-! ## The semiclassical hypotheses from the coherent ones -/

/-- The semiclassical rounds have the lowering workspace when every multiplier has. -/
theorem rounds_workspaceOK (L : PhaseProductLowerer) (U : ℕ → Gate) (c : ℕ)
    (hU : ∀ j, L.GateWorkspaceOK (U j)) :
    ∀ m, MWorkspaceOK L (readoutRounds U c m) := by
  intro m
  induction m with
  | zero => exact trivial
  | succ k ih => exact ⟨ih, trivial, hU k, trivial, trivial, trivial⟩

/-- The coherent circuit's hypotheses through `L` give the semiclassical ones, with the control its
first exponent qubit `c`. -/
theorem semiclassical_hyps_of_coherent {L : PhaseProductLowerer} {a N : ℕ}
    {x y work scratch : ExtReg} {flag : ℕ} {hw : ModMulCircuitWorkspaceOK y work}
    {hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag} {c : ℕ} {rest : List ℕ}
    (hc : x.active.qubits = c :: rest)
    (hws : L.GateWorkspaceOK (orderFindingApprox a N x y work scratch flag hw hs4))
    (hlay : OrderFindingSpaceLayout x y work scratch flag) :
    (∀ m, MWorkspaceOK L (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) ∧
      SemiclassicalLayout c y work scratch flag := by
  have hcx : c ∈ x.ownedQubits := List.mem_append_left _ (by rw [hc]; exact List.mem_cons_self)
  have hcore : L.GateWorkspaceOK
      (CmodMulInPlaceCore ((a ^ (2 ^ 0)) % N) N c y work scratch flag hw hs4) := by
    have h3 := hws.2.2.1
    unfold modExpApproxValid at h3
    rw [hc] at h3
    exact h3.1
  refine ⟨fun m => ⟨hws.2.1, rounds_workspaceOK L
    (semiclassicalMultipliers a N c m y work scratch flag hw hs4) c (fun _ => hcore) m⟩, ?_⟩
  exact
    { c_not_mem_data := fun h => hlay.exponent_data_disjoint hcx h
      c_not_mem_work := fun h => hlay.exponent_work_disjoint hcx h
      c_not_mem_scratch := fun h => hlay.exponent_scratch_disjoint hcx h
      c_ne_flag := fun h => hlay.flag_outside_exponent (h ▸ hcx) }

end PhaseProductLowerer

end Shor
