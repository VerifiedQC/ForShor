import ForShor.ShorVerification.Implementation.Lowerer.Facts
import ForShor.ShorVerification.Implementation.Lowerer.Readout.Balanced
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowerPeak
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.BalancedUL
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.ModMulL

/-!
# Readout: the peak of the lowered semiclassical circuit, through a lowerer

`Readout/Proofs/LowerPeak.lean` with `L : PhaseProductLowerer` in place of the policy. The lowered real
circuit (`initY1`, then `m ≥ 1` rounds `H c ;; CmodMulInPlaceCore … (ctrl := c) ;; ffPhase c j ;; H c ;;
measureReset c`), walked from `orderFindingBaseSetSC`, returns to it and peaks at its size plus one
modular multiplication's peak (none with no round), each phase product charged `need` (or its balanced
site's `sitePeakOf need L.need R`) and each QFT `Rec.qftPeakOf need`, for every `need` with
`PlanWalk L need` and `CPlanWalk L need` (`Facts.peak` gives both; `treeFacts` gives them for every tree).

* `LowersAs L need pc f`: the gate lowering `f` walks every unitary part as the opaque-block walk with
  budget `pc`. `lowersAs_direct` is `lower_walkL`, `lowersAs_balanced` is `balance_walkL` then `lower_walkL`.
* `round_fact`, `readoutRounds_fact`, `circuit_fact`: the rounds and the circuit, for any such `f`.
* `semiclassical_peak_eq`, `semiclassical_peak_eq_balanced`, `semiclassical_peak_eq_U`: the plain
  lowering, the balanced one, and the balanced one when the four sites hold their splits' need (the
  width-only count `Rec.orderFindingPeakUSCL`).
* `ofPolicy_semiclassical_peak_eq` (and `_balanced`): at `ofPolicy P` with `need = Rec.peakReserve P` they
  are upstream's `Readout.semiclassical_peak_eq` and its balanced counterpart.

`MFact` is upstream's (`Readout.MFact`), read at `L.policy`: it only uses the policy's negation.
-/

namespace Shor

namespace QubitCount

open _root_.Shor.Balanced

namespace Rec

/-- Peak extra qubits of the semiclassical circuit through `Lw` when every site splits: upstream's
`orderFindingPeakUSCD` with `need` and `Rec.qftPeakOf need`, from the widths alone. -/
def orderFindingPeakUSCL (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (dW wW sW : ℕ) : ℕ :=
  _root_.Shor.orderFindingPeakSCWith Lw.policy.negation
    (fun wx _ wz _ => _root_.Shor.sitePeakU need defaultRule wx wz) (Rec.qftPeakOf need)
    dW 0 wW 0 sW 0

end Rec

/-- When the four sites of a multiplication hold their splits' need, the capacity-aware balanced
semiclassical peak through `Lw` is the width-only one. -/
theorem orderFindingPeakSCWith_eq_U (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ)
    (dW dC wW wC sW sC : ℕ)
    (h1x : (siteNeedOf Lw.need defaultRule (dW + 1) (wW + 1)).1 ≤ dC - 2)
    (h1z : (siteNeedOf Lw.need defaultRule (dW + 1) (wW + 1)).2 ≤ wC - 1)
    (h2x : (siteNeedOf Lw.need defaultRule (wW + 1) (dW + 2)).1 ≤ wC - 1)
    (h2z : (siteNeedOf Lw.need defaultRule (wW + 1) (dW + 2)).2 ≤ dC - 2)
    (h4x : (siteNeedOf Lw.need defaultRule (wW + 1) (sW + 1)).1 ≤ wC - 1)
    (h4z : (siteNeedOf Lw.need defaultRule (wW + 1) (sW + 1)).2 ≤ sC - 1)
    (h5x : (siteNeedOf Lw.need defaultRule (dW + 2) (wW + 1)).1 ≤ dC - 2)
    (h5z : (siteNeedOf Lw.need defaultRule (dW + 2) (wW + 1)).2 ≤ wC - 1) :
    _root_.Shor.orderFindingPeakSCWith Lw.policy.negation (sitePeakOf need Lw.need defaultRule)
        (Rec.qftPeakOf need) dW dC wW wC sW sC
      = Rec.orderFindingPeakUSCL Lw need dW wW sW := by
  unfold Rec.orderFindingPeakUSCL _root_.Shor.orderFindingPeakSCWith _root_.Shor.modMulPeakWith
    _root_.Shor.modMulPhasePeaksWith
  dsimp only
  rw [sitePeakOf_eq_U_of_siteNeed _ _ h1x h1z, sitePeakOf_eq_U_of_siteNeed _ _ h2x h2z,
    sitePeakOf_eq_U_of_siteNeed _ _ h4x h4z, sitePeakOf_eq_U_of_siteNeed _ _ h5x h5z]

end QubitCount

namespace PhaseProductLowerer

open QubitCount Gate
open _root_.Shor.Balanced (Rule siteNeedOf defaultRule)

/-! ## The lowering with a given gate lowering -/

/-- `lowerM` with the gate lowering `f` on the unitary parts: `seq` kept, `measureReset` and `ffPhase`
copied (upstream's `Policy.lowerMWith`). -/
def lowerMWith (L : PhaseProductLowerer) (f : (u : Gate) → L.GateWorkspaceOK u → LowGate) :
    (g : MGate) → MWorkspaceOK L g → MLowGate
  | .unitary g, h => .unitary (f g h)
  | .seq a b, h => .seq (lowerMWith L f a h.1) (lowerMWith L f b h.2)
  | .measureReset q, _ => .measureReset q
  | .ffPhase q j, _ => .ffPhase q j

/-- `lowerM` is `lowerMWith` the gate lowering of `L`. -/
theorem lowerM_eq_lowerMWith (L : PhaseProductLowerer) :
    ∀ (g : MGate) (h : MWorkspaceOK L g), lowerM L g h = lowerMWith L L.lowerGate g h := by
  intro g
  induction g with
  | unitary u => intro h; rfl
  | seq a b iha ihb =>
      intro h
      simp only [lowerM, lowerMWith]
      rw [iha h.1, ihb h.2]
  | measureReset q => intro _; rfl
  | ffPhase q j => intro _; rfl

/-- `lowerMBalanced` is `lowerMWith` the gate lowering after the balanced split. -/
theorem lowerMBalanced_eq_lowerMWith (L : PhaseProductLowerer) (R : Rule) :
    ∀ (g : MGate) (h : MWorkspaceOK L g), lowerMBalanced L R g h
      = lowerMWith L (fun u hu => L.lowerGate (Balanced.balance L R u) (Balanced.balance_ok L R u hu))
          g h := by
  intro g
  induction g with
  | unitary u => intro h; rfl
  | seq a b iha ihb =>
      intro h
      simp only [lowerMBalanced, lowerMWith]
      rw [iha h.1, ihb h.2]
  | measureReset q => intro _; rfl
  | ffPhase q j => intro _; rfl

/-- The lowered semiclassical circuit after the balanced split through `L`. -/
def orderFindingSemiclassicalLowBalanced (L : PhaseProductLowerer) (R : Rule) (a N c m : ℕ)
    (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK L (orderFindingSemiclassical a N c m y work scratch flag hw hs4)) :
    MLowGate :=
  lowerMBalanced L R (orderFindingSemiclassical a N c m y work scratch flag hw hs4) hws

/-! ## Gate lowerings that walk as their opaque blocks -/

/-- The gate lowering `f` walks every unitary part as the opaque-block walk with the phase-product
budget `pc` (`SFactL L need pc`). -/
def LowersAs (L : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (pc : ℕ → ℕ → ℕ → ℕ → ℕ)
    (f : (u : Gate) → L.GateWorkspaceOK u → LowGate) : Prop :=
  ∀ (u : Gate) (hws : L.GateWorkspaceOK u) (Ls M : Finset ℕ) (p : ℕ),
    SFactL L need pc u true Ls M p → Readout.MFact L.policy (.unitary (f u hws)) Ls M p

/-- `L.lowerGate` walks with the direct budget (`lower_walkL`). -/
theorem lowersAs_direct (L : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (hW : PlanWalk L need)
    (hC : CPlanWalk L need) (hP : L.policy.Admissible) :
    LowersAs L need (fun wx _ wz _ => need wx wz) L.lowerGate := by
  intro u hws Ls M p h
  obtain ⟨g, a, pk⟩ := h
  obtain ⟨la, lp⟩ := lower_walkL L need hW hC hP u hws true Ls g
  exact ⟨la.trans a, lp.trans pk⟩

/-- The balanced lowering walks with the site budget (`balance_walkL`, then `lower_walkL`). -/
theorem lowersAs_balanced (L : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (hW : PlanWalk L need)
    (hC : CPlanWalk L need) (hP : L.policy.Admissible) (R : Rule) :
    LowersAs L need (sitePeakOf need L.need R)
      (fun u hu => L.lowerGate (Balanced.balance L R u) (Balanced.balance_ok L R u hu)) := by
  intro u hws Ls M p h
  obtain ⟨g, a, pk⟩ := h
  obtain ⟨gb, ab, pb⟩ := balance_walkL (Lw := L) (need := need) R u hws true Ls g
  obtain ⟨la, lp⟩ := lower_walkL L need hW hC hP _ (Balanced.balance_ok L R u hws) true Ls gb
  exact ⟨la.trans (ab.trans a), lp.trans (pb.trans pk)⟩

/-! ## The rounds -/

section Rounds

variable {L : PhaseProductLowerer} {need : ℕ → ℕ → ℕ} {pc : ℕ → ℕ → ℕ → ℕ → ℕ}
  {f : (u : Gate) → L.GateWorkspaceOK u → LowGate}

/-- One lowered round on a live control `c`, when the multiplier returns to `Ls` and peaks `e`
above it. -/
theorem round_fact (hf : LowersAs L need pc f) {U : Gate} {c j : ℕ} {Ls : Finset ℕ} {e : ℕ}
    (hc : c ∈ Ls) (hU : SFactL L need pc U true Ls Ls (Ls.card + e))
    (hws : MWorkspaceOK L (.seq (.unitary (Gate.H c)) (.seq (.unitary U)
        (.seq (.ffPhase c j) (.seq (.unitary (Gate.H c)) (.measureReset c)))))) :
    Readout.MFact L.policy (lowerMWith L f (.seq (.unitary (Gate.H c)) (.seq (.unitary U)
        (.seq (.ffPhase c j) (.seq (.unitary (Gate.H c)) (.measureReset c))))) hws)
      Ls Ls (Ls.card + e) := by
  have fH := hf _ hws.1 _ _ _ (SFactL.H (Lw := L) (need := need) (pc := pc) hc true)
  have fH' := hf _ hws.2.2.2.1 _ _ _ (SFactL.H (Lw := L) (need := need) (pc := pc) hc true)
  have fU := hf _ hws.2.1 _ _ _ hU
  have := Readout.MFact.seq fH (Readout.MFact.seq fU (Readout.MFact.seq
    (Readout.MFact.ffPhase (P := L.policy) (j := j) hc)
    (Readout.MFact.seq fH' (Readout.MFact.measureReset (P := L.policy) hc))))
  refine this.congr_peak ?_
  simp

/-- **The rounds.** `m` lowered rounds on a live control `c`, each multiplier returning to `Ls` and
peaking `e` above it, return to `Ls` and peak `e` above it (`0` with no round). -/
theorem readoutRounds_fact (hf : LowersAs L need pc f) (U : ℕ → Gate) {c : ℕ} {Ls : Finset ℕ} {e : ℕ}
    (hc : c ∈ Ls) (hU : ∀ j, SFactL L need pc (U j) true Ls Ls (Ls.card + e)) :
    ∀ (m : ℕ) (hws : MWorkspaceOK L (readoutRounds U c m)),
      Readout.MFact L.policy (lowerMWith L f (readoutRounds U c m) hws) Ls Ls
        (Ls.card + if m = 0 then 0 else e) := by
  intro m
  induction m with
  | zero =>
      intro hws
      exact (hf _ hws _ _ _ (SFactL.id (Lw := L) (need := need) (pc := pc) true Ls)).congr_peak
        (by simp)
  | succ k ih =>
      intro hws
      have := Readout.MFact.seq (ih hws.1) (round_fact (j := k) hf hc (hU k) hws.2)
      refine this.congr_peak ?_
      simp only [Nat.succ_ne_zero, ite_false]
      congr 1
      split <;> simp

end Rounds

/-! ## The circuit -/

section Circuit

variable {c : ℕ} {y work scratch : ExtReg} {flag N : ℕ}

/-- `initY1` on the data register acts on a live qubit of the base set. -/
theorem initY1_factSCL (L : PhaseProductLowerer) (need : ℕ → ℕ → ℕ)
    (pc : ℕ → ℕ → ℕ → ℕ → ℕ) :
    SFactL L need pc (initY1 y.active) true (orderFindingBaseSetSC c y work scratch flag)
      (orderFindingBaseSetSC c y work scratch flag)
      ((orderFindingBaseSetSC c y work scratch flag).card + 0) := by
  have hy : regQubitSet (y.grow 1).active ⊆ orderFindingBaseSetSC c y work scratch flag :=
    fun q h => Readout.mem_baseSC_of (Or.inr (Or.inl h))
  unfold initY1
  split
  · exact SFactL.id true _
  · next q rest heq =>
      apply SFactL.X
      apply hy
      rw [grow_active]
      apply Finset.mem_union_left
      rw [mem_regQubitSet, heq]
      exact List.mem_cons_self

end Circuit

/-- **The lowered circuit, any lowering.** For a gate lowering `f` that walks as the opaque-block walk
with budget `pc`, the lowered real semiclassical circuit returns to the base set and peaks at its size
plus (for `m ≥ 1`) one modular multiplication's peak `Rec.modMulPeakWithL L need pc`. -/
theorem circuit_fact {L : PhaseProductLowerer} {need : ℕ → ℕ → ℕ} {pc : ℕ → ℕ → ℕ → ℕ → ℕ}
    {f : (u : Gate) → L.GateWorkspaceOK u → LowGate} (hf : LowersAs L need pc f)
    (a N c m : ℕ) (y work scratch : ExtReg) (flag : ℕ)
    (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK L (orderFindingSemiclassical a N c m y work scratch flag hw hs4))
    (hlay : SemiclassicalLayout c y work scratch flag) :
    Readout.MFact L.policy
      (lowerMWith L f (orderFindingSemiclassical a N c m y work scratch flag hw hs4) hws)
      (orderFindingBaseSetSC c y work scratch flag) (orderFindingBaseSetSC c y work scratch flag)
      ((orderFindingBaseSetSC c y work scratch flag).card
        + if m = 0 then 0 else Rec.modMulPeakWithL L need pc y.width y.capacity work.width
            work.capacity scratch.width scratch.capacity) := by
  have hc : c ∈ orderFindingBaseSetSC c y work scratch flag := Readout.mem_baseSC_of (Or.inl rfl)
  have hms := Readout.mulSpace_baseSC hw hs4 hlay
  have hU : ∀ j, SFactL L need pc
      (semiclassicalMultipliers a N c m y work scratch flag hw hs4 j) true
      (orderFindingBaseSetSC c y work scratch flag) (orderFindingBaseSetSC c y work scratch flag)
      ((orderFindingBaseSetSC c y work scratch flag).card
        + Rec.modMulPeakWithL L need pc y.width y.capacity work.width work.capacity
          scratch.width scratch.capacity) :=
    fun j => core_factL _ N hw hs4 hms
  have fI := hf _ hws.1 _ _ _ (initY1_factSCL (c := c) (y := y) (work := work)
    (scratch := scratch) (flag := flag) L need pc)
  have fR := readoutRounds_fact hf _ hc hU m hws.2
  exact (Readout.MFact.seq fI fR).congr_peak (by simp)

/-! ## The claims -/

/-- **The lowered semiclassical circuit through `L`, every `m`.** With the layout `hlay`, the lowered
circuit returns to the base set and peaks at its size plus (for `m ≥ 1`) one modular multiplication's
peak, every phase product charged `need` and every QFT `Rec.qftPeakOf need`. -/
theorem semiclassical_peak_eq (L : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (hW : PlanWalk L need)
    (hC : CPlanWalk L need) (hP : L.policy.Admissible) (a N c m : ℕ) (y work scratch : ExtReg)
    (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK L (orderFindingSemiclassical a N c m y work scratch flag hw hs4))
    (hlay : SemiclassicalLayout c y work scratch flag) :
    MLowGate.after (orderFindingSemiclassicalLow L a N c m y work scratch flag hw hs4 hws)
        (orderFindingBaseSetSC c y work scratch flag)
      = orderFindingBaseSetSC c y work scratch flag ∧
    (orderFindingSemiclassicalLow L a N c m y work scratch flag hw hs4 hws).peakQubitsFor
        L.policy.negation (orderFindingBaseSetSC c y work scratch flag)
      = (orderFindingBaseSetSC c y work scratch flag).card
        + if m = 0 then 0 else
            orderFindingPeakSCWith L.policy.negation (fun wx _ wz _ => need wx wz)
              (Rec.qftPeakOf need) y.width 0 work.width 0 scratch.width 0 := by
  have := circuit_fact (lowersAs_direct L need hW hC hP) a N c m y work scratch flag hw hs4 hws hlay
  unfold orderFindingSemiclassicalLow
  rw [lowerM_eq_lowerMWith]
  exact ⟨this.1, this.2⟩

/-- **The balanced lowered semiclassical circuit through `L`, every `m`**: as `semiclassical_peak_eq`
with every phase product charged its site, `sitePeakOf need L.need R`. -/
theorem semiclassical_peak_eq_balanced (L : PhaseProductLowerer) (need : ℕ → ℕ → ℕ)
    (hW : PlanWalk L need) (hC : CPlanWalk L need) (hP : L.policy.Admissible) (R : Rule)
    (a N c m : ℕ) (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK L (orderFindingSemiclassical a N c m y work scratch flag hw hs4))
    (hlay : SemiclassicalLayout c y work scratch flag) :
    MLowGate.after
        (orderFindingSemiclassicalLowBalanced L R a N c m y work scratch flag hw hs4 hws)
        (orderFindingBaseSetSC c y work scratch flag)
      = orderFindingBaseSetSC c y work scratch flag ∧
    (orderFindingSemiclassicalLowBalanced L R a N c m y work scratch flag hw hs4 hws).peakQubitsFor
        L.policy.negation (orderFindingBaseSetSC c y work scratch flag)
      = (orderFindingBaseSetSC c y work scratch flag).card
        + if m = 0 then 0 else
            orderFindingPeakSCWith L.policy.negation (sitePeakOf need L.need R)
              (Rec.qftPeakOf need) y.width y.capacity work.width work.capacity scratch.width
              scratch.capacity := by
  have := circuit_fact (lowersAs_balanced L need hW hC hP R) a N c m y work scratch flag hw hs4 hws
    hlay
  unfold orderFindingSemiclassicalLowBalanced
  rw [lowerMBalanced_eq_lowerMWith]
  exact ⟨this.1, this.2⟩

/-- **The balanced lowered semiclassical circuit through `L`, when its four sites hold their splits'
need**: the peak is the width-only `Rec.orderFindingPeakUSCL`. -/
theorem semiclassical_peak_eq_U (L : PhaseProductLowerer) (need : ℕ → ℕ → ℕ)
    (hW : PlanWalk L need) (hC : CPlanWalk L need) (hP : L.policy.Admissible)
    (a N c m : ℕ) (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MWorkspaceOK L (orderFindingSemiclassical a N c m y work scratch flag hw hs4))
    (hlay : SemiclassicalLayout c y work scratch flag)
    (h1x : (siteNeedOf L.need defaultRule (y.width + 1) (work.width + 1)).1 ≤ y.capacity - 2)
    (h1z : (siteNeedOf L.need defaultRule (y.width + 1) (work.width + 1)).2 ≤ work.capacity - 1)
    (h2x : (siteNeedOf L.need defaultRule (work.width + 1) (y.width + 2)).1 ≤ work.capacity - 1)
    (h2z : (siteNeedOf L.need defaultRule (work.width + 1) (y.width + 2)).2 ≤ y.capacity - 2)
    (h4x : (siteNeedOf L.need defaultRule (work.width + 1) (scratch.width + 1)).1
      ≤ work.capacity - 1)
    (h4z : (siteNeedOf L.need defaultRule (work.width + 1) (scratch.width + 1)).2
      ≤ scratch.capacity - 1)
    (h5x : (siteNeedOf L.need defaultRule (y.width + 2) (work.width + 1)).1 ≤ y.capacity - 2)
    (h5z : (siteNeedOf L.need defaultRule (y.width + 2) (work.width + 1)).2
      ≤ work.capacity - 1) :
    MLowGate.after
        (orderFindingSemiclassicalLowBalanced L defaultRule a N c m y work scratch flag hw hs4 hws)
        (orderFindingBaseSetSC c y work scratch flag)
      = orderFindingBaseSetSC c y work scratch flag ∧
    (orderFindingSemiclassicalLowBalanced L defaultRule a N c m y work scratch flag hw hs4
        hws).peakQubitsFor L.policy.negation (orderFindingBaseSetSC c y work scratch flag)
      = (orderFindingBaseSetSC c y work scratch flag).card
        + if m = 0 then 0 else
            Rec.orderFindingPeakUSCL L need y.width work.width scratch.width := by
  obtain ⟨h1, h2⟩ := semiclassical_peak_eq_balanced L need hW hC hP defaultRule a N c m y work
    scratch flag hw hs4 hws hlay
  refine ⟨h1, h2.trans ?_⟩
  rw [orderFindingPeakSCWith_eq_U L need _ _ _ _ _ _ h1x h1z h2x h2z h4x h4z h5x h5z]

/-! ## The band policy: upstream's statements -/

/-- At the policy instance with `need = Rec.peakReserve P`, `semiclassical_peak_eq` is upstream's
`Readout.semiclassical_peak_eq`. -/
theorem ofPolicy_semiclassical_peak_eq (P : ShorLoweringPolicy) (hP : P.Admissible)
    (a N c m : ℕ) (y work scratch : ExtReg) (flag : ℕ) (hw : ModMulCircuitWorkspaceOK y work)
    (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : MGate.WorkspaceOK P (orderFindingSemiclassical a N c m y work scratch flag hw hs4))
    (hlay : SemiclassicalLayout c y work scratch flag) :
    MLowGate.after (_root_.Shor.orderFindingSemiclassicalLow P a N c m y work scratch flag hw hs4 hws)
        (orderFindingBaseSetSC c y work scratch flag)
      = orderFindingBaseSetSC c y work scratch flag ∧
    (_root_.Shor.orderFindingSemiclassicalLow P a N c m y work scratch flag hw hs4 hws).peakQubitsFor
        P.negation (orderFindingBaseSetSC c y work scratch flag)
      = (orderFindingBaseSetSC c y work scratch flag).card
        + if m = 0 then 0 else Policy.orderFindingPeakSC P y.width work.width scratch.width := by
  have hws' := (ofPolicy_mWorkspaceOK_iff P _).mpr hws
  have := semiclassical_peak_eq (ofPolicy P) (Rec.peakReserve P) (ofPolicy_walk P)
    (ofPolicy_cwalk P) hP a N c m y work scratch flag hw hs4 hws' hlay
  unfold orderFindingSemiclassicalLow at this
  rw [ofPolicy_lowerM P _ hws' hws] at this
  refine ⟨this.1, this.2.trans ?_⟩
  rw [Readout.orderFindingPeakSC_eq P _ y.capacity _ work.capacity _ scratch.capacity]
  rfl

end PhaseProductLowerer

end Shor
