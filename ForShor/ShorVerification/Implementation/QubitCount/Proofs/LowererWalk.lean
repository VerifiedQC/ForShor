import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Lowering
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.LowererQFT
import ForShor.ShorVerification.Implementation.Lowerer.Compiler

/-!
# Qubit count: the walk of `PhaseProductLowerer.lowerGate`

`Lowering.lean` with `Lw : PhaseProductLowerer` in place of the policy: the opaque-block walk
`sAfterL`/`sPeakL`/`sGoodL` reads the QFT's pools from `Lw` (`Lw.qftXWork`, `Lw.qftZWork`) and charges a
phase product `need x.width z.width` and a QFT `Rec.qftPeakOf need`, and `lower_walkL` shows that the walk of
`Lw.lowerGate G` agrees with it in both directions whenever `Lw`'s products walk with `need`
(`PhaseProductLowerer.PlanWalk`, `CPlanWalk`; `Facts.peak` gives both for every lowerer with facts,
`treeFacts` for every tree).

The constant arithmetic and the primitive gates are lowered as under a policy, so their blocks are
upstream's (`cmpGe_block`, `cSub_block` at `Lw.policy`); the QFT block is `qftPlan_walkL` /
`qftPeak_claimL`, and the product blocks are the lowerer's walks.
-/

namespace Shor
namespace QubitCount

open Gate

variable (Lw : PhaseProductLowerer)

/-- Live set after a high-level gate under `Lw`, its blocks opaque. -/
def sAfterL : Gate → Bool → Finset ℕ → Finset ℕ
  | .id, _, L => L
  | .seq U V, true, L => sAfterL V true (sAfterL U true L)
  | .seq U V, false, L => sAfterL U false (sAfterL V false L)
  | .adj U, d, L => sAfterL U (!d) L
  | .QFT r, _, L => if 2 ≤ r.width then L \ firstOf (Lw.qftXWork r) else L
  | .SignedPhaseProd _ _ _, _, L => L
  | .CSignedPhaseProd _ _ _ _, _, L => L
  | .CmpGeConst _ _ s _, _, L => L ∪ allocBits s 1
  | .CSubConst _ _ s _, _, L => L ∪ allocBits s 1
  | .idealCtrlModMul _ _ _ _, _, L => L
  | g, d, L => match sPrim g with
    | some u => after u d L
    | none => L

/-- Peak of a high-level gate under `Lw`, its blocks opaque, scratch included: `sPeak` with `Lw`'s pools,
a QFT charged `Rec.qftPeakOf need` and a phase product on operands of widths `wx`, `wz` and spare
capacities `cx`, `cz` charged `pc wx cx wz cz` (`lower_walkL`: `pc wx _ wz _ = need wx wz`). -/
def sPeakL (need : ℕ → ℕ → ℕ) (pc : ℕ → ℕ → ℕ → ℕ → ℕ) : Gate → Bool → Finset ℕ → ℕ
  | .id, _, L => L.card
  | .seq U V, true, L => max (sPeakL need pc U true L) (sPeakL need pc V true (sAfterL Lw U true L))
  | .seq U V, false, L => max (sPeakL need pc V false L) (sPeakL need pc U false (sAfterL Lw V false L))
  | .adj U, d, L => sPeakL need pc U (!d) L
  | .QFT r, _, L =>
      if 2 ≤ r.width then (L \ firstOf (Lw.qftXWork r)).card + Rec.qftPeakOf need r.width
      else L.card
  | .SignedPhaseProd _ x z, _, L => L.card + pc x.width x.capacity z.width z.capacity
  | .CSignedPhaseProd _ _ x z, _, L => L.card + pc x.width x.capacity z.width z.capacity
  | .CmpGeConst _ _ s _, _, L =>
      (L ∪ allocBits s 1).card + max 2 (negationScratch Lw.policy.negation s.width)
  | .CSubConst _ _ s _, _, L => (L ∪ allocBits s 1).card + negationScratch Lw.policy.negation s.width
  | .idealCtrlModMul _ _ _ _, _, L => L.card
  | g, d, L => match sPrim g with
    | some u => peak (scratchFor Lw.policy.negation) u d L
    | none => L.card

/-- Every block of a high-level gate starts from a live set it can be counted from, the QFT's pools
being `Lw`'s. -/
def sGoodL : Gate → Bool → Finset ℕ → Prop
  | .id, _, _ => True
  | .seq U V, true, L => sGoodL U true L ∧ sGoodL V true (sAfterL Lw U true L)
  | .seq U V, false, L => sGoodL V false L ∧ sGoodL U false (sAfterL Lw V false L)
  | .adj U, d, L => sGoodL U (!d) L
  | .QFT r, true, L =>
      regQubitSet r.active ⊆ L ∧ _root_.Disjoint L (regQubitSet (Lw.qftZWork r)) ∧
        L ∩ regQubitSet (Lw.qftXWork r) ⊆ firstOf (Lw.qftXWork r)
  | .QFT r, false, L => regQubitSet r.active ⊆ L ∧ _root_.Disjoint L (regQubitSet r.reserve)
  | .SignedPhaseProd _ x z, _, L => ppLive x z L
  | .CSignedPhaseProd c _ x z, _, L => c ∈ L ∧ ppLive x z L
  | .CmpGeConst _ data s flag, true, L =>
      regQubitSet data.active ⊆ L ∧ regQubitSet s.active ⊆ L ∧ flag ∈ L ∧
        _root_.Disjoint (allocBits data 1) (L ∪ allocBits s 1)
  | .CSubConst _ data s flag, true, L =>
      regQubitSet data.active ⊆ L ∧ regQubitSet s.active ⊆ L ∧ flag ∈ L
  | .CmpGeConst _ _ _ _, false, _ => False
  | .CSubConst _ _ _ _, false, _ => False
  | .idealCtrlModMul _ _ _ _, _, _ => False
  | g, d, L => match sPrim g with
    | some u => WellFormed u d L
    | none => False

/-! ## Blocks -/

lemma qft_blockL (need : ℕ → ℕ → ℕ) (pc : ℕ → ℕ → ℕ → ℕ → ℕ) (hW : PhaseProductLowerer.PlanWalk Lw need)
    (hP : Lw.policy.Admissible) (r : ExtReg) (hws : Lw.QFTReserveOK r) (d : Bool)
    (L : Finset ℕ) (h : sGoodL Lw (.QFT r) d L) :
    after (Lw.lowerQFT r hws) d L = sAfterL Lw (.QFT r) d L ∧
    peak (scratchFor Lw.policy.negation) (Lw.lowerQFT r hws) d L = sPeakL Lw need pc (.QFT r) d L := by
  have hpools := qftPools_subsetL Lw r
  cases d
  · obtain ⟨hr, hres⟩ := h
    obtain ⟨a, p, w⟩ := qftPeak_claimL Lw need hW hP r hws L hr hres
    obtain ⟨a', p'⟩ := backward_of_forward w a
    have hfirst : L \ firstOf (Lw.qftXWork r) = L := Finset.sdiff_eq_self_of_disjoint
      (Finset.disjoint_of_subset_right ((firstOf_subset _).trans hpools.1) hres)
    simp only [sAfterL, sPeakL, hfirst]
    refine ⟨by rw [a']; split <;> rfl, ?_⟩
    rw [p', show peak (scratchFor Lw.policy.negation) (Lw.lowerQFT r hws) true L = _ from p]
    split
    · rfl
    · next h2 => rw [qftPeakOf_lt_two need (by omega)]; rfl
  · obtain ⟨hr, hz, hx⟩ := h
    obtain ⟨a, p, _⟩ := qftPlan_walkL Lw need hW hP _ _ r.active hws.explicitWorkspace L hr hz hx
    exact ⟨a, p⟩

lemma signed_blockL (need : ℕ → ℕ → ℕ) (hW : PhaseProductLowerer.PlanWalk Lw need)
    (hP : Lw.policy.Admissible) (phi : Angle) (x z : ExtReg) (hws : Lw.WorkspaceOK x z)
    (d : Bool) (L : Finset ℕ) (h : ppLive x z L) :
    after (Lw.lowerSignedPhaseProd phi x z) d L = L ∧
    peak (scratchFor Lw.policy.negation) (Lw.lowerSignedPhaseProd phi x z) d L
      = L.card + need x.width z.width := by
  obtain ⟨a, p, w⟩ := hW hP phi x z hws L h.1 h.2.1 h.2.2
  cases d
  · obtain ⟨a', p'⟩ := backward_of_forward w a
    exact ⟨a', p'.trans p⟩
  · exact ⟨a, p⟩

lemma csigned_blockL (need : ℕ → ℕ → ℕ) (hC : PhaseProductLowerer.CPlanWalk Lw need)
    (hP : Lw.policy.Admissible) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (hws : Lw.CWorkspaceOK ctrl x z) (d : Bool) (L : Finset ℕ) (hc : ctrl ∈ L)
    (h : ppLive x z L) :
    after (Lw.lowerCSignedPhaseProd ctrl phi x z) d L = L ∧
    peak (scratchFor Lw.policy.negation) (Lw.lowerCSignedPhaseProd ctrl phi x z) d L
      = L.card + need x.width z.width := by
  obtain ⟨a, p, w⟩ := hC hP ctrl phi x z hws L hc h.1 h.2.1 h.2.2
  cases d
  · obtain ⟨a', p'⟩ := backward_of_forward w a
    exact ⟨a', p'.trans p⟩
  · exact ⟨a, p⟩

/-! ## The theorem -/

/-- The walk of `Lw.lowerGate G` is the walk of `G` with its blocks opaque, when `Lw`'s products walk
with `need`. -/
theorem lower_walkL (need : ℕ → ℕ → ℕ) (hW : PhaseProductLowerer.PlanWalk Lw need)
    (hC : PhaseProductLowerer.CPlanWalk Lw need) (hP : Lw.policy.Admissible) :
    ∀ (G : Gate) (hws : Lw.GateWorkspaceOK G) (d : Bool) (L : Finset ℕ),
      sGoodL Lw G d L →
      after (Lw.lowerGate G hws) d L = sAfterL Lw G d L ∧
      peak (scratchFor Lw.policy.negation) (Lw.lowerGate G hws) d L
        = sPeakL Lw need (fun wx _ wz _ => need wx wz) G d L := by
  intro G
  induction G with
  | id => intro _ d L _; simp [PhaseProductLowerer.lowerGate, after, peak, sAfterL, sPeakL]
  | seq U V ihU ihV =>
      intro hws d L h
      cases d
      · obtain ⟨hV, hU⟩ := h
        obtain ⟨aV, pV⟩ := ihV hws.2 false L hV
        obtain ⟨aU, pU⟩ := ihU hws.1 false _ hU
        simp only [PhaseProductLowerer.lowerGate, after, peak, sAfterL, sPeakL]
        rw [aV, aU, pV, pU]
        exact ⟨rfl, rfl⟩
      · obtain ⟨hU, hV⟩ := h
        obtain ⟨aU, pU⟩ := ihU hws.1 true L hU
        obtain ⟨aV, pV⟩ := ihV hws.2 true _ hV
        simp only [PhaseProductLowerer.lowerGate, after, peak, sAfterL, sPeakL]
        rw [aU, aV, pU, pV]
        exact ⟨rfl, rfl⟩
  | adj U ih =>
      intro hws d L h
      exact ih hws (!d) L h
  | H _ | X _ | CNOT _ _ | Toffoli _ _ _ | RadixReverse _ _ | ShiftL _ _ | ShiftR _ _
  | Negate _ | AddScaled _ _ _ _ | zeroExtend _ _ | signExtend _ _ | zeroDealloc _ _
  | signDealloc _ _ =>
      intro _ d L _; exact ⟨rfl, rfl⟩
  | QFT r => intro hws d L h; exact qft_blockL Lw need _ hW hP r hws d L h
  | SignedPhaseProd phi x z =>
      intro hws d L h
      exact signed_blockL Lw need hW hP phi x z hws d L h
  | CSignedPhaseProd c phi x z =>
      intro hws d L h
      exact csigned_blockL Lw need hC hP c phi x z hws d L h.1 h.2
  | CmpGeConst N data s flag =>
      intro hws d L h
      cases d
      · exact h.elim
      · exact cmpGe_block Lw.policy N data s flag hws L h
  | CSubConst N data s flag =>
      intro hws d L h
      cases d
      · exact h.elim
      · exact cSub_block Lw.policy N data s flag hws L h
  | idealCtrlModMul _ _ _ _ => intro hws; exact hws.elim

end QubitCount
end Shor

#print axioms Shor.QubitCount.lower_walkL
