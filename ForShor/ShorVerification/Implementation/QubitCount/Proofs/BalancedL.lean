import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Balanced
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.OrderFindingL
import ForShor.ShorVerification.Implementation.Lowerer.Balanced

/-!
# Qubit count: balanced phase products, through a lowerer

`Balanced.lean` with `Lw : PhaseProductLowerer` in place of the policy:
`PhaseProductLowerer.Balanced.balance Lw R` replaces each phase product by
`PhaseProductLowerer.Balanced.siteGate Lw R` (the split when `Lw`'s fit check passes,
`PhaseProductLowerer.Balanced.fitsB`), and walked with the products opaque each site peaks as
`sitePeakOf need Lw.need R`. With `orderFinding_factL` and `lower_walkL` that gives the balanced count
(`orderFindingPeakBalancedL`). The facts on controls and owned registers are upstream's own.
-/

namespace Shor
namespace QubitCount

open Gate _root_.Shor.Balanced

/-- The balancing pass through `Lw` (`PhaseProductLowerer.Balanced.balance`). -/
local notation "balanceL" => PhaseProductLowerer.Balanced.balance

variable {Lw : PhaseProductLowerer} {need : ℕ → ℕ → ℕ} {pc : ℕ → ℕ → ℕ → ℕ → ℕ}

/-! ## Extensions by any number of qubits -/

/-- An extension, walked forwards, activates its bits. -/
lemma SFactL.ext_fwd {E : Gate} {r : ExtReg} {n : ℕ} (hE : E = .zeroExtend r n ∨ E = .signExtend r n)
    {L : Finset ℕ} (hfresh : _root_.Disjoint (allocBits r n) L) (hcap : r.CanGrow n) :
    SFactL Lw need pc E true L (L ∪ allocBits r n) (L.card + n) := by
  have hcard : (L ∪ allocBits r n).card = L.card + n := by
    rw [Finset.card_union_of_disjoint hfresh.symm, card_allocBits r hcap]
  rcases hE with rfl | rfl <;>
  · refine ⟨(moveOK_true _ _).mpr hfresh, rfl, ?_⟩
    show max L.card (move true (allocBits r n) L).card = _
    rw [move_true, hcard]; exact max_eq_right (Nat.le_add_right _ _)

/-- An extension, walked backwards, releases its bits. -/
lemma SFactL.ext_bwd {E : Gate} {r : ExtReg} {n : ℕ} (hE : E = .zeroExtend r n ∨ E = .signExtend r n)
    {L : Finset ℕ} (hfresh : _root_.Disjoint (allocBits r n) L) (hcap : r.CanGrow n) :
    SFactL Lw need pc E false (L ∪ allocBits r n) L (L.card + n) := by
  have hcard : (L ∪ allocBits r n).card = L.card + n := by
    rw [Finset.card_union_of_disjoint hfresh.symm, card_allocBits r hcap]
  have hdiff : (L ∪ allocBits r n) \ allocBits r n = L := Finset.union_sdiff_cancel_right hfresh.symm
  rcases hE with rfl | rfl <;>
  · refine ⟨(moveOK_false _ _).mpr Finset.subset_union_right, hdiff, ?_⟩
    show max (L ∪ allocBits r n).card (move false (allocBits r n) (L ∪ allocBits r n)).card = _
    rw [move_false, hdiff, hcard]; exact max_eq_left (Nat.le_add_right _ _)

/-- A deallocation, walked forwards, releases its bits. -/
lemma SFactL.dealloc_fwd' {D : Gate} {r : ExtReg} {n : ℕ}
    (hD : D = .zeroDealloc r n ∨ D = .signDealloc r n)
    {L : Finset ℕ} (hfresh : _root_.Disjoint (allocBits r n) L) (hcap : r.CanGrow n) :
    SFactL Lw need pc D true (L ∪ allocBits r n) L (L.card + n) := by
  obtain ⟨g, a, p⟩ := SFactL.ext_bwd (Lw := Lw) (need := need) (pc := pc) (E := .zeroExtend r n)
    (Or.inl rfl) hfresh hcap
  rcases hD with rfl | rfl <;> exact ⟨g, a, p⟩

/-- A deallocation, walked backwards, activates its bits. -/
lemma SFactL.dealloc_bwd' {D : Gate} {r : ExtReg} {n : ℕ}
    (hD : D = .zeroDealloc r n ∨ D = .signDealloc r n)
    {L : Finset ℕ} (hfresh : _root_.Disjoint (allocBits r n) L) (hcap : r.CanGrow n) :
    SFactL Lw need pc D false L (L ∪ allocBits r n) (L.card + n) := by
  obtain ⟨g, a, p⟩ := SFactL.ext_fwd (Lw := Lw) (need := need) (pc := pc) (E := .zeroExtend r n)
    (Or.inl rfl) hfresh hcap
  rcases hD with rfl | rfl <;> exact ⟨g, a, p⟩

/-! ## One block product -/

lemma SFactL.ctlGate (c : Ctl) (φ : Angle) {X Z : ExtReg} {L : Finset ℕ} (hc : ctlLive c L)
    (h : ppLive X Z L) (d : Bool) :
    SFactL Lw need pc (c.gate φ X Z) d L L (L.card + pc X.width X.capacity Z.width Z.capacity) := by
  cases c with
  | none => exact ⟨h, rfl, rfl⟩
  | ctrl q => exact ⟨⟨hc, h⟩, rfl, rfl⟩

/-- Extend two operands, run a product of kind `c` on the extended operands,
and release the extensions, in either direction. -/
lemma SFactL.sandwich (c : Ctl) (φ : Angle) {E1 E2 D2 D1 : Gate} {X Z : ExtReg} {a b : ℕ}
    (hE1 : E1 = .zeroExtend X a ∨ E1 = .signExtend X a)
    (hE2 : E2 = .zeroExtend Z b ∨ E2 = .signExtend Z b)
    (hD2 : D2 = .zeroDealloc Z b ∨ D2 = .signDealloc Z b)
    (hD1 : D1 = .zeroDealloc X a ∨ D1 = .signDealloc X a)
    (hX : X.CanGrow a) (hZ : Z.CanGrow b) {L : Finset ℕ} (hc : ctlLive c L)
    (hXa : regQubitSet X.active ⊆ L) (hZa : regQubitSet Z.active ⊆ L)
    (hXr : _root_.Disjoint L (regQubitSet X.reserve)) (hZr : _root_.Disjoint L (regQubitSet Z.reserve))
    (hXZ : _root_.Disjoint (regQubitSet X.reserve) (regQubitSet Z.reserve)) (d : Bool) :
    SFactL Lw need pc (E1 ;; E2 ;; c.gate φ (X.grow a) (Z.grow b) ;; D2 ;; D1) d L L
      (L.card + (a + b + pc (X.width + a) (X.grow a).capacity (Z.width + b) (Z.grow b).capacity)) := by
  have hbxR : allocBits X a ⊆ regQubitSet X.reserve := allocBits_subset_reserve X a
  have hbzR : allocBits Z b ⊆ regQubitSet Z.reserve := allocBits_subset_reserve Z b
  have h1 : _root_.Disjoint (allocBits X a) L := Finset.disjoint_of_subset_left hbxR hXr.symm
  have h2 : _root_.Disjoint (allocBits Z b) (L ∪ allocBits X a) := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_of_subset_left hbzR hZr.symm,
     Finset.disjoint_of_subset_left hbzR (Finset.disjoint_of_subset_right hbxR hXZ.symm)⟩
  have hc1 : (L ∪ allocBits X a).card = L.card + a := by
    rw [Finset.card_union_of_disjoint h1.symm, card_allocBits X hX]
  have hc2 : (L ∪ allocBits X a ∪ allocBits Z b).card = L.card + (a + b) := by
    rw [Finset.card_union_of_disjoint h2.symm, hc1, card_allocBits Z hZ, Nat.add_assoc]
  have hlive : ppLive (X.grow a) (Z.grow b) (L ∪ allocBits X a ∪ allocBits Z b) := by
    have hxr := grow_reserve_subset X a
    have hzr := grow_reserve_subset Z b
    have hxb := allocBits_disjoint_grow_reserve X a
    have hzb := allocBits_disjoint_grow_reserve Z b
    refine ⟨?_, ?_, ?_⟩
    · rw [grow_active]
      exact Finset.union_subset (hXa.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        (Finset.subset_union_right.trans Finset.subset_union_left)
    · rw [grow_active]
      exact Finset.union_subset (hZa.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        Finset.subset_union_right
    · rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_right,
        Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨⟨Finset.disjoint_of_subset_right hxr hXr, Finset.disjoint_of_subset_right hzr hZr⟩,
        ⟨hxb, Finset.disjoint_of_subset_left hbxR (Finset.disjoint_of_subset_right hzr hXZ)⟩⟩,
        ⟨Finset.disjoint_of_subset_left hbzR (Finset.disjoint_of_subset_right hxr hXZ.symm), hzb⟩⟩
  have leaf : SFactL Lw need pc (c.gate φ (X.grow a) (Z.grow b)) d (L ∪ allocBits X a ∪ allocBits Z b)
      (L ∪ allocBits X a ∪ allocBits Z b)
      (L.card + (a + b + pc (X.width + a) (X.grow a).capacity (Z.width + b) (Z.grow b).capacity)) := by
    refine (SFactL.ctlGate c φ (ctlLive_mono ?_ hc) hlive d).congr_peak ?_
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · rw [hc2, ExtReg.width_grow X a hX, ExtReg.width_grow Z b hZ, Nat.add_assoc]
  cases d
  · have e1 := SFactL.dealloc_bwd' (Lw := Lw) (need := need) (pc := pc) hD1 h1 hX
    have e2 := SFactL.dealloc_bwd' (Lw := Lw) (need := need) (pc := pc) hD2 h2 hZ
    have e4 := SFactL.ext_bwd (Lw := Lw) (need := need) (pc := pc) hE2 h2 hZ
    have e5 := SFactL.ext_bwd (Lw := Lw) (need := need) (pc := pc) hE1 h1 hX
    rw [hc1, Nat.add_assoc] at e2 e4
    have := SFactL.seqB (SFactL.seqB (SFactL.seqB (SFactL.seqB e1 e2) leaf) e4) e5
    exact this.congr_peak (by omega)
  · have e1 := SFactL.ext_fwd (Lw := Lw) (need := need) (pc := pc) hE1 h1 hX
    have e2 := SFactL.ext_fwd (Lw := Lw) (need := need) (pc := pc) hE2 h2 hZ
    have e4 := SFactL.dealloc_fwd' (Lw := Lw) (need := need) (pc := pc) hD2 h2 hZ
    have e5 := SFactL.dealloc_fwd' (Lw := Lw) (need := need) (pc := pc) hD1 h1 hX
    rw [hc1, Nat.add_assoc] at e2 e4
    have := SFactL.seq e1 (SFactL.seq e2 (SFactL.seq leaf (SFactL.seq e4 e5)))
    exact this.congr_peak (by omega)

/-! ## The split -/

lemma SFactL.lowGate (c : Ctl) (φ : Angle) {x z : ExtReg} {w t : ℕ} {L : Finset ℕ}
    (hc : ctlLive c L) (hl : ppLive x z L)
    (hxz : _root_.Disjoint (regQubitSet x.reserve) (regQubitSet z.reserve))
    (hw : w ≤ x.width) (hwt : w ≤ t) (hzt : z.width ≤ t)
    (hcx : t - w ≤ x.capacity) (hcz : t - z.width ≤ z.capacity) (d : Bool) :
    SFactL Lw need (fun wx _ wz _ => need wx wz) (lowGate c φ x z w t) d L L
      (L.card + ((t - w) + (t - z.width) + need t t)) := by
  have hXa : regQubitSet (lowBlock x w).active ⊆ L :=
    (regQubitSet_subset_of_sublist (List.take_sublist _ _)).trans hl.1
  have := SFactL.sandwich (Lw := Lw) (need := need) (pc := (fun wx _ wz _ => need wx wz)) c φ
    (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
    (Or.inl rfl) (X := lowBlock x w) (Z := z) (a := t - w) (b := t - z.width) hcx hcz hc hXa hl.2.1
    (Finset.disjoint_union_right.mp hl.2.2).1 (Finset.disjoint_union_right.mp hl.2.2).2 hxz d
  unfold Balanced.lowGate
  refine this.congr_peak ?_
  rw [lowBlock_width x w hw, show w + (t - w) = t by omega, show z.width + (t - z.width) = t by omega]

lemma SFactL.topGate (c : Ctl) (φ : Angle) {x z : ExtReg} {t : ℕ} {L : Finset ℕ}
    (hc : ctlLive c L) (hl : ppLive x z L)
    (hxz : _root_.Disjoint (regQubitSet x.reserve) (regQubitSet z.reserve))
    (hxt : x.width ≤ t) (hzt : z.width ≤ t)
    (hcx : t - x.width ≤ x.capacity) (hcz : t - z.width ≤ z.capacity) (d : Bool) :
    SFactL Lw need (fun wx _ wz _ => need wx wz) (topGate c φ x z t) d L L
      (L.card + ((t - x.width) + (t - z.width) + need t t)) := by
  have := SFactL.sandwich (Lw := Lw) (need := need) (pc := (fun wx _ wz _ => need wx wz)) c φ
    (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
    (X := x) (Z := z) (a := t - x.width) (b := t - z.width) hcx hcz hc hl.1 hl.2.1
    (Finset.disjoint_union_right.mp hl.2.2).1 (Finset.disjoint_union_right.mp hl.2.2).2 hxz d
  unfold Balanced.topGate
  refine this.congr_peak ?_
  rw [show x.width + (t - x.width) = t by omega, show z.width + (t - z.width) = t by omega]

/-- A split whose plan fits returns to its start set, peaking `splitPeakOf`
above it. -/
lemma SFactL.split (c : Ctl) :
    ∀ (bs : List Block) (φ : Angle) (t : ℕ) (x z : ExtReg) (L : Finset ℕ),
      ctlLive c L → ppLive x z L →
      _root_.Disjoint (regQubitSet x.reserve) (regQubitSet z.reserve) →
      PhaseProductLowerer.Balanced.fitsB Lw bs t x z = true → ∀ d : Bool,
      SFactL Lw need (fun wx _ wz _ => need wx wz) (splitGate c φ bs t x z) d L L
        (L.card + _root_.Shor.splitPeakOf need bs t x.width z.width)
  | [], φ, t, x, z, L, hc, hl, hxz, hfit, d => by
      obtain ⟨h1, h2, h3, h4⟩ := PhaseProductLowerer.Balanced.fitsB_nil.mp hfit
      exact SFactL.topGate c φ hc hl hxz h1 h2 (by omega) (by omega) d
  | b :: bs, φ, t, x, z, L, hc, hl, hxz, hfit, d => by
      obtain ⟨hw, ht, hzt, hx, hz, hrest⟩ := PhaseProductLowerer.Balanced.fitsB_cons.mp hfit
      have fL := SFactL.lowGate (Lw := Lw) (need := need) c φ hc hl hxz (le_of_lt hw) (by omega) hzt
        (by omega) (by omega) d
      have hl' : ppLive (highPart x b.w) z L :=
        ⟨(regQubitSet_subset_of_sublist (List.drop_sublist _ _)).trans hl.1, hl.2.1, hl.2.2⟩
      have fR := SFactL.split c bs (φ * 2 ^ b.w) t (highPart x b.w) z L hc hl' hxz hrest d
      rw [highPart_width] at fR
      show SFactL Lw need (fun wx _ wz _ => need wx wz) (Balanced.lowGate c φ x z b.w b.t ;;
        splitGate c (φ * 2 ^ b.w) bs t (highPart x b.w) z) d L L _
      cases d
      · exact (SFactL.seqB fR fL).congr_peak (by simp only [_root_.Shor.splitPeakOf]; rw [max_comm])
      · exact (SFactL.seq fL fR).congr_peak (by simp only [_root_.Shor.splitPeakOf])

/-! ## A balanced site -/

lemma fitsB_eq_planFitsL :
    ∀ (bs : List Block) (t : ℕ) (x z : ExtReg),
      PhaseProductLowerer.Balanced.fitsB Lw bs t x z
        = planFitsOf Lw.need bs t x.width x.capacity z.width z.capacity
  | [], t, x, z => by simp [PhaseProductLowerer.Balanced.fitsB, planFitsOf]
  | b :: bs, t, x, z => by
      simp only [PhaseProductLowerer.Balanced.fitsB, planFitsOf, fitsB_eq_planFitsL bs t (highPart x b.w) z,
        highPart_width, highPart_capacity]

/-- A balanced site returns to its start set, peaking `sitePeak` above it:
the split when its plan fits, the product itself otherwise. -/
lemma SFactL.site (R : Rule) (c : Ctl) (φ : Angle) {x z : ExtReg} {L : Finset ℕ}
    (hown : ExtReg.OwnedDisjoint x z) (hc : ctlLive c L) (hl : ppLive x z L) (d : Bool) :
    SFactL Lw need (fun wx _ wz _ => need wx wz) (PhaseProductLowerer.Balanced.siteGate Lw R c φ x z) d L L
      (L.card + sitePeakOf need Lw.need R x.width x.capacity z.width z.capacity) := by
  have hxz := reserve_disjoint_of_owned hown
  have base : SFactL Lw need (fun wx _ wz _ => need wx wz) (c.gate φ x z) d L L
      (L.card + need x.width z.width) := SFactL.ctlGate c φ hc hl d
  unfold PhaseProductLowerer.Balanced.siteGate sitePeakOf
  split_ifs with h1 h2
  · rcases R.plan x.width z.width with _ | p
    · exact base
    · dsimp only
      rw [fitsB_eq_planFitsL]
      split_ifs with hf
      · exact SFactL.split c p.lower φ p.top x z L hc hl hxz ((fitsB_eq_planFitsL _ _ _ _).trans hf) d
      · exact base
  · rcases R.plan z.width x.width with _ | p
    · exact base
    · dsimp only
      rw [fitsB_eq_planFitsL]
      split_ifs with hf
      · exact SFactL.split c p.lower φ p.top z x L hc (ppLive_swap hl) hxz.symm
          ((fitsB_eq_planFitsL _ _ _ _).trans hf) d
      · exact base
  · exact base

/-! ## The balancing pass -/

/-- Balancing changes the walk only at the phase products, each of which
peaks as the site it became. -/
theorem balance_walkL (R : Rule) :
    ∀ (G : Gate) (_hws : Lw.GateWorkspaceOK G) (d : Bool) (L : Finset ℕ),
      sGoodL Lw G d L →
      sGoodL Lw (balanceL Lw R G) d L ∧ sAfterL Lw (balanceL Lw R G) d L = sAfterL Lw G d L ∧
      sPeakL Lw need (fun wx _ wz _ => need wx wz) (balanceL Lw R G) d L
        = sPeakL Lw need (sitePeakOf need Lw.need R) G d L := by
  intro G
  induction G with
  | seq U V ihU ihV =>
      intro hws d L h
      cases d
      · obtain ⟨hV, hU⟩ := h
        obtain ⟨gV, aV, pV⟩ := ihV hws.2 false L hV
        obtain ⟨gU, aU, pU⟩ := ihU hws.1 false _ hU
        refine ⟨⟨gV, by rw [aV]; exact gU⟩, ?_, ?_⟩
        · show sAfterL Lw (balanceL Lw R U) false (sAfterL Lw (balanceL Lw R V) false L) = _
          rw [aV, aU]; rfl
        · show max (sPeakL Lw need _ (balanceL Lw R V) false L)
            (sPeakL Lw need _ (balanceL Lw R U) false (sAfterL Lw (balanceL Lw R V) false L)) = _
          rw [pV, aV, pU]; rfl
      · obtain ⟨hU, hV⟩ := h
        obtain ⟨gU, aU, pU⟩ := ihU hws.1 true L hU
        obtain ⟨gV, aV, pV⟩ := ihV hws.2 true _ hV
        refine ⟨⟨gU, by rw [aU]; exact gV⟩, ?_, ?_⟩
        · show sAfterL Lw (balanceL Lw R V) true (sAfterL Lw (balanceL Lw R U) true L) = _
          rw [aU, aV]; rfl
        · show max (sPeakL Lw need _ (balanceL Lw R U) true L)
            (sPeakL Lw need _ (balanceL Lw R V) true (sAfterL Lw (balanceL Lw R U) true L)) = _
          rw [pU, aU, pV]; rfl
  | adj U ih =>
      intro hws d L h
      exact ih hws (!d) L h
  | SignedPhaseProd φ x z =>
      intro hws d L h
      obtain ⟨g, a, p⟩ := SFactL.site (Lw := Lw) (need := need) R .none φ hws.owned_disjoint trivial h d
      exact ⟨g, a, p⟩
  | CSignedPhaseProd q φ x z =>
      intro hws d L h
      obtain ⟨g, a, p⟩ := SFactL.site (Lw := Lw) (need := need) R (.ctrl q) φ hws.owned_disjoint h.1 h.2
        d
      exact ⟨g, a, p⟩
  | id | H _ | X _ | CNOT _ _ | Toffoli _ _ _ | RadixReverse _ _ | ShiftL _ _ | ShiftR _ _
  | Negate _ | AddScaled _ _ _ _ | zeroExtend _ _ | signExtend _ _ | zeroDealloc _ _
  | signDealloc _ _ | QFT _ | CmpGeConst _ _ _ _ | CSubConst _ _ _ _ | idealCtrlModMul _ _ _ _ =>
      intro _ _ _ h; exact ⟨h, rfl, rfl⟩

/-! ## The claim -/

/-- **The balanced order-finding circuit lowered through `Lw` peaks at its base set's size plus the
order-finding peak with every product charged its site's `sitePeakOf need Lw.need R`.** -/
theorem orderFindingPeakBalancedL (Lw : PhaseProductLowerer) (need : ℕ → ℕ → ℕ) (R : Rule)
    (hW : PhaseProductLowerer.PlanWalk Lw need) (hC : PhaseProductLowerer.CPlanWalk Lw need)
    (hP : Lw.policy.Admissible) (a N : ℕ) (x y work scratch : ExtReg) (flag : ℕ)
    (hmod : ModMulCircuitWorkspaceOK y work) (hs4 : CmpLtNWWorkspace N (y.grow 1) work scratch flag)
    (hws : Lw.GateWorkspaceOK (orderFindingApprox a N x y work scratch flag hmod hs4))
    (hlay : OrderFindingSpaceLayout x y work scratch flag) :
    (Lw.lowerGate (balanceL Lw R (orderFindingApprox a N x y work scratch flag hmod hs4))
        (PhaseProductLowerer.Balanced.balance_ok Lw R _ hws)).peakQubitsFor
        Lw.policy.negation (orderFindingBaseSet x y work scratch flag)
      = x.width + (y.width + 1) + work.width + scratch.width + 1
        + Rec.orderFindingPeakWithL Lw need (sitePeakOf need Lw.need R) x.width y.width y.capacity
            work.width work.capacity scratch.width scratch.capacity := by
  obtain ⟨g, -, hp⟩ := orderFinding_factL (Lw := Lw) (need := need) (pc := sitePeakOf need Lw.need R)
    a hmod hs4 hlay
  obtain ⟨gb, -, pb⟩ := balance_walkL (Lw := Lw) (need := need) R _ hws true _ g
  obtain ⟨-, lp⟩ := lower_walkL Lw need hW hC hP _ (PhaseProductLowerer.Balanced.balance_ok Lw R _ hws)
    true _ gb
  show peak (QubitCount.scratchFor Lw.policy.negation)
    (Lw.lowerGate _ (PhaseProductLowerer.Balanced.balance_ok Lw R _ hws)) true _ = _
  rw [lp, pb, hp, base_card hmod hs4 hlay]

end QubitCount
end Shor

#print axioms Shor.QubitCount.balance_walkL
#print axioms Shor.QubitCount.orderFindingPeakBalancedL
