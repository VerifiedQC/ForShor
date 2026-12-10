import ForShor.ShorVerification.Implementation.QubitCount.Statement
import ForShor.ShorVerification.Framework.PhaseLeafQubits
import ForShor.ShorVerification.Submission.Audit

/-!
# The order-finding peak with a leaf charge

`PhaseLeaf.signedProduct` builds every leaf product of the run by the signed-product arithmetic, which holds
`PhaseLeaf.shellQubitCharge` more qubits than the board's leaf (`Framework/PhaseLeafQubits.lean`). This file puts
that charge into the peak of `Statement.lean`.

**The chain.** `peakReserveF` returns `0` where its chain stops (no table at the operand width, or the width stops
shrinking): the leaf product itself needs no reserve beyond the levels above it. `peakReserveFT` is the same chain
with a *terminal term* `t wx wz` there, for a leaf product on operands of widths `wx` and `wz`. With `t = 0` it is
`peakReserveF` (`peakReserveFT_zero`). `peakReserveFL l` takes `t = l.charge`: the charge of the leaf form `l`, which
is `0` for every form but `signedProduct`.

**The order-finding peak.** `orderFindingPeakLeafD` is `orderFindingPeakWith` with the charged chain in the
phase products and in the QFT's splits (a QFT's twiddle products are leaf sites too). For a leaf that is not
`signedProduct` it is `orderFindingPeakD` (`orderFindingPeakLeafD_of_ne`), and with a leaf charge of at most `k`
everywhere it lies in `[orderFindingPeakD, orderFindingPeakD + k]`
(`orderFindingPeakD_le_leafD`, `orderFindingPeakLeafD_le_add`).

**What agrees with the pricer.** The pricer's two qubit rules are stated here as plain arithmetic on the rows its
engine gives, and `Implementation/QubitCount/LeafPeakGrid.lean` checks each against the pricer's Python function on a
grid:

* `ppExtra` (the PhaseProduct board; `signed_product_overlay.pp_extra_qubits`): per root-to-leaf path
  `max tablePeak (parentExtra + leafHold [+ charge])`, the largest over the paths, new less old.
* `siteExcess` (the full order-finding board; `qft_overlay.site_excess` with the leaf charges, less the same without):
  per phase of the live-qubit timeline `extra + charge`, the largest, less the run's peak extra, floored at `0`.

`phaseCharge` (`Framework/PhaseLeafQubits.lean`) is the pricer's `signed_product_leaf.phase_charge`: the largest charge
among the leaf shapes one phase runs.
-/

namespace Shor

/-! ### The chain with a terminal term -/

/-- `peakReserveF` with the terminal term `t wx wz` where the chain stops (fuel `0` still returns `0`). -/
def peakReserveFT (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData)) (t : ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, wx, wz =>
    match chooseData D (max wx wz) with
    | none => t wx wz
    | some d =>
      let W := d.levelWidth R wx wz
      if W < max wx wz then
        (d.k * W - wx) + (d.k * W - wz) + max (peakReserveFT m R D t f W W) (d.scratch m W)
      else t wx wz

/-- `peakReserveFT` with fuel for the whole chain, as `peakReserveD`. -/
def peakReserveDT (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData)) (t : ℕ → ℕ → ℕ)
    (wx wz : ℕ) : ℕ :=
  peakReserveFT m R D t (max wx wz + 1) wx wz

/-- The chain with a leaf form's charge as the terminal term. -/
def peakReserveDL (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData)) (l : PhaseLeaf)
    (wx wz : ℕ) : ℕ :=
  peakReserveDT m R D l.charge wx wz

theorem peakReserveFT_zero (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData)) :
    ∀ f wx wz, peakReserveFT m R D (fun _ _ => 0) f wx wz = peakReserveF m R D f wx wz := by
  intro f
  induction f with
  | zero => intro wx wz; rfl
  | succ f ih =>
    intro wx wz
    simp only [peakReserveFT, peakReserveF]
    cases chooseData D (max wx wz) with
    | none => rfl
    | some d =>
      simp only []
      split
      · rw [ih]
      · rfl

theorem peakReserveDT_zero (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData)) (wx wz : ℕ) :
    peakReserveDT m R D (fun _ _ => 0) wx wz = peakReserveD m R D wx wz :=
  peakReserveFT_zero m R D _ wx wz

/-- A pointwise bound on the terminal terms carries through the chain, with the same slack. -/
theorem peakReserveFT_le_add (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData))
    (t t' : ℕ → ℕ → ℕ) (k : ℕ) (h : ∀ wx wz, t' wx wz ≤ t wx wz + k) :
    ∀ f wx wz, peakReserveFT m R D t' f wx wz ≤ peakReserveFT m R D t f wx wz + k := by
  intro f
  induction f with
  | zero => intro wx wz; exact Nat.zero_le _
  | succ f ih =>
    intro wx wz
    simp only [peakReserveFT]
    cases chooseData D (max wx wz) with
    | none => exact h wx wz
    | some d =>
      simp only []
      split
      · have := ih (d.levelWidth R wx wz) (d.levelWidth R wx wz)
        omega
      · exact h wx wz

theorem peakReserveFT_mono (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData))
    (t t' : ℕ → ℕ → ℕ) (h : ∀ wx wz, t wx wz ≤ t' wx wz) :
    ∀ f wx wz, peakReserveFT m R D t f wx wz ≤ peakReserveFT m R D t' f wx wz := by
  intro f
  induction f with
  | zero => intro wx wz; exact Nat.le_refl _
  | succ f ih =>
    intro wx wz
    simp only [peakReserveFT]
    cases chooseData D (max wx wz) with
    | none => exact h wx wz
    | some d =>
      simp only []
      split
      · have := ih (d.levelWidth R wx wz) (d.levelWidth R wx wz)
        omega
      · exact h wx wz

/-- A leaf that is not `signedProduct` charges nothing: its chain is the reserve chain of `Statement.lean`. -/
theorem peakReserveDL_of_ne (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData)) (l : PhaseLeaf)
    (h : l.isSignedProduct = false) (wx wz : ℕ) : peakReserveDL m R D l wx wz = peakReserveD m R D wx wz := by
  have : l.charge = fun _ _ => 0 := by
    funext a b; exact PhaseLeaf.charge_eq_zero_of_ne l h a b
  unfold peakReserveDL
  rw [this]
  exact peakReserveDT_zero m R D wx wz

/-- The charge never lowers the peak. -/
theorem peakReserveD_le_DL (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData)) (l : PhaseLeaf)
    (wx wz : ℕ) : peakReserveD m R D wx wz ≤ peakReserveDL m R D l wx wz := by
  rw [← peakReserveDT_zero m R D wx wz]
  exact peakReserveFT_mono m R D _ _ (fun _ _ => Nat.zero_le _) _ _ _

/-- With every leaf of charge at most `k`, the charged chain exceeds the reserve chain by at most `k`. -/
theorem peakReserveDL_le_add (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData)) (l : PhaseLeaf)
    (k : ℕ) (hk : ∀ wx wz, l.charge wx wz ≤ k) (wx wz : ℕ) :
    peakReserveDL m R D l wx wz ≤ peakReserveD m R D wx wz + k := by
  rw [← peakReserveDT_zero m R D wx wz]
  exact peakReserveFT_le_add m R D _ _ k (fun a b => by simpa using hk a b) _ _ _

/-- A chain that stops at once (no table at the operand width) is its leaf's charge. -/
theorem peakReserveDL_leaf (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData)) (l : PhaseLeaf)
    (wx wz : ℕ) (h : chooseData D (max wx wz) = none) : peakReserveDL m R D l wx wz = l.charge wx wz := by
  unfold peakReserveDL peakReserveDT
  simp only [peakReserveFT, h]

/-! ### The order-finding peak -/

/-- The peak extra qubits of the lowered QFT on `n` qubits, the leaf charge in its twiddle products. -/
def qftPeakLeafD (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData)) (l : PhaseLeaf) (n : ℕ) : ℕ :=
  qftPeakF (peakReserveDL m R D l) (n + 1) n n

/-- `orderFindingPeakD` with the leaf charge in every phase product and every QFT split. -/
def orderFindingPeakLeafD (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData)) (l : PhaseLeaf)
    (xW dW wW sW : ℕ) : ℕ :=
  orderFindingPeakWith m (fun wx _ wz _ => peakReserveDL m R D l wx wz) (qftPeakLeafD m R D l)
    xW dW 0 wW 0 sW 0

theorem qftSplitPeak_le_add (pp pp' : ℕ → ℕ → ℕ) (k : ℕ) (h : ∀ a b, pp' a b ≤ pp a b + k) (n : ℕ) :
    qftSplitPeak pp' n ≤ qftSplitPeak pp n + k := by
  unfold qftSplitPeak
  split
  · have := h (n / 2 + 1) (n - n / 2 + 1); omega
  · omega

theorem qftSplitPeak_mono (pp pp' : ℕ → ℕ → ℕ) (h : ∀ a b, pp a b ≤ pp' a b) (n : ℕ) :
    qftSplitPeak pp n ≤ qftSplitPeak pp' n := by
  unfold qftSplitPeak
  split
  · have := h (n / 2 + 1) (n - n / 2 + 1); omega
  · exact Nat.le_refl _

theorem qftPeakF_le_add (pp pp' : ℕ → ℕ → ℕ) (k : ℕ) (h : ∀ a b, pp' a b ≤ pp a b + k) :
    ∀ f lo hi, qftPeakF pp' f lo hi ≤ qftPeakF pp f lo hi + k := by
  intro f
  induction f with
  | zero => intro lo hi; exact Nat.zero_le _
  | succ f ih =>
    intro lo hi
    simp only [qftPeakF]
    have h1 := qftSplitPeak_le_add pp pp' k h lo
    have h2 := qftSplitPeak_le_add pp pp' k h hi
    split
    · have := ih (lo / 2) ((hi + 1) / 2); omega
    · omega

theorem qftPeakF_mono (pp pp' : ℕ → ℕ → ℕ) (h : ∀ a b, pp a b ≤ pp' a b) :
    ∀ f lo hi, qftPeakF pp f lo hi ≤ qftPeakF pp' f lo hi := by
  intro f
  induction f with
  | zero => intro lo hi; exact Nat.le_refl _
  | succ f ih =>
    intro lo hi
    simp only [qftPeakF]
    have h1 := qftSplitPeak_mono pp pp' h lo
    have h2 := qftSplitPeak_mono pp pp' h hi
    split
    · have := ih (lo / 2) ((hi + 1) / 2); omega
    · omega

theorem max_add_le' {a a' b b' k : ℕ} (ha : a' ≤ a + k) (hb : b' ≤ b + k) : max a' b' ≤ max a b + k := by omega

theorem max_le_max' {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : max a b ≤ max a' b' := by omega

/-- Slack carried through the order-finding peak: if the phase-product peak and the QFT peak each exceed another's by at
most `k`, so does the order-finding peak. -/
theorem orderFindingPeakWith_le_add (m : NegationMethod) (pp pp' : ℕ → ℕ → ℕ → ℕ → ℕ) (qp qp' : ℕ → ℕ) (k : ℕ)
    (hp : ∀ a b c d, pp' a b c d ≤ pp a b c d + k) (hq : ∀ n, qp' n ≤ qp n + k)
    (xW dW dC wW wC sW sC : ℕ) :
    orderFindingPeakWith m pp' qp' xW dW dC wW wC sW sC ≤ orderFindingPeakWith m pp qp xW dW dC wW wC sW sC + k := by
  simp only [orderFindingPeakWith, modMulPeakWith, modMulPhasePeaksWith, List.foldr_cons, List.foldr_nil]
  have h1 := hp (dW + 1) (dC - 2) (wW + 1) (wC - 1)
  have h2 := hp (wW + 1) (wC - 1) (dW + 2) (dC - 2)
  have h3 := hp (wW + 1) (wC - 1) (sW + 1) (sC - 1)
  have h4 := hp (dW + 2) (dC - 2) (wW + 1) (wC - 1)
  by_cases h : 0 < xW
  · simp only [h, ite_true]
    exact max_add_le' (max_add_le' (by omega) (max_add_le' (hq _) (max_add_le' (hq _)
      (max_add_le' (by omega) (max_add_le' (by omega) (max_add_le' (hq _)
        (max_add_le' (by omega) (max_add_le' (by omega) (by omega)))))))))  (hq xW)
  · simp only [h, ite_false]
    exact max_add_le' (by omega) (hq xW)

theorem orderFindingPeakWith_mono (m : NegationMethod) (pp pp' : ℕ → ℕ → ℕ → ℕ → ℕ) (qp qp' : ℕ → ℕ)
    (hp : ∀ a b c d, pp a b c d ≤ pp' a b c d) (hq : ∀ n, qp n ≤ qp' n)
    (xW dW dC wW wC sW sC : ℕ) :
    orderFindingPeakWith m pp qp xW dW dC wW wC sW sC ≤ orderFindingPeakWith m pp' qp' xW dW dC wW wC sW sC := by
  simp only [orderFindingPeakWith, modMulPeakWith, modMulPhasePeaksWith, List.foldr_cons, List.foldr_nil]
  have h1 := hp (dW + 1) (dC - 2) (wW + 1) (wC - 1)
  have h2 := hp (wW + 1) (wC - 1) (dW + 2) (dC - 2)
  have h3 := hp (wW + 1) (wC - 1) (sW + 1) (sC - 1)
  have h4 := hp (dW + 2) (dC - 2) (wW + 1) (wC - 1)
  by_cases h : 0 < xW
  · simp only [h, ite_true]
    exact max_le_max' (max_le_max' (by omega) (max_le_max' (hq _) (max_le_max' (hq _)
      (max_le_max' (by omega) (max_le_max' (Nat.le_refl _) (max_le_max' (hq _)
        (max_le_max' (by omega) (max_le_max' (by omega) (Nat.le_refl _))))))))) (hq xW)
  · simp only [h, ite_false]
    exact max_le_max' (Nat.le_refl _) (hq xW)

/-- A leaf that is not `signedProduct` leaves the order-finding peak as it is. -/
theorem orderFindingPeakLeafD_of_ne (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData)) (l : PhaseLeaf)
    (h : l.isSignedProduct = false) (xW dW wW sW : ℕ) :
    orderFindingPeakLeafD m R D l xW dW wW sW = orderFindingPeakD m R D xW dW wW sW := by
  have hp : peakReserveDL m R D l = peakReserveD m R D := by
    funext a b; exact peakReserveDL_of_ne m R D l h a b
  unfold orderFindingPeakLeafD orderFindingPeakD qftPeakLeafD qftPeakD
  rw [hp]

/-- The charge never lowers the order-finding peak. -/
theorem orderFindingPeakD_le_leafD (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData)) (l : PhaseLeaf)
    (xW dW wW sW : ℕ) : orderFindingPeakD m R D xW dW wW sW ≤ orderFindingPeakLeafD m R D l xW dW wW sW := by
  unfold orderFindingPeakD orderFindingPeakLeafD
  apply orderFindingPeakWith_mono
  · intro a b c d; exact peakReserveD_le_DL m R D l a c
  · intro n
    exact qftPeakF_mono _ _ (fun a b => peakReserveD_le_DL m R D l a b) _ _ _

/-- With every leaf of charge at most `k`, the charge raises the order-finding peak by at most `k`. -/
theorem orderFindingPeakLeafD_le_add (m : NegationMethod) (R : WidthRule) (D : List (ℕ × TableData)) (l : PhaseLeaf)
    (k : ℕ) (hk : ∀ wx wz, l.charge wx wz ≤ k) (xW dW wW sW : ℕ) :
    orderFindingPeakLeafD m R D l xW dW wW sW ≤ orderFindingPeakD m R D xW dW wW sW + k := by
  unfold orderFindingPeakD orderFindingPeakLeafD
  apply orderFindingPeakWith_le_add
  · intro a b c d; exact peakReserveDL_le_add m R D l k hk a c
  · intro n
    exact qftPeakF_le_add _ _ k (fun a b => peakReserveDL_le_add m R D l k hk a b) _ _ _

/-- The signed-product leaf's charge on a `w x w` leaf is at most `2 w + 1`, so a policy whose leaves are at most
`W` wide pays at most `2 W + 1` (`shellQubitCharge_square` for the equality on a square leaf). -/
theorem signedProduct_charge_le (W : ℕ) (wx wz : ℕ) (hx : wx ≤ W) (hz : wz ≤ W) :
    PhaseLeaf.signedProduct.charge wx wz ≤ 2 * W + 1 := by
  show PhaseLeaf.shellQubitCharge wx wz ≤ 2 * W + 1
  unfold PhaseLeaf.shellQubitCharge PhaseLeaf.shellQubitsTotal PhaseLeaf.boardLeafQubits
  omega

/-! ### The pricer's two qubit rules, as arithmetic on its rows -/

/-- One root-to-leaf path of a PhaseProduct: the engine's row (`pp_cma.pp_board_inputs` `paths`). `leafProducts` is
`2 w` for a `w x w` leaf. -/
structure PPPath where
  tablePeak : ℕ
  parentExtra : ℕ
  leafProducts : ℕ
  leafHold : ℕ
  deriving DecidableEq, Repr

/-- The path's peak with `c` charged on its leaf: the table's peak, or what the levels above and the leaf hold. -/
def PPPath.peak (p : PPPath) (c : ℕ) : ℕ := max p.tablePeak (p.parentExtra + p.leafHold + c)

/-- The largest path peak, `charge w` the charge of a `w x w` leaf. -/
def ppPeak (paths : List PPPath) (charge : ℕ → ℕ) : ℕ :=
  paths.foldr (fun p a => max a (p.peak (charge (p.leafProducts / 2)))) 0

/-- The qubits the signed-product leaf adds to a PhaseProduct's peak (`signed_product_overlay.pp_extra_qubits`):
the charged peak less the uncharged one. -/
def ppExtra (paths : List PPPath) : ℕ :=
  ppPeak paths (fun w => PhaseLeaf.shellQubitCharge w w) - ppPeak paths (fun _ => 0)

theorem ppPeak_mono (c c' : ℕ → ℕ) (h : ∀ w, c w ≤ c' w) (paths : List PPPath) :
    ppPeak paths c ≤ ppPeak paths c' := by
  induction paths with
  | nil => exact Nat.le_refl _
  | cons p t ih =>
    simp only [ppPeak, List.foldr, PPPath.peak] at ih ⊢
    have := h (p.leafProducts / 2)
    omega

theorem ppPeak_le_add (c c' : ℕ → ℕ) (k : ℕ) (h : ∀ w, c' w ≤ c w + k) (paths : List PPPath) :
    ppPeak paths c' ≤ ppPeak paths c + k := by
  induction paths with
  | nil => exact Nat.zero_le _
  | cons p t ih =>
    simp only [ppPeak, List.foldr, PPPath.peak] at ih ⊢
    have := h (p.leafProducts / 2)
    omega

/-- The extra is at most the largest charge. -/
theorem ppExtra_le (k : ℕ) (hk : ∀ w, PhaseLeaf.shellQubitCharge w w ≤ k) (paths : List PPPath) :
    ppExtra paths ≤ k := by
  have := ppPeak_le_add (fun _ => 0) (fun w => PhaseLeaf.shellQubitCharge w w) k (fun w => by simpa using hk w) paths
  unfold ppExtra; omega

/-- A path with a table peak above what its levels and its charged leaf hold absorbs the charge: if every path
does, the extra is `0`. -/
theorem ppExtra_eq_zero_of_absorbed (paths : List PPPath)
    (h : ∀ p ∈ paths, p.parentExtra + p.leafHold + PhaseLeaf.shellQubitCharge (p.leafProducts / 2) (p.leafProducts / 2)
      ≤ p.tablePeak) : ppExtra paths = 0 := by
  have key : ∀ ps : List PPPath, (∀ p ∈ ps, p.parentExtra + p.leafHold
      + PhaseLeaf.shellQubitCharge (p.leafProducts / 2) (p.leafProducts / 2) ≤ p.tablePeak) →
      ppPeak ps (fun w => PhaseLeaf.shellQubitCharge w w) = ppPeak ps (fun _ => 0) := by
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons p t ih =>
      intro hp
      have h1 := hp p (List.mem_cons_self ..)
      have h2 := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      simp only [ppPeak, List.foldr, PPPath.peak] at h2 ⊢
      omega
  unfold ppExtra; rw [key paths h]; exact Nat.sub_self _

/-- One path with no table peak above it: the extra is the leaf's charge. -/
theorem ppExtra_single (pe lp lh : ℕ) :
    ppExtra [⟨0, pe, lp, lh⟩] = PhaseLeaf.shellQubitCharge (lp / 2) (lp / 2) := by
  simp only [ppExtra, ppPeak, List.foldr, PPPath.peak]
  omega

/-- A site of the live-qubit timeline: its extra qubits, and the charge of the largest leaf its phase runs. -/
abbrev Site := ℕ × ℕ

/-- The run's peak extra: the largest extra over the sites. -/
def siteMax (sites : List Site) : ℕ := sites.foldr (fun s a => max a s.1) 0

/-- The qubits the charged phases add to a run's peak (`qft_overlay.site_excess` with the leaf charges, less the
same without): each phase's extra raised by its charge, the largest, less the run's peak extra, floored at `0`. -/
def siteExcess (sites : List Site) (peakExtra : ℕ) : ℕ :=
  sites.foldr (fun s a => max a (s.1 + s.2)) 0 - peakExtra

theorem siteExcess_le (sites : List Site) (k : ℕ) (hk : ∀ s ∈ sites, s.2 ≤ k) :
    siteExcess sites (siteMax sites) ≤ k := by
  have key : sites.foldr (fun s a => max a (s.1 + s.2)) 0 ≤ siteMax sites + k := by
    unfold siteMax
    induction sites with
    | nil => exact Nat.zero_le _
    | cons s t ih =>
      simp only [List.foldr]
      have := ih (fun q hq => hk q (List.mem_cons_of_mem _ hq))
      have := hk s (List.mem_cons_self ..)
      omega
  unfold siteExcess; omega

/-- No charge anywhere: nothing is added. -/
theorem siteExcess_of_uncharged (sites : List Site) (hk : ∀ s ∈ sites, s.2 = 0) :
    siteExcess sites (siteMax sites) = 0 := by
  have := siteExcess_le sites 0 (fun s hs => (hk s hs).le)
  omega

/-- Every charged phase stays at or below the run's peak: nothing is added. -/
theorem siteExcess_eq_zero_of_below (sites : List Site) (peak : ℕ) (hb : ∀ s ∈ sites, s.1 + s.2 ≤ peak) :
    siteExcess sites peak = 0 := by
  have key : ∀ ss : List Site, (∀ s ∈ ss, s.1 + s.2 ≤ peak) →
      ss.foldr (fun s a => max a (s.1 + s.2)) 0 ≤ peak := by
    intro ss
    induction ss with
    | nil => intro _; exact Nat.zero_le _
    | cons s t ih =>
      intro h
      simp only [List.foldr]
      have := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      have := h s (List.mem_cons_self ..)
      omega
  have := key sites hb
  unfold siteExcess; omega

#assert_axioms Shor.peakReserveFT_zero
#assert_axioms Shor.peakReserveDT_zero
#assert_axioms Shor.peakReserveFT_le_add
#assert_axioms Shor.peakReserveFT_mono
#assert_axioms Shor.peakReserveDL_of_ne
#assert_axioms Shor.peakReserveD_le_DL
#assert_axioms Shor.peakReserveDL_le_add
#assert_axioms Shor.peakReserveDL_leaf
#assert_axioms Shor.qftSplitPeak_le_add
#assert_axioms Shor.qftSplitPeak_mono
#assert_axioms Shor.qftPeakF_le_add
#assert_axioms Shor.qftPeakF_mono
#assert_axioms Shor.max_add_le'
#assert_axioms Shor.max_le_max'
#assert_axioms Shor.orderFindingPeakWith_le_add
#assert_axioms Shor.orderFindingPeakWith_mono
#assert_axioms Shor.orderFindingPeakLeafD_of_ne
#assert_axioms Shor.orderFindingPeakD_le_leafD
#assert_axioms Shor.orderFindingPeakLeafD_le_add
#assert_axioms Shor.signedProduct_charge_le
#assert_axioms Shor.ppPeak_mono
#assert_axioms Shor.ppPeak_le_add
#assert_axioms Shor.ppExtra_le
#assert_axioms Shor.ppExtra_eq_zero_of_absorbed
#assert_axioms Shor.ppExtra_single
#assert_axioms Shor.siteExcess_le
#assert_axioms Shor.siteExcess_of_uncharged
#assert_axioms Shor.siteExcess_eq_zero_of_below

end Shor
