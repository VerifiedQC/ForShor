import Hybrid.PolicyMiddle
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Lowering
import ForShor.ShorVerification.Implementation.Compiler.Statement
import ForShor.ShorVerification.Implementation.Reference.Balanced.Main

/-!
# The hybrid's Fourier transform with the policy middle is ForShor's QFT lowering (adapter lemma 10)

`scaledCT (policyMiddle Lw pl) 1 r` and ForShor's `lowerQFTPlan (Lw.qftPlan r pl.X pl.Z h)` are
**syntactically equal** `LowGate`s (`scaledCT_policy_eq_lowerQFTPlan`), for every policy `Lw`, every
register `r` and every pair of pools satisfying ForShor's own static condition
`Lw.QFTWorkspaceOK r pl.X pl.Z`. No normal form is needed. The two recursions agree node by node:

* `regSize r = 0`: both `.id`; `regSize r = 1`: both `.H (r.lowQubit _)`;
* `regSize r ≥ 2`: both are `right ;; middle ;; left ;; .RadixReverse r (regSize r / 2)`.
  The middle is `lowerGateRec (Lw.phaseProdUsingPlan θ ws)` on both sides, with
  * angle: the hybrid passes `2 * ((1 : ℤ) : ℚ) / (ASize r : ℚ)`, ForShor `qftPhi (regSize r) = 2 / 2 ^ regSize r`.
    These are equal rationals, but not by `rfl` for a variable `r` (`ctAngle_one`, one rewrite);
  * workspace: `PoolFit.workspace` and `QFTWorkspaceOKOf.phaseWorkspace` both have the reserves `pl.X`, `pl.Z`.
    They differ only in proof fields, so they are definitionally equal;
  * guard: under `QFTWorkspaceOK` every split node fits (`PoolFit.of_qftWorkspaceOK`). So the `.id` branch
    of `policyMiddle` is never taken inside the transform.

Hence ForShor's QFT theorems apply verbatim to the hybrid's transform: correctness on every clean state
of any semantics (`scaledCT_policy_evalL`), the peak walk (`scaledCT_policy_walk`, from
`QubitCount.qftPlan_walk`) and their adjoint forms. The hybrid's inverse transform `(scaledCT m 1 r).adj` is
ForShor's inverse QFT: ForShor has no separate inverse lowering, and `Lw.lowerGate (Gate.adj U)` is
`.adj (Lw.lowerGate U)` (`scaledCT_policy_adj_eq_lowerGate`).

With ForShor's own pools `Lw.qftXWork r` / `Lw.qftZWork r` of an `ExtReg` `r`, the transform is
`Lw.lowerQFT r hws` (`scaledCT_policy_eq_lowerQFT`), and `qftPeak_claim` / `Policy.evalL_lowerQFT`
transfer (`scaledCT_policy_qftPeak_claim`, `scaledCT_policy_evalL_lowerQFT`).

**Out of scope.** `scaledCT m a r` with `a ≠ 1` (Step 4, `a = −M`) has **no ForShor counterpart**: ForShor's
QFT plan only has the angle `qftPhi n`, i.e. `a = 1`. Nothing here is claimed for it. Its correctness stays
`scaledCT_basis` with the code-restricted middle.
-/

namespace Hybrid

open Shor ArithmeticAQFT

/-! ## Angle and split-node fit -/

/-- The hybrid's split-node angle at `a = 1` is ForShor's QFT phase. -/
theorem ctAngle_one (r : Reg) : 2 * ((1 : ℤ) : ℚ) / (ASize r : ℚ) = qftPhi (regSize r) := by
  simp [qftPhi, ASize]

/-- `scaledCT` at a split node (a local copy of the private `PolicyCore` lemma). -/
theorem scaledCT_of_two_le (m : Middle) (a : ℤ) (r : Reg) (h : 2 ≤ regSize r) :
    scaledCT m a r = (scaledCT m a (rightReg r) ;;
      m (leftReg r) (rightReg r) (2 * (a : ℚ) / ASize r) ;;
      scaledCT m a (leftReg r) ;; .RadixReverse r (regSize r / 2)) := by
  have h0 : regSize r ≠ 0 := by omega
  have h1 : regSize r ≠ 1 := by omega
  rw [scaledCT]
  simp [h0, h1]

/-- The QFT workspace recursion at a split node. -/
theorem qftWorkspaceNeedOf_of_two_le (res : ℕ → ℕ → ℕ × ℕ) {n : ℕ} (hn : 2 ≤ n) :
    qftWorkspaceNeedOf res n =
      (max (1 + (res (n / 2 + 1) (n - n / 2 + 1)).1)
          (max (qftWorkspaceNeedOf res (n / 2)).1 (qftWorkspaceNeedOf res (n - n / 2)).1),
        max (1 + (res (n / 2 + 1) (n - n / 2 + 1)).2)
          (max (qftWorkspaceNeedOf res (n / 2)).2 (qftWorkspaceNeedOf res (n - n / 2)).2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [qftWorkspaceNeedOf]

/-- The QFT workspace recursion below width two. -/
theorem qftWorkspaceNeedOf_of_lt_two (res : ℕ → ℕ → ℕ × ℕ) {n : ℕ} (hn : n < 2) :
    qftWorkspaceNeedOf res n = (0, 0) := by
  interval_cases n <;> rw [qftWorkspaceNeedOf]

/-- ForShor's static QFT condition makes the root split fit the pools. -/
theorem PoolFit.of_qftWorkspaceOK {Lw : PhaseProductLowerer} {pl : PolicyPools} {r : Reg}
    (h : Lw.QFTWorkspaceOK r pl.X pl.Z) (hsize : 2 ≤ regSize r) :
    PoolFit Lw pl (leftReg r) (rightReg r) := by
  have hneed := qftWorkspaceNeedOf_of_two_le (Lw.need) hsize
  have hx : (Lw.qftWorkspaceNeed (regSize r)).1 ≤ regSize pl.X := h.x_large_enough
  have hz : (Lw.qftWorkspaceNeed (regSize r)).2 ≤ regSize pl.Z := h.z_large_enough
  unfold PhaseProductLowerer.qftWorkspaceNeed at hx hz
  rw [hneed] at hx hz
  refine ⟨(h.phaseWorkspace hsize).xz_disjoint, (h.phaseWorkspace hsize).x_reserve_disjoint,
    List.Disjoint.symm (h.phaseWorkspace hsize).zReserve_not_x,
    List.Disjoint.symm (h.phaseWorkspace hsize).xReserve_not_z,
    (h.phaseWorkspace hsize).z_reserve_disjoint, ?_, ?_⟩
  · rw [regSize_leftReg, regSize_rightReg]
    exact le_trans (le_max_left _ _) hx
  · rw [regSize_leftReg, regSize_rightReg]
    exact le_trans (le_max_left _ _) hz

/-- The two split-node workspaces coincide (same reserves, proof fields irrelevant). -/
theorem PoolFit.workspace_eq_phaseWorkspace {Lw : PhaseProductLowerer} {pl : PolicyPools} {r : Reg}
    (hfit : PoolFit Lw pl (leftReg r) (rightReg r))
    (h : Lw.QFTWorkspaceOK r pl.X pl.Z) (hsize : 2 ≤ regSize r) :
    hfit.workspace = h.phaseWorkspace hsize := rfl

/-! ## The equality -/

/-- **Adapter lemma 10.** With the policy middle on pools `pl` meeting ForShor's static QFT condition,
the hybrid's `a = 1` Cooley–Tukey transform is, as a `LowGate`, ForShor's lowered policy QFT plan on the
explicit pools `pl.X`, `pl.Z`. -/
theorem scaledCT_policy_eq_lowerQFTPlan (Lw : PhaseProductLowerer) (pl : PolicyPools) (r : Reg)
    (h : Lw.QFTWorkspaceOK r pl.X pl.Z) :
    scaledCT (policyMiddle Lw pl) 1 r = lowerQFTPlan (Lw.qftPlan r pl.X pl.Z h) := by
  by_cases h0 : regSize r = 0
  · rw [scaledCT, PhaseProductLowerer.qftPlan]
    simp only [h0, ↓reduceDIte]
    rfl
  by_cases h1 : regSize r = 1
  · rw [scaledCT, PhaseProductLowerer.qftPlan]
    simp only [h1, ↓reduceDIte]
    rfl
  have hlarge : 2 ≤ regSize r := by omega
  have hfit := PoolFit.of_qftWorkspaceOK h hlarge
  have hp : lowerQFTPlan (Lw.qftPlan r pl.X pl.Z h)
      = (lowerQFTPlan (Lw.qftPlan (rightReg r) pl.X pl.Z (h.right hlarge)) ;;
          lowerGateRec (Lw.phaseProdUsingPlan (qftPhi (regSize r)) (h.phaseWorkspace hlarge)) ;;
          lowerQFTPlan (Lw.qftPlan (leftReg r) pl.X pl.Z (h.left hlarge)) ;;
          LowGate.RadixReverse r (regSize r / 2)) := by
    rw [PhaseProductLowerer.qftPlan]
    simp only [h0, h1, ↓reduceDIte]
    rfl
  rw [hp, scaledCT_of_two_le _ _ r hlarge, ctAngle_one, policyMiddle_of_fit Lw pl hfit,
    scaledCT_policy_eq_lowerQFTPlan Lw pl (rightReg r) (h.right hlarge),
    scaledCT_policy_eq_lowerQFTPlan Lw pl (leftReg r) (h.left hlarge)]
  rfl
termination_by regSize r
decreasing_by
  · rw [regSize_rightReg]
    apply Nat.sub_lt (by omega)
    exact Nat.div_pos (by omega) (by decide)
  · rw [regSize_leftReg]
    exact Nat.div_lt_self (by omega) (by decide)

/-- The same equality for pools given as two registers (`work_disjoint` supplies the pool disjointness). -/
theorem scaledCT_policy_eq_lowerQFTPlan' (Lw : PhaseProductLowerer) (r X Z : Reg)
    (h : Lw.QFTWorkspaceOK r X Z) :
    scaledCT (policyMiddle Lw ⟨X, Z, h.work_disjoint⟩) 1 r = lowerQFTPlan (Lw.qftPlan r X Z h) :=
  scaledCT_policy_eq_lowerQFTPlan Lw ⟨X, Z, h.work_disjoint⟩ r h

/-- The inverse transform: the adjoint of ForShor's lowered plan. -/
theorem scaledCT_policy_adj_eq_lowerQFTPlan (Lw : PhaseProductLowerer) (pl : PolicyPools) (r : Reg)
    (h : Lw.QFTWorkspaceOK r pl.X pl.Z) :
    (scaledCT (policyMiddle Lw pl) 1 r).adj = (lowerQFTPlan (Lw.qftPlan r pl.X pl.Z h)).adj := by
  rw [scaledCT_policy_eq_lowerQFTPlan Lw pl r h]

/-! ## ForShor's QFT theorems, transported (explicit pools) -/

/-- **Correctness (explicit pools).** For an admissible policy, on every state of any semantics whose
pools are clean, the hybrid's transform is `Gate.QFT r` and leaves the pools clean
(`Policy.qftPlan_ready_and_clean_explicit`, `evalL_lowerQFTPlan`). -/
theorem scaledCT_policy_evalL
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (Lw : PhaseProductLowerer) (hP : Lw.policy.Admissible) (pl : PolicyPools) (r : Reg)
    (h : Lw.QFTWorkspaceOK r pl.X pl.Z) (ψ : qs.State)
    (hclean : QFTWorkspaceCleanState qs pl.X pl.Z ψ) :
    LowerGateClass.evalL (qs := qs) (scaledCT (policyMiddle Lw pl) 1 r) ψ =
        qs.eval (Gate.QFT (ExtReg.ofReg r)) ψ ∧
      QFTWorkspaceCleanState qs pl.X pl.Z
        (LowerGateClass.evalL (qs := qs) (scaledCT (policyMiddle Lw pl) 1 r) ψ) := by
  obtain ⟨hready, hclean'⟩ :=
    PhaseProductLowerer.qftPlan_ready_and_clean_explicit qs Lw hP r pl.X pl.Z ψ h hclean
  rw [scaledCT_policy_eq_lowerQFTPlan Lw pl r h]
  exact ⟨evalL_lowerQFTPlan_offers qs hP _ ψ hready, hclean'⟩

/-- **Inverse correctness (explicit pools).** The hybrid's inverse transform undoes `Gate.QFT r` on every
state whose pools are clean. -/
theorem scaledCT_policy_adj_evalL
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (Lw : PhaseProductLowerer) (hP : Lw.policy.Admissible) (pl : PolicyPools) (r : Reg)
    (h : Lw.QFTWorkspaceOK r pl.X pl.Z) (ψ : qs.State)
    (hclean : QFTWorkspaceCleanState qs pl.X pl.Z ψ) :
    LowerGateClass.evalL (qs := qs) (scaledCT (policyMiddle Lw pl) 1 r).adj
      (qs.eval (Gate.QFT (ExtReg.ofReg r)) ψ) = ψ := by
  rw [← (scaledCT_policy_evalL qs Lw hP pl r h ψ hclean).1]
  exact LowerGateClass.evalL_adj_apply (qs := qs) _ _

open QubitCount in
/-- **Peak walk (explicit pools).** From a live set holding `r` and none of either pool, the hybrid's
transform returns the live set, peaks `qftPeakL F (regSize r)` above it, and is well formed
(`QubitCount.qftPlan_walk`). -/
theorem scaledCT_policy_walk (Lw : PhaseProductLowerer) (hP : Lw.policy.Admissible) (F : PhaseProductLowerer.Facts Lw) (pl : PolicyPools) (r : Reg)
    (h : Lw.QFTWorkspaceOK r pl.X pl.Z) (L : Finset ℕ)
    (hr : regQubitSet r ⊆ L) (hx : _root_.Disjoint L (regQubitSet pl.X))
    (hz : _root_.Disjoint L (regQubitSet pl.Z)) :
    after (scaledCT (policyMiddle Lw pl) 1 r) true L = L ∧
      (scaledCT (policyMiddle Lw pl) 1 r).peakQubitsFor Lw.policy.negation L =
        L.card + qftPeakL F (regSize r) ∧
      WellFormed (scaledCT (policyMiddle Lw pl) 1 r) true L := by
  have hfirst : L \ firstOf pl.X = L := Finset.sdiff_eq_self_of_disjoint
    (Finset.disjoint_of_subset_right (firstOf_subset _) hx)
  obtain ⟨a, p, w⟩ := qftPlan_walkL Lw F.peak.need F.peak.walk hP pl.X pl.Z r h L hr hz
    (by rw [Finset.disjoint_iff_inter_eq_empty.mp hx]; exact Finset.empty_subset _)
  rw [hfirst] at a p
  rw [scaledCT_policy_eq_lowerQFTPlan Lw pl r h]
  refine ⟨?_, ?_, w hx⟩
  · rw [a]
    split <;> rfl
  · change peak (scratchFor Lw.policy.negation) _ true L = _
    rw [p]
    split
    · rfl
    · next h2 => rw [qftPeakL_lt_two F (by omega)]; rfl

open QubitCount in
/-- **Peak walk of the inverse transform (explicit pools)**, by ForShor's reversal of a balanced walk
(`QubitCount.backward_of_forward`, `QubitCount.reverse`). -/
theorem scaledCT_policy_adj_walk (Lw : PhaseProductLowerer) (hP : Lw.policy.Admissible) (F : PhaseProductLowerer.Facts Lw) (pl : PolicyPools)
    (r : Reg) (h : Lw.QFTWorkspaceOK r pl.X pl.Z) (L : Finset ℕ)
    (hr : regQubitSet r ⊆ L) (hx : _root_.Disjoint L (regQubitSet pl.X))
    (hz : _root_.Disjoint L (regQubitSet pl.Z)) :
    after (scaledCT (policyMiddle Lw pl) 1 r).adj true L = L ∧
      (scaledCT (policyMiddle Lw pl) 1 r).adj.peakQubitsFor Lw.policy.negation L =
        L.card + qftPeakL F (regSize r) ∧
      WellFormed (scaledCT (policyMiddle Lw pl) 1 r).adj true L := by
  obtain ⟨a, p, w⟩ := scaledCT_policy_walk Lw hP F pl r h L hr hx hz
  obtain ⟨a', p'⟩ := backward_of_forward (anc := scratchFor Lw.policy.negation) w a
  have wr := (reverse (scratchFor Lw.policy.negation) _ true L w).1
  rw [a] at wr
  refine ⟨a', ?_, wr⟩
  change peak (scratchFor Lw.policy.negation) _ false L = _
  rw [p']
  exact p

/-! ## ForShor's own pools (`Policy.lowerQFT`) -/

/-- **Adapter lemma 10, `ExtReg` form.** When the pools are ForShor's own slices `Lw.qftXWork r`,
`Lw.qftZWork r` of the reserve of `r`, the hybrid's transform on `r.active` is `Policy.lowerQFT`. -/
theorem scaledCT_policy_eq_lowerQFT (Lw : PhaseProductLowerer) (pl : PolicyPools) (r : ExtReg)
    (hws : Lw.QFTReserveOK r)
    (hX : pl.X = Lw.qftXWork r) (hZ : pl.Z = Lw.qftZWork r) :
    scaledCT (policyMiddle Lw pl) 1 r.active = Lw.lowerQFT r hws := by
  obtain ⟨X, Z, hd⟩ := pl
  dsimp only at hX hZ
  subst hX hZ
  exact scaledCT_policy_eq_lowerQFTPlan Lw _ r.active hws.explicitWorkspace

/-- ForShor's pools of `r` as `PolicyPools`. -/
def qftPools (Lw : PhaseProductLowerer) (r : ExtReg) (hws : Lw.QFTReserveOK r) : PolicyPools where
  X := Lw.qftXWork r
  Z := Lw.qftZWork r
  disjoint := hws.explicitWorkspace.work_disjoint

theorem scaledCT_qftPools_eq_lowerQFT (Lw : PhaseProductLowerer) (r : ExtReg)
    (hws : Lw.QFTReserveOK r) :
    scaledCT (policyMiddle Lw (qftPools Lw r hws)) 1 r.active = Lw.lowerQFT r hws :=
  scaledCT_policy_eq_lowerQFT Lw _ r hws rfl rfl

/-- The inverse transform is ForShor's lowering of `†(Gate.QFT r)` (ForShor has no separate inverse QFT
lowering; `Policy.lowerGate` sends `Gate.adj U` to `.adj`). -/
theorem scaledCT_policy_adj_eq_lowerGate (Lw : PhaseProductLowerer) (pl : PolicyPools) (r : ExtReg)
    (hws : Lw.QFTReserveOK r)
    (hX : pl.X = Lw.qftXWork r) (hZ : pl.Z = Lw.qftZWork r) :
    (scaledCT (policyMiddle Lw pl) 1 r.active).adj = Lw.lowerGate (Gate.adj (Gate.QFT r)) hws := by
  rw [scaledCT_policy_eq_lowerQFT Lw pl r hws hX hZ]
  rfl

/-- **Correctness (ForShor's pools)**, from `Policy.evalL_lowerQFT`. -/
theorem scaledCT_policy_evalL_lowerQFT
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (Lw : PhaseProductLowerer) (hP : Lw.policy.Admissible) (pl : PolicyPools) (r : ExtReg) (ψ : qs.State)
    (hws : Lw.QFTWorkspaceStateOK qs r ψ)
    (hX : pl.X = Lw.qftXWork r) (hZ : pl.Z = Lw.qftZWork r) :
    LowerGateClass.evalL (qs := qs) (scaledCT (policyMiddle Lw pl) 1 r.active) ψ =
      qs.eval (Gate.QFT r) ψ := by
  rw [scaledCT_policy_eq_lowerQFT Lw pl r hws.static hX hZ]
  exact PhaseProductLowerer.evalL_lowerQFT qs Lw hP r ψ hws

open QubitCount in
/-- **`qftPeak_claim` (ForShor's pools)**: the hybrid's transform returns the live set, peaks
`L.card + qftPeakL F r.width`, and is well formed. -/
theorem scaledCT_policy_qftPeak_claim (Lw : PhaseProductLowerer) (hP : Lw.policy.Admissible) (F : PhaseProductLowerer.Facts Lw) (pl : PolicyPools)
    (r : ExtReg) (hws : Lw.QFTReserveOK r)
    (hX : pl.X = Lw.qftXWork r) (hZ : pl.Z = Lw.qftZWork r) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve)) :
    after (scaledCT (policyMiddle Lw pl) 1 r.active) true L = L ∧
      (scaledCT (policyMiddle Lw pl) 1 r.active).peakQubitsFor Lw.policy.negation L =
        L.card + qftPeakL F r.width ∧
      WellFormed (scaledCT (policyMiddle Lw pl) 1 r.active) true L := by
  rw [scaledCT_policy_eq_lowerQFT Lw pl r hws hX hZ]
  exact qftPeak_claimL Lw F.peak.need F.peak.walk hP r hws L hr hres

#print axioms ctAngle_one
#print axioms PoolFit.of_qftWorkspaceOK
#print axioms scaledCT_policy_eq_lowerQFTPlan
#print axioms scaledCT_policy_eq_lowerQFTPlan'
#print axioms scaledCT_policy_adj_eq_lowerQFTPlan
#print axioms scaledCT_policy_evalL
#print axioms scaledCT_policy_adj_evalL
#print axioms scaledCT_policy_walk
#print axioms scaledCT_policy_adj_walk
#print axioms scaledCT_policy_eq_lowerQFT
#print axioms scaledCT_qftPools_eq_lowerQFT
#print axioms scaledCT_policy_adj_eq_lowerGate
#print axioms scaledCT_policy_evalL_lowerQFT
#print axioms scaledCT_policy_qftPeak_claim

end Hybrid
