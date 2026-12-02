import Hybrid.PolicyMiddle
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.Lowering
import ForShor.ShorVerification.Implementation.Compiler.Statement

/-!
# The hybrid's Fourier transform with the policy middle is ForShor's QFT lowering (adapter lemma 10)

`scaledCT (policyMiddle P pl) 1 r` and ForShor's `lowerQFTPlan (Policy.qftPlan P r pl.X pl.Z h)` are
**syntactically equal** `LowGate`s (`scaledCT_policy_eq_lowerQFTPlan`), for every policy `P`, every
register `r` and every pair of pools satisfying ForShor's own static condition
`Policy.QFTWorkspaceOK P r pl.X pl.Z`. No normal form is needed. The two recursions agree node by node:

* `regSize r = 0`: both `.id`; `regSize r = 1`: both `.H (r.lowQubit _)`;
* `regSize r ≥ 2`: both are `right ;; middle ;; left ;; .RadixReverse r (regSize r / 2)`.
  The middle is `lowerGateRec (Policy.phaseProdUsingPlan P θ ws)` on both sides, with
  * angle: the hybrid passes `2 * ((1 : ℤ) : ℚ) / (ASize r : ℚ)`, ForShor `qftPhi (regSize r) = 2 / 2 ^ regSize r`.
    These are equal rationals, but not by `rfl` for a variable `r` (`ctAngle_one`, one rewrite);
  * workspace: `PoolFit.workspace` and `QFTWorkspaceOKOf.phaseWorkspace` both have the reserves `pl.X`, `pl.Z`.
    They differ only in proof fields, so they are definitionally equal;
  * guard: under `QFTWorkspaceOK` every split node fits (`PoolFit.of_qftWorkspaceOK`). So the `.id` branch
    of `policyMiddle` is never taken inside the transform.

Hence ForShor's QFT theorems apply verbatim to the hybrid's transform: correctness on every clean state
of any semantics (`scaledCT_policy_evalL`), the peak walk (`scaledCT_policy_walk`, from
`QubitCount.qftPlan_walk`) and their adjoint forms. The hybrid's inverse transform `(scaledCT m 1 r).adj` is
ForShor's inverse QFT: ForShor has no separate inverse lowering, and `Policy.lowerGate P (Gate.adj U)` is
`.adj (Policy.lowerGate P U)` (`scaledCT_policy_adj_eq_lowerGate`).

With ForShor's own pools `Policy.qftXWork P r` / `Policy.qftZWork P r` of an `ExtReg` `r`, the transform is
`Policy.lowerQFT P r hws` (`scaledCT_policy_eq_lowerQFT`), and `qftPeak_claim` / `Policy.evalL_lowerQFT`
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
theorem PoolFit.of_qftWorkspaceOK {P : ShorLoweringPolicy} {pl : PolicyPools} {r : Reg}
    (h : Policy.QFTWorkspaceOK P r pl.X pl.Z) (hsize : 2 ≤ regSize r) :
    PoolFit P pl (leftReg r) (rightReg r) := by
  have hneed := qftWorkspaceNeedOf_of_two_le (Policy.reserveNeed P) hsize
  have hx : (Policy.qftWorkspaceNeed P (regSize r)).1 ≤ regSize pl.X := h.x_large_enough
  have hz : (Policy.qftWorkspaceNeed P (regSize r)).2 ≤ regSize pl.Z := h.z_large_enough
  unfold Policy.qftWorkspaceNeed at hx hz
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
theorem PoolFit.workspace_eq_phaseWorkspace {P : ShorLoweringPolicy} {pl : PolicyPools} {r : Reg}
    (hfit : PoolFit P pl (leftReg r) (rightReg r))
    (h : Policy.QFTWorkspaceOK P r pl.X pl.Z) (hsize : 2 ≤ regSize r) :
    hfit.workspace = h.phaseWorkspace hsize := rfl

/-! ## The equality -/

/-- **Adapter lemma 10.** With the policy middle on pools `pl` meeting ForShor's static QFT condition,
the hybrid's `a = 1` Cooley–Tukey transform is, as a `LowGate`, ForShor's lowered policy QFT plan on the
explicit pools `pl.X`, `pl.Z`. -/
theorem scaledCT_policy_eq_lowerQFTPlan (P : ShorLoweringPolicy) (pl : PolicyPools) (r : Reg)
    (h : Policy.QFTWorkspaceOK P r pl.X pl.Z) :
    scaledCT (policyMiddle P pl) 1 r = lowerQFTPlan (Policy.qftPlan P r pl.X pl.Z h) := by
  by_cases h0 : regSize r = 0
  · rw [scaledCT, Policy.qftPlan]
    simp only [h0, ↓reduceDIte]
    rfl
  by_cases h1 : regSize r = 1
  · rw [scaledCT, Policy.qftPlan]
    simp only [h1, ↓reduceDIte]
    rfl
  have hlarge : 2 ≤ regSize r := by omega
  have hfit := PoolFit.of_qftWorkspaceOK h hlarge
  have hp : lowerQFTPlan (Policy.qftPlan P r pl.X pl.Z h)
      = (lowerQFTPlan (Policy.qftPlan P (rightReg r) pl.X pl.Z (h.right hlarge)) ;;
          lowerGateRec (Policy.phaseProdUsingPlan P (qftPhi (regSize r)) (h.phaseWorkspace hlarge)) ;;
          lowerQFTPlan (Policy.qftPlan P (leftReg r) pl.X pl.Z (h.left hlarge)) ;;
          LowGate.RadixReverse r (regSize r / 2)) := by
    rw [Policy.qftPlan]
    simp only [h0, h1, ↓reduceDIte]
    rfl
  rw [hp, scaledCT_of_two_le _ _ r hlarge, ctAngle_one, policyMiddle_of_fit P pl hfit,
    scaledCT_policy_eq_lowerQFTPlan P pl (rightReg r) (h.right hlarge),
    scaledCT_policy_eq_lowerQFTPlan P pl (leftReg r) (h.left hlarge)]
  rfl
termination_by regSize r
decreasing_by
  · rw [regSize_rightReg]
    apply Nat.sub_lt (by omega)
    exact Nat.div_pos (by omega) (by decide)
  · rw [regSize_leftReg]
    exact Nat.div_lt_self (by omega) (by decide)

/-- The same equality for pools given as two registers (`work_disjoint` supplies the pool disjointness). -/
theorem scaledCT_policy_eq_lowerQFTPlan' (P : ShorLoweringPolicy) (r X Z : Reg)
    (h : Policy.QFTWorkspaceOK P r X Z) :
    scaledCT (policyMiddle P ⟨X, Z, h.work_disjoint⟩) 1 r = lowerQFTPlan (Policy.qftPlan P r X Z h) :=
  scaledCT_policy_eq_lowerQFTPlan P ⟨X, Z, h.work_disjoint⟩ r h

/-- The inverse transform: the adjoint of ForShor's lowered plan. -/
theorem scaledCT_policy_adj_eq_lowerQFTPlan (P : ShorLoweringPolicy) (pl : PolicyPools) (r : Reg)
    (h : Policy.QFTWorkspaceOK P r pl.X pl.Z) :
    (scaledCT (policyMiddle P pl) 1 r).adj = (lowerQFTPlan (Policy.qftPlan P r pl.X pl.Z h)).adj := by
  rw [scaledCT_policy_eq_lowerQFTPlan P pl r h]

/-! ## ForShor's QFT theorems, transported (explicit pools) -/

/-- **Correctness (explicit pools).** For an admissible policy, on every state of any semantics whose
pools are clean, the hybrid's transform is `Gate.QFT r` and leaves the pools clean
(`Policy.qftPlan_ready_and_clean_explicit`, `evalL_lowerQFTPlan`). -/
theorem scaledCT_policy_evalL
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (hP : P.Admissible) (pl : PolicyPools) (r : Reg)
    (h : Policy.QFTWorkspaceOK P r pl.X pl.Z) (ψ : qs.State)
    (hclean : QFTWorkspaceCleanState qs pl.X pl.Z ψ) :
    LowerGateClass.evalL (qs := qs) (scaledCT (policyMiddle P pl) 1 r) ψ =
        qs.eval (Gate.QFT (ExtReg.ofReg r)) ψ ∧
      QFTWorkspaceCleanState qs pl.X pl.Z
        (LowerGateClass.evalL (qs := qs) (scaledCT (policyMiddle P pl) 1 r) ψ) := by
  obtain ⟨hready, hclean'⟩ :=
    Policy.qftPlan_ready_and_clean_explicit qs P hP r pl.X pl.Z ψ h hclean
  rw [scaledCT_policy_eq_lowerQFTPlan P pl r h]
  exact ⟨evalL_lowerQFTPlan qs hP _ ψ hready, hclean'⟩

/-- **Inverse correctness (explicit pools).** The hybrid's inverse transform undoes `Gate.QFT r` on every
state whose pools are clean. -/
theorem scaledCT_policy_adj_evalL
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (hP : P.Admissible) (pl : PolicyPools) (r : Reg)
    (h : Policy.QFTWorkspaceOK P r pl.X pl.Z) (ψ : qs.State)
    (hclean : QFTWorkspaceCleanState qs pl.X pl.Z ψ) :
    LowerGateClass.evalL (qs := qs) (scaledCT (policyMiddle P pl) 1 r).adj
      (qs.eval (Gate.QFT (ExtReg.ofReg r)) ψ) = ψ := by
  rw [← (scaledCT_policy_evalL qs P hP pl r h ψ hclean).1]
  exact LowerGateClass.evalL_adj_apply (qs := qs) _ _

open QubitCount in
/-- **Peak walk (explicit pools).** From a live set holding `r` and none of either pool, the hybrid's
transform returns the live set, peaks `Rec.qftPeak P (regSize r)` above it, and is well formed
(`QubitCount.qftPlan_walk`). -/
theorem scaledCT_policy_walk (P : ShorLoweringPolicy) (hP : P.Admissible) (pl : PolicyPools) (r : Reg)
    (h : Policy.QFTWorkspaceOK P r pl.X pl.Z) (L : Finset ℕ)
    (hr : regQubitSet r ⊆ L) (hx : _root_.Disjoint L (regQubitSet pl.X))
    (hz : _root_.Disjoint L (regQubitSet pl.Z)) :
    after (scaledCT (policyMiddle P pl) 1 r) true L = L ∧
      (scaledCT (policyMiddle P pl) 1 r).peakQubitsFor P.negation L =
        L.card + Rec.qftPeak P (regSize r) ∧
      WellFormed (scaledCT (policyMiddle P pl) 1 r) true L := by
  have hfirst : L \ firstOf pl.X = L := Finset.sdiff_eq_self_of_disjoint
    (Finset.disjoint_of_subset_right (firstOf_subset _) hx)
  obtain ⟨a, p, w⟩ := qftPlan_walk P hP pl.X pl.Z r h L hr hz
    (by rw [Finset.disjoint_iff_inter_eq_empty.mp hx]; exact Finset.empty_subset _)
  rw [hfirst] at a p
  rw [scaledCT_policy_eq_lowerQFTPlan P pl r h]
  refine ⟨?_, ?_, w hx⟩
  · rw [a]
    split <;> rfl
  · change peak (scratchFor P.negation) _ true L = _
    rw [p]
    split
    · rfl
    · next h2 => rw [qftPeak_lt_two P (by omega)]; rfl

open QubitCount in
/-- **Peak walk of the inverse transform (explicit pools)**, by ForShor's reversal of a balanced walk
(`QubitCount.backward_of_forward`, `QubitCount.reverse`). -/
theorem scaledCT_policy_adj_walk (P : ShorLoweringPolicy) (hP : P.Admissible) (pl : PolicyPools)
    (r : Reg) (h : Policy.QFTWorkspaceOK P r pl.X pl.Z) (L : Finset ℕ)
    (hr : regQubitSet r ⊆ L) (hx : _root_.Disjoint L (regQubitSet pl.X))
    (hz : _root_.Disjoint L (regQubitSet pl.Z)) :
    after (scaledCT (policyMiddle P pl) 1 r).adj true L = L ∧
      (scaledCT (policyMiddle P pl) 1 r).adj.peakQubitsFor P.negation L =
        L.card + Rec.qftPeak P (regSize r) ∧
      WellFormed (scaledCT (policyMiddle P pl) 1 r).adj true L := by
  obtain ⟨a, p, w⟩ := scaledCT_policy_walk P hP pl r h L hr hx hz
  obtain ⟨a', p'⟩ := backward_of_forward (anc := scratchFor P.negation) w a
  have wr := (reverse (scratchFor P.negation) _ true L w).1
  rw [a] at wr
  refine ⟨a', ?_, wr⟩
  change peak (scratchFor P.negation) _ false L = _
  rw [p']
  exact p

/-! ## ForShor's own pools (`Policy.lowerQFT`) -/

/-- **Adapter lemma 10, `ExtReg` form.** When the pools are ForShor's own slices `Policy.qftXWork P r`,
`Policy.qftZWork P r` of the reserve of `r`, the hybrid's transform on `r.active` is `Policy.lowerQFT`. -/
theorem scaledCT_policy_eq_lowerQFT (P : ShorLoweringPolicy) (pl : PolicyPools) (r : ExtReg)
    (hws : Policy.QFTReserveOK P r)
    (hX : pl.X = Policy.qftXWork P r) (hZ : pl.Z = Policy.qftZWork P r) :
    scaledCT (policyMiddle P pl) 1 r.active = Policy.lowerQFT P r hws := by
  obtain ⟨X, Z, hd⟩ := pl
  dsimp only at hX hZ
  subst hX hZ
  exact scaledCT_policy_eq_lowerQFTPlan P _ r.active hws.explicitWorkspace

/-- ForShor's pools of `r` as `PolicyPools`. -/
def qftPools (P : ShorLoweringPolicy) (r : ExtReg) (hws : Policy.QFTReserveOK P r) : PolicyPools where
  X := Policy.qftXWork P r
  Z := Policy.qftZWork P r
  disjoint := hws.explicitWorkspace.work_disjoint

theorem scaledCT_qftPools_eq_lowerQFT (P : ShorLoweringPolicy) (r : ExtReg)
    (hws : Policy.QFTReserveOK P r) :
    scaledCT (policyMiddle P (qftPools P r hws)) 1 r.active = Policy.lowerQFT P r hws :=
  scaledCT_policy_eq_lowerQFT P _ r hws rfl rfl

/-- The inverse transform is ForShor's lowering of `†(Gate.QFT r)` (ForShor has no separate inverse QFT
lowering; `Policy.lowerGate` sends `Gate.adj U` to `.adj`). -/
theorem scaledCT_policy_adj_eq_lowerGate (P : ShorLoweringPolicy) (pl : PolicyPools) (r : ExtReg)
    (hws : Policy.QFTReserveOK P r)
    (hX : pl.X = Policy.qftXWork P r) (hZ : pl.Z = Policy.qftZWork P r) :
    (scaledCT (policyMiddle P pl) 1 r.active).adj = Policy.lowerGate P (Gate.adj (Gate.QFT r)) hws := by
  rw [scaledCT_policy_eq_lowerQFT P pl r hws hX hZ]
  rfl

/-- **Correctness (ForShor's pools)**, from `Policy.evalL_lowerQFT`. -/
theorem scaledCT_policy_evalL_lowerQFT
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (hP : P.Admissible) (pl : PolicyPools) (r : ExtReg) (ψ : qs.State)
    (hws : Policy.QFTWorkspaceStateOK qs P r ψ)
    (hX : pl.X = Policy.qftXWork P r) (hZ : pl.Z = Policy.qftZWork P r) :
    LowerGateClass.evalL (qs := qs) (scaledCT (policyMiddle P pl) 1 r.active) ψ =
      qs.eval (Gate.QFT r) ψ := by
  rw [scaledCT_policy_eq_lowerQFT P pl r hws.static hX hZ]
  exact Policy.evalL_lowerQFT qs P hP r ψ hws

open QubitCount in
/-- **`qftPeak_claim` (ForShor's pools)**: the hybrid's transform returns the live set, peaks
`L.card + Rec.qftPeak P r.width`, and is well formed. -/
theorem scaledCT_policy_qftPeak_claim (P : ShorLoweringPolicy) (hP : P.Admissible) (pl : PolicyPools)
    (r : ExtReg) (hws : Policy.QFTReserveOK P r)
    (hX : pl.X = Policy.qftXWork P r) (hZ : pl.Z = Policy.qftZWork P r) (L : Finset ℕ)
    (hr : regQubitSet r.active ⊆ L) (hres : _root_.Disjoint L (regQubitSet r.reserve)) :
    after (scaledCT (policyMiddle P pl) 1 r.active) true L = L ∧
      (scaledCT (policyMiddle P pl) 1 r.active).peakQubitsFor P.negation L =
        L.card + Rec.qftPeak P r.width ∧
      WellFormed (scaledCT (policyMiddle P pl) 1 r.active) true L := by
  rw [scaledCT_policy_eq_lowerQFT P pl r hws hX hZ]
  exact qftPeak_claim P hP r hws L hr hres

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
