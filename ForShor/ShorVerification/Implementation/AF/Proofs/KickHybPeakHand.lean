import ForShor.ShorVerification.Implementation.AF.Proofs.KickHybPeakSkel
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardHand

/-!
# The hybrid kick board peaks: the component nodes proved by hand (lane K, P-AF17p)

`mid_proof : mid_Stmt`, `root_proof : root_Stmt`, `ct_proof : ct_Stmt`: the kicked middles and roots are gadget folds
of `usingOps` (`opsLow_LW`, names from `lk_usingOps_ok`, no register kick under AF-B2u from `peakNodes`); a controlled
root's fresh transient is one window (`sf_C2_N4b`); a Cooley-Tukey slot is the halving recursion of its middles.
-/

set_option autoImplicit false

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF17
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid
open Shor.AF.Quotient.PQ5 (sf_LW sf_LWEq sf_C2_N4a sf_C2_N4b sf_C2_N4c sf_LW_mono sf_LWEq.toLW)

/-- The gadget fold of `usingOps` on its support. -/
theorem usingOps_LW (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (f : Form)
    (hf : f ≠ .b3) (hfit : LayoutFits f k.p k.lay) (tc : ℕ) (ctrl : Option ℕ) (phi : Angle) (x z : Reg)
    (L : Finset ℕ) (hx : regQubitSet x ⊆ L) (hz : regQubitSet z ⊆ L)
    (hc : ∀ c, ctrl = some c → c ∈ L ∧ tc ∈ L) (hcat : regQubitSet k.lay.cat ⊆ L)
    (hcar : _root_.Disjoint L (regQubitSet k.lay.car)) (hB : B2uWidthsOK f x.width z.width) :
    sf_LW P.negation (opsLow (.gadget k.p k.lay) (usingOps P t (f.config k.p tc) ctrl phi x z)) L
      k.lay.car.width := by
  apply opsLow_LW _ _ _ _ hcar
  refine opsSupp_of_OKo f k.p k.lay L _ (sf_S (f.config k.p tc) ctrl x z) x.qubits z.qubits hf hfit hcat ?_ ?_ ?_ ?_
  · intro q hq
    rcases hq with hq | hq | ⟨h1, h2⟩
    · rcases List.mem_append.1 hq with hq | hq
      · exact hx (List.mem_toFinset.2 hq)
      · exact hz (List.mem_toFinset.2 hq)
    · exact (hc q hq).1
    · obtain ⟨c, hcs⟩ := Option.isSome_iff_exists.1 h1
      rw [h2, sf_cfg_t]
      exact (hc c hcs).2
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hx (List.mem_toFinset.2 hq)
    · exact hz (List.mem_toFinset.2 hq)
  · intro o ho
    obtain ⟨h1, h2⟩ := lk_usingOps_ok P hP t (f.config k.p tc) ctrl phi x z o ho
    rw [config_mstar] at h2
    exact ⟨h1, h2⟩
  · intro hb o ho Q sg c
    subst hb
    exact peakNodes.usingNoKreg P hP t k.p tc ctrl phi x z hB o ho Q sg c

/-- **mid.** -/
theorem mid_proof : mid_Stmt := by
  intro P hP t Lw k s f hσ hmode hf hfit x z θ L hx hz hcat hcar hB
  have e : middleK P t Lw k s x z θ =
      opsLow (.gadget k.p k.lay) (usingOps P t (f.config k.p k.lay.tIdle) none θ x z) := by
    unfold middleK; rw [hσ]; simp only [real_gadget k f hf hmode]
  rw [e]
  exact usingOps_LW P hP t k f hf hfit _ none θ x z L hx hz (fun c h => by cases h) hcat hcar hB

theorem regQubitSet_interval_one (q : ℕ) : regQubitSet (Reg.interval q 1) = {q} := by
  ext y; simp [regQubitSet, Reg.interval]

/-- **root.** -/
theorem root_proof : root_Stmt := by
  intro P hP t Lw k s f hσ hmode hf hfit hfresh ctrl phi x z L hx hz hc ht hcat hcar hB
  have hcarL : _root_.Disjoint L (regQubitSet k.lay.car) :=
    Finset.disjoint_of_subset_left Finset.subset_union_left hcar
  cases ctrl with
  | none =>
    have e : rootK P t Lw k s none phi x z =
        opsLow (.gadget k.p k.lay) (usingOps P t (f.config k.p k.lay.tIdle) none phi x z) := by
      unfold rootK; rw [hσ]; simp only [real_gadget k f hf hmode, Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [e]
    have := usingOps_LW P hP t k f hf hfit k.lay.tIdle none phi x z L hx hz (fun c h => by cases h) hcat hcarL hB
    simpa using this
  | some c =>
    have e : rootK P t Lw k s (some c) phi x z = inWindow (Reg.interval k.lay.t 1)
        (opsLow (.gadget k.p k.lay) (usingOps P t (f.config k.p k.lay.t) (some c) phi x z)) := by
      unfold rootK; rw [hσ]
      simp only [real_gadget k f hf hmode, Option.isSome_some, ite_true, KRun.tWindow, hfresh, hmode,
        Bool.true_and]
      simp only [show (KMode.gadget == KMode.gadget) = true from rfl, ite_true]
    rw [e]
    have hT := regQubitSet_interval_one k.lay.t
    have hL' : L ⊆ L ∪ regQubitSet (Reg.interval k.lay.t 1) := Finset.subset_union_left
    have hg := usingOps_LW P hP t k f hf hfit k.lay.t (some c) phi x z (L ∪ regQubitSet (Reg.interval k.lay.t 1))
      (hx.trans hL') (hz.trans hL')
      (fun c' h => by cases h; exact ⟨hL' (hc c rfl), by rw [hT]; simp⟩) (hcat.trans hL')
      (by rw [hT]; exact hcar) hB
    have hd : _root_.Disjoint L (regQubitSet (Reg.interval k.lay.t 1)) := by
      rw [hT]; exact Finset.disjoint_singleton_right.mpr ht
    have h := sf_C2_N4b (Reg.interval k.lay.t 1) _ L _ hd hg
    have hr : regSize (Reg.interval k.lay.t 1) = 1 := regSize_interval _ _
    rw [hr] at h
    exact sf_LW_mono h (by simp; omega)

/-- **ct.** -/
theorem ct_proof : ct_Stmt := by
  intro P hP t Lw k s f hσ hmode hf hfit a r0 L hr0 hcat hcar hw0
  have key : ∀ (n : ℕ) (r : Reg), regSize r ≤ n → regQubitSet r ⊆ L → regSize r < bigMstar →
      sf_LW P.negation (scaledCT (middleK P t Lw k s) a r) L k.lay.car.width := by
    intro n
    induction n with
    | zero =>
      intro r hr _ _
      rw [scaledCT_of_zero _ _ (by omega)]
      exact sf_LW_mono (sf_C2_N4c _ LowGate.id rfl L (by simp [LowGate.usedQubits])).toLW (Nat.zero_le _)
    | succ n ih =>
      intro r hr hL hB
      by_cases h0 : regSize r = 0
      · rw [scaledCT_of_zero _ _ h0]
        exact sf_LW_mono (sf_C2_N4c _ LowGate.id rfl L (by simp [LowGate.usedQubits])).toLW (Nat.zero_le _)
      by_cases h1 : regSize r = 1
      · rw [scaledCT_of_one _ _ h1]
        refine sf_LW_mono (sf_C2_N4c _ _ rfl L ?_).toLW (Nat.zero_le _)
        simp only [LowGate.usedQubits, Finset.singleton_subset_iff]
        apply hL
        rw [QubitCount.mem_regQubitSet]
        exact List.get_mem _ _
      have h2 : 2 ≤ regSize r := by omega
      rw [scaledCT_of_two _ _ h2]
      have fR := ih (rightReg r) (by rw [regSize_rightReg]; omega) ((regQubitSet_rightReg r).trans hL)
        (by rw [regSize_rightReg]; omega)
      have fL := ih (leftReg r) (by rw [regSize_leftReg]; omega) ((regQubitSet_leftReg r).trans hL)
        (by rw [regSize_leftReg]; omega)
      have fM := mid_proof P hP t Lw k s f hσ hmode hf hfit (leftReg r) (rightReg r) (2 * (a : ℚ) / ASize r) L
        ((regQubitSet_leftReg r).trans hL) ((regQubitSet_rightReg r).trans hL) hcat hcar
        (fun _ => ⟨by show regSize (leftReg r) < bigMstar; rw [regSize_leftReg]; omega,
          by show regSize (rightReg r) < bigMstar; rw [regSize_rightReg]; omega⟩)
      have fX : sf_LW P.negation (LowGate.RadixReverse r (regSize r / 2)) L 0 :=
        (sf_C2_N4c _ _ rfl L (by simpa [LowGate.usedQubits, regQubitSet] using hL)).toLW
      have := sf_C2_N4a fR (sf_C2_N4a fM (sf_C2_N4a fL fX))
      exact sf_LW_mono this (by simp)
  exact key _ r0 le_rfl hr0 hw0

end Shor.AF.SF17p
