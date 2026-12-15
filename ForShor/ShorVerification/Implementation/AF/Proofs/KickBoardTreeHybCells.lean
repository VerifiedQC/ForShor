import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardTreeHybPartial
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBoardK2HybCells

namespace Shor.AF.SF17p

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer
open IR.HRSHybrid.ShaveKick IR.HRSHybrid

/-- **T-17f at its printed `W = 48, g = 4`**: the peak lies in `[4447, 4493]`; the printed 4,493 is its upper bound. -/
theorem hyb_T17f_peak (P : ShorLoweringPolicy) (tree : ShorLoweringTree)
    (hP : P.Admissible) (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) :
    let p : KParams := ⟨48, 4⟩
    let Q := MLowGate.peakQubitsFor P.negation (afTreeMeasuredHybridK P tree k2σK3 p inst Reference.m2048)
      (measuredBaseKTree P tree inst Reference.m2048 ∪ regQubitSet (treeHybridRun P tree k2σK3 p inst Reference.m2048).lay.cat)
    4447 ≤ Q ∧ Q ≤ 4493 := by
  intro p Q
  have e : (treeHybridRun P tree k2σK3 p inst Reference.m2048).lay = KLayout.above (layoutTop
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P tree) inst Reference.m2048)) 48 46 none := rfl
  have hc1 : regSize (treeHybridRun P tree k2σK3 p inst Reference.m2048).lay.cat = 48 := by rw [e]; exact regSize_interval _ _
  have hc2 : (treeHybridRun P tree k2σK3 p inst Reference.m2048).lay.car.width = 46 := by rw [e]; exact sf_width_interval_lk _ _
  obtain ⟨lo, hi⟩ := tree_hybrid_measured_partial tree P hP k2σK3 p (.b2r 0) .qftComparator rfl
    (fun s g h => by unfold k2σK3 at h; split at h <;> first | exact (Option.some.inj h).symm | cases h)
    (fun h => by cases h) (by decide) (by decide) inst hN
  have hE : k2hE k2σK3 46 = 46 := by decide
  have hL : (if (k2σK3 .step1).isSome then 46 + 1 else 0) = 0 := by decide
  rw [hc1, hc2, hL] at lo
  rw [hc1, hc2, hE] at hi
  exact ⟨lo, hi⟩

/-- **T-17s at its printed `W = 44, g = 3`**: exactly 4,486, the printed figure. -/
theorem hyb_T17s_peak (P : ShorLoweringPolicy) (tree : ShorLoweringTree)
    (hP : P.Admissible) (inst : ShorOrderFindingInstance)
    (hN : Is2048Bit inst.N) :
    let p : KParams := ⟨44, 3⟩
    MLowGate.peakQubitsFor P.negation (afTreeMeasuredHybridK P tree k2σK2 p inst Reference.m2048)
      (measuredBaseKTree P tree inst Reference.m2048 ∪ regQubitSet (treeHybridRun P tree k2σK2 p inst Reference.m2048).lay.cat) =
      4486 := by
  intro p
  have e : (treeHybridRun P tree k2σK2 p inst Reference.m2048).lay = KLayout.above (layoutTop
      (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P tree) inst Reference.m2048)) 44 42 none := rfl
  have hc1 : regSize (treeHybridRun P tree k2σK2 p inst Reference.m2048).lay.cat = 44 := by rw [e]; exact regSize_interval _ _
  have hc2 : (treeHybridRun P tree k2σK2 p inst Reference.m2048).lay.car.width = 42 := by rw [e]; exact sf_width_interval_lk _ _
  have hn : ∀ s g, k2σK2 s = some g → g ≠ .b3 := by
    intro s g h
    unfold k2σK2 at h
    split at h
    · obtain rfl := Option.some.inj h
      exact fun e => by cases e
    · cases h
  have eq := tree_hybrid_measured_load tree P hP k2σK2 p (.b2r 13) rfl hn (by decide) (by decide) inst hN
  dsimp only at eq
  rw [hc1, hc2] at eq
  exact eq

end Shor.AF.SF17p
