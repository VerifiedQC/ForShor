import ForShor.ShorVerification.Implementation.AF.Proofs.KickTreeCutPeakA
import ForShor.ShorVerification.Implementation.AF.Proofs.KickCutCoreW

namespace Shor.AF.SF17h

open AF.KickForm AF.KickLower AF.KickCert AF.KickBoards QubitCount PhaseProductLowerer SF17p
open IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid IR.HRSHybrid.ShaveCert
open Shor.AF.Quotient.PQ5 (sf_C2_N4e)

variable (t : ShorLoweringTree)

/- Cuts do not change the controlled load. Its peak is attained immediately
   after the retained Hadamards, before any cut QFT or either Step 3. -/
private theorem load_lower (m : NegationMethod) (S : SiteProvider) (ctx : ArithmeticAQFT.ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) (flag : Bool)
    (L : Finset ℕ) (e : ℕ) (hw : regQubitSet ctx.work.active ⊆ L)
    (load : WalkFact (scratchFor m) L S.load e) :
    L.card + e ≤ peak (scratchFor m) (if flag then S.coreForFlag ctx s else S.coreFor ctx s) true L := by
  have hH := retainedHadamards_fact (l := ctx.work.active.qubits) m
    (fun _ h => hw (QubitCount.mem_regQubitSet.mpr h))
  have lb := (sf_C2_N4e m (retainedHadamards ctx.work.active.qubits)
    (.seq S.load (S.qft1 ctx.work.active).adj) L).2
  rw [(hH true).1] at lb
  have first : L.card + e ≤ peak (scratchFor m) (load₂ S.qft1 S.load ctx.work.active) true L :=
    (load true).2.1.ge.trans (((sf_C2_N4e m S.load _ L).1).trans lb)
  cases flag <;> exact first.trans (sf_C2_N4e m _ _ L).1

private theorem cat_le (P : ShorLoweringPolicy) (σ : KScopes) (p : KParams) (f : Form)
    (hσ : ∀ s, σ s = some f) (hf : f ≠ .b3) (h4 : 4 ≤ p.W) (h64 : p.W ≤ 64)
    (inst : ShorOrderFindingInstance) :
    (regQubitSet (treeHybridRun P t σ p inst Reference.m2048).lay.cat).card ≤ 64 := by
  rw [QubitCount.card_regQubitSet, (k2_hybRun_layTq t P σ p inst Reference.m2048 f hσ hf h4 .gadget).1]
  cases f <;> simp only [catW] <;> omega

/-- The measured core attains the transient and carry bound for every cut. -/
theorem cutCoreM_proofTq : cutCoreM_StmtTq t := by
  intro P hP σ p f hσ hf h4 h64 a flag inst hN c hc
  let k := treeHybridRun P t σ p inst Reference.m2048
  let ctx := sfCtxTq t P inst c
  let L := sfL0Tq t P σ p inst
  obtain ⟨hs, -, -⟩ := sf_N1Tq t P σ p inst c hc
  let s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag := ⟨hs.1, hs.2.1, hs.2.2⟩
  obtain ⟨sub, cat, fresh, ht, car, -, -, mode, fit, -⟩ := sf_N2Tq t P σ p f hσ hf h4 h64 inst hN c hc
  have card : L.card < bigMstar := by
    have base : (measuredBaseKTree P t inst Reference.m2048).card = 4399 :=
      Hybrid.AFP15.tree_base_card P t inst hN
    refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_
    rw [base]
    have := cat_le t P σ p f hσ hf h4 h64 inst
    unfold bigMstar
    omega
  have upper := PW.cutCore_LW mid_proof root_proof ct_proof P hP t (ofTreeShaved P t) k f hσ mode hf fit fresh
    a flag ctx s (sf_work_posTq t P inst Reference.m2048 c _) L sub cat card ht car
  have lower := load_lower P.negation (afCutProviderK P t (ofTreeShaved P t) k ctx a) ctx s flag L
    (k.lay.car.width + 1) (work_sub_hybridBase.trans sub) (sf_N5Tq t root_proof P hP σ p f hσ hf h4 h64 inst hN c hc)
  intro Lw ctrl run live
  unfold afCutCoreAtLK
  dsimp only
  rw [dite_eq_left hs]
  exact ⟨kW_of_LW upper, lower⟩

private theorem coherentSub (P : ShorLoweringPolicy) (inst : ShorOrderFindingInstance) (c q : ℕ)
    (hq : q ∈ (PhaseProductLowerer.Reference.allocateReferenceLayout (ofTreeShaved P t) inst Reference.m2048).x.active.qubits) :
    hybridBase (refContextL (ofTreeShaved P t) inst Reference.m2048 c q) ⊆
      coherentLiveAtTree P t inst Reference.m2048 := by
  intro x hx
  unfold coherentLiveAtTree
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, QubitCount.mem_regQubitSet]
  rcases mem_hybridBase.1 hx with h | h | h | h | h | h
  · exact Or.inl (Or.inl (Or.inl (h.symm ▸ hq)))
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr (Or.inr h))

/-- The coherent step only needs an upper bound. Keep all exponent qubits live;
    the catalyst, transient and carries occupy the same locations as in HM. -/
theorem cutCoreC_proofTq : cutCoreC_StmtTq t := by
  intro P hP σ p f hσ hf h4 h64 a flag inst hN c hc q hq
  let Lw := ofTreeShaved P t
  let RL := PhaseProductLowerer.Reference.allocateReferenceLayout Lw inst Reference.m2048
  let ctx := refContextL Lw inst Reference.m2048 c q
  let k := treeHybridRun P t σ p inst Reference.m2048
  let base := coherentLiveAtTree P t inst Reference.m2048
  let L := base ∪ regQubitSet k.lay.cat
  obtain ⟨-, cat, fresh, ht, car, -, -, mode, fit, -⟩ := sf_N2Tq t P σ p f hσ hf h4 h64 inst hN c hc
  have below : ∀ x ∈ base, x < layoutTop RL := k2_coherentLive_ltTq t P inst Reference.m2048
  have above := SF16.lk_hybrid_hBTq t P σ p inst Reference.m2048 .gadget
  have ht' : k.lay.t ∉ L := by
    intro h
    rcases Finset.mem_union.mp h with hb | hcat
    · exact (not_lt_of_ge (above _ (Or.inr (Or.inl rfl)))) (below _ hb)
    · exact ht (cat hcat)
  have car' : _root_.Disjoint (L ∪ {k.lay.t}) (regQubitSet k.lay.car) := by
    apply Finset.disjoint_left.mpr
    intro x hx hcar
    rcases Finset.mem_union.mp hx with hl | ht0
    · rcases Finset.mem_union.mp hl with hb | hcat
      · exact (not_lt_of_ge (above x (Or.inr (Or.inr (Or.inl (QubitCount.mem_regQubitSet.mp hcar))))))
          (below x hb)
      · exact Finset.disjoint_left.mp car (Finset.mem_union_left _ (cat hcat)) hcar
    · exact Finset.disjoint_left.mp car (Finset.mem_union_right _ ht0) hcar
  have card : L.card < bigMstar := by
    have hb : base.card = Reference.referenceXWidth inst + 4398 := Hybrid.AFP14T.sf_card P t inst hN
    have cap : (regQubitSet k.lay.cat).card ≤ 64 := cat_le t P σ p f hσ hf h4 h64 inst
    obtain ⟨-, -, -, hx⟩ := QubitCount.reference_widths_2048 hN
    refine lt_of_le_of_lt (Finset.card_union_le base (regQubitSet k.lay.cat)) ?_
    unfold bigMstar
    omega
  have sub : hybridBase ctx ⊆ L := (coherentSub t P inst c q hq).trans Finset.subset_union_left
  have work : 0 < ctx.work.width := sf_work_posTq t P inst Reference.m2048 c q
  intro _ _ _
  apply kW_of_LW
  unfold afCutCoreAtLK
  dsimp only
  split
  · rename_i hs
    exact PW.cutCore_LW mid_proof root_proof ct_proof P hP t Lw k f hσ mode hf fit fresh a flag ctx
      ⟨hs.1, hs.2.1, hs.2.2⟩ work L sub Finset.subset_union_right card ht' car'
  · exact sf_ofWFTq WalkFact.id

theorem flagCoreM_proofTq : flagCoreM_StmtTq t :=
  fun P hP σ p f hσ hf h4 h64 => cutCoreM_proofTq t P hP σ p f hσ hf h4 h64 {} true

theorem flagCoreC_proofTq : flagCoreC_StmtTq t :=
  fun P hP σ p f hσ hf h4 h64 => cutCoreC_proofTq t P hP σ p f hσ hf h4 h64 {} true

end Shor.AF.SF17h
