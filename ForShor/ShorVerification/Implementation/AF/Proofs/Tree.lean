import ForShor.ShorVerification.Implementation.Lowerer.AF
import ForShor.ShorVerification.Implementation.Lowerer.Facts
import ForShor.ShorVerification.Implementation.Lowerer.AngleFree
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Main
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.PrimOnly
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreeQubits
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowFootprintTree
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.OffersSemantics
import ForShor.ShorVerification.Implementation.AF.Proofs.TreeWitness
import ForShor.ShorVerification.Submission.Correct
import ForShor.ShorVerification.Implementation.AF.Proofs.Transport
import ForShor.ShorVerification.Implementation.AF.Proofs.Node
import ForShor.ShorVerification.Implementation.AF.Proofs.Lowerer

/-!
# P-AF4 skeleton: tree/forest readiness, consumer facts, 2n count

Stable name list (namespace `Shor.AFP4`), in dependency order:
* N0   tree_none, tree_noshave, tree_shave, tree_cnone, tree_cnoshave, tree_cshave
* N1   lem_treeRoot, lem_treeRoot_ctrl                       (lem:treeRoot)
* N2   tree_ready                                            (thm:treeReadyOf, uncontrolled)
* N3   tree_cready                                           (thm:treeReadyOf, controlled)
* N4   treeReady, treeReady_forest                           (thm:treeReady)
* N5   tree_shape, tree_cshape                               (helper: shape / support)
* N6   tree_erase, tree_cerase                               (helper: angle erasure)
* N7   treeFacts_footprint, treeFacts_walk, treeFacts_cwalk, treeFacts_angleFree,
       forestFacts_footprint, forestFacts_walk, forestFacts_cwalk, forestFacts_angleFree
                                                             (thm:treeFacts)
* N8   treeQubits, treeQubits_ctrl                           (thm:treeQubits)
* N9   treeCertificate                                       (cor:treeCertificate)
* N10  nv_wellFormed, nv_shaveable (in `TreeWitness.lean`)    (lem:nv)
-/

/-!
# Ancilla-free lowering through trees and forests (package P-AF4, J2a)

Promoted 2026-12-10 from `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF4/run1` (`lean/Final.lean`; CHECK 19/19,
FIDELITY faithful, reference judge 7/7 faithful). Generic declarations verbatim (namespace `Shor.AFP4`); the last section
adds the reference names of `build_scope/packages/P-AF4/_judge/Reference.lean` in `Shor.AF`. The closed lowerers
`ofTreeShaved` / `ofForestShaved` are in `Implementation/Lowerer/AFTreeClosed.lean`.
-/

namespace Shor
open Gate Operations QubitCount

namespace AFP4

/-! ## N0 equation lemmas -/

/-- N0 equation lemma: node with no table is the naive base. -/
theorem tree_none (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → ShorLoweringTree)
    (phi : Angle) (x z : ExtReg) (n : ℕ) (h : P.tableAt band = none) :
    AF.treeSignedPlanOf P (.node band arity ch) phi x z n = PhaseLoweringPlan.signedBase phi x z := by
  rw [AF.treeSignedPlanOf]; simp [h]

/-- N0 equation lemma: node whose test fails is the naive base. -/
theorem tree_noshave (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → ShorLoweringTree)
    (phi : Angle) (x z : ExtReg) (n : ℕ)
    (T : ToomCookTable) (h : P.tableAt band = some T)
    (hs : ¬ (arity = q T.k ∧ AF.shaveable T x.width z.width = true)) :
    AF.treeSignedPlanOf P (.node band arity ch) phi x z n = PhaseLoweringPlan.signedBase phi x z := by
  rw [AF.treeSignedPlanOf]; simp only [h]; rw [ite_eq_right hs]

/-- N0 equation lemma: fitting node is a shaved node. -/
theorem tree_shave (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → ShorLoweringTree)
    (phi : Angle) (x z : ExtReg) (n : ℕ)
    (T : ToomCookTable) (h : P.tableAt band = some T) (hs : arity = q T.k)
    (hsh : AF.shaveable T x.width z.width = true) :
    AF.treeSignedPlanOf P (.node band arity ch) phi x z n =
      PhaseLoweringPlan.signedBy phi x z (AF.body T phi x z)
        (AF.opsPlan P n (phaseInputSize x z)
          (fun l θ X Z _ =>
            if hl : l < arity then
              AF.treeSignedPlanOf P (ch ⟨l, hl⟩) θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n
            else PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (fun _l c θ X Z _ => PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (AF.bodyOps T phi x z)) := by
  rw [AF.treeSignedPlanOf]; simp [h, hs, hsh]

/-- N0 equation lemma (controlled twin): node with no table. -/
theorem tree_cnone (P : ShorLoweringPolicy) (ctrl : ℕ) (band arity : ℕ)
    (ch : Fin arity → ShorLoweringTree) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (h : P.tableAt band = none) :
    AF.treeCSignedPlanOf P ctrl (.node band arity ch) phi x z n =
      PhaseLoweringPlan.cSignedBase ctrl phi x z := by
  rw [AF.treeCSignedPlanOf]; simp [h]

/-- N0 equation lemma (controlled twin): node whose test fails. -/
theorem tree_cnoshave (P : ShorLoweringPolicy) (ctrl : ℕ) (band arity : ℕ)
    (ch : Fin arity → ShorLoweringTree) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (T : ToomCookTable) (h : P.tableAt band = some T)
    (hs : ¬ (arity = q T.k ∧ AF.shaveable T x.width z.width = true)) :
    AF.treeCSignedPlanOf P ctrl (.node band arity ch) phi x z n =
      PhaseLoweringPlan.cSignedBase ctrl phi x z := by
  rw [AF.treeCSignedPlanOf]; simp only [h]; rw [ite_eq_right hs]

/-- N0 equation lemma (controlled twin): fitting node is a controlled shaved node. -/
theorem tree_cshave (P : ShorLoweringPolicy) (ctrl : ℕ) (band arity : ℕ)
    (ch : Fin arity → ShorLoweringTree) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (T : ToomCookTable) (h : P.tableAt band = some T) (hs : arity = q T.k)
    (hsh : AF.shaveable T x.width z.width = true) :
    AF.treeCSignedPlanOf P ctrl (.node band arity ch) phi x z n =
      PhaseLoweringPlan.cSignedBy ctrl phi x z (AF.cBody T ctrl phi x z)
        (AF.opsPlan P n (phaseInputSize x z)
          (fun _l θ X Z _ => PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (fun l c θ X Z _ =>
            if hl : l < arity then
              AF.treeCSignedPlanOf P c (ch ⟨l, hl⟩) θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n
            else PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (AF.cBodyOps T ctrl phi x z)) := by
  rw [AF.treeCSignedPlanOf]; simp [h, hs, hsh]

/-! ## N1 lem:treeRoot -/

/-- N1 lem:treeRoot (uncontrolled): a fitting node shaves. -/
theorem lem_treeRoot (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → ShorLoweringTree)
    (phi : Angle) (x z : ExtReg) (n : ℕ)
    (T : ToomCookTable) (h : P.tableAt band = some T) (hs : arity = q T.k)
    (hsh : AF.shaveable T x.width z.width = true) :
    ∃ (n' : ℕ) (G : Gate) (c : PhaseLoweringPlan P n' G),
      AF.treeSignedPlanOf P (.node band arity ch) phi x z n =
        PhaseLoweringPlan.signedBy phi x z G c := by
  exact ⟨_, _, _, tree_shave P band arity ch phi x z n T h hs hsh⟩

/-- N1 lem:treeRoot (controlled twin helper). -/
theorem lem_treeRoot_ctrl (P : ShorLoweringPolicy) (ctrl : ℕ) (band arity : ℕ)
    (ch : Fin arity → ShorLoweringTree) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (T : ToomCookTable) (h : P.tableAt band = some T) (hs : arity = q T.k)
    (hsh : AF.shaveable T x.width z.width = true) :
    ∃ (n' : ℕ) (G : Gate) (c : PhaseLoweringPlan P n' G),
      AF.treeCSignedPlanOf P ctrl (.node band arity ch) phi x z n =
        PhaseLoweringPlan.cSignedBy ctrl phi x z G c := by
  exact ⟨_, _, _, tree_cshave P ctrl band arity ch phi x z n T h hs hsh⟩

/-! ## N2, N3 thm:treeReadyOf -/

/-- N2 thm:treeReadyOf (uncontrolled): tree readiness at every index. -/
theorem tree_ready (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) :
    ∀ (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg) (n : ℕ),
      ExtReg.OwnedDisjoint x z → ∀ ψ : qs.State,
      PhaseLoweringOffersReady qs (AF.treeSignedPlanOf P t phi x z n) ψ := by
  intro t
  induction t with
  | leaf => intro phi x z n _ ψ; rw [AF.treeSignedPlanOf]; trivial
  | bands => intro phi x z n hxz ψ; rw [AF.treeSignedPlanOf]; exact AF.signedPlanOf_ready qs P hP phi x z n _ rfl ψ hxz
  | node band arity ch ih =>
    intro phi x z n hxz ψ
    rcases hT : P.tableAt band with _ | T
    · rw [tree_none P band arity ch phi x z n hT]; trivial
    · by_cases hs : arity = q T.k ∧ AF.shaveable T x.width z.width = true
      · rw [tree_shave P band arity ch phi x z n T hT hs.1 hs.2]
        have hok := AFP3.body_opsOK T phi x z hs.2
        refine ⟨?_, ?_⟩
        · refine AFP3.n5_opsPlan_ready qs P n (phaseInputSize x z) _ _ (AF.bodyOps T phi x z) ?_ ?_ ψ
          · intro l θ X Z hm hlt ψ'
            obtain ⟨hR, hS, -, -⟩ := hok _ hm
            show PhaseLoweringOffersReady qs (if hl : l < arity then _ else _) ψ'
            split
            · exact ih _ _ _ _ _ (AFP3.ofReg_ownedDisjoint x z X Z hxz hR hS) ψ'
            · exact (by trivial)
          · intro l c θ X Z hm hlt ψ'
            trivial
        · exact AF.eval_eq_SPP_of_run qs (AF.body T phi x z) (AFP3.n4_frag_opsGate _) phi x z
            (fun s => AF.body_run T phi x z (hP.of_offers (ShorLoweringPolicy.offers_of_tableAt hT)).1 hs.2 (AFP3.activeDisjoint_of_owned x z hxz) s) ψ
      · rw [tree_noshave P band arity ch phi x z n T hT hs]; trivial

/-- N3 thm:treeReadyOf (controlled): tree readiness at every index. -/
theorem tree_cready (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) :
    ∀ (t : ShorLoweringTree) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ),
      ExtReg.OwnedDisjoint x z → ExtReg.CtrlDisjoint ctrl x z → ∀ ψ : qs.State,
      PhaseLoweringOffersReady qs (AF.treeCSignedPlanOf P ctrl t phi x z n) ψ := by
  intro t
  induction t with
  | leaf => intro ctrl phi x z n _ _ ψ; rw [AF.treeCSignedPlanOf]; trivial
  | bands => intro ctrl phi x z n hxz hc ψ; rw [AF.treeCSignedPlanOf]; exact AF.cSignedPlanOf_ready qs P hP ctrl phi x z n _ rfl ψ hxz hc
  | node band arity ch ih =>
    intro ctrl phi x z n hxz hc ψ
    rcases hT : P.tableAt band with _ | T
    · rw [tree_cnone P ctrl band arity ch phi x z n hT]; trivial
    · by_cases hs : arity = q T.k ∧ AF.shaveable T x.width z.width = true
      · rw [tree_cshave P ctrl band arity ch phi x z n T hT hs.1 hs.2]
        have hok := AFP3.cBody_opsOK T ctrl phi x z hs.2
        refine ⟨?_, ?_⟩
        · refine AFP3.n5_opsPlan_ready qs P n (phaseInputSize x z) _ _ (AF.cBodyOps T ctrl phi x z) ?_ ?_ ψ
          · intro l θ X Z hm hlt ψ'
            trivial
          · intro l c' θ X Z hm hlt ψ'
            obtain ⟨hcc, hR, hS, -, -⟩ := hok _ hm
            have hc' : c' = ctrl := by simpa using hcc.symm
            subst hc'
            show PhaseLoweringOffersReady qs (if hl : l < arity then _ else _) ψ'
            split
            · exact ih _ _ _ _ _ _ (AFP3.ofReg_ownedDisjoint x z X Z hxz hR hS) (AFP3.ofReg_ctrlDisjoint c' x z X Z hc hR hS) ψ'
            · exact (by trivial)
        · exact AF.eval_eq_CSPP_of_run qs (AF.cBody T ctrl phi x z) (AFP3.n4_frag_opsGate _) ctrl phi x z
            (fun s => AF.cBody_run T ctrl phi x z (hP.of_offers (ShorLoweringPolicy.offers_of_tableAt hT)).1 hs.2 (AFP3.activeDisjoint_of_owned x z hxz)
              (fun h' => hc.1 (List.mem_append_left _ h')) (fun h' => hc.2 (List.mem_append_left _ h')) s) ψ
      · rw [tree_cnoshave P ctrl band arity ch phi x z n T hT hs]; trivial

/-! ## N4 thm:treeReady -/

/-- N4 thm:treeReady (tree): both tree readiness statements. -/
theorem treeReady (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    AF.TreePlanReadyStmt P t ∧ AF.TreeCPlanReadyStmt P t := by
  exact ⟨fun qs _ _ _ hP phi x z ψ hws _ => tree_ready qs P hP t phi x z _ hws.owned_disjoint ψ,
    fun qs _ _ _ hP ctrl phi x z ψ hws _ =>
      tree_cready qs P hP t ctrl phi x z _ hws.owned_disjoint hws.control_disjoint ψ⟩

/-- N4 thm:treeReady (forest): both forest readiness statements. -/
theorem treeReady_forest (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree) :
    AF.ForestPlanReadyStmt P f ∧ AF.ForestCPlanReadyStmt P f := by
  exact ⟨fun qs _ _ _ hP phi x z ψ hws _ => tree_ready qs P hP (f x.width z.width) phi x z _ hws.owned_disjoint ψ,
    fun qs _ _ _ hP ctrl phi x z ψ hws _ =>
      tree_cready qs P hP (f x.width z.width) ctrl phi x z _ hws.owned_disjoint hws.control_disjoint ψ⟩

/-- N5 uncontrolled. -/
theorem tree_shape (P : ShorLoweringPolicy) :
    ∀ (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg) (n : ℕ),
      (AF.treeSignedPlanOf P t phi x z n).StepsOK ∧ (AF.treeSignedPlanOf P t phi x z n).ViaOK ∧
      (lowerGateRec (AF.treeSignedPlanOf P t phi x z n)).primOnly = true ∧
      ∀ S : Finset ℕ, regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
        (lowerGateRec (AF.treeSignedPlanOf P t phi x z n)).usedQubits ⊆ S := by
  intro t
  induction t with
  | leaf =>
    intro phi x z n; rw [AF.treeSignedPlanOf]
    exact ⟨trivial, trivial, AFP3.primOnly_naive phi x z, fun S hx hz =>
        AFP3.used_of_touchIn S _ (touchIn_naive phi hx hz)⟩
  | bands =>
    intro phi x z n; rw [AF.treeSignedPlanOf]
    have := AFP3.n7_shape P phi x z n _ rfl
    exact ⟨this.1, this.2.1, this.2.2.1, fun S hx hz => this.2.2.2 S hx hz⟩
  | node band arity ch ih =>
    intro phi x z n
    have base : ∀ (hq : AF.treeSignedPlanOf P (.node band arity ch) phi x z n = PhaseLoweringPlan.signedBase phi x z),
        (AF.treeSignedPlanOf P (.node band arity ch) phi x z n).StepsOK ∧ (AF.treeSignedPlanOf P (.node band arity ch) phi x z n).ViaOK ∧
        (lowerGateRec (AF.treeSignedPlanOf P (.node band arity ch) phi x z n)).primOnly = true ∧
        ∀ S : Finset ℕ, regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
          (lowerGateRec (AF.treeSignedPlanOf P (.node band arity ch) phi x z n)).usedQubits ⊆ S := by
      intro hq; rw [hq]
      exact ⟨trivial, trivial, AFP3.primOnly_naive phi x z, fun S hx hz =>
        AFP3.used_of_touchIn S _ (touchIn_naive phi hx hz)⟩
    rcases hT : P.tableAt band with _ | T
    · exact base (tree_none P band arity ch phi x z n hT)
    · by_cases hs : arity = q T.k ∧ AF.shaveable T x.width z.width = true
      · have hok := AFP3.body_ok T phi x z hs.2
        rw [tree_shave P band arity ch phi x z n T hT hs.1 hs.2]
        have hsup := AFP3.n4_opsGate_support x z (AF.bodyOps T phi x z) hok
        have hfrag : (∀ p ∈ (AF.body T phi x z).qubitSupport, p ∈ (Gate.SignedPhaseProd phi x z).qubitSupport) := by
          intro p hp; exact hsup p hp
        have hmain : ∀ S : Finset ℕ, regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
            AFP3.Shape S (AF.opsPlan P n (phaseInputSize x z)
              (fun l θ X Z _ =>
                if hl : l < arity then
                  AF.treeSignedPlanOf P (ch ⟨l, hl⟩) θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n
                else PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
              (fun _l c θ X Z _ => PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
              (AF.bodyOps T phi x z)) := by
          intro S hx hz
          rw [AFP3.regQubitSet_subset_iff] at hx hz
          have hops : ∀ o ∈ AF.bodyOps T phi x z, AFP3.OpInS S o :=
            fun o ho => AFP3.opInS_of_opOK S _ _ none hx hz (fun c hc => by simp at hc) o (hok o ho)
          refine AFP3.opsPlan_shape P n _ _ _ S _ hops ?_ ?_
          · intro l θ X Z hm hlt
            have hX := (AFP3.opInS_of_opOK S _ _ none hx hz (fun c hc => by simp at hc) _ (hok _ hm))
            show AFP3.Shape S (dite _ _ _)
            split
            · rename_i hl
              have := ih ⟨l, hl⟩ θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n
              exact ⟨this.1, this.2.1, this.2.2.1,
                this.2.2.2 S ((AFP3.regQubitSet_subset_iff _ _).mpr hX.1) ((AFP3.regQubitSet_subset_iff _ _).mpr hX.2)⟩
            · exact AFP3.shape_signedBase S θ _ _ ((AFP3.regQubitSet_subset_iff _ _).mpr hX.1)
                ((AFP3.regQubitSet_subset_iff _ _).mpr hX.2)
          · intro l c θ X Z hm hlt
            have hX := (AFP3.opInS_of_opOK S _ _ none hx hz (fun c hc => by simp at hc) _ (hok _ hm))
            exact AFP3.shape_cSignedBase S c θ _ _ hX.1 ((AFP3.regQubitSet_subset_iff _ _).mpr hX.2.1)
              ((AFP3.regQubitSet_subset_iff _ _).mpr hX.2.2)
        have hS0 := hmain _ Finset.subset_union_left Finset.subset_union_right
        exact ⟨hS0.1, ⟨hfrag, hS0.2.1⟩, hS0.2.2.1, fun S hx hz => (hmain S hx hz).2.2.2⟩
      · exact base (tree_noshave P band arity ch phi x z n T hT hs)

/-- N5 controlled. -/
theorem tree_cshape (P : ShorLoweringPolicy) :
    ∀ (t : ShorLoweringTree) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ),
      (AF.treeCSignedPlanOf P ctrl t phi x z n).StepsOK ∧
      (AF.treeCSignedPlanOf P ctrl t phi x z n).ViaOK ∧
      (lowerGateRec (AF.treeCSignedPlanOf P ctrl t phi x z n)).primOnly = true ∧
      ∀ S : Finset ℕ, ctrl ∈ S → regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
        (lowerGateRec (AF.treeCSignedPlanOf P ctrl t phi x z n)).usedQubits ⊆ S := by
  intro t
  induction t with
  | leaf =>
    intro ctrl phi x z n; rw [AF.treeCSignedPlanOf]
    exact ⟨trivial, trivial, AFP3.primOnly_cnaive ctrl phi x z, fun S hc hx hz =>
        AFP3.used_of_touchIn S _ (touchIn_cnaive phi hc hx hz)⟩
  | bands =>
    intro ctrl phi x z n; rw [AF.treeCSignedPlanOf]
    have := AFP3.n7_cshape P ctrl phi x z n _ rfl
    exact ⟨this.1, this.2.1, this.2.2.1, fun S hc hx hz => this.2.2.2 S hc hx hz⟩
  | node band arity ch ih =>
    intro ctrl phi x z n
    have base : ∀ (hq : AF.treeCSignedPlanOf P ctrl (.node band arity ch) phi x z n = PhaseLoweringPlan.cSignedBase ctrl phi x z),
        (AF.treeCSignedPlanOf P ctrl (.node band arity ch) phi x z n).StepsOK ∧
        (AF.treeCSignedPlanOf P ctrl (.node band arity ch) phi x z n).ViaOK ∧
        (lowerGateRec (AF.treeCSignedPlanOf P ctrl (.node band arity ch) phi x z n)).primOnly = true ∧
        ∀ S : Finset ℕ, ctrl ∈ S → regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
          (lowerGateRec (AF.treeCSignedPlanOf P ctrl (.node band arity ch) phi x z n)).usedQubits ⊆ S := by
      intro hq; rw [hq]
      exact ⟨trivial, trivial, AFP3.primOnly_cnaive ctrl phi x z, fun S hc hx hz =>
        AFP3.used_of_touchIn S _ (touchIn_cnaive phi hc hx hz)⟩
    rcases hT : P.tableAt band with _ | T
    · exact base (tree_cnone P ctrl band arity ch phi x z n hT)
    · by_cases hs : arity = q T.k ∧ AF.shaveable T x.width z.width = true
      · have hok := AFP3.cbody_ok T ctrl phi x z hs.2
        rw [tree_cshave P ctrl band arity ch phi x z n T hT hs.1 hs.2]
        have hsup := AFP3.n4_opsGate_csupport ctrl x z (AF.cBodyOps T ctrl phi x z) hok
        have hfrag : (∀ p ∈ (AF.cBody T ctrl phi x z).qubitSupport, p ∈ (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport) := by
          intro p hp; exact hsup p hp
        have hmain : ∀ S : Finset ℕ, ctrl ∈ S → regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
            AFP3.Shape S (AF.opsPlan P n (phaseInputSize x z)
              (fun _l θ X Z _ => PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
              (fun l c θ X Z _ =>
                if hl : l < arity then
                  AF.treeCSignedPlanOf P c (ch ⟨l, hl⟩) θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n
                else PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
              (AF.cBodyOps T ctrl phi x z)) := by
          intro S hc hx hz
          rw [AFP3.regQubitSet_subset_iff] at hx hz
          have hc' : ∀ c, some ctrl = some c → c ∈ S := fun c hc2 => by
            cases hc2; exact hc
          have hops : ∀ o ∈ AF.cBodyOps T ctrl phi x z, AFP3.OpInS S o :=
            fun o ho => AFP3.opInS_of_opOK S _ _ (some ctrl) hx hz hc' o (hok o ho)
          refine AFP3.opsPlan_shape P n _ _ _ S _ hops ?_ ?_
          · intro l θ X Z hm hlt
            have hX := (AFP3.opInS_of_opOK S _ _ (some ctrl) hx hz hc' _ (hok _ hm))
            exact AFP3.shape_signedBase S θ _ _ ((AFP3.regQubitSet_subset_iff _ _).mpr hX.1)
              ((AFP3.regQubitSet_subset_iff _ _).mpr hX.2)
          · intro l c θ X Z hm hlt
            have hX := (AFP3.opInS_of_opOK S _ _ (some ctrl) hx hz hc' _ (hok _ hm))
            show AFP3.Shape S (dite _ _ _)
            split
            · rename_i hl
              have := ih ⟨l, hl⟩ c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n
              exact ⟨this.1, this.2.1, this.2.2.1,
                this.2.2.2 S hX.1 ((AFP3.regQubitSet_subset_iff _ _).mpr hX.2.1)
                  ((AFP3.regQubitSet_subset_iff _ _).mpr hX.2.2)⟩
            · exact AFP3.shape_cSignedBase S c θ _ _ hX.1 ((AFP3.regQubitSet_subset_iff _ _).mpr hX.2.1)
                ((AFP3.regQubitSet_subset_iff _ _).mpr hX.2.2)
        have hS0 := hmain (insert ctrl (regQubitSet x.active ∪ regQubitSet z.active))
          (Finset.mem_insert_self _ _)
          (Finset.subset_union_left.trans (Finset.subset_insert _ _))
          (Finset.subset_union_right.trans (Finset.subset_insert _ _))
        exact ⟨hS0.1, ⟨hfrag, hS0.2.1⟩, hS0.2.2.1, fun S hc hx hz => (hmain S hc hx hz).2.2.2⟩
      · exact base (tree_cnoshave P ctrl band arity ch phi x z n T hT hs)

/-- N6 helper for thm:treeFacts angle-freeness (uncontrolled). -/
theorem tree_erase (P : ShorLoweringPolicy) :
    ∀ (t : ShorLoweringTree) (x z : ExtReg) (phi phi' : Angle) (n : ℕ),
      LowGate.eraseAngles (lowerGateRec (AF.treeSignedPlanOf P t phi x z n)) =
        LowGate.eraseAngles (lowerGateRec (AF.treeSignedPlanOf P t phi' x z n)) := by
  intro t
  induction t with
  | leaf => intro x z phi phi' n; rw [AF.treeSignedPlanOf, AF.treeSignedPlanOf]; exact AngleFree.eraseAngles_naiveSigned phi phi' x z
  | bands => intro x z phi phi' n; rw [AF.treeSignedPlanOf, AF.treeSignedPlanOf]; exact AFP3.signedPlanOf_erase P _ x z rfl phi phi' n _ rfl
  | node band arity ch ih =>
    intro x z phi phi' n
    rcases hT : P.tableAt band with _ | T
    · rw [tree_none P band arity ch phi x z n hT, tree_none P band arity ch phi' x z n hT]
      exact AngleFree.eraseAngles_naiveSigned phi phi' x z
    · by_cases hs : arity = q T.k ∧ AF.shaveable T x.width z.width = true
      · rw [tree_shave P band arity ch phi x z n T hT hs.1 hs.2, tree_shave P band arity ch phi' x z n T hT hs.1 hs.2]
        show LowGate.eraseAngles (lowerGateRec (AF.opsPlan P n (phaseInputSize x z) _ _ _)) =
          LowGate.eraseAngles (lowerGateRec (AF.opsPlan P n (phaseInputSize x z) _ _ _))
        refine AFP3.opsPlan_erase P n (phaseInputSize x z) _ _ ?_ ?_ _ _ (AFP3.bodyOps_erase T phi phi' x z)
        · intro l θ θ' X Z hlt
          show LowGate.eraseAngles (lowerGateRec (dite _ _ _)) = LowGate.eraseAngles (lowerGateRec (dite _ _ _))
          split
          · exact ih _ _ _ θ θ' n
          · exact AngleFree.eraseAngles_naiveSigned θ θ' _ _
        · intro l c θ θ' X Z hlt
          exact AngleFree.eraseAngles_naiveCSigned c θ θ' _ _
      · rw [tree_noshave P band arity ch phi x z n T hT hs, tree_noshave P band arity ch phi' x z n T hT hs]
        exact AngleFree.eraseAngles_naiveSigned phi phi' x z

/-- N6 helper for thm:treeFacts angle-freeness (controlled). -/
theorem tree_cerase (P : ShorLoweringPolicy) :
    ∀ (t : ShorLoweringTree) (ctrl : ℕ) (x z : ExtReg) (phi phi' : Angle) (n : ℕ),
      LowGate.eraseAngles (lowerGateRec (AF.treeCSignedPlanOf P ctrl t phi x z n)) =
        LowGate.eraseAngles (lowerGateRec (AF.treeCSignedPlanOf P ctrl t phi' x z n)) := by
  intro t
  induction t with
  | leaf => intro ctrl x z phi phi' n; rw [AF.treeCSignedPlanOf, AF.treeCSignedPlanOf]; exact AngleFree.eraseAngles_naiveCSigned ctrl phi phi' x z
  | bands => intro ctrl x z phi phi' n; rw [AF.treeCSignedPlanOf, AF.treeCSignedPlanOf]; exact AFP3.cSignedPlanOf_erase P _ ctrl x z rfl phi phi' n _ rfl
  | node band arity ch ih =>
    intro ctrl x z phi phi' n
    rcases hT : P.tableAt band with _ | T
    · rw [tree_cnone P ctrl band arity ch phi x z n hT, tree_cnone P ctrl band arity ch phi' x z n hT]
      exact AngleFree.eraseAngles_naiveCSigned ctrl phi phi' x z
    · by_cases hs : arity = q T.k ∧ AF.shaveable T x.width z.width = true
      · rw [tree_cshave P ctrl band arity ch phi x z n T hT hs.1 hs.2, tree_cshave P ctrl band arity ch phi' x z n T hT hs.1 hs.2]
        show LowGate.eraseAngles (lowerGateRec (AF.opsPlan P n (phaseInputSize x z) _ _ _)) =
          LowGate.eraseAngles (lowerGateRec (AF.opsPlan P n (phaseInputSize x z) _ _ _))
        refine AFP3.opsPlan_erase P n (phaseInputSize x z) _ _ ?_ ?_ _ _ (AFP3.cBodyOps_erase T ctrl phi phi' x z)
        · intro l θ θ' X Z hlt
          exact AngleFree.eraseAngles_naiveSigned θ θ' _ _
        · intro l c θ θ' X Z hlt
          show LowGate.eraseAngles (lowerGateRec (dite _ _ _)) = LowGate.eraseAngles (lowerGateRec (dite _ _ _))
          split
          · exact ih _ _ _ _ θ θ' n
          · exact AngleFree.eraseAngles_naiveCSigned c θ θ' _ _
      · rw [tree_cnoshave P ctrl band arity ch phi x z n T hT hs, tree_cnoshave P ctrl band arity ch phi' x z n T hT hs]
        exact AngleFree.eraseAngles_naiveCSigned ctrl phi phi' x z

/-- N7a thm:treeFacts footprint (tree). -/
theorem treeFacts_footprint (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (hr : AF.TreePlanReadyStmt P t) (hc : AF.TreeCPlanReadyStmt P t) :
    PhaseProductLowerer.Footprint (PhaseProductLowerer.ofTreeShavedOf P t hr hc) := by
  refine { low := ?_, clow := ?_, owned := ?_, cowned := ?_ }
  · intro phi x z _
    exact Readout.lowerGateRec_lowFootprint_of (AF.treeSignedPlan P t phi x z)
      (tree_shape P t phi x z _).1 (tree_shape P t phi x z _).2.1
  · intro ctrl phi x z _
    exact Readout.lowerGateRec_lowFootprint_of (AF.treeCSignedPlan P t ctrl phi x z)
      (tree_cshape P t ctrl phi x z _).1 (tree_cshape P t ctrl phi x z _).2.1
  · intro phi x z _
    exact Readout.lowerGateRec_ownedFoot_of (AF.treeSignedPlan P t phi x z)
      (tree_shape P t phi x z _).1 (tree_shape P t phi x z _).2.1
  · intro ctrl phi x z _
    exact Readout.lowerGateRec_ownedFoot_of (AF.treeCSignedPlan P t ctrl phi x z)
      (tree_cshape P t ctrl phi x z _).1 (tree_cshape P t ctrl phi x z _).2.1

/-- N7b thm:treeFacts PlanWalk (fun _ _ => 0) (tree). -/
theorem treeFacts_walk (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (hr : AF.TreePlanReadyStmt P t) (hc : AF.TreeCPlanReadyStmt P t) :
    PhaseProductLowerer.PlanWalk (PhaseProductLowerer.ofTreeShavedOf P t hr hc) (fun _ _ => 0) := by
  intro _ phi x z _ Ls hx hz _
  have hs := tree_shape P t phi x z (phaseInputSize x z)
  have := AFP3.walk_of_shape P.negation _ hs.2.2.1 Ls (hs.2.2.2 Ls hx hz)
  exact ⟨this.1, this.2.1, this.2.2⟩

/-- N7c thm:treeFacts CPlanWalk (fun _ _ => 0) (tree). -/
theorem treeFacts_cwalk (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (hr : AF.TreePlanReadyStmt P t) (hc : AF.TreeCPlanReadyStmt P t) :
    PhaseProductLowerer.CPlanWalk (PhaseProductLowerer.ofTreeShavedOf P t hr hc) (fun _ _ => 0) := by
  intro _ ctrl phi x z _ Ls hc' hx hz _
  have hs := tree_cshape P t ctrl phi x z (phaseInputSize x z)
  have := AFP3.walk_of_shape P.negation _ hs.2.2.1 Ls
    (hs.2.2.2 Ls hc' hx hz)
  exact ⟨this.1, this.2.1, this.2.2⟩

/-- N7d thm:treeFacts AngleFree (tree). -/
theorem treeFacts_angleFree (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (hr : AF.TreePlanReadyStmt P t) (hc : AF.TreeCPlanReadyStmt P t) :
    PhaseProductLowerer.AngleFree (PhaseProductLowerer.ofTreeShavedOf P t hr hc) := by
  refine { signed := ?_, csigned := ?_ }
  · intro φ φ' x z
    exact tree_erase P t x z φ φ' _
  · intro ctrl φ φ' x z
    exact tree_cerase P t ctrl x z φ φ' _

/-- N7e thm:treeFacts footprint (forest). -/
theorem forestFacts_footprint (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree)
    (hr : AF.ForestPlanReadyStmt P f) (hc : AF.ForestCPlanReadyStmt P f) :
    PhaseProductLowerer.Footprint (PhaseProductLowerer.ofForestShavedOf P f hr hc) := by
  refine { low := ?_, clow := ?_, owned := ?_, cowned := ?_ }
  · intro phi x z _
    exact Readout.lowerGateRec_lowFootprint_of (AF.treeSignedPlan P (f x.width z.width) phi x z)
      (tree_shape P (f x.width z.width) phi x z _).1 (tree_shape P (f x.width z.width) phi x z _).2.1
  · intro ctrl phi x z _
    exact Readout.lowerGateRec_lowFootprint_of (AF.treeCSignedPlan P (f x.width z.width) ctrl phi x z)
      (tree_cshape P (f x.width z.width) ctrl phi x z _).1 (tree_cshape P (f x.width z.width) ctrl phi x z _).2.1
  · intro phi x z _
    exact Readout.lowerGateRec_ownedFoot_of (AF.treeSignedPlan P (f x.width z.width) phi x z)
      (tree_shape P (f x.width z.width) phi x z _).1 (tree_shape P (f x.width z.width) phi x z _).2.1
  · intro ctrl phi x z _
    exact Readout.lowerGateRec_ownedFoot_of (AF.treeCSignedPlan P (f x.width z.width) ctrl phi x z)
      (tree_cshape P (f x.width z.width) ctrl phi x z _).1 (tree_cshape P (f x.width z.width) ctrl phi x z _).2.1

/-- N7f thm:treeFacts PlanWalk (fun _ _ => 0) (forest). -/
theorem forestFacts_walk (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree)
    (hr : AF.ForestPlanReadyStmt P f) (hc : AF.ForestCPlanReadyStmt P f) :
    PhaseProductLowerer.PlanWalk (PhaseProductLowerer.ofForestShavedOf P f hr hc) (fun _ _ => 0) := by
  intro _ phi x z _ Ls hx hz _
  have hs := tree_shape P (f x.width z.width) phi x z (phaseInputSize x z)
  have := AFP3.walk_of_shape P.negation _ hs.2.2.1 Ls (hs.2.2.2 Ls hx hz)
  exact ⟨this.1, this.2.1, this.2.2⟩

/-- N7g thm:treeFacts CPlanWalk (fun _ _ => 0) (forest). -/
theorem forestFacts_cwalk (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree)
    (hr : AF.ForestPlanReadyStmt P f) (hc : AF.ForestCPlanReadyStmt P f) :
    PhaseProductLowerer.CPlanWalk (PhaseProductLowerer.ofForestShavedOf P f hr hc) (fun _ _ => 0) := by
  intro _ ctrl phi x z _ Ls hc' hx hz _
  have hs := tree_cshape P (f x.width z.width) ctrl phi x z (phaseInputSize x z)
  have := AFP3.walk_of_shape P.negation _ hs.2.2.1 Ls
    (hs.2.2.2 Ls hc' hx hz)
  exact ⟨this.1, this.2.1, this.2.2⟩

/-- N7h thm:treeFacts AngleFree (forest). -/
theorem forestFacts_angleFree (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree)
    (hr : AF.ForestPlanReadyStmt P f) (hc : AF.ForestCPlanReadyStmt P f) :
    PhaseProductLowerer.AngleFree (PhaseProductLowerer.ofForestShavedOf P f hr hc) := by
  refine { signed := ?_, csigned := ?_ }
  · intro φ φ' x z
    exact tree_erase P (f x.width z.width) x z φ φ' _
  · intro ctrl φ φ' x z
    exact tree_cerase P (f x.width z.width) ctrl x z φ φ' _

/-! ## N8 thm:treeQubits -/

/-- N8a thm:treeQubits: the 2n count for `ofTreeShavedOf` (uncontrolled). -/
theorem treeQubits (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (hr : AF.TreePlanReadyStmt P t) (hc : AF.TreeCPlanReadyStmt P t)
    (φ : Angle) (x z : ExtReg) (hxz : ExtReg.OwnedDisjoint x z) :
    ((PhaseProductLowerer.ofTreeShavedOf P t hr hc).lowerSignedPhaseProd φ x z).peakQubitsFor
        P.negation (regQubitSet x.active ∪ regQubitSet z.active) = x.width + z.width := by
  have hs := tree_shape P t φ x z (phaseInputSize x z)
  have := AFP3.walk_of_shape P.negation _ hs.2.2.1 (regQubitSet x.active ∪ regQubitSet z.active)
    (hs.2.2.2 _ Finset.subset_union_left Finset.subset_union_right)
  exact this.2.1.trans (Tree.card_operands hxz)

/-- N8b thm:treeQubits: the 2n+1 count for `ofTreeShavedOf` (controlled). -/
theorem treeQubits_ctrl (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (hr : AF.TreePlanReadyStmt P t) (hc : AF.TreeCPlanReadyStmt P t)
    (ctrl : ℕ) (φ : Angle) (x z : ExtReg) (hxz : ExtReg.OwnedDisjoint x z)
    (hctrl : ExtReg.CtrlDisjoint ctrl x z) :
    ((PhaseProductLowerer.ofTreeShavedOf P t hr hc).lowerCSignedPhaseProd ctrl φ x z).peakQubitsFor
        P.negation (insert ctrl (regQubitSet x.active ∪ regQubitSet z.active)) =
      x.width + z.width + 1 := by
  have hs := tree_cshape P t ctrl φ x z (phaseInputSize x z)
  have := AFP3.walk_of_shape P.negation _ hs.2.2.1
    (insert ctrl (regQubitSet x.active ∪ regQubitSet z.active))
    (hs.2.2.2 _ (Finset.mem_insert_self _ _)
      (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      (Finset.subset_union_right.trans (Finset.subset_insert _ _)))
  have hn : ctrl ∉ regQubitSet x.active ∪ regQubitSet z.active := by
    simp only [Finset.mem_union, regQubitSet, List.mem_toFinset, not_or]
    exact ⟨fun h => hctrl.1 (List.mem_append_left _ h), fun h => hctrl.2 (List.mem_append_left _ h)⟩
  exact this.2.1.trans (by rw [Finset.card_insert_of_notMem hn, Tree.card_operands hxz])

/-! ## N9 cor:treeCertificate -/

/-- N9 cor:treeCertificate: `referenceProgramAt_success` at `ofTreeShavedOf s.policy s.tree`
with `hr hc` from `treeReady`, in the form of `tree_submission_correct`. -/
theorem treeCertificate {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] (s : ShorTreeSubmission) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      _root_.Shor.Reference.referenceSuccessProbabilityAt submissionPrecision inst.N ≤
        probability_of_success
          (qs := qs)
          (evalC := LowerGateClass.evalL (qs := qs))
          (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofTreeShavedOf s.policy s.tree
              (treeReady s.policy s.tree).1 (treeReady s.policy s.tree).2)
            s.policy_admissible submissionPrecision inst).output)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofTreeShavedOf s.policy s.tree
              (treeReady s.policy s.tree).1 (treeReady s.policy s.tree).2)
            s.policy_admissible submissionPrecision inst).output)
          (C := (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofTreeShavedOf s.policy s.tree
              (treeReady s.policy s.tree).1 (treeReady s.policy s.tree).2)
            s.policy_admissible submissionPrecision inst).circuit)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) := by
  exact PhaseProductLowerer.Reference.referenceProgramAt_success
    (PhaseProductLowerer.ofTreeShavedOf s.policy s.tree (treeReady s.policy s.tree).1 (treeReady s.policy s.tree).2) s.policy_admissible submissionPrecision

end AFP4
end Shor

/-! ## Reference-name aliases (P-AF4 `_judge/Reference.lean`) -/

namespace Shor
namespace AF

open Operations QubitCount

/-- `thm:treeReadyOf`. -/
theorem treeSignedPlanOf_ready (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree)
    (phi : Angle) (x z : ExtReg) (n : ℕ) (ψ : qs.State) (hxz : ExtReg.OwnedDisjoint x z) :
    PhaseLoweringOffersReady qs (AF.treeSignedPlanOf P t phi x z n) ψ :=
  AFP4.tree_ready qs P hP t phi x z n hxz ψ

theorem treeCSignedPlanOf_ready (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) (ctrl : ℕ) (t : ShorLoweringTree)
    (phi : Angle) (x z : ExtReg) (n : ℕ) (ψ : qs.State) (hxz : ExtReg.OwnedDisjoint x z)
    (hctrl : ExtReg.CtrlDisjoint ctrl x z) :
    PhaseLoweringOffersReady qs (AF.treeCSignedPlanOf P ctrl t phi x z n) ψ :=
  AFP4.tree_cready qs P hP t ctrl phi x z n hxz hctrl ψ

/-- `thm:treeReady`. -/
theorem treePlan_ready (P : ShorLoweringPolicy) (t : ShorLoweringTree) :
    AF.TreePlanReadyStmt P t ∧ AF.TreeCPlanReadyStmt P t :=
  AFP4.treeReady P t

theorem forestPlan_ready (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree) :
    AF.ForestPlanReadyStmt P f ∧ AF.ForestCPlanReadyStmt P f :=
  AFP4.treeReady_forest P f

/-- `thm:treeFacts` (tree). -/
theorem ofTreeShavedOf_facts (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (hr : AF.TreePlanReadyStmt P t) (hc : AF.TreeCPlanReadyStmt P t) :
    PhaseProductLowerer.Footprint (PhaseProductLowerer.ofTreeShavedOf P t hr hc) ∧
    PhaseProductLowerer.PlanWalk (PhaseProductLowerer.ofTreeShavedOf P t hr hc) (fun _ _ => 0) ∧
    PhaseProductLowerer.CPlanWalk (PhaseProductLowerer.ofTreeShavedOf P t hr hc) (fun _ _ => 0) ∧
    PhaseProductLowerer.AngleFree (PhaseProductLowerer.ofTreeShavedOf P t hr hc) :=
  ⟨AFP4.treeFacts_footprint P t hr hc, AFP4.treeFacts_walk P t hr hc, AFP4.treeFacts_cwalk P t hr hc,
    AFP4.treeFacts_angleFree P t hr hc⟩

/-- `thm:treeFacts` (forest). -/
theorem ofForestShavedOf_facts (P : ShorLoweringPolicy) (f : ℕ → ℕ → ShorLoweringTree)
    (hr : AF.ForestPlanReadyStmt P f) (hc : AF.ForestCPlanReadyStmt P f) :
    PhaseProductLowerer.Footprint (PhaseProductLowerer.ofForestShavedOf P f hr hc) ∧
    PhaseProductLowerer.PlanWalk (PhaseProductLowerer.ofForestShavedOf P f hr hc) (fun _ _ => 0) ∧
    PhaseProductLowerer.CPlanWalk (PhaseProductLowerer.ofForestShavedOf P f hr hc) (fun _ _ => 0) ∧
    PhaseProductLowerer.AngleFree (PhaseProductLowerer.ofForestShavedOf P f hr hc) :=
  ⟨AFP4.forestFacts_footprint P f hr hc, AFP4.forestFacts_walk P f hr hc, AFP4.forestFacts_cwalk P f hr hc,
    AFP4.forestFacts_angleFree P f hr hc⟩

/-- `thm:treeQubits`. -/
theorem treeSignedPhaseProductQubits (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (hr : AF.TreePlanReadyStmt P t) (hc : AF.TreeCPlanReadyStmt P t) (phi : Angle) (x z : ExtReg)
    (hxz : ExtReg.OwnedDisjoint x z) :
    ((PhaseProductLowerer.ofTreeShavedOf P t hr hc).lowerSignedPhaseProd phi x z).peakQubitsFor P.negation
        (regQubitSet x.active ∪ regQubitSet z.active) = x.width + z.width :=
  AFP4.treeQubits P t hr hc phi x z hxz

theorem treeCSignedPhaseProductQubits (P : ShorLoweringPolicy) (t : ShorLoweringTree)
    (hr : AF.TreePlanReadyStmt P t) (hc : AF.TreeCPlanReadyStmt P t) (ctrl : ℕ) (phi : Angle)
    (x z : ExtReg) (hxz : ExtReg.OwnedDisjoint x z) (hctrl : ExtReg.CtrlDisjoint ctrl x z) :
    ((PhaseProductLowerer.ofTreeShavedOf P t hr hc).lowerCSignedPhaseProd ctrl phi x z).peakQubitsFor
        P.negation (insert ctrl (regQubitSet x.active ∪ regQubitSet z.active)) = x.width + z.width + 1 :=
  AFP4.treeQubits_ctrl P t hr hc ctrl phi x z hxz hctrl

/-- `lem:treeRoot`. -/
theorem treeSignedPlanOf_node_shaved (P : ShorLoweringPolicy) (band arity : ℕ)
    (children : Fin arity → ShorLoweringTree) (T : ToomCookTable) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (hT : P.tableAt band = some T) (ha : arity = q T.k) (hsh : AF.shaveable T x.width z.width = true) :
    ∃ (n' : ℕ) (G : Gate) (c : PhaseLoweringPlan P n' G),
      AF.treeSignedPlanOf P (.node band arity children) phi x z n = PhaseLoweringPlan.signedBy phi x z G c :=
  AFP4.lem_treeRoot P band arity children phi x z n T hT ha hsh

/-- `cor:treeCertificate`: the reference certificate at the all-shave tree lowerer of a tree submission. -/
theorem tree_submission_reference_success {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] (s : ShorTreeSubmission) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      Shor.Reference.referenceSuccessProbabilityAt submissionPrecision inst.N ≤
        probability_of_success (qs := qs) (evalC := LowerGateClass.evalL (qs := qs)) (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofTreeShavedOf s.policy s.tree (treePlan_ready s.policy s.tree).1
              (treePlan_ready s.policy s.tree).2) s.policy_admissible submissionPrecision inst).output)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofTreeShavedOf s.policy s.tree (treePlan_ready s.policy s.tree).1
              (treePlan_ready s.policy s.tree).2) s.policy_admissible submissionPrecision inst).output)
          (C := (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofTreeShavedOf s.policy s.tree (treePlan_ready s.policy s.tree).1
              (treePlan_ready s.policy s.tree).2) s.policy_admissible submissionPrecision inst).circuit)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
  AFP4.treeCertificate s

end AF
end Shor
