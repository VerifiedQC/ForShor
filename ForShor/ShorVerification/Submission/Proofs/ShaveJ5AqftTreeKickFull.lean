import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreePlainEligible
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickMenu
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftTreeKickRunPeak
import ForShor.ShorVerification.Submission.Proofs.ShaveJ5AqftKickAtt
import ForShor.ShorVerification.Implementation.AF.Proofs.KickTreeJ5

/-!
# The tree J5 + driver + kick forms, coherent: the whole run, exponent IQFT included (lane B, build 20)

This is the tree twin of `ShaveJ5AqftKickFull`. D1tree's `j5AqftTreeK_coherent` (and D4tree's `TreePilot.Board.coherent`)
bounds the multiplier chain only; this module adds the preparation and the kicked exponent IQFT.

* `iqft_attT`: on a state clean on the core set, the tree's kicked exponent IQFT
  (`lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier RL) (IQFT RL.x)`) transports the exact `IQFT RL.x` under the
  catalyst within its own rounding ledger `sf_budgetTq`. This is lane Q's `sf_iqft_xTq` with `sf_qk_mainTq`, plus the
  printed IQFT's correctness on the clean exponent reserve (`sf_hopTq`).
* `TreePilot.Board.coherent_full`: the whole `coherentCircuit` from the catalyst-attached all-zero ket, against the
  catalyst-attached `orderFindingIdeal`, within the chain's ledger plus the IQFT's ledger.
* `TreePilot.coherentK_full`: the same for D4tree's `j5AqftTreeCoherentK`, every policy and tree, every 2048-bit
  instance.

No hypothesis is added beyond the chain's and `4 ≤ W ≤ 64`, and no charge beyond the two ledgers. This is a
state-distance bound, not a numerical budget or a success probability.
-/

namespace Hybrid.J5Aqft.KickCert

open Shor Shor.Readout ArithmeticAQFT ArithmeticAQFT.Submission Shor.QubitCount
open Shor.AF.KickForm Shor.AF.KickLower Shor.AF.KickBoards Shor.AF.KickCert Shor.AF.SF16
open PhaseProductLowerer

/-- **The tree's kicked exponent IQFT under the catalyst.** On a state clean on the core set, it is within its own
rounding ledger of the exact `IQFT RL.x`. -/
theorem iqft_attT (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible) (σ : KScopes) (p : KParams)
    (hs : ScopesOK σ p) (RL : Shor.Reference.ReferenceShorLayout)
    (hlay : OrderFindingSpaceLayout RL.x RL.data RL.work RL.scratch RL.flag)
    (hW : sf_widthsOK RL) (hsent : layoutTop RL < sentinel)
    (hq : (ofTreeShaved P t).GateWorkspaceOK (IQFT RL.x)) (v : Model.State)
    (hv : AFP12.sf_Cl Model.qs (coreT σ p RL) v) :
    ‖LowerGateClass.evalL (qs := Model.qs)
        (lowerGateK P t (ofTreeShaved P t) (j5Run σ p RL) 1 (j5Classifier RL) (IQFT RL.x) hq)
        (att (j5Run σ p RL) v) - att (j5Run σ p RL) (Model.qs.eval (IQFT RL.x) v)‖ ≤
      sf_budgetTq P t (j5Run σ p RL) 1 (j5Classifier RL) (IQFT RL.x) hq * ‖v‖ := by
  have hcc : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits ++ (j5Run σ p RL).lay.car.qubits, layoutTop RL ≤ q :=
    (sf_runLayout_ge σ p _ _).1
  have htI : layoutTop RL ≤ (j5Run σ p RL).lay.tIdle := (sf_runLayout_ge σ p _ _).2
  have hdX := sf_disjX σ p RL hlay hcc htI
  have hsq : ∀ q ∈ (Gate.QFT RL.x).qubitSupport, q < layoutTop RL := fun q h => sf_layoutTop_gt RL q (Or.inl h)
  have hK := sf_iqft_xTq t (qs := Model.qs) sf_qk_mainTq P hP σ p hs RL hlay hW hsent hsq hq
  have pq : AFP12.sf_Pres Model.qs ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay)
      (Gate.QFT RL.x) :=
    AFP12.sf_pres_of_write trivial (Set.disjoint_left.2 fun q hqA hq' => hdX q hq' hqA)
  have hq' : (ofTreeShaved P t).GateWorkspaceOK (Gate.adj (Gate.QFT RL.x)) := hq
  have tr : AFP12.sf_Tr Model.qs (ofTreeShaved P t)
      ((sf_S0 RL (j5Run σ p RL).lay ∪ sf_Shost RL) ∪ sf16r2_catSet (j5Run σ p RL).lay) (Gate.adj (Gate.QFT RL.x))
      (AF.fullBoardAF 1 (Gate.adj (Gate.QFT RL.x))) hq'
      (AF.fullBoardAF_wsOK (ofTreeShaved P t) rfl 1 _ hq') :=
    AFP12T.sf_Tr_fba_fix (G := Gate.adj (Gate.QFT RL.x)) rfl hq'
  have hc : (ofTreeShaved P t).GateWorkspaceCleanState Model.qs (Gate.adj (Gate.QFT RL.x)) hq' v := by
    show QFTWorkspaceCleanState Model.qs ((ofTreeShaved P t).qftXWork RL.x) ((ofTreeShaved P t).qftZWork RL.x)
      (Model.qs.eval (Gate.adj (Gate.QFT RL.x)) v)
    have hcl := AFP12.sf_pres_cl (AFP12.sf_pres_adj pq) hv
    refine AFP12.sf_cl_mono (qs := Model.qs) (fun b hb => ?_) hcl
    have hz : ∀ R : Reg, (∀ q ∈ R.qubits, q ∈ RL.x.reserve.qubits) → FreshZero R b :=
      fun R hR => sf_freshZero_of_bits R (fun q hq'' => hb q (Or.inl (Or.inl (Or.inr (hR q hq'')))))
    exact ⟨hz _ (fun _ h => List.mem_of_mem_take h),
      hz _ (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))⟩
  obtain ⟨e, -, -⟩ := sf_hopTq t hP subset_rfl tr (AFP12.sf_pres_adj pq) hv hc
  have e' : LowerGateClass.evalL (qs := Model.qs) (sf_printedTq t P (IQFT RL.x) hq) v =
      Model.qs.eval (IQFT RL.x) v := e
  have hfoot : ∀ q ∈ (j5Run σ p RL).lay.cat.qubits, q ∉ (IQFT RL.x).qubitSupport := fun q hq'' h => by
    have := hsq q h
    have := hcc q (List.mem_append_left _ hq'')
    omega
  have hcomm := sf16r2_printed_commTq t (qs := Model.qs) P (j5Run σ p RL) (IQFT RL.x) hq hfoot v
  have hb := hK v hv hc
  rw [hcomm, e'] at hb
  exact hb

namespace TreePilot

variable {P : ShorLoweringPolicy} {t : ShorLoweringTree} {inst : ShorOrderFindingInstance} {m : ℕ}
  (b : Board P t inst m)

namespace Board

variable (σ : KScopes) (p : KParams) (ch : Role → FourierChoice)

private theorem cat_top (q : ℕ) (hq : q ∈ (j5Run σ p b.rl).lay.cat.qubits) : layoutTop b.rl ≤ q :=
  (sf_runLayout_ge σ p _ _).1 q (List.mem_append_left _ hq)

theorem prepare_att :
    LowerGateClass.evalL (qs := Model.qs) (initY1Low b.rl.data.active)
        (LowerGateClass.evalL (qs := Model.qs) (hRegLow b.rl.x.active) (att (j5Run σ p b.rl) zeroKet)) =
      att (j5Run σ p b.rl) (prepared b) := by
  have hH : ∀ q ∈ (j5Run σ p b.rl).lay.cat.qubits, q ∉ Frame.gfoot (H_reg b.rl.x.active) := fun q hq h => by
    have := sf_layoutTop_gt b.rl q (Or.inl (List.mem_append_left _ (gfoot_Hreg _ q h)))
    have := b.cat_top σ p q hq
    omega
  have hI : ∀ q ∈ (j5Run σ p b.rl).lay.cat.qubits, q ∉ Frame.gfoot (initY1 b.rl.data.active) := fun q hq h => by
    have := sf_layoutTop_gt b.rl q (Or.inr (Or.inl (List.mem_append_left _ (gfoot_initY1 _ q h))))
    have := b.cat_top σ p q hq
    omega
  simp only [prepared, evalL_hRegLow, evalL_initY1Low]
  change Model.evalG _ (Model.evalG _ (att _ zeroKet)) = att _ (Model.evalG _ (Model.evalG _ zeroKet))
  rw [evalG_att' _ _ hH, evalG_att' _ _ hI]

theorem steps_att (ψ : Model.State) :
    evalHighCLM (highSteps b.ideal 0 b.rl.x.active.qubits) (att (j5Run σ p b.rl) ψ) =
      att (j5Run σ p b.rl) (evalHighCLM (highSteps b.ideal 0 b.rl.x.active.qubits) ψ) := by
  have h : ∀ q ∈ (j5Run σ p b.rl).lay.cat.qubits, q ∉ Frame.gfoot (highSteps b.ideal 0 b.rl.x.active.qubits) :=
    fun q hq hf => by
      have hlt : q < layoutTop b.rl := by
        rcases gfoot_highSteps b.rl.data.active inst.a inst.N _ 0 q hf with h | h
        · exact sf_layoutTop_gt b.rl q (Or.inl (List.mem_append_left _ h))
        · exact sf_layoutTop_gt b.rl q (Or.inr (Or.inl (List.mem_append_left _ h)))
      have := b.cat_top σ p q hq
      omega
  exact evalG_att' _ _ h ψ

/-- **The whole coherent tree J5 + driver + kick run** on the board, from the catalyst-attached all-zero ket, against
the catalyst-attached ideal circuit `orderFindingIdeal`: within the chain's ledger (per core `kickEpsT +
coreQFTBudget + stepErr 1600 η`) plus the kicked exponent IQFT's ledger (`sf_budgetTq`). -/
theorem coherent_full (hp : P.Admissible) (hs : ScopesOK σ p) (hc : ∀ r, (ch r).ParameterOK)
    (hq : (ofTreeShaved P t).GateWorkspaceOK (IQFT b.rl.x)) :
    ‖LowerGateClass.evalL (qs := Model.qs)
        (coherentCircuit b.rl.x.active b.rl.data.active (b.gate σ p ch)
          (lowerGateK P t (ofTreeShaved P t) (j5Run σ p b.rl) 1 (j5Classifier b.rl) (IQFT b.rl.x) hq))
        (att (j5Run σ p b.rl) zeroKet) -
      att (j5Run σ p b.rl) (Model.qs.eval (orderFindingIdeal Model.qs inst.a inst.N b.rl.x b.rl.data) zeroKet)‖ ≤
      (∑ i ∈ Finset.range b.rl.x.active.qubits.length,
          b.error σ p ch (0 + i) (b.rl.x.active.qubits.getD i 0)) +
        sf_budgetTq P t (j5Run σ p b.rl) 1 (j5Classifier b.rl) (IQFT b.rl.x) hq := by
  set k := j5Run σ p b.rl with hk
  set xs := b.rl.x.active.qubits with hxs
  set Q := lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier b.rl) (IQFT b.rl.x) hq with hQdef
  set ψ := prepared b with hψdef
  set v := evalHighCLM (highSteps b.ideal 0 xs) ψ with hvdef
  have hψ : ψ ∈ b.span := prepared_mem b
  have hn : ‖ψ‖ = 1 := by
    rw [hψdef, prepared, ← evalLowCLM_apply, evalLow_norm, ← evalLowCLM_apply, evalLow_norm]
    exact ket_norm_one Model.qs _
  have hi (i : Fin xs.length) : (b.cfg (0 + i.val) (xs.get i)).idealGate = b.ideal (0 + i.val) (xs.get i) := by
    change b.ideal (0 + i.val) (b.control (xs.get i)) = _
    rw [b.control_eq (List.get_mem _ _)]
  have hv : v ∈ b.span := highSteps_mem b.span b.ideal xs 0 (fun i φ hφ => by
    rw [← hi i]; exact b.invariant _ _ φ hφ) ψ hψ
  have hvn : ‖v‖ = 1 := by rw [hvdef, evalHigh_norm, hn]
  have hchain : ‖evalLowCLM (lowSteps (b.gate σ p ch) 0 xs) (att k ψ) - evalHighCLM (highSteps b.ideal 0 xs) (att k ψ)‖ ≤
      (∑ i ∈ Finset.range xs.length, b.error σ p ch (0 + i) (xs.getD i 0)) * ‖ψ‖ :=
    b.coherent σ p ch hp hs hc ψ hψ
  have hcomm : evalHighCLM (highSteps b.ideal 0 xs) (att k ψ) = att k v := b.steps_att σ p ψ
  rw [hn, mul_one, hcomm] at hchain
  have hQ : ‖LowerGateClass.evalL (qs := Model.qs) Q (att k v) - att k (Model.qs.eval (IQFT b.rl.x) v)‖ ≤
      sf_budgetTq P t k 1 (j5Classifier b.rl) (IQFT b.rl.x) hq * ‖v‖ :=
    iqft_attT P t hp σ p hs b.rl b.space b.widths b.sent hq v (b.span_clean σ p v hv)
  rw [hvn, mul_one] at hQ
  have hprep : LowerGateClass.evalL (qs := Model.qs) (initY1Low b.rl.data.active)
      (LowerGateClass.evalL (qs := Model.qs) (hRegLow b.rl.x.active) (att k zeroKet)) = att k ψ := b.prepare_att σ p
  have hlow : LowerGateClass.evalL (qs := Model.qs) (coherentCircuit b.rl.x.active b.rl.data.active (b.gate σ p ch) Q)
      (att k zeroKet) = LowerGateClass.evalL (qs := Model.qs) Q
        (evalLowCLM (lowSteps (b.gate σ p ch) 0 xs) (att k ψ)) := by
    rw [coherentCircuit, LowerGateClass.evalL_seq (qs := Model.qs), LowerGateClass.evalL_seq (qs := Model.qs),
      LowerGateClass.evalL_seq (qs := Model.qs), hprep]
    rfl
  have hmod : modExpIdeal' Model.qs inst.a inst.N b.rl.x.active b.rl.data.active = highSteps b.ideal 0 xs :=
    highSteps_ideal Model.qs inst.a inst.N b.rl.data.active 0 xs
  have hp' : Model.qs.eval (initY1 b.rl.data.active) (Model.qs.eval (H_reg b.rl.x.active) zeroKet) = ψ := by
    rw [hψdef, prepared, evalL_hRegLow, evalL_initY1Low]
  have hhigh : Model.qs.eval (orderFindingIdeal Model.qs inst.a inst.N b.rl.x b.rl.data) zeroKet =
      Model.qs.eval (IQFT b.rl.x) v := by
    rw [orderFindingIdeal_eval, hmod, hp']
    rfl
  rw [hlow, hhigh]
  have hiso : ∀ u w : Model.State,
      ‖LowerGateClass.evalL (qs := Model.qs) Q u - LowerGateClass.evalL (qs := Model.qs) Q w‖ = ‖u - w‖ := by
    intro u w
    rw [← evalLowCLM_apply, ← evalLowCLM_apply, ← map_sub, evalLow_norm]
  calc _ ≤ ‖LowerGateClass.evalL (qs := Model.qs) Q (evalLowCLM (lowSteps (b.gate σ p ch) 0 xs) (att k ψ)) -
          LowerGateClass.evalL (qs := Model.qs) Q (att k v)‖ +
        ‖LowerGateClass.evalL (qs := Model.qs) Q (att k v) - att k (Model.qs.eval (IQFT b.rl.x) v)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
        rw [hiso]
        exact add_le_add hchain hQ

end Board

local notation "lvl" => Shor.Reference.m2048

private theorem core_eqT {P : ShorLoweringPolicy} {t : ShorLoweringTree} {k : KRun} {cls : Classifier}
    {ch : Role → FourierChoice} {x y : ArithmeticContext} {hx : (ofTreeShaved P t).GateWorkspaceOK x.coreGate}
    {hy : (ofTreeShaved P t).GateWorkspaceOK y.coreGate} (h : x = y) :
    j5AqftTreeCoreRK P t k cls ch x hx = j5AqftTreeCoreRK P t k cls ch y hy := by
  subst y
  rfl

private theorem steps_eqT {A B : ℕ → ℕ → LowGate} (xs : List ℕ) (e : ℕ)
    (h : ∀ i q, q ∈ xs → A i q = B i q) : lowSteps A e xs = lowSteps B e xs := by
  induction xs generalizing e with
  | nil => rfl
  | cons q qs ih =>
    rw [lowSteps_cons, lowSteps_cons, h e q List.mem_cons_self,
      ih (e + 1) (fun i c hc => h i c (List.mem_cons_of_mem _ hc))]

/-- **D4tree's coherent circuit `j5AqftTreeCoherentK`, whole**, on the AF reference layout of every 2048-bit
instance, every policy and tree, every scope map, every parameter-valid driver and every gradient with
`4 ≤ W ≤ 64`: from the catalyst-attached all-zero ket, within the chain's ledger plus the kicked exponent IQFT's
ledger of the catalyst-attached `orderFindingIdeal`. -/
theorem coherentK_full (P : ShorLoweringPolicy) (t : ShorLoweringTree) (hP : P.Admissible)
    (inst : ShorOrderFindingInstance) (hN : Is2048Bit inst.N) (σ : KScopes) (p : KParams)
    (ch : Role → FourierChoice) (hs : ScopesOK σ p) (hc : ∀ r, (ch r).ParameterOK) :
    let b := coBoard P t hP inst lvl (size2048 inst hN)
    let k := j5Run σ p b.rl
    ‖LowerGateClass.evalL (qs := Model.qs)
        (j5AqftTreeCoherentK P t σ p ch inst lvl (TreeMenu.iqft_workspace P t hP inst hN)
          (TreeMenu.co_workspace P t hP inst hN))
        (att k zeroKet) -
      att k (Model.qs.eval (orderFindingIdeal Model.qs inst.a inst.N b.rl.x b.rl.data) zeroKet)‖ ≤
      (∑ i ∈ Finset.range b.rl.x.active.qubits.length,
          b.error σ p ch (0 + i) (b.rl.x.active.qubits.getD i 0)) +
        sf_budgetTq P t k 1 (j5Classifier b.rl) (IQFT b.rl.x) (TreeMenu.iqft_workspace P t hP inst hN) := by
  intro b k
  have hsteps : lowSteps (b.gate σ p ch) 0 b.rl.x.active.qubits =
      lowSteps (TreeKickWalk.coStep P t σ p inst lvl ch (TreeMenu.co_workspace P t hP inst hN)) 0
        b.rl.x.active.qubits := by
    apply steps_eqT
    intro e q hq
    have hq' : q ∈ (TreeKickWalk.coLayout P t inst lvl).x.active.qubits := hq
    simp only [TreeKickWalk.coStep, dite_eq_left hq']
    exact core_eqT (TreeMenu.co_context P t hP inst hN e q hq')
  have e : j5AqftTreeCoherentK P t σ p ch inst lvl (TreeMenu.iqft_workspace P t hP inst hN)
        (TreeMenu.co_workspace P t hP inst hN) =
      coherentCircuit b.rl.x.active b.rl.data.active (b.gate σ p ch)
        (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier b.rl) (IQFT b.rl.x)
          (TreeMenu.iqft_workspace P t hP inst hN)) :=
    congrArg (fun chain => LowGate.seq (hRegLow b.rl.x.active) (.seq (initY1Low b.rl.data.active)
      (.seq chain (lowerGateK P t (ofTreeShaved P t) k 1 (j5Classifier b.rl) (IQFT b.rl.x)
        (TreeMenu.iqft_workspace P t hP inst hN))))) hsteps.symm
  rw [e]
  exact b.coherent_full σ p ch hP hs hc _

end TreePilot

end Hybrid.J5Aqft.KickCert
