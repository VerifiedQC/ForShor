import ForShor.ShorVerification.Implementation.AF.Proofs.KickJ5Final
import ForShor.ShorVerification.Implementation.AF.Proofs.KickDiag

/-!
# The kicked QFT plan transport `KTrA_qft` (package P-AF16q, promoted; `sf_runs/P-AF16q/run1`, 1/1)

`SF16.sf_qk_main : sf16r2_KTrA_qft_Stmt`, verbatim; on the way, `sf_twiddle_leaf_error_noT` (a transient-free twiddle
leaf). Run declarations verbatim; no `sorry`.
-/

namespace Shor.AF.SF16

open KickForm KickLower KickBoards KickCert PhaseProductLowerer IR.HRSHybrid.ShaveKick Hybrid IR.HRSHybrid

/-- Side conditions of a grown twiddle leaf `(X, Z)` inside the QFT of `r`: owned qubits and reserves inside those of `r`,
disjoint, widths below `bigMstar`. -/
def sf_qk_LeafSide (r X Z : ExtReg) : Prop :=
  ExtReg.OwnedDisjoint X Z ∧
  (∀ q, q ∈ X.ownedQubits ∨ q ∈ Z.ownedQubits → q ∈ r.ownedQubits) ∧
  (∀ q ∈ X.reserve.qubits ++ Z.reserve.qubits, q ∈ r.reserve.qubits) ∧
  X.width < bigMstar ∧ Z.width < bigMstar

/-! ### N1, N2, N3, N4: plan bookkeeping -/

/-- N1a. A signed phase product plan is lowered by `hS`. -/
theorem sf_qk_N1a {P : ShorLoweringPolicy} {n : ℕ} (phi : Angle) (x z : ExtReg)
    (hS : Angle → ExtReg → ExtReg → LowGate) (hC : ℕ → Angle → ExtReg → ExtReg → LowGate)
    (pl : PhaseLoweringPlan P n (Gate.SignedPhaseProd phi x z)) :
    lowerGateRecK hS hC pl = hS phi x z := by
  cases pl <;> rfl

/-- N1b. The QFT's middle `phaseProdUsingPlan`, lowered through `hS`, acts as `hS` on the grown operands. -/
theorem sf_qk_N1b {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) (phi : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z)
    (hS : Angle → ExtReg → ExtReg → LowGate) (hC : ℕ → Angle → ExtReg → ExtReg → LowGate) (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) (lowerGateRecK hS hC (L.phaseProdUsingPlan phi ws)) ψ =
      LowerGateClass.evalL (qs := qs) (hS phi (ws.xExt.grow 1) (ws.zExt.grow 1)) ψ := by
  unfold PhaseProductLowerer.phaseProdUsingPlan
  simp only [lowerGateRecK, lowerGateRec, sf_qk_N1a, LowerGateClass.evalL_seq,
    LowerGateClass.evalL_zeroExtend_id, LowerGateClass.evalL_zeroDealloc_id]

/-- N2a. Ledger of a trivial plan is `0`. -/
theorem sf_qk_N2a (L : PhaseProductLowerer) (hSl : Angle → ExtReg → ExtReg → LowGate)
    (hCl : ℕ → Angle → ExtReg → ExtReg → LowGate) (r' xW zW : Reg) (h : L.QFTWorkspaceOK r' xW zW)
    (hs : regSize r' ≤ 1) :
    ledgerUnits (lowerQFTPlanK hSl hCl (L.qftPlan r' xW zW h)) = 0 := by
  have hzero : regSize r' = 0 ∨ regSize r' = 1 := by omega
  rcases hzero with hz | hz
  · have hpl : lowerQFTPlanK hSl hCl (L.qftPlan r' xW zW h) = LowGate.id := by
      rw [PhaseProductLowerer.qftPlan]; simp only [hz, ↓reduceDIte]; rfl
    rw [hpl]; rfl
  · have hpl : lowerQFTPlanK hSl hCl (L.qftPlan r' xW zW h) = LowGate.H (r'.lowQubit (by omega)) := by
      rw [PhaseProductLowerer.qftPlan]; simp only [hz, ↓reduceDIte]; rfl
    rw [hpl]; rfl

/-- N2b. Ledger of a split plan: right + leaf + left. -/
theorem sf_qk_N2b (L : PhaseProductLowerer) (hSl : Angle → ExtReg → ExtReg → LowGate)
    (hCl : ℕ → Angle → ExtReg → ExtReg → LowGate) (r' xW zW : Reg) (h : L.QFTWorkspaceOK r' xW zW)
    (hl : 2 ≤ regSize r') :
    ledgerUnits (lowerQFTPlanK hSl hCl (L.qftPlan r' xW zW h)) =
      ledgerUnits (lowerQFTPlanK hSl hCl (L.qftPlan (rightReg r') xW zW (h.right hl))) +
      ledgerUnits (hSl (qftPhi (regSize r')) ((h.phaseWorkspace hl).xExt.grow 1) ((h.phaseWorkspace hl).zExt.grow 1)) +
      ledgerUnits (lowerQFTPlanK hSl hCl (L.qftPlan (leftReg r') xW zW (h.left hl))) := by
  have hzero : ¬ regSize r' = 0 := by omega
  have hone : ¬ regSize r' = 1 := by omega
  have hpl : lowerQFTPlanK hSl hCl (L.qftPlan r' xW zW h)
      = (lowerQFTPlanK hSl hCl (L.qftPlan (rightReg r') xW zW (h.right hl)) ;;
          lowerGateRecK hSl hCl (L.phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hl)) ;;
          lowerQFTPlanK hSl hCl (L.qftPlan (leftReg r') xW zW (h.left hl)) ;;
          LowGate.RadixReverse r' (regSize r' / 2)) := by
    rw [PhaseProductLowerer.qftPlan]; simp only [hzero, hone, ↓reduceDIte]; rfl
  rw [hpl]
  have hph : ledgerUnits (lowerGateRecK hSl hCl (L.phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hl))) =
      ledgerUnits (hSl (qftPhi (regSize r')) ((h.phaseWorkspace hl).xExt.grow 1) ((h.phaseWorkspace hl).zExt.grow 1)) := by
    unfold PhaseProductLowerer.phaseProdUsingPlan
    simp only [lowerGateRecK, lowerGateRec, sf_qk_N1a, ledgerUnits]
    simp
  simp only [ledgerUnits, hph]
  ring

/-- N2c. `epsOf` is additive. -/
theorem sf_qk_N2c (p : KParams) (a b : ℚ) : epsOf p (a + b) = epsOf p a + epsOf p b := by
  unfold epsOf; push_cast; ring

/-- N2d. `epsOf` at `0`. -/
theorem sf_qk_N2d (p : KParams) : epsOf p 0 = 0 := by
  unfold epsOf; simp

/-- N3. The grown twiddle operands of a split node satisfy the leaf side conditions. -/
theorem sf_qk_N3 (L : PhaseProductLowerer) (r : ExtReg) (r' xW zW : Reg) (h : L.QFTWorkspaceOK r' xW zW)
    (hl : 2 ≤ regSize r') (hsz : regSize r' ≤ regSize r.active) (hSize : regSize r.active < bigMstar)
    (hr' : ∀ q ∈ r'.qubits, q ∈ r.active.qubits) (hW : ∀ q ∈ xW.qubits ++ zW.qubits, q ∈ r.reserve.qubits) :
    sf_qk_LeafSide r ((h.phaseWorkspace hl).xExt.grow 1) ((h.phaseWorkspace hl).zExt.grow 1) := by
  have hxz : ∀ (ws : Gate.PhaseProdWorkspace (leftReg r') (rightReg r')),
      ws.xReserve = xW → ws.zReserve = zW →
      sf_qk_LeafSide r (ws.xExt.grow 1) (ws.zExt.grow 1) := by
    intro ws hx hz
    have hown : ∀ (e : ExtReg) (n : ℕ), (e.grow n).ownedQubits = e.ownedQubits := by
      intro e n
      simp [ExtReg.ownedQubits, ExtReg.grow, Reg.append, ExtReg.newBits,
        ExtReg.remainingReserve, Reg.take, Reg.drop, List.append_assoc]
    have hleft : ∀ q ∈ (leftReg r').qubits, q ∈ r.active.qubits := by
      intro q hq
      apply hr' q
      simp only [leftReg, splitLeft, Reg.take] at hq
      exact List.mem_of_mem_take hq
    have hright : ∀ q ∈ (rightReg r').qubits, q ∈ r.active.qubits := by
      intro q hq
      apply hr' q
      simp only [rightReg, splitRight, Reg.drop] at hq
      exact List.mem_of_mem_drop hq
    have hwid : ∀ (e : ExtReg), e.CanGrow 1 → (e.grow 1).width = e.width + 1 := by
      intro e hcap
      simp [ExtReg.width, ExtReg.grow, Reg.append, ExtReg.newBits, Reg.take, regSize, Reg.width,
        ExtReg.CanGrow, ExtReg.capacity] at hcap ⊢
      omega
    refine ⟨ws.ownedDisjoint_grow, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rw [hown, hown] at hq
      unfold ExtReg.ownedQubits
      rcases hq with hq | hq
      · change q ∈ (leftReg r').qubits ++ ws.xReserve.qubits at hq
        rw [hx] at hq
        rcases List.mem_append.mp hq with hq | hq
        · exact List.mem_append_left _ (hleft q hq)
        · exact List.mem_append_right _ (hW q (List.mem_append_left _ hq))
      · change q ∈ (rightReg r').qubits ++ ws.zReserve.qubits at hq
        rw [hz] at hq
        rcases List.mem_append.mp hq with hq | hq
        · exact List.mem_append_left _ (hright q hq)
        · exact List.mem_append_right _ (hW q (List.mem_append_right _ hq))
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · have : q ∈ ws.xReserve.qubits := by
          change q ∈ (List.drop 1 ws.xReserve.qubits) at hq
          exact List.mem_of_mem_drop hq
        rw [hx] at this
        exact hW q (List.mem_append_left _ this)
      · have : q ∈ ws.zReserve.qubits := by
          change q ∈ (List.drop 1 ws.zReserve.qubits) at hq
          exact List.mem_of_mem_drop hq
        rw [hz] at this
        exact hW q (List.mem_append_right _ this)
    · rw [hwid _ ws.xExt_canGrow]
      change regSize (leftReg r') + 1 < bigMstar
      rw [regSize_leftReg]
      omega
    · rw [hwid _ ws.zExt_canGrow]
      change regSize (rightReg r') + 1 < bigMstar
      have := regSize_rightReg r'
      omega
  exact hxz _ rfl rfl

section N4

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]

/-- N4a. Cleanliness of the workspace after the right QFT and after the middle product (printed states). -/
theorem sf_qk_N4a (P : ShorLoweringPolicy) (_hP : P.Admissible) (r' xW zW : Reg)
    (h : (ofPolicyShaved P).QFTWorkspaceOK r' xW zW) (hl : 2 ≤ regSize r') (w : qs.State)
    (hc : QFTWorkspaceCleanState qs xW zW w) :
    QFTWorkspaceCleanState qs xW zW
      (LowerGateClass.evalL (qs := qs)
        (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl))) w) ∧
    QFTWorkspaceCleanState qs xW zW
      (LowerGateClass.evalL (qs := qs)
        (lowerGateRec ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hl)))
        (LowerGateClass.evalL (qs := qs)
          (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl))) w)) := by
  have hphaseStatic : (ofPolicyShaved P).WorkspaceOK ((h.phaseWorkspace hl).xExt.grow 1)
      ((h.phaseWorkspace hl).zExt.grow 1) := by
    exact h.signedWorkspaceOKOf hl
  have hright := qftPlan_ready_and_clean_explicit qs (ofPolicyShaved P) _hP (rightReg r') xW zW w
    (h.right hl) hc
  have hphase := phaseProdUsingPlan_ready_and_clean qs (ofPolicyShaved P) _hP (qftPhi (regSize r'))
    (h.phaseWorkspace hl) rfl rfl
    (LowerGateClass.evalL (qs := qs)
      (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl))) w)
    hphaseStatic hright.2
  have heval1 : LowerGateClass.evalL (qs := qs)
        (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl))) w =
      qs.eval (Gate.QFT (ExtReg.ofReg (rightReg r'))) w :=
    evalL_lowerQFTPlan_offers (qs := qs) _hP
      (plan := (ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl)) (ψ := w) hright.1
  have heval2 := evalL_lowerGateRec_correct_offers qs _hP
    ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hl))
    (LowerGateClass.evalL (qs := qs)
      (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl))) w) hphase.1
  exact ⟨hright.2, hphase.2⟩

/-- N4b. The printed right QFT and the middle product are the ideal gates. -/
theorem sf_qk_N4b (P : ShorLoweringPolicy) (_hP : P.Admissible) (r' xW zW : Reg)
    (h : (ofPolicyShaved P).QFTWorkspaceOK r' xW zW) (hl : 2 ≤ regSize r') (w : qs.State)
    (hc : QFTWorkspaceCleanState qs xW zW w) :
    LowerGateClass.evalL (qs := qs)
        (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl))) w =
      qs.eval (Gate.QFT (ExtReg.ofReg (rightReg r'))) w ∧
    LowerGateClass.evalL (qs := qs)
        (lowerGateRec ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hl)))
        (qs.eval (Gate.QFT (ExtReg.ofReg (rightReg r'))) w) =
      qs.eval (Gate.PhaseProdUsing (qftPhi (regSize r')) (leftReg r') (rightReg r') (h.phaseWorkspace hl))
        (qs.eval (Gate.QFT (ExtReg.ofReg (rightReg r'))) w) := by
  have hphaseStatic : (ofPolicyShaved P).WorkspaceOK ((h.phaseWorkspace hl).xExt.grow 1)
      ((h.phaseWorkspace hl).zExt.grow 1) := by
    exact h.signedWorkspaceOKOf hl
  have hright := qftPlan_ready_and_clean_explicit qs (ofPolicyShaved P) _hP (rightReg r') xW zW w
    (h.right hl) hc
  have hphase := phaseProdUsingPlan_ready_and_clean qs (ofPolicyShaved P) _hP (qftPhi (regSize r'))
    (h.phaseWorkspace hl) rfl rfl
    (LowerGateClass.evalL (qs := qs)
      (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl))) w)
    hphaseStatic hright.2
  have heval1 : LowerGateClass.evalL (qs := qs)
        (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl))) w =
      qs.eval (Gate.QFT (ExtReg.ofReg (rightReg r'))) w :=
    evalL_lowerQFTPlan_offers (qs := qs) _hP
      (plan := (ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl)) (ψ := w) hright.1
  have heval2 := evalL_lowerGateRec_correct_offers qs _hP
    ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hl))
    (LowerGateClass.evalL (qs := qs)
      (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl))) w) hphase.1
  refine ⟨heval1, ?_⟩
  rw [← heval1]
  exact heval2

/-- N4c. `S`-cleanliness is preserved by the printed right QFT and the middle product, when `S` avoids `r'`. -/
theorem sf_qk_N4c (P : ShorLoweringPolicy) (_hP : P.Admissible) (r' xW zW : Reg)
    (h : (ofPolicyShaved P).QFTWorkspaceOK r' xW zW) (hl : 2 ≤ regSize r') (w : qs.State)
    (hc : QFTWorkspaceCleanState qs xW zW w) (U : Set ℕ) (hU : ∀ q ∈ U, q ∉ r'.qubits)
    (hw : AFP12.sf_Cl qs U w) :
    AFP12.sf_Cl qs U
      (LowerGateClass.evalL (qs := qs)
        (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl))) w) ∧
    AFP12.sf_Cl qs U
      (LowerGateClass.evalL (qs := qs)
        (lowerGateRec ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hl)))
        (LowerGateClass.evalL (qs := qs)
          (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl))) w)) := by
  have hphaseStatic : (ofPolicyShaved P).WorkspaceOK ((h.phaseWorkspace hl).xExt.grow 1)
      ((h.phaseWorkspace hl).zExt.grow 1) := by
    exact h.signedWorkspaceOKOf hl
  have hright := qftPlan_ready_and_clean_explicit qs (ofPolicyShaved P) _hP (rightReg r') xW zW w
    (h.right hl) hc
  have hphase := phaseProdUsingPlan_ready_and_clean qs (ofPolicyShaved P) _hP (qftPhi (regSize r'))
    (h.phaseWorkspace hl) rfl rfl
    (LowerGateClass.evalL (qs := qs)
      (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl))) w)
    hphaseStatic hright.2
  have heval1 : LowerGateClass.evalL (qs := qs)
        (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl))) w =
      qs.eval (Gate.QFT (ExtReg.ofReg (rightReg r'))) w :=
    evalL_lowerQFTPlan_offers (qs := qs) _hP
      (plan := (ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl)) (ψ := w) hright.1
  have heval2 := evalL_lowerGateRec_correct_offers qs _hP
    ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hl))
    (LowerGateClass.evalL (qs := qs)
      (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl))) w) hphase.1
  have hw1 : AFP12.sf_Cl qs U (LowerGateClass.evalL (qs := qs)
        (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hl))) w) := by
    rw [heval1]
    exact AFP12.sf_pres_cl (AFP12.sf_pres_QFT (qs := qs) (ExtReg.ofReg (rightReg r'))
      (fun q hq hq' => hU q hq (Shor.AF7aH.rightReg_sub r' q hq'))) hw
  refine ⟨hw1, ?_⟩
  refine (congrArg (AFP12.sf_Cl qs U) heval2).mpr ?_
  exact AFP12.sf_pres_cl (AFP12.sf_pres_macro (qs := qs) U (qftPhi (regSize r'))
    (h.phaseWorkspace hl)) hw1

/-- N4e. Footprint of the printed plan lies in `r' ∪ xW ∪ zW`. -/
theorem sf_qk_N4e (P : ShorLoweringPolicy) (r' xW zW : Reg) (h : (ofPolicyShaved P).QFTWorkspaceOK r' xW zW) :
    ∀ p ∈ (lowerQFTPlan ((ofPolicyShaved P).qftPlan r' xW zW h)).lowFootprint,
      p ∈ r'.qubits ∨ p ∈ xW.qubits ∨ p ∈ zW.qubits := by
  exact sf_qftPlan_foot (ofPolicyShaved P) (ofPolicyShavedFacts P).footprint (regSize r') r' xW zW h le_rfl

end N4

/-! ### N8, N6: the twiddle leaf -/

/-- N8. The twiddle leaf error WITHOUT the clause `tIdle ∉ cat ∪ car` of `ApartT`: only the owned qubits of `X, Z`
are apart from catalyst and carries (`prodOps .. none` never reads `cfg.t`). -/
theorem sf_qk_ublock_t (cfg : Cfg) (τ b : ℕ) (regs acc : List Part) :
    ublock { cfg with t := τ } b regs acc = ublock cfg b regs acc := rfl

theorem sf_qk_block_t (cfg : Cfg) (τ b : ℕ) (regs : List Part) (A : Acc) :
    block { cfg with t := τ } none b regs A = block cfg none b regs A := rfl

theorem sf_qk_flush_t (cfg : Cfg) (τ : ℕ) (A : Acc) :
    flush { cfg with t := τ } none A = flush cfg none A := rfl

theorem sf_qk_realise_t (cfg : Cfg) (τ : ℕ) (A B : List ℕ) (evs : List Ev)
    (h : ∀ e ∈ evs, AF16ra.EvSup A B none e) :
    realise { cfg with t := τ } none evs = realise cfg none evs := by
  unfold realise
  congr 1
  generalize (([], {}) : List KOp × Acc) = st
  induction evs generalizing st with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    have he := h e List.mem_cons_self
    rw [← ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    congr 1
    cases e with
    | op o =>
      cases o with
      | ctap θ c a b => simp [AF16ra.EvSup, AF16ra.OpSup] at he
      | _ => rfl
    | blk b regs => rfl
    | fl => rfl

theorem sf_qk_expandAux_congr (lc lc' : ℕ → Option ℕ → Angle → Reg → Reg → List KOp) (ops : List KOp)
    (hc : ∀ j θ X Z, KOp.child θ X Z ∈ ops → lc j none θ X Z = lc' j none θ X Z)
    (hcc : ∀ c θ X Z, KOp.cchild c θ X Z ∉ ops) (i : ℕ) :
    expandAux lc i ops = expandAux lc' i ops := by
  induction ops generalizing i with
  | nil => rfl
  | cons o os ih =>
    have ih' := ih (fun j θ X Z h => hc j θ X Z (List.mem_cons_of_mem _ h))
      (fun c θ X Z h => hcc c θ X Z (List.mem_cons_of_mem _ h))
    cases o with
    | child θ X Z => simp only [expandAux]; rw [hc i θ X Z List.mem_cons_self, ih']
    | cchild c θ X Z => exact absurd List.mem_cons_self (hcc c θ X Z)
    | _ => simp only [expandAux]; rw [ih']

theorem sf_qk_leafOps_t (cfg : Cfg) (τ : ℕ) (phi : Angle) (x z : ExtReg) :
    leafOps { cfg with t := τ } none phi x z = leafOps cfg none phi x z :=
  sf_qk_realise_t cfg τ _ _ _ (AF16ra.sf_evSup_leaf none phi x.active z.active true true)

theorem sf_qk_lowKOps_t (P : ShorLoweringPolicy) (hP : P.Admissible) (cfg : Cfg) (τ : ℕ) (fuel : ℕ) :
    ∀ (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg),
      lowKOps P { cfg with t := τ } fuel t none phi x z = lowKOps P cfg fuel t none phi x z := by
  induction fuel with
  | zero => intro t phi x z; exact sf_qk_leafOps_t cfg τ phi x z
  | succ fuel ih =>
    intro t phi x z
    rw [lowKOps, lowKOps]
    rcases hpk : pick P t x z with _ | ⟨T, ch⟩
    · exact sf_qk_leafOps_t cfg τ phi x z
    · dsimp only
      obtain ⟨hT, hsh⟩ := AF15.sf_pick_hyps P t x z T ch hP hpk
      obtain ⟨hk, hW, hx, hz⟩ := AFP3.shaveable_hyp T x z hsh
      have hev := AF16ra.sf_evSup_node T.k (phaseLimbWidth x z T.k) T.pts (weight T x z) none phi
        x.active z.active hk hW hx hz
      rw [sf_qk_realise_t cfg τ _ _ _ hev]
      apply sf_qk_expandAux_congr
      · intro j θ X Z _
        split_ifs
        · exact ih _ _ _ _
        · exact sf_qk_leafOps_t cfg τ _ _ _
      · intro c θ X Z hm
        obtain ⟨l, hl⟩ := (AF15.sf_realise_child_src cfg none _ _ hm).2 c θ X Z rfl
        have := hev _ hl
        simp [AF16ra.EvSup, AF16ra.OpSup] at this

theorem sf_qk_prodOps_t (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (cfg : Cfg) (τ : ℕ)
    (phi : Angle) (x z : ExtReg) :
    prodOps P t { cfg with t := τ } none phi x z = prodOps P t cfg none phi x z :=
  sf_qk_lowKOps_t P hP cfg τ _ t phi x z

/-- 2'. For `ctrl = none` the ops name only owned qubits. -/
theorem sf_qk_prodOps_noT (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (cfg : Cfg)
    (phi : Angle) (x z : ExtReg) (hp : ProdHyps cfg none x z) :
    ∀ o ∈ prodOps P t cfg none phi x z,
      o.isChild = false ∧ (∀ q ∈ o.qubits, q ∈ x.ownedQubits ∨ q ∈ z.ownedQubits) ∧
      (∀ Q sg c, o = KOp.kreg Q sg c →
        cfg.mstar ≤ Q.length ∧ Q.Nodup ∧ Q ≠ [] ∧
          ((∀ q ∈ Q, q ∈ x.active.qubits) ∨ (∀ q ∈ Q, q ∈ z.active.qubits))) := by
  intro o ho
  obtain ⟨h1, h2, h3⟩ := AF16ra.sf_prodSup P t cfg none phi x z hP hp o ho
  have ho' : o ∈ prodOps P t { cfg with t := cfg.t + 1 } none phi x z := by
    rw [sf_qk_prodOps_t P hP]; exact ho
  obtain ⟨-, h2', -⟩ := AF16ra.sf_prodOps_sup P hP t _ none phi x z o ho'
  refine ⟨h1, fun q hq => ?_, h3⟩
  rcases h2 q hq with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · cases h
  · rcases h2' q hq with h' | h' | h' | h'
    · exact Or.inl (List.mem_append_left _ h')
    · exact Or.inr (List.mem_append_left _ h')
    · cases h'
    · simp at h'; omega

/-! ### Stage 3: frame — a stream not naming `p` is blind to the bit at `p` -/

theorem sf_qk_step_agree (o : KOp) (p : ℕ) (ho : o.isChild = false) (hp : p ∉ o.qubits)
    (s s' : ℕ → Bool) (h : ∀ q, q ≠ p → s q = s' q) :
    (∀ q, q ≠ p → (KickForm.run [o] s).1 q = (KickForm.run [o] s').1 q) ∧
      (KickForm.run [o] s).2 = (KickForm.run [o] s').2 := by
  rw [AF11.SFB.sf_run_single, AF11.SFB.sf_run_single]
  have hm : ∀ q ∈ o.qubits, s q = s' q := fun q hq => h q (fun e => hp (e ▸ hq))
  cases o with
  | cnot c t =>
    have hc := hm c (by simp [KOp.qubits])
    have ht := hm t (by simp [KOp.qubits])
    simp only [AF11.SFB.sf_stp, stepOn, id, hc]
    refine ⟨fun q hq => ?_, trivial⟩
    split_ifs <;> simp [AF.flip, Function.update, ht, h q hq]
  | tof a b t =>
    have ha := hm a (by simp [KOp.qubits])
    have hb := hm b (by simp [KOp.qubits])
    have ht := hm t (by simp [KOp.qubits])
    simp only [AF11.SFB.sf_stp, stepOn, id, ha, hb]
    refine ⟨fun q hq => ?_, trivial⟩
    split_ifs <;> simp [AF.flip, Function.update, ht, h q hq]
  | kick q θ =>
    have hq := hm q (by simp [KOp.qubits])
    simp only [AF11.SFB.sf_stp, stepOn, id, hq]
    exact ⟨fun q' hq' => h q' hq', trivial⟩
  | kreg Q sg coef =>
    simp only [AF11.SFB.sf_stp, stepOn, id]
    refine ⟨fun q' hq' => h q' hq', ?_⟩
    congr 4
    refine List.map_congr_left (fun i hi => ?_)
    have hi' : i < Q.length := List.mem_range.mp hi
    have := hm (qAt Q i) (by unfold qAt; rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi')
    simp only [this]
  | child θ X Z => simp [KOp.isChild] at ho
  | cchild c θ X Z => simp [KOp.isChild] at ho

theorem sf_qk_run_agree (ops : List KOp) (p : ℕ) (hops : ∀ o ∈ ops, o.isChild = false ∧ p ∉ o.qubits) :
    ∀ s s' : ℕ → Bool, (∀ q, q ≠ p → s q = s' q) →
      (∀ q, q ≠ p → (KickForm.run ops s).1 q = (KickForm.run ops s').1 q) ∧
        (KickForm.run ops s).2 = (KickForm.run ops s').2 := by
  induction ops with
  | nil => intro s s' h; exact ⟨h, rfl⟩
  | cons o os ih =>
    intro s s' h
    rw [show o :: os = [o] ++ os from rfl, AF11.SFB.sf_run_append [o] os s, AF11.SFB.sf_run_append [o] os s']
    obtain ⟨h1, h2⟩ := sf_qk_step_agree o p (hops o List.mem_cons_self).1 (hops o List.mem_cons_self).2 s s' h
    obtain ⟨h3, h4⟩ := ih (fun o' ho' => hops o' (List.mem_cons_of_mem _ ho')) _ _ h1
    exact ⟨h3, by simp only [h2, h4]⟩

/-! ### Stage 4: the run without a clean transient -/

theorem sf_qk_prodOps_run_none (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (cfg : Cfg)
    (phi : Angle) (x z : ExtReg) (hp : ProdHyps cfg none x z) (s : ℕ → Bool) :
    KickForm.run (prodOps P t cfg none phi x z) s =
      (s, if (none : Option ℕ).all s then phi * (sval x s : ℚ) * (sval z s : ℚ) else 0) := by
  have hsup := sf_qk_prodOps_noT P hP t cfg phi x z hp
  have hops : ∀ o ∈ prodOps P t cfg none phi x z, o.isChild = false ∧ cfg.t ∉ o.qubits := by
    intro o ho
    refine ⟨(hsup o ho).1, fun hm => ?_⟩
    rcases (hsup o ho).2.1 _ hm with h | h
    · exact hp.2.2.1 h
    · exact hp.2.2.2 h
  set s' := Function.update s cfg.t false with hs'
  have hag : ∀ q, q ≠ cfg.t → s q = s' q := fun q hq => by simp [hs', hq]
  have hr := prodOps_run P t cfg none phi x z hP hp s' (by simp [hs'])
  obtain ⟨h1, h2⟩ := sf_qk_run_agree _ cfg.t hops s s' hag
  have hsv : ∀ e : ExtReg, cfg.t ∉ e.ownedQubits → sval e s' = sval e s := by
    intro e he
    unfold sval
    refine Shor.AF11.SFS.sfr_svalAux_congr s s' _ _ _ (fun q hq => (hag q ?_).symm)
    rintro rfl
    exact he (List.mem_append_left _ hq)
  rw [hr] at h1 h2
  refine Prod.ext (funext fun q => ?_) ?_
  · by_cases hq : q = cfg.t
    · subst hq
      exact AF15.sf_run_frame _ s _ (fun o ho => (hops o ho).2)
    · have := h1 q hq
      simp only at this ⊢
      rw [this, hag q hq]
  · rw [h2]
    simp only [Option.all_none, ite_true]
    rw [hsv x hp.2.2.1, hsv z hp.2.2.2]

/-! ### Stage 5: the diagonal action without `bit tc b = false` and without `tc ∉ cat ∪ car` -/

theorem sf_qk_diag_none (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (t : ShorLoweringTree) (f : Form) (p : KParams) (lay : KLayout) (tc : ℕ)
    (phi : Angle) (x z : ExtReg) (b : qs.Basis) (hP : P.Admissible) (hfit : LayoutFits f p lay)
    (hw : B2uWidthsOK f x.width z.width) (hp : ProdHyps (f.config p tc) none x z)
    (hap0 : ∀ q, (q ∈ x.ownedQubits ∨ q ∈ z.ownedQubits) → q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits)
    (hcar : ∀ q ∈ lay.car.qubits, RegEncoding.bit q b = false) :
    ∃ α : Angle,
      LowerGateClass.evalL (qs := qs) (opsLow (f.realisation p lay) (prodOps P t (f.config p tc) none phi x z))
          (catState qs f p lay b) =
        Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I) • catState qs f p lay b ∧
      circDist α (prodPhase none phi x z b) ≤ allowance f p (prodOps P t (f.config p tc) none phi x z) := by
  have hsup := sf_qk_prodOps_noT P hP t (f.config p tc) phi x z hp
  have hrun := sf_qk_prodOps_run_none P hP t (f.config p tc) phi x z hp (fun q => RegEncoding.bit q b)
  -- a fresh transient name, outside catalyst and carries
  set L := lay.cat.qubits ++ lay.car.qubits with hL
  have hfresh : ∀ q ∈ L, q ≠ L.sum + 1 := fun q hq => by
    have := List.le_sum_of_mem hq; omega
  have hS : ∀ q, (q ∈ x.ownedQubits ++ z.ownedQubits ∨ (none : Option ℕ) = some q ∨ q = L.sum + 1) →
      q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits := by
    rintro q (hq | hq | hq)
    · exact hap0 q (List.mem_append.mp hq)
    · cases hq
    · subst hq
      exact ⟨fun h => hfresh _ (List.mem_append_left _ h) rfl,
        fun h => hfresh _ (List.mem_append_right _ h) rfl⟩
  have hsup' : ∀ o ∈ prodOps P t (f.config p tc) none phi x z, o.isChild = false ∧
      (∀ q ∈ o.qubits, q ∈ x.ownedQubits ++ z.ownedQubits ∨ (none : Option ℕ) = some q ∨ q = L.sum + 1) ∧
      (∀ Q sg c, o = KOp.kreg Q sg c →
        (f = .b2u → bigMstar ≤ Q.length) ∧ Q.Nodup ∧ Q ≠ [] ∧
          ((∀ q ∈ Q, q ∈ x.active.qubits) ∨ (∀ q ∈ Q, q ∈ z.active.qubits))) := by
    intro o ho
    obtain ⟨h1, h2, h3⟩ := hsup o ho
    refine ⟨h1, fun q hq => Or.inl (List.mem_append.mpr (h2 q hq)), fun Q sg c hc => ?_⟩
    obtain ⟨hm, hr⟩ := h3 Q sg c hc
    exact ⟨fun hf => by subst hf; exact hm, hr⟩
  obtain ⟨hg, hnk⟩ := AF16ra.sf_hyps_core qs f lay p (L.sum + 1) (prodOps P t (f.config p tc) none phi x z) b
    (x.ownedQubits ++ z.ownedQubits) none x.active.qubits z.active.qubits hfit hw hS hcar
    (by rw [hrun]) hsup'
  obtain ⟨α, hα, hd⟩ := AF16ra.sf_diagGeneric qs f p lay _ b hfit hg hnk
  refine ⟨α, hα, ?_⟩
  rw [hrun] at hd
  exact hd

/-! ### Stage 6: N8 -/

theorem sf_twiddle_leaf_error_noT
    {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (_hP : P.Admissible) (t : ShorLoweringTree)
    (k : KRun) (_hmode : k.mode = .gadget) (s : KScope) (f : Form) (_hf : k.σ s = some f) (phi : Angle)
    (X Z : ExtReg) (_hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay) (_hw : B2uWidthsOK f X.width Z.width)
    (_hph : ProdHyps (f.config k.p k.lay.tIdle) none X Z)
    (_hap : ∀ q, (q ∈ X.ownedQubits ∨ q ∈ Z.ownedQubits) → q ∉ k.lay.cat.qubits ∧ q ∉ k.lay.car.qubits)
    (S : Set ℕ) (_hS : k.lay.tIdle ∈ S ∧ (∀ q ∈ k.lay.car.qubits, q ∈ S) ∧ ∀ q ∈ X.reserve.qubits ++ Z.reserve.qubits, q ∈ S)
    (w : qs.State) (_hw' : AFP12.sf_Cl qs (S ∪ sf16r2_catSet k.lay) w) :
    ‖LowerGateClass.evalL (qs := qs) (prodS P t (ofPolicyShaved P) k s phi X Z) (sf16r2_AttK qs k w) -
        LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerSignedPhaseProd phi X Z) (sf16r2_AttK qs k w)‖ ≤
      Real.pi * ((allowance f k.p (prodOps P t (f.config k.p k.lay.tIdle) none phi X Z) : ℚ) : ℝ) * ‖w‖ := by
  have hP := _hP; have hmode := _hmode; have hf := _hf; have hfit := _hfit; have hw := _hw
  have hph := _hph; have hap0 := _hap; have hS := _hS; have hw' := _hw'
  have hreal : k.real f = f.realisation k.p k.lay := by
    cases f <;> simp [KRun.real, Form.realisation, hmode]
  have hprod : prodS P t (ofPolicyShaved P) k s phi X Z =
      opsLow (f.realisation k.p k.lay) (prodOps P t (f.config k.p k.lay.tIdle) none phi X Z) := by
    simp [prodS, hf, lowerPhaseProductK, hreal]
  rw [hprod]
  have hod : ExtReg.OwnedDisjoint X Z := hph.1
  obtain ⟨-, hScar, hSres⟩ := hS
  have hnc : ∀ q, q ∈ X.ownedQubits ∨ q ∈ Z.ownedQubits → q ∉ k.lay.cat.qubits := fun q hq => (hap0 q hq).1
  have hresO : ∀ q ∈ X.reserve.qubits ++ Z.reserve.qubits, q ∈ X.ownedQubits ∨ q ∈ Z.ownedQubits := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact Or.inl (List.mem_append_right _ h)
    · exact Or.inr (List.mem_append_right _ h)
  have hAtt : sf16r2_AttK qs k = sf16r2_Att qs (sf_catForm k.σ) k.p k.lay := rfl
  rw [hAtt]
  by_cases hb3 : f = .b3
  · subst hb3
    have hfit3 : LayoutFits .b3 k.p k.lay := by simpa [sf_relabel] using hfit
    have hall : allowance .b3 k.p (prodOps P t (Form.b3.config k.p k.lay.tIdle) none phi X Z) = 0 := by
      simp [allowance]
    rw [hall]
    suffices h : sf_evalLin (qs := qs)
        (opsLow (Form.b3.realisation k.p k.lay) (prodOps P t (Form.b3.config k.p k.lay.tIdle) none phi X Z))
          (sf16r2_Att qs (sf_catForm k.σ) k.p k.lay w) =
        sf_evalLin (qs := qs) ((ofPolicyShaved P).lowerSignedPhaseProd phi X Z)
          (sf16r2_Att qs (sf_catForm k.σ) k.p k.lay w) by
      change ‖sf_evalLin (qs := qs) _ _ - sf_evalLin (qs := qs) _ _‖ ≤ _
      rw [h]; simp
    refine sf_b3_agree_Att _ _ (sf_catForm k.σ) k.p k.lay
      {q | q ∈ k.lay.car.qubits ∨ q ∈ X.reserve.qubits ++ Z.reserve.qubits} S ?_ ?_ ?_ w hw'
    · rintro q (h | h)
      · exact hScar q h
      · exact hSres q h
    · rintro q (h | h)
      · have := hfit3.2.1
        rw [Disjoint, List.disjoint_left] at this
        exact fun hc => this hc h
      · exact hnc q (hresO q h)
    · intro b hb
      obtain ⟨α, hα, hcd⟩ := sf_qk_diag_none qs P t .b3 k.p k.lay k.lay.tIdle phi X Z b hP hfit3
        (fun h => by cases h) hph hap0 (fun q hq => hb q (Or.inl hq))
      have hc0 : circDist α (prodPhase none phi X Z b) = 0 := by
        have h1 := AF11.SF.sf_circDist_nonneg α (prodPhase none phi X Z b)
        have h2 : circDist α (prodPhase none phi X Z b) ≤ 0 := by simpa [allowance] using hcd
        exact le_antisymm h2 h1
      have h6 := sf_N6_printed_prod_diag (qs := qs) P hP .b3 k.p k.lay phi X Z b hod hnc
        (fun q hq => hb q (Or.inr hq))
      change LowerGateClass.evalL (qs := qs) _ (qs.ket b) = LowerGateClass.evalL (qs := qs) _ (qs.ket b)
      have hα' : LowerGateClass.evalL (qs := qs)
          (opsLow (Form.b3.realisation k.p k.lay) (prodOps P t (Form.b3.config k.p k.lay.tIdle) none phi X Z))
          (qs.ket b) = _ := hα
      have h6' : LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerSignedPhaseProd phi X Z)
          (qs.ket b) = _ := h6
      rw [hα', h6', sf_N4_eq_of_circDist_zero α _ hc0]
  · obtain hcases := sf_form_cases k.σ s f hf hb3
    obtain ⟨hcfg, hreal', hall⟩ := sf_N8_relabel_same k.σ k.p k.lay k.lay.tIdle f
      (prodOps P t (f.config k.p k.lay.tIdle) none phi X Z)
    have hfc : LayoutFits (sf_catForm k.σ) k.p k.lay ∧
        ∀ b, catState qs (sf_catForm k.σ) k.p k.lay b = catState qs (sf_relabel k.σ f) k.p k.lay b := by
      rcases hcases with ⟨h1, m, h2⟩ | ⟨h1, h2⟩
      · rw [h1]; rw [h2] at hfit
        exact ⟨hfit, fun b => by rw [h2]; rfl⟩
      · rw [h1]; rw [h2] at hfit
        exact ⟨hfit, fun b => by rw [h2]⟩
    obtain ⟨hfitcf, hcs⟩ := hfc
    have hw2 : B2uWidthsOK (sf_relabel k.σ f) X.width Z.width := by
      cases f with
      | b3 => exact absurd rfl hb3
      | b2r m => intro h; simp [sf_relabel] at h
      | b2u => intro _; exact hw rfl
    change ‖sf_evalLin (qs := qs) _ _ - sf_evalLin (qs := qs) _ _‖ ≤ _
    refine sf_diag_error_Att (sf_catForm k.σ) k.p k.lay hfitcf _ _ S
      (Real.pi * ((allowance f k.p (prodOps P t (f.config k.p k.lay.tIdle) none phi X Z) : ℚ) : ℝ))
      ?_ w hw'
    intro b hbS hbc
    obtain ⟨α, hα, hcd⟩ := sf_qk_diag_none qs P t (sf_relabel k.σ f) k.p k.lay k.lay.tIdle phi X Z b hP hfit
      hw2 (by rw [hcfg]; exact hph) hap0 (fun q hq => hbS q (hScar q hq))
    rw [hcfg] at hα hcd
    rw [hreal'] at hα
    rw [hall] at hcd
    have h6 := sf_N6_printed_prod_diag (qs := qs) P hP (sf_catForm k.σ) k.p k.lay phi X Z b hod hnc
      (fun q hq => hbS q (hSres q hq))
    refine ⟨Complex.exp (((Angle.toReal α : ℝ) : ℂ) * Complex.I),
      Complex.exp (((Angle.toReal (prodPhase none phi X Z b) : ℝ) : ℂ) * Complex.I), ?_, h6, ?_⟩
    · change LowerGateClass.evalL (qs := qs) _ _ = _
      rw [hcs b]; exact hα
    · refine (sf_N4_chord α _).trans ?_
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcd) Real.pi_pos.le




theorem sf_qk_N6
    {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (hmode : k.mode = .gadget)
    (s : KScope) (f : Form) (hf : k.σ s = some f) (hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (T : Set ℕ) (r : ExtReg)
    (hApart : ∀ q ∈ r.ownedQubits, q ∉ k.lay.cat.qubits ∧ q ∉ k.lay.car.qubits ∧ q ≠ k.lay.tIdle)
    (hS : (∀ q ∈ r.reserve.qubits, q ∈ T) ∧ (∀ q ∈ k.lay.car.qubits, q ∈ T) ∧ k.lay.tIdle ∈ T)
    (phi : Angle) (X Z : ExtReg) (hL : sf_qk_LeafSide r X Z)
    (w : qs.State) (hw : AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w) :
    ‖LowerGateClass.evalL (qs := qs) (prodS P t (ofPolicyShaved P) k s phi X Z) (sf16r2_AttK qs k w) -
        LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerSignedPhaseProd phi X Z) (sf16r2_AttK qs k w)‖ ≤
      epsOf k.p (ledgerUnits (prodS P t (ofPolicyShaved P) (k.withMode .ledger) s phi X Z)) * ‖w‖ := by
  obtain ⟨hOD, hOwn, hRes, hWx, hWz⟩ := hL
  have hap : ∀ q, (q ∈ X.ownedQubits ∨ q ∈ Z.ownedQubits) →
      q ∉ k.lay.cat.qubits ∧ q ∉ k.lay.car.qubits := by
    intro q hq
    have := hApart q (hOwn q hq)
    exact ⟨this.1, this.2.1⟩
  have hne : ∀ q, (q ∈ X.ownedQubits ∨ q ∈ Z.ownedQubits) → q ≠ k.lay.tIdle := fun q hq =>
    (hApart q (hOwn q hq)).2.2
  have hph : ProdHyps (f.config k.p k.lay.tIdle) none X Z := by
    have h1 : (f.config k.p k.lay.tIdle).t ∉ X.ownedQubits := fun hm => hne _ (Or.inl hm) rfl
    have h2 : (f.config k.p k.lay.tIdle).t ∉ Z.ownedQubits := fun hm => hne _ (Or.inr hm) rfl
    exact ⟨hOD, (fun c hc => nomatch hc), h1, h2⟩
  have hbound := sf_twiddle_leaf_error_noT (qs := qs) P hP t k hmode s f hf phi X Z hfit
    (fun _ => ⟨hWx, hWz⟩) hph hap T
    ⟨hS.2.2, hS.2.1, fun q hq => hS.1 q (hRes q hq)⟩ w hw
  rw [sf_N7_ledger_prodS P t k s f hf phi X Z]
  exact hbound

/-! ### N5: the plan invariant -/

/-- N5. Plan induction: on the explicit `qftPlan`, the kicked and printed plans agree up to the ledger budget. The leaf
bound is the hypothesis `hleaf` (supplied by N6). -/
theorem sf_qk_N5
    {qs : QSemantics.{0}} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (k : KRun) (_hmode : k.mode = .gadget)
    (s : KScope) (f : Form) (_hf : k.σ s = some f) (_hfit : LayoutFits (sf_relabel k.σ f) k.p k.lay)
    (T : Set ℕ) (r : ExtReg) (hSize : regSize r.active < bigMstar)
    (hApart : ∀ q ∈ r.ownedQubits, q ∉ k.lay.cat.qubits ∧ q ∉ k.lay.car.qubits ∧ q ≠ k.lay.tIdle)
    (hS : (∀ q ∈ r.reserve.qubits, q ∈ T) ∧ (∀ q ∈ k.lay.car.qubits, q ∈ T) ∧ k.lay.tIdle ∈ T)
    (hr : ∀ q ∈ r.active.qubits, q ∉ T)
    (hleaf : ∀ (phi : Angle) (X Z : ExtReg), sf_qk_LeafSide r X Z → ∀ w : qs.State,
      AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w →
      ‖LowerGateClass.evalL (qs := qs) (prodS P t (ofPolicyShaved P) k s phi X Z) (sf16r2_AttK qs k w) -
          LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerSignedPhaseProd phi X Z) (sf16r2_AttK qs k w)‖ ≤
        epsOf k.p (ledgerUnits (prodS P t (ofPolicyShaved P) (k.withMode .ledger) s phi X Z)) * ‖w‖) :
    ∀ (n : ℕ) (r' xW zW : Reg) (h : (ofPolicyShaved P).QFTWorkspaceOK r' xW zW), regSize r' ≤ n →
      regSize r' ≤ regSize r.active →
      (∀ q ∈ r'.qubits, q ∈ r.active.qubits) → (∀ q ∈ xW.qubits ++ zW.qubits, q ∈ r.reserve.qubits) →
      ∀ w : qs.State, AFP12.sf_Cl qs (T ∪ sf16r2_catSet k.lay) w → QFTWorkspaceCleanState qs xW zW w →
        ‖LowerGateClass.evalL (qs := qs)
              (lowerQFTPlanK (prodS P t (ofPolicyShaved P) k s) (prodC P t (ofPolicyShaved P) k s)
                ((ofPolicyShaved P).qftPlan r' xW zW h)) (sf16r2_AttK qs k w) -
            LowerGateClass.evalL (qs := qs) (lowerQFTPlan ((ofPolicyShaved P).qftPlan r' xW zW h))
              (sf16r2_AttK qs k w)‖ ≤
          epsOf k.p (ledgerUnits (lowerQFTPlanK (prodS P t (ofPolicyShaved P) (k.withMode .ledger) s)
            (prodC P t (ofPolicyShaved P) (k.withMode .ledger) s) ((ofPolicyShaved P).qftPlan r' xW zW h))) * ‖w‖ := by
  have small : ∀ (r' xW zW : Reg) (h : (ofPolicyShaved P).QFTWorkspaceOK r' xW zW), regSize r' ≤ 1 →
      ∀ hS hC, lowerQFTPlanK hS hC ((ofPolicyShaved P).qftPlan r' xW zW h) =
        lowerQFTPlan ((ofPolicyShaved P).qftPlan r' xW zW h) := by
    intro r' xW zW h hs hS hC
    by_cases hz : regSize r' = 0
    · rw [PhaseProductLowerer.qftPlan]; simp only [hz, ↓reduceDIte]; rfl
    · have h1 : regSize r' = 1 := by omega
      rw [PhaseProductLowerer.qftPlan]; simp only [h1, ↓reduceDIte]; rfl
  have smallCase : ∀ (r' xW zW : Reg) (h : (ofPolicyShaved P).QFTWorkspaceOK r' xW zW), regSize r' ≤ 1 →
      ∀ w : qs.State,
        ‖LowerGateClass.evalL (qs := qs)
              (lowerQFTPlanK (prodS P t (ofPolicyShaved P) k s) (prodC P t (ofPolicyShaved P) k s)
                ((ofPolicyShaved P).qftPlan r' xW zW h)) (sf16r2_AttK qs k w) -
            LowerGateClass.evalL (qs := qs) (lowerQFTPlan ((ofPolicyShaved P).qftPlan r' xW zW h))
              (sf16r2_AttK qs k w)‖ ≤
          epsOf k.p (ledgerUnits (lowerQFTPlanK (prodS P t (ofPolicyShaved P) (k.withMode .ledger) s)
            (prodC P t (ofPolicyShaved P) (k.withMode .ledger) s) ((ofPolicyShaved P).qftPlan r' xW zW h))) * ‖w‖ := by
    intro r' xW zW h hs w
    rw [small r' xW zW h hs, sub_self, norm_zero, sf_qk_N2a _ _ _ r' xW zW h hs, sf_qk_N2d, zero_mul]
  intro n
  induction n with
  | zero =>
    intro r' xW zW h hn hsz hsub hW w hCl hclean
    exact smallCase r' xW zW h (by omega) w
  | succ n ih =>
    intro r' xW zW h hn hsz hsub hW w hCl hclean
    by_cases hs1 : regSize r' ≤ 1
    · exact smallCase r' xW zW h hs1 w
    have hlarge : 2 ≤ regSize r' := by omega
    have hzero : ¬ regSize r' = 0 := by omega
    have hone : ¬ regSize r' = 1 := by omega
    have hplP : lowerQFTPlan ((ofPolicyShaved P).qftPlan r' xW zW h)
        = (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hlarge)) ;;
            lowerGateRec ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge)) ;;
            lowerQFTPlan ((ofPolicyShaved P).qftPlan (leftReg r') xW zW (h.left hlarge)) ;;
            LowGate.RadixReverse r' (regSize r' / 2)) := by
      rw [PhaseProductLowerer.qftPlan]; simp only [hzero, hone, ↓reduceDIte]; rfl
    have hplK : ∀ hS hC, lowerQFTPlanK hS hC ((ofPolicyShaved P).qftPlan r' xW zW h)
        = (lowerQFTPlanK hS hC ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hlarge)) ;;
            lowerGateRecK hS hC ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge)) ;;
            lowerQFTPlanK hS hC ((ofPolicyShaved P).qftPlan (leftReg r') xW zW (h.left hlarge)) ;;
            LowGate.RadixReverse r' (regSize r' / 2)) := by
      intro hS hC
      rw [PhaseProductLowerer.qftPlan]; simp only [hzero, hone, ↓reduceDIte]; rfl
    have hfoot := sf_qk_N4e P r' xW zW h
    have hown : ∀ p, p ∈ (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hlarge))).lowFootprint ∨
        p ∈ (lowerGateRec ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge))).lowFootprint →
        p ∈ r.ownedQubits := by
      intro p hp
      have h1 := hfoot p (by
        rw [hplP]; simp only [LowGate.lowFootprint, Finset.mem_union]; tauto)
      rcases h1 with h1 | h1 | h1
      · exact List.mem_append_left _ (hsub p h1)
      · exact List.mem_append_right _ (hW p (List.mem_append_left _ h1))
      · exact List.mem_append_right _ (hW p (List.mem_append_right _ h1))
    have hg1 : ∀ q ∈ k.lay.cat.qubits,
        q ∉ (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hlarge))).lowFootprint :=
      fun q hq hp => (hApart q (hown q (Or.inl hp))).1 hq
    have hg2 : ∀ q ∈ k.lay.cat.qubits,
        q ∉ (lowerGateRec ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge))).lowFootprint :=
      fun q hq hp => (hApart q (hown q (Or.inr hp))).1 hq
    obtain ⟨hc1, hc2⟩ := sf_qk_N4a P hP r' xW zW h hlarge w hclean
    have hU : ∀ q ∈ T ∪ sf16r2_catSet k.lay, q ∉ r'.qubits := by
      intro q hq hq'
      rcases hq with hq | hq
      · exact hr q (hsub q hq') hq
      · exact (hApart q (List.mem_append_left _ (hsub q hq'))).1 hq
    obtain ⟨hCl1, hCl2⟩ := sf_qk_N4c P hP r' xW zW h hlarge w hclean _ hU hCl
    have hprint : ∀ ψ : qs.State, LowerGateClass.evalL (qs := qs)
        (lowerGateRec ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge))) ψ =
        LowerGateClass.evalL (qs := qs) ((ofPolicyShaved P).lowerSignedPhaseProd (qftPhi (regSize r'))
          ((h.phaseWorkspace hlarge).xExt.grow 1) ((h.phaseWorkspace hlarge).zExt.grow 1)) ψ := by
      intro ψ
      unfold PhaseProductLowerer.phaseProdUsingPlan
      have hrec : lowerGateRec ((ofPolicyShaved P).plan (qftPhi (regSize r'))
          ((h.phaseWorkspace hlarge).xExt.grow 1) ((h.phaseWorkspace hlarge).zExt.grow 1)) =
          (ofPolicyShaved P).lowerSignedPhaseProd (qftPhi (regSize r'))
          ((h.phaseWorkspace hlarge).xExt.grow 1) ((h.phaseWorkspace hlarge).zExt.grow 1) := rfl
      simp only [lowerGateRec, hrec, LowerGateClass.evalL_seq,
        LowerGateClass.evalL_zeroExtend_id, LowerGateClass.evalL_zeroDealloc_id]
    have hyb : ∀ (G H : LowGate) (K1 P1 : qs.State → qs.State) (ψ : qs.State),
        ‖LowerGateClass.evalL (qs := qs) G (K1 ψ) - LowerGateClass.evalL (qs := qs) H (P1 ψ)‖ ≤
          ‖K1 ψ - P1 ψ‖ + ‖LowerGateClass.evalL (qs := qs) G (P1 ψ) - LowerGateClass.evalL (qs := qs) H (P1 ψ)‖ :=
      fun G H K1 P1 ψ => sf_hybrid_seq (sf_evalLin G) (LowerGateClass.evalL (qs := qs) H)
        (fun a => sf_N1_norm G a) K1 P1 ψ
    have hL3 := sf_qk_N3 (ofPolicyShaved P) r r' xW zW h hlarge hsz hSize hsub hW
    have e2 := hleaf (qftPhi (regSize r')) _ _ hL3
    -- IH
    have ih1 := ih (rightReg r') xW zW (h.right hlarge) (by rw [regSize_rightReg]; omega)
      (by rw [regSize_rightReg]; omega) (fun p hp => hsub p (List.mem_of_mem_drop hp)) hW w hCl hclean
    have hn1 : ‖LowerGateClass.evalL (qs := qs)
        (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hlarge))) w‖ = ‖w‖ :=
      sf_N1_norm _ _
    have hn2 := sf_N1_norm (qs := qs)
        (lowerGateRec ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge)))
        (LowerGateClass.evalL (qs := qs)
          (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hlarge))) w)
    have ih2 := ih (leftReg r') xW zW (h.left hlarge) (by rw [regSize_leftReg]; omega)
      (by rw [regSize_leftReg]; omega) (fun p hp => hsub p (List.mem_of_mem_take hp)) hW _ hCl2 hc2
    rw [sf_qk_N2b _ _ _ r' xW zW h hlarge, sf_qk_N2c, sf_qk_N2c, add_mul, add_mul]
    rw [hplK, hplP]
    simp only [LowerGateClass.evalL_seq]
    have e2' := e2 (LowerGateClass.evalL (qs := qs)
          (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hlarge))) w) hCl1
    have e2'' : ‖LowerGateClass.evalL (qs := qs)
          (lowerGateRecK (prodS P t (ofPolicyShaved P) k s) (prodC P t (ofPolicyShaved P) k s)
            ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge)))
          (sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs)
          (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hlarge))) w)) -
        LowerGateClass.evalL (qs := qs)
          (lowerGateRec ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge)))
          (sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs)
          (lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hlarge))) w))‖ ≤
        epsOf k.p (ledgerUnits (prodS P t (ofPolicyShaved P) (k.withMode .ledger) s (qftPhi (regSize r'))
          ((h.phaseWorkspace hlarge).xExt.grow 1) ((h.phaseWorkspace hlarge).zExt.grow 1))) * ‖w‖ := by
      rw [sf_qk_N1b, hprint, ← hn1]; exact e2'
    set A := sf16r2_AttK qs k w with hAdef
    set PR := lowerQFTPlan ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hlarge)) with hPR
    set PPh := lowerGateRec ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge))
      with hPPh
    set KR := lowerQFTPlanK (prodS P t (ofPolicyShaved P) k s) (prodC P t (ofPolicyShaved P) k s)
      ((ofPolicyShaved P).qftPlan (rightReg r') xW zW (h.right hlarge)) with hKR
    set KPh := lowerGateRecK (prodS P t (ofPolicyShaved P) k s) (prodC P t (ofPolicyShaved P) k s)
      ((ofPolicyShaved P).phaseProdUsingPlan (qftPhi (regSize r')) (h.phaseWorkspace hlarge)) with hKPh
    set KLf := lowerQFTPlanK (prodS P t (ofPolicyShaved P) k s) (prodC P t (ofPolicyShaved P) k s)
      ((ofPolicyShaved P).qftPlan (leftReg r') xW zW (h.left hlarge)) with hKLf
    set PLf := lowerQFTPlan ((ofPolicyShaved P).qftPlan (leftReg r') xW zW (h.left hlarge)) with hPLf
    set RR := LowGate.RadixReverse r' (regSize r' / 2) with hRR
    have hA1 : LowerGateClass.evalL (qs := qs) PR A =
        sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) PR w) :=
      sf16r2_Att_comm (qs := qs) (sf_catForm k.σ) k.p k.lay PR hg1 w
    have hA2 : LowerGateClass.evalL (qs := qs) PPh (sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) PR w)) =
        sf16r2_AttK qs k (LowerGateClass.evalL (qs := qs) PPh (LowerGateClass.evalL (qs := qs) PR w)) :=
      sf16r2_Att_comm (qs := qs) (sf_catForm k.σ) k.p k.lay PPh hg2 _
    have s1 := hyb RR RR (fun x => LowerGateClass.evalL (qs := qs) KLf (LowerGateClass.evalL (qs := qs) KPh
      (LowerGateClass.evalL (qs := qs) KR x)))
      (fun x => LowerGateClass.evalL (qs := qs) PLf (LowerGateClass.evalL (qs := qs) PPh
      (LowerGateClass.evalL (qs := qs) PR x))) A
    have s2 := hyb KLf PLf (fun x => LowerGateClass.evalL (qs := qs) KPh (LowerGateClass.evalL (qs := qs) KR x))
      (fun x => LowerGateClass.evalL (qs := qs) PPh (LowerGateClass.evalL (qs := qs) PR x)) A
    have s3 := hyb KPh PPh (LowerGateClass.evalL (qs := qs) KR) (LowerGateClass.evalL (qs := qs) PR) A
    simp only [sub_self, norm_zero, add_zero] at s1
    rw [← hA1] at e2''
    rw [hn2, hn1, ← hA2, ← hA1] at ih2
    linarith

/-! ### N7 and the main theorem -/

/-- N7 (assembly): the claim from N5 and N6. -/
theorem sf_qk_main : sf16r2_KTrA_qft_Stmt := by
  intro qs _ _ _ P hP t k cls hmode T r hws s hs f hf hfit hSize hApart hS hr w hw hW
  have hX : ∀ q ∈ ((ofPolicyShaved P).qftXWork r).qubits, q ∈ r.reserve.qubits := by
    intro q hq
    simp only [PhaseProductLowerer.qftXWork, qftXWorkOf, Reg.take] at hq ⊢
    exact List.mem_of_mem_take hq
  have hZ : ∀ q ∈ ((ofPolicyShaved P).qftZWork r).qubits, q ∈ r.reserve.qubits := by
    intro q hq
    simp only [PhaseProductLowerer.qftZWork, qftZWorkOf, Reg.take, Reg.drop] at hq ⊢
    exact List.mem_of_mem_drop (List.mem_of_mem_take hq)
  have hN5 := sf_qk_N5 (qs := qs) P hP t k hmode s f hf hfit T r hSize hApart hS hr
    (fun phi X Z hL w' hw' => sf_qk_N6 P hP t k hmode s f hf hfit T r hApart hS phi X Z hL w' hw')
    (regSize r.active) r.active ((ofPolicyShaved P).qftXWork r) ((ofPolicyShaved P).qftZWork r)
    hws.explicitWorkspace le_rfl le_rfl (fun q hq => hq)
    (fun q hq => (List.mem_append.mp hq).elim (hX q) (hZ q)) w hw hW
  have e : ∀ md : KMode, lowerGateK P t (ofPolicyShaved P) (k.withMode md) 1 cls (Gate.QFT r) hws =
      lowerQFTPlanK (prodS P t (ofPolicyShaved P) (k.withMode md) s)
        (prodC P t (ofPolicyShaved P) (k.withMode md) s) ((ofPolicyShaved P).reserveQftPlan r hws) := by
    intro md
    simp only [lowerGateK, hs, lowerQFTK, KRun.withMode, hf]
  have e0 : lowerGateK P t (ofPolicyShaved P) k 1 cls (Gate.QFT r) hws =
      lowerQFTPlanK (prodS P t (ofPolicyShaved P) k s) (prodC P t (ofPolicyShaved P) k s)
        ((ofPolicyShaved P).reserveQftPlan r hws) := by
    have := e k.mode
    simpa [KRun.withMode] using this
  have hb : sf_budget P t k 1 cls (Gate.QFT r) hws =
      epsOf k.p (ledgerUnits (lowerQFTPlanK (prodS P t (ofPolicyShaved P) (k.withMode .ledger) s)
        (prodC P t (ofPolicyShaved P) (k.withMode .ledger) s) ((ofPolicyShaved P).reserveQftPlan r hws))) := by
    unfold sf_budget
    rw [e .ledger]
  have hp : sf_printed P (Gate.QFT r) hws = lowerQFTPlan ((ofPolicyShaved P).reserveQftPlan r hws) := rfl
  rw [e0, hb, hp]
  exact hN5

end Shor.AF.SF16
