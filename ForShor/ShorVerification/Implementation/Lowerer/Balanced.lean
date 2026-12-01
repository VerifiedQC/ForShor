import ForShor.ShorVerification.Implementation.Reference.Balanced.Proofs.Correctness
import ForShor.ShorVerification.Implementation.Lowerer.Compiler
import ForShor.ShorVerification.Implementation.Lowerer.Instances

/-!
# The balanced split over an abstract phase-product lowerer

`Reference/Balanced/` splits a phase product of unequal widths into equal-width block products
(`Balanced.splitGate`). The split itself does not mention a policy; only the conditional pass's fit
check, and the reserve its blocks need, read the core's reserve function `Policy.reserveNeed P`.
Here they read a lowerer's `L.need`, so a tree's phase products are split exactly where a band
policy's are, against the tree's own reserves:

* `planNeed`, `siteNeed`, `fitsB`, `siteGate`, `balance`: `Balanced.planNeed` … `Balanced.balance`
  with `L.need`;
* `balance_ok`: the pass keeps `L`'s lowering workspace, on any layout;
* `balance_correct`, `lowerGate_balance_correctness`: lowering the balanced circuit with
  `L.lowerGate` implements the source circuit under its own preconditions.

At `ofPolicy P` every definition is upstream's (`planNeed_ofPolicy`, `siteNeed_ofPolicy`,
`fitsB_ofPolicy`, `siteGate_ofPolicy`, `balance_ofPolicy`), so a band policy's balanced circuits,
and what is emitted from them, are unchanged.
-/

namespace Shor

namespace PhaseProductLowerer

namespace Balanced

open Gate
open _root_.Shor.Balanced (Ctl Block Plan Rule lowGate topGate splitGate lowBlock highPart
  lowBlock_width lowBlock_owned_sub highPart_owned_sub ownedDisjoint_mono ctlAway_mono
  ownedDisjoint_swap lowGate_ket topGate_ket extToInt_split phaseFactor_add phaseFactor_comm
  recClean_of_clean clean_of_recClean clean_swap clean_grow clean_after_signExtend_right
  clean_after_signExtend_left closure_map closure_mono eval_eq_on_closure disj_of_owned
  disj_of_owned' reserve_sub_owned grow_reserve_sub_reserve newBits_sub_owned Clean)

/-! ## The pass -/

/-- `Balanced.planNeed` with `L.need`. -/
def planNeed (L : PhaseProductLowerer) : List Block → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], t, xw, zw => ((t - xw) + (L.need t t).1, (t - zw) + (L.need t t).2)
  | b :: bs, t, xw, zw =>
      (max ((b.t - b.w) + (L.need b.t b.t).1) (planNeed L bs t (xw - b.w) zw).1,
       max ((b.t - zw) + (L.need b.t b.t).2) (planNeed L bs t (xw - b.w) zw).2)

/-- `Balanced.siteNeed` with `L.need`. -/
def siteNeed (L : PhaseProductLowerer) (R : Rule) (wx wz : ℕ) : ℕ × ℕ :=
  if wz < wx then
    match R.plan wx wz with
    | some p => planNeed L p.lower p.top wx wz
    | none => (0, 0)
  else if wx < wz then
    match R.plan wz wx with
    | some p => ((planNeed L p.lower p.top wz wx).2, (planNeed L p.lower p.top wz wx).1)
    | none => (0, 0)
  else (0, 0)

/-- `Balanced.fitsB` with `L.need`. -/
def fitsB (L : PhaseProductLowerer) : List Block → ℕ → ExtReg → ExtReg → Bool
  | [], t, x, z =>
      decide (x.width ≤ t) && decide (z.width ≤ t) &&
      decide ((t - x.width) + (L.need t t).1 ≤ x.capacity) &&
      decide ((t - z.width) + (L.need t t).2 ≤ z.capacity)
  | b :: bs, t, x, z =>
      decide (b.w < x.width) && decide (b.w + 1 ≤ b.t) && decide (z.width ≤ b.t) &&
      decide ((b.t - b.w) + (L.need b.t b.t).1 ≤ x.capacity) &&
      decide ((b.t - z.width) + (L.need b.t b.t).2 ≤ z.capacity) &&
      fitsB L bs t (highPart x b.w) z

/-- `Balanced.siteGate` with `L`'s fit check. -/
def siteGate (L : PhaseProductLowerer) (R : Rule) (c : Ctl) (φ : Angle) (x z : ExtReg) : Gate :=
  if z.width < x.width then
    match R.plan x.width z.width with
    | some p => if fitsB L p.lower p.top x z then splitGate c φ p.lower p.top x z else c.gate φ x z
    | none => c.gate φ x z
  else if x.width < z.width then
    match R.plan z.width x.width with
    | some p => if fitsB L p.lower p.top z x then splitGate c φ p.lower p.top z x else c.gate φ x z
    | none => c.gate φ x z
  else c.gate φ x z

/-- **The conditional balanced pass through `L`**: every signed and controlled signed phase
product becomes its `siteGate`. -/
def balance (L : PhaseProductLowerer) (R : Rule) : Gate → Gate
  | .seq U V => .seq (balance L R U) (balance L R V)
  | .adj U => .adj (balance L R U)
  | .SignedPhaseProd φ x z => siteGate L R .none φ x z
  | .CSignedPhaseProd q φ x z => siteGate L R (.ctrl q) φ x z
  | G => G

/-! ## At the policy instance -/

theorem planNeed_ofPolicy (P : ShorLoweringPolicy) :
    ∀ (bs : List Block) (t xw zw : ℕ),
      planNeed (ofPolicy P) bs t xw zw = _root_.Shor.Balanced.planNeed P bs t xw zw := by
  intro bs
  induction bs with
  | nil => intro t xw zw; rfl
  | cons b bs ih =>
      intro t xw zw
      simp only [planNeed, _root_.Shor.Balanced.planNeed, ih]
      all_goals rfl

theorem siteNeed_ofPolicy (P : ShorLoweringPolicy) (R : Rule) (wx wz : ℕ) :
    siteNeed (ofPolicy P) R wx wz = _root_.Shor.Balanced.siteNeed P R wx wz := by
  unfold siteNeed _root_.Shor.Balanced.siteNeed
  split_ifs
  · cases R.plan wx wz <;> simp [planNeed_ofPolicy]
  · cases R.plan wz wx <;> simp [planNeed_ofPolicy]
  · rfl

theorem fitsB_ofPolicy (P : ShorLoweringPolicy) :
    ∀ (bs : List Block) (t : ℕ) (x z : ExtReg),
      fitsB (ofPolicy P) bs t x z = _root_.Shor.Balanced.fitsB P bs t x z := by
  intro bs
  induction bs with
  | nil => intro t x z; rfl
  | cons b bs ih =>
      intro t x z
      simp only [fitsB, _root_.Shor.Balanced.fitsB, ih]
      all_goals rfl

theorem siteGate_ofPolicy (P : ShorLoweringPolicy) (R : Rule) (c : Ctl) (φ : Angle) (x z : ExtReg) :
    siteGate (ofPolicy P) R c φ x z = _root_.Shor.Balanced.siteGate P R c φ x z := by
  unfold siteGate _root_.Shor.Balanced.siteGate
  split_ifs
  · cases R.plan x.width z.width <;> simp [fitsB_ofPolicy]
  · cases R.plan z.width x.width <;> simp [fitsB_ofPolicy]
  · rfl

/-- **At the policy instance the pass is upstream's `Balanced.balance`.** -/
theorem balance_ofPolicy (P : ShorLoweringPolicy) (R : Rule) :
    ∀ G : Gate, balance (ofPolicy P) R G = _root_.Shor.Balanced.balance P R G := by
  intro G
  induction G with
  | seq U V ihU ihV => simp only [balance, _root_.Shor.Balanced.balance, ihU, ihV]
  | adj U ih => simp only [balance, _root_.Shor.Balanced.balance, ih]
  | SignedPhaseProd φ x z => exact siteGate_ofPolicy P R .none φ x z
  | CSignedPhaseProd q φ x z => exact siteGate_ofPolicy P R (.ctrl q) φ x z
  | id | H _ | X _ | CNOT _ _ | Toffoli _ _ _ | QFT _ | RadixReverse _ _ | CmpGeConst _ _ _ _
  | CSubConst _ _ _ _ | ShiftL _ _ | ShiftR _ _ | Negate _ | AddScaled _ _ _ _ | zeroExtend _ _
  | signExtend _ _ | zeroDealloc _ _ | signDealloc _ _ | idealCtrlModMul _ _ _ _ => rfl

/-! ## Static workspace -/

/-- `L`'s static predicate for a product of kind `c`. -/
def CtlOK (L : PhaseProductLowerer) : Ctl → ExtReg → ExtReg → Prop
  | .none, x, z => L.WorkspaceOK x z
  | .ctrl q, x, z => L.CWorkspaceOK q x z

theorem CtlOK.gateOK {L : PhaseProductLowerer} {c : Ctl} {φ : Angle} {x z : ExtReg}
    (h : CtlOK L c x z) : L.GateWorkspaceOK (c.gate φ x z) := by
  cases c <;> exact h

theorem CtlOK.disjoint {L : PhaseProductLowerer} {c : Ctl} {x z : ExtReg} (h : CtlOK L c x z) :
    ExtReg.OwnedDisjoint x z := by
  cases c with
  | none => exact h.owned_disjoint
  | ctrl q => exact h.owned_disjoint

theorem CtlOK.away {L : PhaseProductLowerer} {c : Ctl} {x z : ExtReg} (h : CtlOK L c x z) :
    c.Away x z := by
  cases c with
  | none => trivial
  | ctrl q => exact h.control_disjoint

theorem fitsB_nil {L : PhaseProductLowerer} {t : ℕ} {x z : ExtReg} :
    fitsB L [] t x z = true ↔
      x.width ≤ t ∧ z.width ≤ t ∧ (t - x.width) + (L.need t t).1 ≤ x.capacity ∧
        (t - z.width) + (L.need t t).2 ≤ z.capacity := by
  simp [fitsB, and_assoc]

theorem fitsB_cons {L : PhaseProductLowerer} {b : Block} {bs : List Block} {t : ℕ} {x z : ExtReg} :
    fitsB L (b :: bs) t x z = true ↔
      b.w < x.width ∧ b.w + 1 ≤ b.t ∧ z.width ≤ b.t ∧
        (b.t - b.w) + (L.need b.t b.t).1 ≤ x.capacity ∧
        (b.t - z.width) + (L.need b.t b.t).2 ≤ z.capacity ∧
        fitsB L bs t (highPart x b.w) z = true := by
  simp [fitsB, and_assoc]

/-- One block product's static workspace, from the fit numbers. -/
theorem blockOK {L : PhaseProductLowerer} {c : Ctl} {x z X : ExtReg} (a d t : ℕ)
    (hX : X.ownedQubits ⊆ x.ownedQubits)
    (hXw : X.width + a = t) (hzw : z.width + d = t)
    (hxa : a + (L.need t t).1 ≤ X.capacity)
    (hzd : d + (L.need t t).2 ≤ z.capacity)
    (hd : ExtReg.OwnedDisjoint x z) (hc : c.Away x z) :
    CtlOK L c (X.grow a) (z.grow d) := by
  have hXa : X.CanGrow a := by unfold ExtReg.CanGrow; omega
  have hzd' : z.CanGrow d := by unfold ExtReg.CanGrow; omega
  have base : L.WorkspaceOK (X.grow a) (z.grow d) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [ExtReg.OwnedDisjoint, Gate.ExtReg.ownedQubits_grow, Gate.ExtReg.ownedQubits_grow]
      exact ownedDisjoint_mono hd hX (fun _ h => h)
    · rw [ExtReg.width_grow X a hXa, ExtReg.width_grow z d hzd', hXw, hzw,
        ExtReg.capacity_grow X a hXa]
      omega
    · rw [ExtReg.width_grow X a hXa, ExtReg.width_grow z d hzd', hXw, hzw,
        ExtReg.capacity_grow z d hzd']
      omega
  cases c with
  | none => exact base
  | ctrl q =>
      refine ⟨base, ?_⟩
      show q ∉ (X.grow a).ownedQubits ∧ q ∉ (z.grow d).ownedQubits
      refine ⟨?_, ?_⟩
      · rw [Gate.ExtReg.ownedQubits_grow]; exact fun h => hc.1 (hX h)
      · rw [Gate.ExtReg.ownedQubits_grow]; exact hc.2

theorem lowGate_ok {L : PhaseProductLowerer} {c : Ctl} {φ : Angle} {x z : ExtReg} {w t : ℕ}
    (hw : w < x.width) (ht : w + 1 ≤ t) (hzt : z.width ≤ t)
    (hx : (t - w) + (L.need t t).1 ≤ x.capacity)
    (hz : (t - z.width) + (L.need t t).2 ≤ z.capacity)
    (hd : ExtReg.OwnedDisjoint x z) (hc : c.Away x z) :
    L.GateWorkspaceOK (lowGate c φ x z w t) := by
  refine ⟨trivial, trivial, CtlOK.gateOK ?_, trivial, trivial⟩
  exact blockOK (t - w) (t - z.width) t (lowBlock_owned_sub x w)
    (by rw [lowBlock_width x w (by omega)]; omega) (by omega) (by simpa using hx) hz hd hc

theorem topGate_ok {L : PhaseProductLowerer} {c : Ctl} {φ : Angle} {x z : ExtReg} {t : ℕ}
    (hxt : x.width ≤ t) (hzt : z.width ≤ t)
    (hx : (t - x.width) + (L.need t t).1 ≤ x.capacity)
    (hz : (t - z.width) + (L.need t t).2 ≤ z.capacity)
    (hd : ExtReg.OwnedDisjoint x z) (hc : c.Away x z) :
    L.GateWorkspaceOK (topGate c φ x z t) := by
  refine ⟨trivial, trivial, CtlOK.gateOK ?_, trivial, trivial⟩
  exact blockOK (t - x.width) (t - z.width) t (fun _ h => h) (by omega) (by omega) hx hz hd hc

theorem splitGate_ok (L : PhaseProductLowerer) (c : Ctl) :
    ∀ (bs : List Block) (φ : Angle) (t : ℕ) (x z : ExtReg),
      fitsB L bs t x z = true → ExtReg.OwnedDisjoint x z → c.Away x z →
      L.GateWorkspaceOK (splitGate c φ bs t x z)
  | [], φ, t, x, z, hfit, hd, hc => by
      obtain ⟨h1, h2, h3, h4⟩ := fitsB_nil.mp hfit
      exact topGate_ok h1 h2 h3 h4 hd hc
  | blk :: bs, φ, t, x, z, hfit, hd, hc => by
      obtain ⟨hw, ht, hzt, hx, hz, hrest⟩ := fitsB_cons.mp hfit
      exact ⟨lowGate_ok hw ht hzt hx hz hd hc,
        splitGate_ok L c bs _ t _ z hrest
          (ownedDisjoint_mono hd (highPart_owned_sub x blk.w) (fun _ h => h))
          (ctlAway_mono hc (highPart_owned_sub x blk.w) (fun _ h => h))⟩

theorem siteGate_ok (L : PhaseProductLowerer) (R : Rule) (c : Ctl) (φ : Angle) (x z : ExtReg)
    (h : CtlOK L c x z) : L.GateWorkspaceOK (siteGate L R c φ x z) := by
  unfold siteGate
  split_ifs with h1 h2
  · split
    · split_ifs with hf
      · exact splitGate_ok L c _ φ _ x z hf h.disjoint h.away
      · exact CtlOK.gateOK h
    · exact CtlOK.gateOK h
  · split
    · split_ifs with hf
      · exact splitGate_ok L c _ φ _ z x hf (ownedDisjoint_swap h.disjoint) h.away.swap
      · exact CtlOK.gateOK h
    · exact CtlOK.gateOK h
  · exact CtlOK.gateOK h

/-- **`balance` through `L` needs no more static workspace than its source.** -/
theorem balance_ok (L : PhaseProductLowerer) (R : Rule) :
    ∀ (G : Gate), L.GateWorkspaceOK G → L.GateWorkspaceOK (balance L R G)
  | .seq U V, h => ⟨balance_ok L R U h.1, balance_ok L R V h.2⟩
  | .adj U, h => balance_ok L R U h
  | .SignedPhaseProd φ x z, h => siteGate_ok L R .none φ x z h
  | .CSignedPhaseProd q φ x z, h => siteGate_ok L R (.ctrl q) φ x z h
  | .id, h | .H _, h | .X _, h | .CNOT _ _, h | .Toffoli _ _ _, h | .QFT _, h
  | .RadixReverse _ _, h | .CmpGeConst _ _ _ _, h | .CSubConst _ _ _ _, h | .ShiftL _ _, h
  | .ShiftR _ _, h | .Negate _, h | .AddScaled _ _ _ _, h | .zeroExtend _ _, h
  | .signExtend _ _, h | .zeroDealloc _ _, h | .signDealloc _ _, h
  | .idealCtrlModMul _ _ _ _, h => h

/-! ## Semantics and cleanliness under `L`'s lowering -/

section Semantics

variable (qs : QSemantics) [RegEncoding qs.Basis]

/-- `Balanced.splitGate_ket` for a plan passing `L`'s fit check. -/
theorem splitGate_ket [GateSemanticsFacts qs] (L : PhaseProductLowerer) (c : Ctl) :
    ∀ (bs : List Block) (φ : Angle) (t : ℕ) (x z : ExtReg) (b : qs.Basis),
      fitsB L bs t x z = true → ExtReg.OwnedDisjoint x z → c.Away x z → Clean x z b →
      qs.eval (splitGate c φ bs t x z) (qs.ket b) =
        c.factor φ (extToInt x b) (extToInt z b) b • qs.ket b
  | [], φ, t, x, z, b, hfit, hd, hc, hb => by
      obtain ⟨_, _, hx, hz⟩ := fitsB_nil.mp hfit
      exact topGate_ket qs c φ x z t b (by omega) (by omega) hd hc hb
  | blk :: bs, φ, t, x, z, b, hfit, hd, hc, hb => by
      obtain ⟨hw, ht, _, hx, hz, hrest⟩ := fitsB_cons.mp hfit
      have hd' : ExtReg.OwnedDisjoint (highPart x blk.w) z :=
        ownedDisjoint_mono hd (highPart_owned_sub x blk.w) (fun _ h => h)
      have hc' : c.Away (highPart x blk.w) z := ctlAway_mono hc (highPart_owned_sub x blk.w) (fun _ h => h)
      have hb' : Clean (highPart x blk.w) z b := hb
      simp only [splitGate, QSemantics.eval_seq]
      rw [lowGate_ket qs c φ x z blk.w blk.t b (by omega) ht (by omega) (by omega) hd hc hb,
        QSemantics.eval_smul,
        splitGate_ket L c bs (φ * 2 ^ blk.w) t (highPart x blk.w) z b hrest hd' hc' hb', smul_smul]
      congr 1
      rw [extToInt_split x blk.w hw b]
      unfold _root_.Shor.Balanced.Ctl.factor
      by_cases hon : c.on b = true
      · simp only [hon, ite_true]
        exact phaseFactor_add φ blk.w _ _ _
      · simp [hon]

variable [GateSemanticsFacts qs] [LowerGateClass qs]

theorem clean_seq {L : PhaseProductLowerer} (hP : L.policy.Admissible) {U V : Gate}
    (hw : L.GateWorkspaceOK (U ;; V)) {ψ : qs.State}
    (hU : L.GateWorkspaceCleanState qs U hw.1 ψ)
    (hV : L.GateWorkspaceCleanState qs V hw.2 (qs.eval U ψ)) :
    L.GateWorkspaceCleanState qs (U ;; V) hw ψ := by
  refine ⟨hU, ?_⟩
  rw [lowerGate_correctness qs L hP U hw.1 ψ hU]
  exact hV

theorem clean_gate {L : PhaseProductLowerer} {c : Ctl} {φ : Angle} {x z : ExtReg}
    (hw : L.GateWorkspaceOK (c.gate φ x z)) {ψ : qs.State}
    (h : RecursiveWorkspaceCleanState qs x z ψ) :
    L.GateWorkspaceCleanState qs (c.gate φ x z) hw ψ := by
  cases c <;> exact h

theorem clean_gate_iff {L : PhaseProductLowerer} {c : Ctl} {φ : Angle} {x z : ExtReg}
    (hw : L.GateWorkspaceOK (c.gate φ x z)) {ψ : qs.State} :
    L.GateWorkspaceCleanState qs (c.gate φ x z) hw ψ ↔ RecursiveWorkspaceCleanState qs x z ψ := by
  cases c <;> exact Iff.rfl

theorem lowGate_clean {L : PhaseProductLowerer} (hP : L.policy.Admissible) {c : Ctl} {φ : Angle}
    {x z : ExtReg} {w t : ℕ} (hd : ExtReg.OwnedDisjoint x z)
    (hw : L.GateWorkspaceOK (lowGate c φ x z w t)) {ψ : qs.State}
    (hψ : CleanClosure (Clean x z) ψ) :
    L.GateWorkspaceCleanState qs (lowGate c φ x z w t) hw ψ := by
  unfold lowGate at hw ⊢
  apply clean_seq qs hP hw trivial
  rw [ExtensionSemantics.eval_zeroExtend]
  apply clean_seq qs hP hw.2 trivial
  apply clean_seq qs hP hw.2.2 _ ⟨trivial, trivial⟩
  rw [clean_gate_iff qs]
  refine closure_map qs _ (Q := Clean x z) ?_ hψ
  intro b hb
  refine ⟨1, signExtendBasis z (t - z.width) b, ?_, ?_⟩
  · rw [ExtensionSemantics.eval_signExtend_ket_total, one_smul]
  · apply recClean_of_clean
    apply clean_after_signExtend_right qs _ (clean_grow qs _ hb)
    exact disj_of_owned hd (fun q hq => lowBlock_owned_sub x w
      (reserve_sub_owned _ (grow_reserve_sub_reserve _ _ hq))) (newBits_sub_owned z _)

theorem topGate_clean {L : PhaseProductLowerer} (hP : L.policy.Admissible) {c : Ctl} {φ : Angle}
    {x z : ExtReg} {t : ℕ} (hd : ExtReg.OwnedDisjoint x z)
    (hw : L.GateWorkspaceOK (topGate c φ x z t)) {ψ : qs.State}
    (hψ : CleanClosure (Clean x z) ψ) :
    L.GateWorkspaceCleanState qs (topGate c φ x z t) hw ψ := by
  unfold topGate at hw ⊢
  apply clean_seq qs hP hw trivial
  apply clean_seq qs hP hw.2 trivial
  apply clean_seq qs hP hw.2.2 _ ⟨trivial, trivial⟩
  rw [clean_gate_iff qs]
  have h1 : CleanClosure (Clean (x.grow (t - x.width)) z)
      (qs.eval (Gate.signExtend x (t - x.width)) ψ) := by
    refine closure_map qs _ (Q := Clean x z) ?_ hψ
    intro b hb
    refine ⟨1, signExtendBasis x (t - x.width) b, ?_, ?_⟩
    · rw [ExtensionSemantics.eval_signExtend_ket_total, one_smul]
    · exact clean_after_signExtend_left qs _ hb
        (disj_of_owned' hd (reserve_sub_owned z) (newBits_sub_owned x _))
  refine closure_map qs _ (Q := Clean (x.grow (t - x.width)) z) ?_ h1
  intro b hb
  refine ⟨1, signExtendBasis z (t - z.width) b, ?_, ?_⟩
  · rw [ExtensionSemantics.eval_signExtend_ket_total, one_smul]
  · apply recClean_of_clean
    apply clean_after_signExtend_right qs _ hb
    exact disj_of_owned hd (fun q hq => reserve_sub_owned x (grow_reserve_sub_reserve _ _ hq))
      (newBits_sub_owned z _)

theorem splitGate_clean {L : PhaseProductLowerer} (hP : L.policy.Admissible) (c : Ctl) :
    ∀ (bs : List Block) (φ : Angle) (t : ℕ) (x z : ExtReg),
      fitsB L bs t x z = true → ExtReg.OwnedDisjoint x z → c.Away x z →
      ∀ (hw : L.GateWorkspaceOK (splitGate c φ bs t x z)) (ψ : qs.State),
        CleanClosure (Clean x z) ψ →
        L.GateWorkspaceCleanState qs (splitGate c φ bs t x z) hw ψ
  | [], φ, t, x, z, _, hd, _, hw, ψ, hψ => topGate_clean qs hP hd hw hψ
  | blk :: bs, φ, t, x, z, hfit, hd, hc, hw, ψ, hψ => by
      obtain ⟨hwid, ht, _, hx, hz, hrest⟩ := fitsB_cons.mp hfit
      have hd' : ExtReg.OwnedDisjoint (highPart x blk.w) z :=
        ownedDisjoint_mono hd (highPart_owned_sub x blk.w) (fun _ h => h)
      have hc' : c.Away (highPart x blk.w) z := ctlAway_mono hc (highPart_owned_sub x blk.w) (fun _ h => h)
      apply clean_seq qs hP hw (lowGate_clean qs hP hd hw.1 hψ)
      apply splitGate_clean hP c bs _ t _ z hrest hd' hc' hw.2
      refine closure_map qs _ (Q := Clean x z) ?_ hψ
      intro b hb
      exact ⟨_, b, lowGate_ket qs c φ x z blk.w blk.t b (by omega) ht (by omega) (by omega) hd hc hb, hb⟩

omit [LowerGateClass qs] in
theorem splitGate_eval {L : PhaseProductLowerer} {c : Ctl} {φ : Angle} {bs : List Block} {t : ℕ}
    {x z : ExtReg} (hfit : fitsB L bs t x z = true) (hd : ExtReg.OwnedDisjoint x z) (hc : c.Away x z)
    {ψ : qs.State} (hψ : CleanClosure (Clean x z) ψ) :
    qs.eval (splitGate c φ bs t x z) ψ = qs.eval (c.gate φ x z) ψ :=
  eval_eq_on_closure qs _ _ (fun b hb => by
    rw [splitGate_ket qs L c bs φ t x z b hfit hd hc hb, _root_.Shor.Balanced.Ctl.eval_gate_ket]) hψ

omit [LowerGateClass qs] in
theorem splitGate_eval_swap {L : PhaseProductLowerer} {c : Ctl} {φ : Angle} {bs : List Block}
    {t : ℕ} {x z : ExtReg} (hfit : fitsB L bs t z x = true) (hd : ExtReg.OwnedDisjoint z x)
    (hc : c.Away z x) {ψ : qs.State} (hψ : CleanClosure (Clean z x) ψ) :
    qs.eval (splitGate c φ bs t z x) ψ = qs.eval (c.gate φ x z) ψ :=
  eval_eq_on_closure qs _ _ (fun b hb => by
    rw [splitGate_ket qs L c bs φ t z x b hfit hd hc hb, _root_.Shor.Balanced.Ctl.eval_gate_ket]
    unfold _root_.Shor.Balanced.Ctl.factor; rw [phaseFactor_comm]) hψ

/-- One site: the balanced site is clean-ready and equal to the source site. -/
theorem siteGate_correct {L : PhaseProductLowerer} (hP : L.policy.Admissible) (R : Rule) (c : Ctl)
    (φ : Angle) (x z : ExtReg) (hok : CtlOK L c x z) (ψ : qs.State)
    (hψ : RecursiveWorkspaceCleanState qs x z ψ) :
    L.GateWorkspaceCleanState qs (siteGate L R c φ x z) (siteGate_ok L R c φ x z hok) ψ ∧
      qs.eval (siteGate L R c φ x z) ψ = qs.eval (c.gate φ x z) ψ := by
  have hcl : CleanClosure (Clean x z) ψ := closure_mono qs (fun b hb => clean_of_recClean qs hb) hψ
  have hcl' : CleanClosure (Clean z x) ψ := closure_mono qs (fun b hb => clean_swap qs hb) hcl
  suffices H : ∀ (G' : Gate), siteGate L R c φ x z = G' → ∀ (hw : L.GateWorkspaceOK G'),
      L.GateWorkspaceCleanState qs G' hw ψ ∧ qs.eval G' ψ = qs.eval (c.gate φ x z) ψ from
    H _ rfl _
  intro G' hG hw
  unfold siteGate at hG
  split_ifs at hG with h1 h2
  · split at hG
    · split_ifs at hG with hf
      · subst hG
        exact ⟨splitGate_clean qs hP c _ φ _ x z hf hok.disjoint hok.away hw ψ hcl,
          splitGate_eval qs hf hok.disjoint hok.away hcl⟩
      · subst hG; exact ⟨clean_gate qs hw hψ, rfl⟩
    · subst hG; exact ⟨clean_gate qs hw hψ, rfl⟩
  · split at hG
    · split_ifs at hG with hf
      · subst hG
        exact ⟨splitGate_clean qs hP c _ φ _ z x hf (ownedDisjoint_swap hok.disjoint) hok.away.swap hw ψ hcl',
          splitGate_eval_swap qs hf (ownedDisjoint_swap hok.disjoint) hok.away.swap hcl'⟩
      · subst hG; exact ⟨clean_gate qs hw hψ, rfl⟩
    · subst hG; exact ⟨clean_gate qs hw hψ, rfl⟩
  · subst hG; exact ⟨clean_gate qs hw hψ, rfl⟩

/-- **The pass through `L` preserves the lowering preconditions and the semantics.** -/
theorem balance_correct {L : PhaseProductLowerer} (hP : L.policy.Admissible) (R : Rule) :
    ∀ (G : Gate) (hw : L.GateWorkspaceOK G) (ψ : qs.State),
      L.GateWorkspaceCleanState qs G hw ψ →
      L.GateWorkspaceCleanState qs (balance L R G) (balance_ok L R G hw) ψ ∧
        qs.eval (balance L R G) ψ = qs.eval G ψ := by
  intro G
  induction G with
  | seq U V ihU ihV =>
      intro hw ψ hclean
      obtain ⟨cU, cV⟩ := hclean
      obtain ⟨cbU, eU⟩ := ihU hw.1 ψ cU
      have hLU : LowerGateClass.evalL (qs := qs) (L.lowerGate U hw.1) ψ = qs.eval U ψ :=
        lowerGate_correctness qs L hP U hw.1 ψ cU
      have hLbU : LowerGateClass.evalL (qs := qs)
          (L.lowerGate (balance L R U) (balance_ok L R U hw.1)) ψ = qs.eval U ψ := by
        rw [lowerGate_correctness qs L hP _ _ ψ cbU, eU]
      rw [hLU] at cV
      obtain ⟨cbV, eV⟩ := ihV hw.2 (qs.eval U ψ) cV
      refine ⟨⟨cbU, ?_⟩, ?_⟩
      · change L.GateWorkspaceCleanState qs (balance L R V) (balance_ok L R V hw.2)
          (LowerGateClass.evalL (qs := qs) (L.lowerGate (balance L R U) (balance_ok L R U hw.1)) ψ)
        rw [hLbU]; exact cbV
      · change qs.eval (balance L R U ;; balance L R V) ψ = qs.eval (U ;; V) ψ
        rw [QSemantics.eval_seq, QSemantics.eval_seq, eU, eV]
  | adj U ih =>
      intro hw ψ hclean
      obtain ⟨cb, e⟩ := ih hw (qs.eval (Gate.adj U) ψ) hclean
      have hfwd : qs.eval (balance L R U) (qs.eval (Gate.adj U) ψ) = ψ := by
        rw [e, QSemantics.eval_apply_adj]
      have hback : qs.eval (Gate.adj (balance L R U)) ψ = qs.eval (Gate.adj U) ψ := by
        conv_lhs => rw [← hfwd]
        rw [QSemantics.eval_adj_apply]
      refine ⟨?_, hback⟩
      change L.GateWorkspaceCleanState qs (balance L R U) (balance_ok L R U hw)
        (qs.eval (Gate.adj (balance L R U)) ψ)
      rw [hback]; exact cb
  | SignedPhaseProd φ x z =>
      intro hw ψ hclean
      exact siteGate_correct qs hP R .none φ x z hw ψ hclean
  | CSignedPhaseProd q φ x z =>
      intro hw ψ hclean
      exact siteGate_correct qs hP R (.ctrl q) φ x z hw ψ hclean
  | id | H _ | X _ | CNOT _ _ | Toffoli _ _ _ | QFT _ | RadixReverse _ _ | CmpGeConst _ _ _ _
  | CSubConst _ _ _ _ | ShiftL _ _ | ShiftR _ _ | Negate _ | AddScaled _ _ _ _ | zeroExtend _ _
  | signExtend _ _ | zeroDealloc _ _ | signDealloc _ _ | idealCtrlModMul _ _ _ _ =>
      intro hw ψ hclean
      exact ⟨hclean, rfl⟩

/-- **End-to-end lowering with the balanced split through `L`**: `L.lowerGate`, run on the
balanced circuit, implements the source circuit under its own static and dynamic preconditions. -/
theorem lowerGate_balance_correctness (L : PhaseProductLowerer) (hP : L.policy.Admissible) (R : Rule)
    (G : Gate) (hw : L.GateWorkspaceOK G) (ψ : qs.State)
    (hclean : L.GateWorkspaceCleanState qs G hw ψ) :
    LowerGateClass.evalL (qs := qs) (L.lowerGate (balance L R G) (balance_ok L R G hw)) ψ =
      qs.eval G ψ := by
  obtain ⟨cb, e⟩ := balance_correct qs hP R G hw ψ hclean
  rw [lowerGate_correctness qs L hP _ _ ψ cb, e]

end Semantics

end Balanced

end PhaseProductLowerer

end Shor
