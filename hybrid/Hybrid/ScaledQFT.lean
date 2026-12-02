import Hybrid.PolicyQFT

/-!
# The scaled transform `a = −M` is ForShor's QFT plan with scaled angles (lemma 10s)

## Census

* `lowTally f g`: the additive, adjoint-blind tally of a `LowGate` by a function `f` on its atoms
  (`seq ↦ +`, `adj ↦` unchanged, `id ↦ 0`). Every gate count of a `LowGate` is such a tally.
* `Census`: one counter per `LowGate` atom constructor; `census g = lowTally censusAtom g` counts
  the atoms of `g` by constructor (an adjoint counts like its body, `RadixReverse r m` counts one).
  The gate fields `h`, `x`, `cnot`, `toffoli`, `rz` of ForShor's `LowGate.resources M` are tallies too
  (`resources_*_eq_lowTally`).

## Angles

* `eraseAngles g`: `g` with every `Phase q θ` replaced by `Phase q 0`. Two gates with the same
  erasure are the same circuit **node for node** except for rotation angles; every angle-blind tally
  (`census`, the gate fields of `resources`) agrees on them (`lowTally_eraseAngles`).
* **Angle independence of the policy products** (`eraseAngles_lowerSignedPhaseProd`): for every
  policy `P`, `Policy.lowerSignedPhaseProd P φ x z` and `… φ' x z` have the same erasure. By
  strong induction on `phaseInputSize x z` through ForShor's dispatcher `Policy.signedPlanOf`: the
  policy's choice and the shrink test read the widths only, the allocation and deallocation plans do
  not mention the angle, the annotated body passes `φ · coeff` to its children, and the naive leaf
  is a list of `CPhase`s whose shape does not depend on the angle. Hence the same for the unsigned
  macro plan `Policy.phaseProdUsingPlan` (`eraseAngles_phaseProdUsingPlan`), i.e. for every
  `policyProduct` (`eraseAngles_policyProduct`).

## Lemma 10s

* `scaledQFTLowering P a r X Z h`: ForShor's lowered QFT plan recursion (`lowerQFTPlan (Policy.qftPlan
  P r X Z h)`) with the twiddle `lowerGateRec (Policy.phaseProdUsingPlan P (a · qftPhi n) ws)` in place
  of `… (qftPhi n) …` (same workspace `h.phaseWorkspace`, same children, same radix reversal).
  At `a = 1` it **is** `lowerQFTPlan (Policy.qftPlan …)` (`scaledQFTLowering_one`).
* **`scaledCT_policy_eq_scaledQFTLowering`**: the hybrid's scaled transform with the policy middle,
  `scaledCT (policyMiddle P pl) a r`, equals `scaledQFTLowering P a r pl.X pl.Z h` as a `LowGate`, for
  every `a` (in particular `a = −M`), under ForShor's own static condition `Policy.QFTWorkspaceOK`.
* **`eraseAngles_scaledCT_policy`**: its erasure is that of `lowerQFTPlan (Policy.qftPlan P r pl.X pl.Z h)`,
  so (`census_scaledCT_policy`, `lowTally_scaledCT_policy`) every angle-blind count of the scaled
  transform is that of ForShor's `qft(|r|)` on the same pools: the `scaled_qft` template's census is
  `qft(w)`'s.
-/

namespace Hybrid

open Shor ArithmeticAQFT Operations

/-! ## Tallies and the census -/

/-- The additive, adjoint-blind tally of a `LowGate` by a function on its atoms. -/
def lowTally {α : Type*} [AddCommMonoid α] (f : LowGate → α) : LowGate → α
  | .id => 0
  | .seq U V => lowTally f U + lowTally f V
  | .adj U => lowTally f U
  | .H q => f (.H q)
  | .X q => f (.X q)
  | .Phase q θ => f (.Phase q θ)
  | .CNOT a b => f (.CNOT a b)
  | .Toffoli a b c => f (.Toffoli a b c)
  | .ShiftL r n => f (.ShiftL r n)
  | .ShiftR r n => f (.ShiftR r n)
  | .Negate r => f (.Negate r)
  | .AddScaled d s b n => f (.AddScaled d s b n)
  | .zeroExtend r n => f (.zeroExtend r n)
  | .signExtend r n => f (.signExtend r n)
  | .zeroDealloc r n => f (.zeroDealloc r n)
  | .signDealloc r n => f (.signDealloc r n)
  | .RadixReverse r m => f (.RadixReverse r m)

section Tally
variable {α : Type*} [AddCommMonoid α] (f : LowGate → α)

@[simp] theorem lowTally_id : lowTally f .id = 0 := rfl
@[simp] theorem lowTally_seq (U V : LowGate) : lowTally f (U ;; V) = lowTally f U + lowTally f V := rfl
@[simp] theorem lowTally_adj (U : LowGate) : lowTally f U.adj = lowTally f U := rfl

/-- The tally of a right-nested sequence of a list. -/
theorem lowTally_sequence (l : List LowGate) :
    lowTally f (LowGate.sequence l) = (l.map (lowTally f)).sum := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    change lowTally f g + lowTally f (LowGate.sequence l) = _
    rw [ih, List.map_cons, List.sum_cons]

end Tally

/-- Atom counts of a `LowGate`, one counter per atom constructor. -/
@[ext] structure Census where
  h : ℕ := 0
  x : ℕ := 0
  phase : ℕ := 0
  cnot : ℕ := 0
  toffoli : ℕ := 0
  shiftL : ℕ := 0
  shiftR : ℕ := 0
  negate : ℕ := 0
  addScaled : ℕ := 0
  zeroExtend : ℕ := 0
  signExtend : ℕ := 0
  zeroDealloc : ℕ := 0
  signDealloc : ℕ := 0
  radixReverse : ℕ := 0
deriving DecidableEq, Repr

instance : Add Census where
  add a b :=
    { h := a.h + b.h, x := a.x + b.x, phase := a.phase + b.phase, cnot := a.cnot + b.cnot,
      toffoli := a.toffoli + b.toffoli, shiftL := a.shiftL + b.shiftL,
      shiftR := a.shiftR + b.shiftR, negate := a.negate + b.negate,
      addScaled := a.addScaled + b.addScaled, zeroExtend := a.zeroExtend + b.zeroExtend,
      signExtend := a.signExtend + b.signExtend, zeroDealloc := a.zeroDealloc + b.zeroDealloc,
      signDealloc := a.signDealloc + b.signDealloc, radixReverse := a.radixReverse + b.radixReverse }

instance : Zero Census := ⟨{}⟩

instance : AddCommMonoid Census where
  add_assoc a b c := by ext <;> exact Nat.add_assoc _ _ _
  zero_add a := by ext <;> exact Nat.zero_add _
  add_zero a := by ext <;> exact Nat.add_zero _
  add_comm a b := by ext <;> exact Nat.add_comm _ _
  nsmul := nsmulRec

/-- The census of one atom. -/
def censusAtom : LowGate → Census
  | .H _ => { h := 1 }
  | .X _ => { x := 1 }
  | .Phase _ _ => { phase := 1 }
  | .CNOT _ _ => { cnot := 1 }
  | .Toffoli _ _ _ => { toffoli := 1 }
  | .ShiftL _ _ => { shiftL := 1 }
  | .ShiftR _ _ => { shiftR := 1 }
  | .Negate _ => { negate := 1 }
  | .AddScaled _ _ _ _ => { addScaled := 1 }
  | .zeroExtend _ _ => { zeroExtend := 1 }
  | .signExtend _ _ => { signExtend := 1 }
  | .zeroDealloc _ _ => { zeroDealloc := 1 }
  | .signDealloc _ _ => { signDealloc := 1 }
  | .RadixReverse _ _ => { radixReverse := 1 }
  | _ => 0

/-- **The census**: atom counts by `LowGate` constructor. -/
def census (g : LowGate) : Census := lowTally censusAtom g

/-! ## ForShor's resource fields are tallies -/

section Resources
variable (M : LowGateResourceModel)

theorem resources_h_eq_lowTally (g : LowGate) :
    (LowGate.resources M g).h = lowTally (fun a => (LowGate.resources M a).h) g := by
  induction g with
  | seq U V ihU ihV => simp only [LowGate.resources, GateResources.seq, ihU, ihV, lowTally]
  | adj U ih => simp only [LowGate.resources, ih, lowTally]
  | id => rfl
  | _ => rfl

theorem resources_x_eq_lowTally (g : LowGate) :
    (LowGate.resources M g).x = lowTally (fun a => (LowGate.resources M a).x) g := by
  induction g with
  | seq U V ihU ihV => simp only [LowGate.resources, GateResources.seq, ihU, ihV, lowTally]
  | adj U ih => simp only [LowGate.resources, ih, lowTally]
  | id => rfl
  | _ => rfl

theorem resources_cnot_eq_lowTally (g : LowGate) :
    (LowGate.resources M g).cnot = lowTally (fun a => (LowGate.resources M a).cnot) g := by
  induction g with
  | seq U V ihU ihV => simp only [LowGate.resources, GateResources.seq, ihU, ihV, lowTally]
  | adj U ih => simp only [LowGate.resources, ih, lowTally]
  | id => rfl
  | _ => rfl

theorem resources_toffoli_eq_lowTally (g : LowGate) :
    (LowGate.resources M g).toffoli = lowTally (fun a => (LowGate.resources M a).toffoli) g := by
  induction g with
  | seq U V ihU ihV => simp only [LowGate.resources, GateResources.seq, ihU, ihV, lowTally]
  | adj U ih => simp only [LowGate.resources, ih, lowTally]
  | id => rfl
  | _ => rfl

theorem resources_rz_eq_lowTally (g : LowGate) :
    (LowGate.resources M g).rz = lowTally (fun a => (LowGate.resources M a).rz) g := by
  induction g with
  | seq U V ihU ihV => simp only [LowGate.resources, GateResources.seq, ihU, ihV, lowTally]
  | adj U ih => simp only [LowGate.resources, ih, lowTally]
  | id => rfl
  | _ => rfl

end Resources

/-! ## Angle erasure -/

/-- `g` with every rotation angle set to `0`. -/
def eraseAngles : LowGate → LowGate
  | .seq U V => .seq (eraseAngles U) (eraseAngles V)
  | .adj U => .adj (eraseAngles U)
  | .Phase q _ => .Phase q 0
  | g => g

/-- An atom function that does not read rotation angles. -/
def AngleBlind {α : Type*} (f : LowGate → α) : Prop := ∀ q θ, f (.Phase q θ) = f (.Phase q 0)

/-- Angle-blind tallies cannot see the angles. -/
theorem lowTally_eraseAngles {α : Type*} [AddCommMonoid α] {f : LowGate → α} (hf : AngleBlind f)
    (g : LowGate) : lowTally f (eraseAngles g) = lowTally f g := by
  induction g with
  | seq U V ihU ihV =>
    change lowTally f (eraseAngles U) + lowTally f (eraseAngles V) = _
    rw [ihU, ihV]
    rfl
  | adj U ih => exact ih
  | Phase q θ => exact (hf q θ).symm
  | _ => rfl

theorem censusAtom_angleBlind : AngleBlind censusAtom := fun _ _ => rfl

/-- Gates with the same erasure have the same angle-blind tallies. -/
theorem lowTally_eq_of_eraseAngles {α : Type*} [AddCommMonoid α] {f : LowGate → α}
    (hf : AngleBlind f) {g g' : LowGate} (h : eraseAngles g = eraseAngles g') :
    lowTally f g = lowTally f g' := by
  rw [← lowTally_eraseAngles hf g, h, lowTally_eraseAngles hf g']

theorem census_eq_of_eraseAngles {g g' : LowGate} (h : eraseAngles g = eraseAngles g') :
    census g = census g' :=
  lowTally_eq_of_eraseAngles censusAtom_angleBlind h

private theorem erase_seq {a a' b b' : LowGate} (ha : eraseAngles a = eraseAngles a')
    (hb : eraseAngles b = eraseAngles b') : eraseAngles (a ;; b) = eraseAngles (a' ;; b') := by
  change LowGate.seq _ _ = LowGate.seq _ _
  rw [ha, hb]

theorem eraseAngles_sequence (l : List LowGate) :
    eraseAngles (LowGate.sequence l) = LowGate.sequence (l.map eraseAngles) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    change LowGate.seq _ (eraseAngles (LowGate.sequence l)) = _
    rw [ih]
    rfl

theorem eraseAngles_CPhase (a b : ℕ) (θ θ' : Angle) :
    eraseAngles (LowGate.CPhase a b θ) = eraseAngles (LowGate.CPhase a b θ') := by
  unfold LowGate.CPhase
  split_ifs <;> rfl

/-- The naive leaf's shape does not depend on the angle. -/
theorem eraseAngles_naiveSigned (φ φ' : Angle) (x z : ExtReg) :
    eraseAngles (LowGate.Naive_SignedPhaseProd φ x z) =
      eraseAngles (LowGate.Naive_SignedPhaseProd φ' x z) := by
  unfold LowGate.Naive_SignedPhaseProd LowGate.naiveSignedPhaseGates
  rw [eraseAngles_sequence, eraseAngles_sequence, List.map_flatMap, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro a _
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro b _
  exact eraseAngles_CPhase _ _ _ _

/-! ## Angle independence of ForShor's policy products -/

section PolicyAngle
variable (P : ShorLoweringPolicy)

/-- The annotated body: children called with `φ · coeff` and arbitrary other angles. -/
theorem eraseAngles_annotatedBody {k : ℕ} {hk : 1 < k} (initSize : ℕ) (φ φ' : Angle)
    (c : Fin (q k) → ℚ) (st : LayoutState k)
    (rec rec' : ∀ (i : Fin k) (θ : Angle),
      PhaseLoweringPlan P initSize (Gate.SignedPhaseProd θ (st.xslot i) (st.zslot i)))
    (h : ∀ i θ θ', eraseAngles (lowerGateRec (rec i θ)) = eraseAngles (lowerGateRec (rec' i θ'))) :
    ∀ ops : List (AnnotatedOp k),
      eraseAngles (lowerGateRec
          (planCompileAnnotatedOpsToSignedGateAux (hk := hk) initSize φ c st rec ops)) =
        eraseAngles (lowerGateRec
          (planCompileAnnotatedOpsToSignedGateAux (hk := hk) initSize φ' c st rec' ops))
  | [] => rfl
  | ⟨op, t⟩ :: rest => by
    have ih := eraseAngles_annotatedBody (hk := hk) initSize φ φ' c st rec rec' h rest
    cases op with
    | shiftL i n => exact erase_seq rfl (erase_seq rfl ih)
    | shiftR i n => exact erase_seq rfl (erase_seq rfl ih)
    | negate i => exact erase_seq rfl (erase_seq rfl ih)
    | addScaled d s b n => exact erase_seq rfl (erase_seq rfl ih)
    | phaseProduct i =>
      cases t with
      | none => exact ih
      | some l => exact erase_seq (h i _ _) ih

/-- One recursive level: allocations, the annotated body, deallocations. -/
theorem eraseAngles_stepPlan (T : ToomCookTable) (φ φ' : Angle) (x z : ExtReg)
    (layout : Gate.PhaseProductLayout x z T.k)
    (rec rec' : let src := initSignedLayoutState layout
      let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
      ∀ (i : Fin T.k) (theta : Angle),
        PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
          (Gate.SignedPhaseProd theta (dst.xslot i) (dst.zslot i)))
    (h : ∀ i θ θ', eraseAngles (lowerGateRec (rec i θ)) = eraseAngles (lowerGateRec (rec' i θ'))) :
    eraseAngles (lowerGateRec (Policy.stepPlan P T φ x z layout rec)) =
      eraseAngles (lowerGateRec (Policy.stepPlan P T φ' x z layout rec')) :=
  erase_seq rfl (erase_seq (eraseAngles_annotatedBody P _ φ φ' _ _ rec rec' h _) rfl)

/-- The dispatcher at one node, given the claim for every strictly smaller input size. -/
theorem eraseAngles_lowerSignedPhaseProd_step (x z : ExtReg)
    (ih : ∀ x' z' : ExtReg, phaseInputSize x' z' < phaseInputSize x z → ∀ θ θ' : Angle,
      eraseAngles (Policy.lowerSignedPhaseProd P θ x' z') =
        eraseAngles (Policy.lowerSignedPhaseProd P θ' x' z'))
    (φ φ' : Angle) :
    eraseAngles (Policy.lowerSignedPhaseProd P φ x z) =
      eraseAngles (Policy.lowerSignedPhaseProd P φ' x z) := by
  rcases ho : P.choose (phaseInputSize x z) with _ | T
  · rw [Policy.lowerSignedPhaseProd_eq_of P φ x z (phaseInputSize x z) none ho,
      Policy.lowerSignedPhaseProd_eq_of P φ' x z (phaseInputSize x z) none ho,
      Policy.signedPlanOf, Policy.signedPlanOf]
    exact eraseAngles_naiveSigned φ φ' x z
  · rw [Policy.lowerSignedPhaseProd_eq_of P φ x z (phaseInputSize x z) (some T) ho,
      Policy.lowerSignedPhaseProd_eq_of P φ' x z (phaseInputSize x z) (some T) ho,
      Policy.signedPlanOf, Policy.signedPlanOf]
    by_cases hrec : nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
    · simp only [hrec, ↓reduceDIte]
      refine eraseAngles_stepPlan P T φ φ' x z _ _ _ ?_
      intro i θ θ'
      rw [← Policy.lowerSignedPhaseProd_eq_of, ← Policy.lowerSignedPhaseProd_eq_of]
      exact ih _ _ (lt_of_le_of_lt (phaseInputSize_target_le_by P.widthRule _ T.ops i) hrec) θ θ'
    · simp only [hrec, ↓reduceDIte]
      exact eraseAngles_naiveSigned φ φ' x z

/-- **Angle independence of ForShor's policy-lowered signed phase product.** -/
theorem eraseAngles_lowerSignedPhaseProd (φ φ' : Angle) (x z : ExtReg) :
    eraseAngles (Policy.lowerSignedPhaseProd P φ x z) =
      eraseAngles (Policy.lowerSignedPhaseProd P φ' x z) := by
  suffices H : ∀ n (x z : ExtReg), phaseInputSize x z = n → ∀ θ θ' : Angle,
      eraseAngles (Policy.lowerSignedPhaseProd P θ x z) =
        eraseAngles (Policy.lowerSignedPhaseProd P θ' x z) from H _ x z rfl φ φ'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro x z hn
    exact eraseAngles_lowerSignedPhaseProd_step P x z
      (fun x' z' hlt => ihn _ (hn ▸ hlt) x' z' rfl)

/-- The unsigned macro plan, lowered: the two zero extensions, the signed product on the grown
operands, the two deallocations. -/
theorem lowerGateRec_phaseProdUsingPlan (θ : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    lowerGateRec (Policy.phaseProdUsingPlan P θ ws) =
      (LowGate.zeroExtend ws.xExt 1 ;; LowGate.zeroExtend ws.zExt 1 ;;
        Policy.lowerSignedPhaseProd P θ (ws.xExt.grow 1) (ws.zExt.grow 1) ;;
        LowGate.zeroDealloc ws.zExt 1 ;; LowGate.zeroDealloc ws.xExt 1) := rfl

/-- The policy's plan of the unsigned macro is ForShor's `Policy.lowerGate` of the macro. -/
theorem lowerGateRec_phaseProdUsingPlan_eq_lowerGate (θ : Angle) {x z : Reg}
    (ws : Gate.PhaseProdWorkspace x z) (hws : Policy.GateWorkspaceOK P (Gate.PhaseProdUsing θ x z ws)) :
    lowerGateRec (Policy.phaseProdUsingPlan P θ ws) = Policy.lowerGate P (Gate.PhaseProdUsing θ x z ws) hws :=
  rfl

theorem eraseAngles_phaseProdUsingPlan (θ θ' : Angle) {x z : Reg} (ws : Gate.PhaseProdWorkspace x z) :
    eraseAngles (lowerGateRec (Policy.phaseProdUsingPlan P θ ws)) =
      eraseAngles (lowerGateRec (Policy.phaseProdUsingPlan P θ' ws)) := by
  rw [lowerGateRec_phaseProdUsingPlan, lowerGateRec_phaseProdUsingPlan]
  exact erase_seq rfl (erase_seq rfl
    (erase_seq (eraseAngles_lowerSignedPhaseProd P θ θ' _ _) rfl))

/-- **Every policy product has an angle-independent shape.** -/
theorem eraseAngles_policyProduct (pl : PolicyPools) {x z : Reg} (h : PoolFit P pl x z)
    (θ θ' : Angle) :
    eraseAngles (policyProduct P pl h θ) = eraseAngles (policyProduct P pl h θ') :=
  eraseAngles_phaseProdUsingPlan P θ θ' h.workspace

theorem census_policyProduct (pl : PolicyPools) {x z : Reg} (h : PoolFit P pl x z) (θ θ' : Angle) :
    census (policyProduct P pl h θ) = census (policyProduct P pl h θ') :=
  census_eq_of_eraseAngles (eraseAngles_policyProduct P pl h θ θ')

end PolicyAngle

/-! ## Lemma 10s -/

/-- **ForShor's lowered QFT plan recursion with the twiddle angle scaled by `a`.** -/
def scaledQFTLowering (P : ShorLoweringPolicy) (a : ℤ) (r X Z : Reg)
    (h : Policy.QFTWorkspaceOK P r X Z) : LowGate :=
  if h0 : regSize r = 0 then .id
  else if h1 : regSize r = 1 then .H (r.lowQubit (by omega))
  else
    scaledQFTLowering P a (rightReg r) X Z (h.right (by omega)) ;;
    lowerGateRec (Policy.phaseProdUsingPlan P ((a : ℚ) * qftPhi (regSize r))
      (h.phaseWorkspace (by omega))) ;;
    scaledQFTLowering P a (leftReg r) X Z (h.left (by omega)) ;;
    .RadixReverse r (regSize r / 2)
termination_by regSize r
decreasing_by
  · rw [regSize_rightReg]
    apply Nat.sub_lt (by omega)
    exact Nat.div_pos (by omega) (by decide)
  · rw [regSize_leftReg]
    exact Nat.div_lt_self (by omega) (by decide)

section Scaled
variable (P : ShorLoweringPolicy)

theorem scaledQFTLowering_of_two_le (a : ℤ) (r X Z : Reg) (h : Policy.QFTWorkspaceOK P r X Z)
    (h2 : 2 ≤ regSize r) :
    scaledQFTLowering P a r X Z h =
      (scaledQFTLowering P a (rightReg r) X Z (h.right h2) ;;
        lowerGateRec (Policy.phaseProdUsingPlan P ((a : ℚ) * qftPhi (regSize r)) (h.phaseWorkspace h2)) ;;
        scaledQFTLowering P a (leftReg r) X Z (h.left h2) ;;
        .RadixReverse r (regSize r / 2)) := by
  have h0 : regSize r ≠ 0 := by omega
  have h1 : regSize r ≠ 1 := by omega
  rw [scaledQFTLowering]
  simp only [h0, h1, ↓reduceDIte]

/-- The scaled split angle in ForShor's form. -/
theorem ctAngle_scaled (a : ℤ) (r : Reg) : 2 * (a : ℚ) / (ASize r : ℚ) = (a : ℚ) * qftPhi (regSize r) := by
  simp only [qftPhi, ASize]
  push_cast
  ring

/-- **Lemma 10s.** With the policy middle on pools meeting ForShor's static QFT condition, the
hybrid's scaled transform at any `a` is, as a `LowGate`, ForShor's QFT plan recursion with the twiddle
angle `a · qftPhi n`. -/
theorem scaledCT_policy_eq_scaledQFTLowering (pl : PolicyPools) (a : ℤ) (r : Reg)
    (h : Policy.QFTWorkspaceOK P r pl.X pl.Z) :
    scaledCT (policyMiddle P pl) a r = scaledQFTLowering P a r pl.X pl.Z h := by
  by_cases h0 : regSize r = 0
  · rw [scaledCT, scaledQFTLowering]
    simp only [h0, ↓reduceDIte]
  by_cases h1 : regSize r = 1
  · rw [scaledCT, scaledQFTLowering]
    simp only [h1, ↓reduceDIte]
  have hlarge : 2 ≤ regSize r := by omega
  have hfit := PoolFit.of_qftWorkspaceOK h hlarge
  rw [scaledQFTLowering_of_two_le P a r pl.X pl.Z h hlarge, scaledCT_of_two_le _ _ r hlarge,
    ctAngle_scaled, policyMiddle_of_fit P pl hfit,
    scaledCT_policy_eq_scaledQFTLowering pl a (rightReg r) (h.right hlarge),
    scaledCT_policy_eq_scaledQFTLowering pl a (leftReg r) (h.left hlarge)]
  rfl
termination_by regSize r
decreasing_by
  · rw [regSize_rightReg]
    apply Nat.sub_lt (by omega)
    exact Nat.div_pos (by omega) (by decide)
  · rw [regSize_leftReg]
    exact Nat.div_lt_self (by omega) (by decide)

/-- At `a = 1` the scaled recursion is ForShor's lowered QFT plan. -/
theorem scaledQFTLowering_one (r X Z : Reg) (h : Policy.QFTWorkspaceOK P r X Z) :
    scaledQFTLowering P 1 r X Z h = lowerQFTPlan (Policy.qftPlan P r X Z h) := by
  rw [← scaledCT_policy_eq_scaledQFTLowering P ⟨X, Z, h.work_disjoint⟩ 1 r h,
    scaledCT_policy_eq_lowerQFTPlan P ⟨X, Z, h.work_disjoint⟩ r h]

/-- The scaled recursions at any two `a` agree node for node up to rotation angles. -/
theorem eraseAngles_scaledQFTLowering (a a' : ℤ) (r X Z : Reg) (h : Policy.QFTWorkspaceOK P r X Z) :
    eraseAngles (scaledQFTLowering P a r X Z h) = eraseAngles (scaledQFTLowering P a' r X Z h) := by
  by_cases h0 : regSize r = 0
  · rw [scaledQFTLowering, scaledQFTLowering]
    simp only [h0, ↓reduceDIte]
  by_cases h1 : regSize r = 1
  · rw [scaledQFTLowering, scaledQFTLowering]
    simp only [h1, ↓reduceDIte]
  have hlarge : 2 ≤ regSize r := by omega
  rw [scaledQFTLowering_of_two_le P a r X Z h hlarge, scaledQFTLowering_of_two_le P a' r X Z h hlarge]
  exact erase_seq (eraseAngles_scaledQFTLowering a a' (rightReg r) X Z (h.right hlarge))
    (erase_seq (eraseAngles_phaseProdUsingPlan P _ _ _)
      (erase_seq (eraseAngles_scaledQFTLowering a a' (leftReg r) X Z (h.left hlarge)) rfl))
termination_by regSize r
decreasing_by
  · rw [regSize_rightReg]
    apply Nat.sub_lt (by omega)
    exact Nat.div_pos (by omega) (by decide)
  · rw [regSize_leftReg]
    exact Nat.div_lt_self (by omega) (by decide)

/-- **The scaled transform has the shape of ForShor's QFT** (`a` arbitrary, e.g. `a = −M`): equal
to `lowerQFTPlan (Policy.qftPlan P r pl.X pl.Z h)` up to rotation angles. -/
theorem eraseAngles_scaledCT_policy (pl : PolicyPools) (a : ℤ) (r : Reg)
    (h : Policy.QFTWorkspaceOK P r pl.X pl.Z) :
    eraseAngles (scaledCT (policyMiddle P pl) a r) =
      eraseAngles (lowerQFTPlan (Policy.qftPlan P r pl.X pl.Z h)) := by
  rw [scaledCT_policy_eq_scaledQFTLowering P pl a r h, eraseAngles_scaledQFTLowering P a 1,
    scaledQFTLowering_one]

/-- Every angle-blind tally of the scaled transform is that of ForShor's QFT plan. -/
theorem lowTally_scaledCT_policy {α : Type*} [AddCommMonoid α] {f : LowGate → α} (hf : AngleBlind f)
    (pl : PolicyPools) (a : ℤ) (r : Reg) (h : Policy.QFTWorkspaceOK P r pl.X pl.Z) :
    lowTally f (scaledCT (policyMiddle P pl) a r) =
      lowTally f (lowerQFTPlan (Policy.qftPlan P r pl.X pl.Z h)) :=
  lowTally_eq_of_eraseAngles hf (eraseAngles_scaledCT_policy P pl a r h)

/-- **The `scaled_qft` census is `qft`'s.** -/
theorem census_scaledCT_policy (pl : PolicyPools) (a : ℤ) (r : Reg)
    (h : Policy.QFTWorkspaceOK P r pl.X pl.Z) :
    census (scaledCT (policyMiddle P pl) a r) = census (lowerQFTPlan (Policy.qftPlan P r pl.X pl.Z h)) :=
  lowTally_scaledCT_policy P censusAtom_angleBlind pl a r h

/-- The same for ForShor's resource model: every gate field of `LowGate.resources M` (H, X, CNOT,
Toffoli, Rz) of the scaled transform equals that of ForShor's QFT plan. -/
theorem resources_scaledCT_policy (M : LowGateResourceModel) (pl : PolicyPools) (a : ℤ) (r : Reg)
    (h : Policy.QFTWorkspaceOK P r pl.X pl.Z) :
    let g := scaledCT (policyMiddle P pl) a r
    let q := lowerQFTPlan (Policy.qftPlan P r pl.X pl.Z h)
    (LowGate.resources M g).h = (LowGate.resources M q).h ∧
      (LowGate.resources M g).x = (LowGate.resources M q).x ∧
      (LowGate.resources M g).cnot = (LowGate.resources M q).cnot ∧
      (LowGate.resources M g).toffoli = (LowGate.resources M q).toffoli ∧
      (LowGate.resources M g).rz = (LowGate.resources M q).rz := by
  intro g q
  have e := eraseAngles_scaledCT_policy P pl a r h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [resources_h_eq_lowTally, resources_h_eq_lowTally]
    exact lowTally_eq_of_eraseAngles (fun _ _ => rfl) e
  · rw [resources_x_eq_lowTally, resources_x_eq_lowTally]
    exact lowTally_eq_of_eraseAngles (fun _ _ => rfl) e
  · rw [resources_cnot_eq_lowTally, resources_cnot_eq_lowTally]
    exact lowTally_eq_of_eraseAngles (fun _ _ => rfl) e
  · rw [resources_toffoli_eq_lowTally, resources_toffoli_eq_lowTally]
    exact lowTally_eq_of_eraseAngles (fun _ _ => rfl) e
  · rw [resources_rz_eq_lowTally, resources_rz_eq_lowTally]
    exact lowTally_eq_of_eraseAngles (fun _ _ => rfl) e

end Scaled

#print axioms lowTally_sequence
#print axioms resources_h_eq_lowTally
#print axioms lowTally_eraseAngles
#print axioms eraseAngles_naiveSigned
#print axioms eraseAngles_annotatedBody
#print axioms eraseAngles_stepPlan
#print axioms eraseAngles_lowerSignedPhaseProd
#print axioms lowerGateRec_phaseProdUsingPlan_eq_lowerGate
#print axioms eraseAngles_policyProduct
#print axioms census_policyProduct
#print axioms scaledCT_policy_eq_scaledQFTLowering
#print axioms scaledQFTLowering_one
#print axioms eraseAngles_scaledQFTLowering
#print axioms eraseAngles_scaledCT_policy
#print axioms census_scaledCT_policy
#print axioms resources_scaledCT_policy

end Hybrid
