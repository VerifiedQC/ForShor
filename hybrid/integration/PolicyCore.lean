import HybridCore
import Hybrid.PolicyMiddle
import Hybrid.ApproxCT
import ApproxQFT.Submission.FixtureLayout

/-!
# Policy pools and site fit for the hybrid core (adapter lemma 6)

* `CorePools ctx pl`: the pools sit in `data.reserve.drop 1` (x side) and
  `work.reserve.drop 1` (z side), away from every live bit of the core.
* `ctSplits r`: the operand pairs `scaledCT` passes to its middle on `r`
  (`scaledCT_callsOnly`).
* `coreCalls ctx`: every operand pair `hybridCoreFor ctx s middle p` passes to `middle`
  (`hybridCoreFor_callsOnly`: the core depends on the middle only through these pairs).
* `CoreSitesFit L ctx pl`: `PoolFit L pl x z` on `coreCalls ctx` and on the three roots.
* `coreSites_fit`: under `CoreSitesFit`, every middle call of the core takes the policy branch,
  and the `.id` fallback of `policyMiddle` is dead code in the core.
-/

namespace Hybrid

open Shor ArithmeticAQFT

attribute [local instance] decDisjoint

/-! ## Middle dependence -/

/-- Operand pairs of middle calls. -/
abbrev Sites := List (Reg × Reg)

/-- Two middles agree on every listed operand pair, at every angle. -/
def AgreeOn (S : Sites) (m₁ m₂ : Middle) : Prop :=
  ∀ p ∈ S, ∀ θ, m₁ p.1 p.2 θ = m₂ p.1 p.2 θ

/-- A middle-parameterised circuit only calls its middle on the listed pairs. -/
def CallsOnly (S : Sites) (build : Middle → LowGate) : Prop :=
  ∀ m₁ m₂, AgreeOn S m₁ m₂ → build m₁ = build m₂

namespace CallsOnly

variable {S T : Sites} {f g : Middle → LowGate}

theorem mono (h : CallsOnly S f) (hST : S ⊆ T) : CallsOnly T f :=
  fun m₁ m₂ hm => h m₁ m₂ fun p hp => hm p (hST hp)

theorem const (S : Sites) (c : LowGate) : CallsOnly S fun _ => c :=
  fun _ _ _ => rfl

theorem seq (hf : CallsOnly S f) (hg : CallsOnly T g) :
    CallsOnly (S ++ T) fun m => f m ;; g m := by
  intro m₁ m₂ hm
  have h₁ := hf m₁ m₂ fun p hp => hm p (List.mem_append_left _ hp)
  have h₂ := hg m₁ m₂ fun p hp => hm p (List.mem_append_right _ hp)
  simp only [h₁, h₂]

theorem seq' (hf : CallsOnly S f) (hg : CallsOnly S g) : CallsOnly S fun m => f m ;; g m :=
  (hf.seq hg).mono fun _ hp => by
    rcases List.mem_append.mp hp with h | h <;> exact h

theorem adj (hf : CallsOnly S f) : CallsOnly S fun m => (f m).adj := by
  intro m₁ m₂ hm
  simp only [hf m₁ m₂ hm]

theorem call (x z : Reg) (θ : Angle) : CallsOnly [(x, z)] fun m => m x z θ :=
  fun _ _ hm => hm (x, z) (List.mem_singleton_self _) θ

end CallsOnly

/-! ## The Cooley–Tukey split family -/

/-- The split family of `scaledCT` on `r`, with fuel: the split node `(leftReg r, rightReg r)`
followed by the right and left sub-families, as in the recursion of `scaledCT`. -/
def ctSplitsFuel : ℕ → Reg → Sites
  | 0, _ => []
  | n+1, r =>
    if regSize r ≤ 1 then []
    else (leftReg r, rightReg r) :: (ctSplitsFuel n (rightReg r) ++ ctSplitsFuel n (leftReg r))

/-- Every operand pair `scaledCT middle a r` passes to `middle`. -/
def ctSplits (r : Reg) : Sites := ctSplitsFuel (regSize r) r

private theorem scaledCT_small (m₁ m₂ : Middle) (a : ℤ) (r : Reg) (h : regSize r ≤ 1) :
    scaledCT m₁ a r = scaledCT m₂ a r := by
  by_cases h0 : regSize r = 0
  · have e (m : Middle) : scaledCT m a r = .id := by rw [scaledCT]; simp [h0]
    rw [e, e]
  · have h1 : regSize r = 1 := by omega
    have e (m : Middle) : scaledCT m a r = .H (r.lowQubit (by omega)) := by
      rw [scaledCT]; simp [h1]
    rw [e, e]

private theorem scaledCT_split (m : Middle) (a : ℤ) (r : Reg) (h : ¬ regSize r ≤ 1) :
    scaledCT m a r = (scaledCT m a (rightReg r) ;;
      m (leftReg r) (rightReg r) (2 * (a : ℚ) / ASize r) ;;
      scaledCT m a (leftReg r) ;; .RadixReverse r (regSize r / 2)) := by
  have h0 : regSize r ≠ 0 := by omega
  have h1 : regSize r ≠ 1 := by omega
  rw [scaledCT]
  simp [h0, h1]

private theorem ctSplitsFuel_callsOnly (a : ℤ) :
    ∀ (n : ℕ) (r : Reg), regSize r ≤ n →
      CallsOnly (ctSplitsFuel n r) fun m => scaledCT m a r := by
  intro n
  induction n with
  | zero =>
    intro r hr m₁ m₂ _
    exact scaledCT_small m₁ m₂ a r (by omega)
  | succ n ih =>
    intro r hr
    by_cases hle : regSize r ≤ 1
    · intro m₁ m₂ _
      exact scaledCT_small m₁ m₂ a r hle
    have hR : regSize (rightReg r) ≤ n := by rw [regSize_rightReg]; omega
    have hL : regSize (leftReg r) ≤ n := by rw [regSize_leftReg]; omega
    intro m₁ m₂ hm
    simp only [ctSplitsFuel, hle, ite_false] at hm
    have hnode := hm (leftReg r, rightReg r) (List.mem_cons_self ..)
    have hright := ih (rightReg r) hR m₁ m₂ fun p hp =>
      hm p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
    have hleft := ih (leftReg r) hL m₁ m₂ fun p hp =>
      hm p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))
    show scaledCT m₁ a r = scaledCT m₂ a r
    simp only at hright hleft hnode
    rw [scaledCT_split m₁ a r hle, scaledCT_split m₂ a r hle, hright, hleft, hnode]

theorem scaledCT_callsOnly (a : ℤ) (r : Reg) :
    CallsOnly (ctSplits r) fun m => scaledCT m a r :=
  ctSplitsFuel_callsOnly a (regSize r) r le_rfl

/-- A predicate holds on every executed split of `scaledCT` on `r` iff it holds on the
explicit split family. -/
theorem ctSplits_forall {S : Reg → Reg → Prop} {r : Reg} :
    (∀ p ∈ ctSplits r, S p.1 p.2) → ∀ m₁ m₂ : Middle,
      (∀ x z θ, S x z → m₁ x z θ = m₂ x z θ) → ∀ a, scaledCT m₁ a r = scaledCT m₂ a r :=
  fun h m₁ m₂ hm a => scaledCT_callsOnly a r m₁ m₂ fun p hp θ => hm p.1 p.2 θ (h p hp)

/-! ## Calls of each construction -/

private theorem fourierTranslate_callsOnly {S T : Sites} {F G : Middle → LowGate}
    (hF : CallsOnly S F) (hG : CallsOnly T G) :
    CallsOnly (S ++ T) fun m => fourierTranslate (F m) (G m) := by
  intro m₁ m₂ hm
  have h₁ := hF m₁ m₂ fun p hp => hm p (List.mem_append_left _ hp)
  have h₂ := hG m₁ m₂ fun p hp => hm p (List.mem_append_right _ hp)
  simp only [fourierTranslate, h₁, h₂]

theorem constantTranslation_callsOnly (r : Reg) (c : ℤ) :
    CallsOnly (ctSplits r) fun m => constantTranslation m r c := by
  have h := fourierTranslate_callsOnly (scaledCT_callsOnly 1 r) (CallsOnly.const [] (phaseGradient r c))
  rw [List.append_nil] at h
  exact h

/-- Calls of `scaledTranslation`: the accumulator CT and the product `source × accum`. -/
def translationSites (source accum : Reg) : Sites := ctSplits accum ++ [(source, accum)]

theorem scaledTranslation_callsOnly (a : ℤ) (source accum : Reg) :
    CallsOnly (translationSites source accum) fun m => scaledTranslation m a source accum :=
  fourierTranslate_callsOnly (scaledCT_callsOnly 1 accum) (CallsOnly.call _ _ _)

/-- Calls of Step 3 on `data` with the widened comparison register `wide`:
the comparison CT on `wide`, the subtraction CT on `data`, and the product `flag × data` (P3). -/
def step3Sites (wide data : Reg) (flag : ℕ) : Sites :=
  ctSplits wide ++ translationSites (qubitReg flag) data

theorem step3_callsOnly {data : Reg} {helper flag : ℕ} (layout : Step3.Layout data helper flag)
    (N : ℕ) :
    CallsOnly (step3Sites (Step3.wide layout) data flag) fun m => Step3.step3 m layout N := by
  have hA := constantTranslation_callsOnly (Step3.wide layout) (-(N : ℤ))
  have hcmp : CallsOnly (ctSplits (Step3.wide layout)) fun m => Step3.comparison m layout N := by
    exact ((CallsOnly.const _ (LowGate.CNOT helper flag)).seq'
      (hA.seq' ((CallsOnly.const _ (LowGate.CNOT helper flag)).seq' hA.adj))).seq'
      (CallsOnly.const _ (LowGate.X flag))
  exact hcmp.seq (scaledTranslation_callsOnly (-(N : ℤ)) (qubitReg flag) data)

/-- Calls of the streamed comparator body on layout `l`: accumulator CT, the two
`lowWork × accum` products (P4a/P4b), the `lowWork` CTs, and `highWork × accum` (P4c) iff
`highWork` is nonempty. -/
def streamSites (l : Layout) : Sites :=
  ctSplits l.accum ++ [(l.lowWork, l.accum)] ++ ctSplits l.lowWork ++
    (if regSize l.highWork = 0 then [] else [(l.highWork, l.accum)])

theorem splitTransfer_callsOnly (a : ℤ) (x z : Reg) :
    CallsOnly (ctSplits z ++ [(x, z)] ++ ctSplits x) fun m => splitTransfer m a x z := by
  have hF := scaledCT_callsOnly 1 z
  have hfm : CallsOnly (ctSplits x) fun m => fourierMul m a x :=
    (scaledCT_callsOnly a x).seq' (scaledCT_callsOnly 1 x).adj
  have h := (hF.seq ((CallsOnly.call x z (2 * (a : ℚ) / (ASize x * ASize z))).seq
    (hfm.seq ((CallsOnly.call x z (-2 / (ASize x * ASize z))).seq hF.adj))))
  refine h.mono ?_
  intro p hp
  simp only [List.mem_append, List.mem_singleton] at hp ⊢
  tauto

theorem splitTransferRegion_callsOnly (a : ℤ) (x high z : Reg) :
    CallsOnly (ctSplits z ++ [(x, z)] ++ ctSplits x ++ [(high, z)]) fun m =>
      splitTransferRegion m a x high z := by
  have hF := scaledCT_callsOnly 1 z
  have hfm : CallsOnly (ctSplits x) fun m => fourierMul m a x :=
    (scaledCT_callsOnly a x).seq' (scaledCT_callsOnly 1 x).adj
  have hfirst := (CallsOnly.call high z (2 * (a : ℚ) / ASize z)).seq
    (CallsOnly.call x z (2 * (a : ℚ) / (ASize x * ASize z)))
  have h := (hF.seq (hfirst.seq
    (hfm.seq ((CallsOnly.call x z (-2 / (ASize x * ASize z))).seq hF.adj))))
  refine h.mono ?_
  intro p hp
  simp only [List.mem_append, List.mem_singleton] at hp ⊢
  tauto

theorem streamedComparator_callsOnly (l : Layout) (M : ℕ) :
    CallsOnly (streamSites l) fun m => streamedComparator m l M := by
  have hbody : CallsOnly (streamSites l) fun m => streamBody m l M := by
    unfold streamBody splitTransferWithHigh
    by_cases h : regSize l.highWork = 0
    · simp only [h, ite_true]
      refine (splitTransfer_callsOnly _ _ _).mono ?_
      intro p hp
      simp only [streamSites, h, ite_true, List.mem_append] at hp ⊢
      tauto
    · simp only [h, ite_false]
      refine (splitTransferRegion_callsOnly _ _ _ _).mono ?_
      intro p hp
      simp only [streamSites, h, ite_false, List.mem_append, List.mem_singleton] at hp ⊢
      tauto
  exact (CallsOnly.const _ (maskedCopy l)).seq'
    (hbody.seq' ((CallsOnly.const _ (maskedCopy l)).seq' hbody.adj))

/-! ## The core -/

/-- The register built from a list, when the list has no repetition (`Reg.empty` otherwise). -/
def mkReg (l : List ℕ) : Reg := if h : l.Nodup then ⟨l, h⟩ else Reg.empty

theorem reg_ext' {r s : Reg} (h : r.qubits = s.qubits) : r = s := by
  cases r
  cases s
  cases h
  rfl

/-- The carry-extended data register `(data.grow 1).active` (C2/C3b/R2/R5 operand). -/
abbrev dataCarry (ctx : ArithmeticContext) : Reg := (ctx.data.grow 1).active

/-- Step 3's comparison register `dataCarry ++ [step3Helper]`, independent of the layout
proof. -/
def wideOf (ctx : ArithmeticContext) : Reg := mkReg ((dataCarry ctx).qubits ++ [step3Helper ctx])

theorem wide_eq_wideOf (ctx : ArithmeticContext)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) : Step3.wide s = wideOf ctx := by
  have hnd := (Step3.wide s).nodup
  have hq : (Step3.wide s).qubits = (dataCarry ctx).qubits ++ [step3Helper ctx] := rfl
  rw [hq] at hnd
  apply reg_ext'
  simp only [hq, wideOf, mkReg, hnd, dite_true]

/-- Every operand pair the hybrid core passes to its middle, by stage: C1 (Step 1 CT† on
`work.active`), C2 (Step 2 CT/CT† on `dataCarry`), Step 3 (C3a, C3b, P3), Step 4 (C4a–c,
P4a–c) and C5 (Step 5 CT on `work.active`). -/
def coreCalls (ctx : ArithmeticContext) : Sites :=
  ctSplits ctx.work.active ++ ctSplits (dataCarry ctx) ++
    step3Sites (wideOf ctx) (dataCarry ctx) ctx.flag ++ streamSites (coreLayout ctx) ++
    ctSplits ctx.work.active

theorem retainedStep1_callsOnly (ctx : ArithmeticContext) (p : CorePhases ctx) :
    CallsOnly (ctSplits ctx.work.active) fun m =>
      retainedStep1 m ctx.c ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace p.load :=
  ((CallsOnly.const _ (retainedHadamards ctx.work.active.qubits)).seq'
    ((CallsOnly.const _ p.load.circuit).seq' (scaledCT_callsOnly 1 _).adj))

theorem retainedStep2_callsOnly (ctx : ArithmeticContext) (p : CorePhases ctx) :
    CallsOnly (ctSplits (dataCarry ctx)) fun m =>
      retainedStep2 m ctx.N ctx.data ctx.work ctx.hworkspace p.subtract :=
  (scaledCT_callsOnly 1 _).seq' ((CallsOnly.const _ p.subtract.circuit).seq'
    (scaledCT_callsOnly 1 _).adj)

theorem retainedStep5_callsOnly (ctx : ArithmeticContext) (p : CorePhases ctx) :
    CallsOnly (ctSplits ctx.work.active) fun m =>
      retainedStep5 m (coreK5 ctx) ctx.N ctx.ctrl ctx.data ctx.work ctx.hworkspace p.unload :=
  ((CallsOnly.const _ (retainedHadamards ctx.work.active.qubits)).seq'
    ((CallsOnly.const _ p.unload.circuit).seq' (scaledCT_callsOnly 1 _).adj)).adj

/-- **The enumeration is exhaustive**: the core depends on its middle only through
`coreCalls ctx`. -/
theorem hybridCoreFor_callsOnly (ctx : ArithmeticContext)
    (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (p : CorePhases ctx) :
    CallsOnly (coreCalls ctx) fun m => hybridCoreFor ctx s m p := by
  have h3 := step3_callsOnly s ctx.N
  rw [wide_eq_wideOf ctx s] at h3
  exact (retainedStep1_callsOnly ctx p).seq ((retainedStep2_callsOnly ctx p).seq
    (h3.seq ((streamedComparator_callsOnly (coreLayout ctx) (oddPart ctx)).seq
      (retainedStep5_callsOnly ctx p)))) |>.mono fun q hq => by
    simp only [coreCalls, List.mem_append] at hq ⊢
    tauto

/-! ## Pools and fit -/

/-- The three roots: root R1 (`data.active × work.active`), root R2 (`work.active × dataCarry`)
and root R5 (`dataCarry × work.active`). Today they are `RetainedPhase`s, not middle calls; they are
listed so that one fit predicate covers every policy site. -/
def rootSites (ctx : ArithmeticContext) : Sites :=
  [(ctx.data.active, ctx.work.active), (ctx.work.active, dataCarry ctx),
    (dataCarry ctx, ctx.work.active)]

def coreSites (ctx : ArithmeticContext) : Sites := rootSites ctx ++ coreCalls ctx

/-- Pools in `data.reserve.drop 1` (x) and `work.reserve.drop 1` (z), off every live bit. -/
def CorePools (ctx : ArithmeticContext) (pl : PolicyPools) : Prop :=
  (∀ q ∈ pl.X.qubits, q ∈ ctx.data.reserve.qubits.drop 1) ∧
  (∀ q ∈ pl.Z.qubits, q ∈ ctx.work.reserve.qubits.drop 1) ∧
  (∀ q ∈ pl.X.qubits ++ pl.Z.qubits,
    q ≠ dataTop ctx ∧ q ≠ step4Helper ctx ∧ q ≠ step3Helper ctx ∧ q ≠ ctx.flag ∧
      q ≠ ctx.ctrl ∧ q ∉ ctx.data.active.qubits ∧ q ∉ ctx.work.active.qubits)

instance CorePools.decidable (ctx : ArithmeticContext) (pl : PolicyPools) :
    Decidable (CorePools ctx pl) := by
  unfold CorePools
  infer_instance

/-- `L`'s products fit the pools at every policy site of the core (roots and middle calls). -/
def CoreSitesFit (L : PhaseProductLowerer) (ctx : ArithmeticContext) (pl : PolicyPools) : Prop :=
  ∀ p ∈ coreSites ctx, PoolFit L pl p.1 p.2

instance CoreSitesFit.decidable (L : PhaseProductLowerer) (ctx : ArithmeticContext)
    (pl : PolicyPools) : Decidable (CoreSitesFit L ctx pl) := by
  unfold CoreSitesFit
  infer_instance

/-- **Every executed middle call takes the policy branch.** Under `CoreSitesFit`:
(1) every middle call of the core fits and `policyMiddle` there is the policy's own lowered
macro on the fixed pools; (2) the `.id` fallback is dead code: any middle that is the policy
product on fitting pairs (and arbitrary elsewhere) emits the same core; (3) the three roots fit. -/
theorem coreSites_fit {L : PhaseProductLowerer} {ctx : ArithmeticContext} {pl : PolicyPools}
    (h : CoreSitesFit L ctx pl) :
    (∀ p ∈ coreCalls ctx, ∃ hf : PoolFit L pl p.1 p.2,
        ∀ θ, policyMiddle L pl p.1 p.2 θ = policyProduct L pl hf θ) ∧
    (∀ (s : Step3.Layout (dataCarry ctx) (step3Helper ctx) ctx.flag) (cp : CorePhases ctx)
        (m : Middle), (∀ x z θ (hf : PoolFit L pl x z), m x z θ = policyProduct L pl hf θ) →
        hybridCoreFor ctx s (policyMiddle L pl) cp = hybridCoreFor ctx s m cp) ∧
    (∀ p ∈ rootSites ctx, PoolFit L pl p.1 p.2) := by
  have hcalls : ∀ p ∈ coreCalls ctx, PoolFit L pl p.1 p.2 :=
    fun p hp => h p (List.mem_append_right _ hp)
  refine ⟨fun p hp => ⟨hcalls p hp, policyMiddle_of_fit L pl _⟩, ?_,
    fun p hp => h p (List.mem_append_left _ hp)⟩
  intro s cp m hm
  apply hybridCoreFor_callsOnly ctx s cp
  intro p hp θ
  rw [policyMiddle_of_fit L pl (hcalls p hp), hm]


/-! ## Approximate-CT retained terms

`approxCT R t r` calls `R.middle` once per split node of `r`, on the high-bit views
`highReg (leftReg r') t × highReg (rightReg r') t`. `approxCTWith` is the same circuit with an
arbitrary `Middle` (so a policy middle can be plugged in once `approxCT` is generalised beyond
`CTResolver`, lemma 8); `approxCT_eq_with` shows it is literally `approxCT` today. -/

def approxMiddleCall (m : Middle) (t : ℕ) (r : Reg) : LowGate :=
  m (highReg (leftReg r) t) (highReg (rightReg r) t)
    (2 / (ASize (highReg (leftReg r) t) * ASize (highReg (rightReg r) t)))

def approxCTWith (m : Middle) (t : ℕ) (r : Reg) : LowGate :=
  (leadingPlan r t).lowerWith (fun r _ => approxMiddleCall m t r) .RadixReverse

theorem approxCT_eq_with (R : CTResolver) (t : ℕ) (r : Reg) :
    approxCT R t r = approxCTWith R.middle t r := rfl

/-- The retained-term operand pairs of `approxCT · t r`. -/
def approxSplits (t : ℕ) (r : Reg) : Sites :=
  (ctSplits r).map fun p => (highReg p.1 t, highReg p.2 t)

private theorem approxSplitsFuel_callsOnly (t : ℕ) :
    ∀ (n : ℕ) (r : Reg), regSize r ≤ n →
      CallsOnly ((ctSplitsFuel n r).map fun p => (highReg p.1 t, highReg p.2 t))
        fun m => approxCTWith m t r := by
  intro n
  induction n with
  | zero =>
    intro r hr m₁ m₂ _
    have h0 : regSize r = 0 := by omega
    have e (m : Middle) : approxCTWith m t r = .id := by
      rw [approxCTWith, leadingPlan]; simp [h0, QFTPlan.lowerWith]
    show approxCTWith m₁ t r = approxCTWith m₂ t r
    rw [e, e]
  | succ n ih =>
    intro r hr
    by_cases hle : regSize r ≤ 1
    · intro m₁ m₂ _
      show approxCTWith m₁ t r = approxCTWith m₂ t r
      by_cases h0 : regSize r = 0
      · have e (m : Middle) : approxCTWith m t r = .id := by
          rw [approxCTWith, leadingPlan]; simp [h0, QFTPlan.lowerWith]
        rw [e, e]
      · have h1 : regSize r = 1 := by omega
        have e (m : Middle) : approxCTWith m t r = .H (r.lowQubit (by omega)) := by
          rw [approxCTWith, leadingPlan]; simp [h1, QFTPlan.lowerWith]
        rw [e, e]
    have hR : regSize (rightReg r) ≤ n := by rw [regSize_rightReg]; omega
    have hL : regSize (leftReg r) ≤ n := by rw [regSize_leftReg]; omega
    have h0 : regSize r ≠ 0 := by omega
    have h1 : regSize r ≠ 1 := by omega
    have e (m : Middle) : approxCTWith m t r = (approxCTWith m t (rightReg r) ;;
        approxMiddleCall m t r ;; approxCTWith m t (leftReg r) ;;
        .RadixReverse r (regSize r / 2)) := by
      rw [approxCTWith, leadingPlan]
      simp [h0, h1, QFTPlan.lowerWith, approxCTWith]
    intro m₁ m₂ hm
    simp only [ctSplitsFuel, hle, ite_false, List.map_cons, List.map_append] at hm
    have hnode := hm _ (List.mem_cons_self ..)
    have hright := ih (rightReg r) hR m₁ m₂ fun p hp =>
      hm p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
    have hleft := ih (leftReg r) hL m₁ m₂ fun p hp =>
      hm p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))
    show approxCTWith m₁ t r = approxCTWith m₂ t r
    simp only at hright hleft hnode
    rw [e, e, hright, hleft, approxMiddleCall, approxMiddleCall, hnode]

theorem approxCTWith_callsOnly (t : ℕ) (r : Reg) :
    CallsOnly (approxSplits t r) fun m => approxCTWith m t r :=
  approxSplitsFuel_callsOnly t (regSize r) r le_rfl

/-- Retained-term sites of the approximate core's four retained transforms
(Step 1 on `work.active` with cutoff `t1`, Step 2 CT and CT† on `dataCarry` with `t2`,
Step 5 on `work.active` with `t5`). -/
def approxRetainedSites (ctx : ArithmeticContext) (t1 t2 t5 : ℕ) : Sites :=
  approxSplits t1 ctx.work.active ++ approxSplits t2 (dataCarry ctx) ++
    approxSplits t5 ctx.work.active

/-- Fit at the approximate-CT retained terms; together with `CoreSitesFit` minus
the exact C1/C2/C5 families this is the fit predicate of the approximate core. -/
def ApproxSitesFit (L : PhaseProductLowerer) (ctx : ArithmeticContext) (pl : PolicyPools)
    (t1 t2 t5 : ℕ) : Prop :=
  ∀ p ∈ approxRetainedSites ctx t1 t2 t5, PoolFit L pl p.1 p.2

instance ApproxSitesFit.decidable (L : PhaseProductLowerer) (ctx : ArithmeticContext)
    (pl : PolicyPools) (t1 t2 t5 : ℕ) : Decidable (ApproxSitesFit L ctx pl t1 t2 t5) := by
  unfold ApproxSitesFit
  infer_instance

/-! ## Smoke check: the empty-band policy at the N = 3 fixture

Pools `X = [3] ⊆ data.reserve.drop 1 = [3,4]`, `Z = [12] = work.reserve.drop 1`. With no
bands `reserveNeed = (0,0)`, so each site needs only the sign bit of each pool. -/

namespace PolicyCoreFixture

open ArithmeticAQFT.ValidCoreChecks

def pools : PolicyPools where
  X := ⟨[3], by decide⟩
  Z := ⟨[12], by decide⟩
  disjoint := by decide

set_option maxRecDepth 16384 in
theorem fixture_corePools : CorePools ctx pools := by decide +kernel

set_option maxRecDepth 16384 in
theorem fixture_coreSitesFit : CoreSitesFit lowerer ctx pools := by decide +kernel

set_option maxRecDepth 16384 in
theorem fixture_coreCalls_length : (coreCalls ctx).length = 26 := by decide +kernel

/-- The gate can fail: a pool on the Step 3 helper `work.active[0] = 5` is refused. -/
def badPools : PolicyPools where
  X := ⟨[3], by decide⟩
  Z := ⟨[5], by decide⟩
  disjoint := by decide

set_option maxRecDepth 16384 in
theorem fixture_badPools_refused : ¬ CorePools ctx badPools ∧ ¬ CoreSitesFit lowerer ctx badPools := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem fixture_approxSitesFit : ApproxSitesFit lowerer ctx pools 1 1 1 := by decide +kernel

#print axioms fixture_corePools
#print axioms fixture_coreSitesFit
#print axioms fixture_coreCalls_length
#print axioms fixture_badPools_refused
#print axioms fixture_approxSitesFit

end PolicyCoreFixture

#print axioms scaledCT_callsOnly
#print axioms hybridCoreFor_callsOnly
#print axioms coreSites_fit
#print axioms approxCTWith_callsOnly

end Hybrid
