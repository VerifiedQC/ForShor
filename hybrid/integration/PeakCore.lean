import ReducedCore
import PeakLemma

/-!
# Every gate of the hybrid core is primitive-only

`primOnly` for every builder of `Hybrid.hybridCoreFor`, with the supplied CT middle as the one explicit premise
(`MiddlePrim`), discharged unconditionally for every `CTResolver`.
-/

namespace Hybrid
open Shor ArithmeticAQFT

/-- The CT middle emits primitive-only gates. -/
def MiddlePrim (middle : Middle) : Prop := ∀ x z θ, (middle x z θ).primOnly = true

private theorem seq_prim {a b : LowGate} (ha : a.primOnly = true) (hb : b.primOnly = true) :
    (a ;; b).primOnly = true := by simp [LowGate.primOnly, ha, hb]

private theorem adj_prim {a : LowGate} (ha : a.primOnly = true) : a.adj.primOnly = true := by
  simpa [LowGate.primOnly] using ha

theorem lowerPhased_primOnly : ∀ p : PhaseProduct.Physical.Circuit Nat,
    (StreamedComparator.ForShor.lowerPhased p).primOnly = true
  | [] => by simp [StreamedComparator.ForShor.lowerPhased, LowGate.primOnly]
  | g :: p => by
      have ih := lowerPhased_primOnly p
      cases g <;>
        simp [StreamedComparator.ForShor.lowerPhased, StreamedComparator.ForShor.lowerPhaseGate,
          LowGate.primOnly, ih]

theorem PhaseProvider.circuit_primOnly {site : PhaseSite} (p : PhaseProvider site) :
    p.circuit.primOnly = true := lowerPhased_primOnly _

theorem RetainedPhase.circuit_primOnly {id : String} {x z : Reg} {ctrl : Option Nat} {φ : Angle}
    (p : RetainedPhase id x z ctrl φ) : p.circuit.primOnly = true :=
  PhaseProvider.circuit_primOnly p.provider

theorem CTResolver.middle_primOnly (R : CTResolver) : MiddlePrim R.middle := by
  intro x z θ
  unfold CTResolver.middle
  split
  · exact PhaseProvider.circuit_primOnly _
  · rfl

theorem scaledCT_primOnly {middle : Middle} (hm : MiddlePrim middle) (a : ℤ) :
    ∀ (n : Nat) (r : Reg), regSize r = n → (scaledCT middle a r).primOnly = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r hr
    unfold scaledCT
    split
    · rfl
    · split
      · rfl
      · rename_i h0 h1
        have hr' : regSize (rightReg r) < n := by
          rw [regSize_rightReg]; omega
        have hl' : regSize (leftReg r) < n := by
          rw [regSize_leftReg]; omega
        exact seq_prim (ih _ hr' _ rfl) (seq_prim (hm _ _ _)
          (seq_prim (ih _ hl' _ rfl) rfl))

theorem scaledCT_prim {middle : Middle} (hm : MiddlePrim middle) (a : ℤ) (r : Reg) :
    (scaledCT middle a r).primOnly = true := scaledCT_primOnly hm a _ r rfl

theorem fourierTranslate_prim {F G : LowGate} (hF : F.primOnly = true) (hG : G.primOnly = true) :
    (fourierTranslate F G).primOnly = true :=
  seq_prim hF (seq_prim hG (adj_prim hF))

theorem computeCopyUncompute_prim {c k : LowGate} (hc : c.primOnly = true) (hk : k.primOnly = true) :
    (computeCopyUncompute c k).primOnly = true :=
  seq_prim hc (seq_prim hk (adj_prim hc))

theorem gradientWires_prim : ∀ (ws : List Nat) (rate : ℚ), (gradientWires ws rate).primOnly = true
  | [], _ => rfl
  | _q :: qs, _rate => seq_prim rfl (gradientWires_prim qs _)

theorem phaseGradient_prim (r : Reg) (c : ℤ) : (phaseGradient r c).primOnly = true :=
  gradientWires_prim _ _

theorem constantTranslation_prim {middle : Middle} (hm : MiddlePrim middle) (r : Reg) (c : ℤ) :
    (constantTranslation middle r c).primOnly = true :=
  fourierTranslate_prim (scaledCT_prim hm 1 r) (phaseGradient_prim r c)

theorem fourierMul_prim {middle : Middle} (hm : MiddlePrim middle) (a : ℤ) (r : Reg) :
    (fourierMul middle a r).primOnly = true :=
  seq_prim (scaledCT_prim hm a r) (adj_prim (scaledCT_prim hm 1 r))

theorem scaledTranslation_prim {middle : Middle} (hm : MiddlePrim middle) (a : ℤ) (s z : Reg) :
    (scaledTranslation middle a s z).primOnly = true :=
  fourierTranslate_prim (scaledCT_prim hm 1 z) (hm _ _ _)

theorem splitActions_prim {F a b c : LowGate} (hF : F.primOnly = true) (ha : a.primOnly = true)
    (hb : b.primOnly = true) (hc : c.primOnly = true) : (splitActions F a b c).primOnly = true :=
  seq_prim hF (seq_prim ha (seq_prim hb (seq_prim hc (adj_prim hF))))

theorem splitTransfer_prim {middle : Middle} (hm : MiddlePrim middle) (a : ℤ) (x z : Reg) :
    (splitTransfer middle a x z).primOnly = true :=
  splitActions_prim (scaledCT_prim hm 1 z) (hm _ _ _) (fourierMul_prim hm a x) (hm _ _ _)

theorem splitTransferRegion_prim {middle : Middle} (hm : MiddlePrim middle) (a : ℤ) (x h z : Reg) :
    (splitTransferRegion middle a x h z).primOnly = true :=
  splitActions_prim (scaledCT_prim hm 1 z) (seq_prim (hm _ _ _) (hm _ _ _)) (fourierMul_prim hm a x)
    (hm _ _ _)

theorem splitTransferWithHigh_prim {middle : Middle} (hm : MiddlePrim middle) (a : ℤ) (x h z : Reg) :
    (splitTransferWithHigh middle a x h z).primOnly = true := by
  unfold splitTransferWithHigh
  split
  · exact splitTransfer_prim hm a x z
  · exact splitTransferRegion_prim hm a x h z

theorem streamBody_prim {middle : Middle} (hm : MiddlePrim middle) (l : Layout) (M : Nat) :
    (streamBody middle l M).primOnly = true :=
  splitTransferWithHigh_prim hm _ _ _ _

theorem maskedCopy_prim (l : Layout) : (maskedCopy l).primOnly = true := rfl

theorem streamedComparator_prim {middle : Middle} (hm : MiddlePrim middle) (l : Layout) (M : Nat) :
    (streamedComparator middle l M).primOnly = true :=
  seq_prim (maskedCopy_prim l) (computeCopyUncompute_prim (streamBody_prim hm l M) (maskedCopy_prim l))

theorem Step3.comparison_prim {middle : Middle} (hm : MiddlePrim middle) {data : Reg} {helper flag : Nat}
    (layout : Step3.Layout data helper flag) (N : Nat) :
    (Step3.comparison middle layout N).primOnly = true := by
  unfold Step3.comparison
  exact seq_prim (seq_prim rfl (computeCopyUncompute_prim (constantTranslation_prim hm _ _) rfl)) rfl

theorem Step3.step3_prim {middle : Middle} (hm : MiddlePrim middle) {data : Reg} {helper flag : Nat}
    (layout : Step3.Layout data helper flag) (N : Nat) :
    (Step3.step3 middle layout N).primOnly = true :=
  seq_prim (Step3.comparison_prim hm layout N) (scaledTranslation_prim hm _ _ _)

theorem retainedHadamards_prim (qs : List Nat) : (retainedHadamards qs).primOnly = true := by
  unfold retainedHadamards
  suffices h : ∀ (l : List Nat) (acc : LowGate), acc.primOnly = true →
      (l.foldl (fun acc q => LowGate.H q ;; acc) acc).primOnly = true from h qs .id rfl
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons q l ih => intro acc h; exact ih _ (seq_prim rfl h)

theorem retainedLoad_prim {id : String} {x z : Reg} {ctrl : Nat} {φ : Angle} {middle : Middle}
    (hm : MiddlePrim middle) (p : RetainedPhase id x z (some ctrl) φ) :
    (retainedLoad middle p).primOnly = true :=
  seq_prim (retainedHadamards_prim _) (seq_prim (RetainedPhase.circuit_primOnly p)
    (adj_prim (scaledCT_prim hm 1 z)))

theorem retainedStep1_prim {middle : Middle} (hm : MiddlePrim middle) (c N ctrl : Nat) (data work : ExtReg)
    (hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id data.active work.active (some ctrl) (step1Coefficient c N)) :
    (retainedStep1 middle c N ctrl data work hw p).primOnly = true :=
  retainedLoad_prim hm p

theorem retainedStep2_prim {middle : Middle} (hm : MiddlePrim middle) (N : Nat) (data work : ExtReg)
    (hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id work.active (data.grow 1).active none (step2Coefficient N data work)) :
    (retainedStep2 middle N data work hw p).primOnly = true :=
  seq_prim (scaledCT_prim hm 1 _) (seq_prim (RetainedPhase.circuit_primOnly p)
    (adj_prim (scaledCT_prim hm 1 _)))

theorem retainedStep5_prim {middle : Middle} (hm : MiddlePrim middle) (k5 N ctrl : Nat) (data work : ExtReg)
    (hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id (data.grow 1).active work.active (some ctrl) (step5Coefficient k5 N)) :
    (retainedStep5 middle k5 N ctrl data work hw p).primOnly = true :=
  adj_prim (retainedLoad_prim hm p)

/-- **Every gate of the hybrid core is primitive-only**, for every context, layout, CT middle that emits
primitive-only gates, and supplied phase providers. -/
theorem hybridCoreFor_primOnly {middle : Middle} (hm : MiddlePrim middle) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) (p : CorePhases ctx) :
    (hybridCoreFor ctx s middle p).primOnly = true := by
  unfold hybridCoreFor
  exact seq_prim (retainedStep1_prim hm _ _ _ _ _ _ _)
    (seq_prim (retainedStep2_prim hm _ _ _ _ _)
      (seq_prim (Step3.step3_prim hm _ _)
        (seq_prim (streamedComparator_prim hm _ _)
          (retainedStep5_prim hm _ _ _ _ _ _ _))))

theorem hybridCore_primOnly {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
    {middle : Middle} (hm : MiddlePrim middle) (p : CorePhases (configContext cfg)) :
    (hybridCore cfg profile middle p).primOnly = true :=
  hybridCoreFor_primOnly hm _ _ p

theorem largestSquareCore_primOnly {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (iso : FullControlIsolated (configContext cfg)) :
    (largestSquareCore cfg profile iso).primOnly = true :=
  hybridCoreFor_primOnly (largestSquareResolver "Core/CT").middle_primOnly _ _ _

#print axioms lowerPhased_primOnly
#print axioms CTResolver.middle_primOnly
#print axioms scaledCT_primOnly
#print axioms hybridCoreFor_primOnly
#print axioms hybridCore_primOnly
#print axioms largestSquareCore_primOnly


/-- **Peak of the exact hybrid core, from any live set `L`**: at most `|L ∪ coreOwned|`. Premises: the CT middle emits
primitive-only gates (`MiddlePrim`) and names only qubits of its operands (`MiddleFootprint`, as in
`hybridCore_support`); both hold for every `CTResolver`. -/
theorem hybridCore_peak_le {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) {middle : Middle} (hm : MiddlePrim middle)
    (hf : MiddleFootprint middle) (p : CorePhases (configContext cfg)) (L : Finset ℕ) :
    (hybridCore cfg profile middle p).peakQubits L ≤ (L ∪ (coreOwned (configContext cfg)).toFinset).card :=
  LowGate.peakQubits_le_of_support _ (hybridCore_primOnly cfg profile hm p) L _
    (hybridCore_support cfg profile middle hf p)

/-- **Started from its owned allocation, the exact hybrid core peaks exactly at the allocation**, and the allocation is
`|data owned| + |work owned| + 2` (control and flag), for every context with an isolated control. -/
theorem hybridCore_peak_eq_owned {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) {middle : Middle} (hm : MiddlePrim middle)
    (hf : MiddleFootprint middle) (p : CorePhases (configContext cfg))
    (iso : FullControlIsolated (configContext cfg)) :
    (hybridCore cfg profile middle p).peakQubits (coreOwned (configContext cfg)).toFinset =
      (configContext cfg).data.ownedQubits.length + (configContext cfg).work.ownedQubits.length + 2 := by
  rw [LowGate.peakQubits_eq_of_support _ (hybridCore_primOnly cfg profile hm p) _
    (hybridCore_support cfg profile middle hf p)]
  exact coreOwned_register_count iso

/-- The same under either negation method `m` (no negation gate occurs, so the method is irrelevant). -/
theorem hybridCore_peakFor_eq_owned {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) {middle : Middle} (hm : MiddlePrim middle)
    (hf : MiddleFootprint middle) (p : CorePhases (configContext cfg))
    (iso : FullControlIsolated (configContext cfg)) (m : NegationMethod) :
    (hybridCore cfg profile middle p).peakQubitsFor m (coreOwned (configContext cfg)).toFinset =
      (configContext cfg).data.ownedQubits.length + (configContext cfg).work.ownedQubits.length + 2 := by
  rw [LowGate.peakQubitsFor_eq_of_support m _ (hybridCore_primOnly cfg profile hm p) _
    (hybridCore_support cfg profile middle hf p)]
  exact coreOwned_register_count iso

/-- **The concrete core (`largestSquareCore`) has no premise beyond the layout's own** (profile, isolated control). -/
theorem largestSquareCore_peak_eq_owned {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (iso : FullControlIsolated (configContext cfg)) :
    (largestSquareCore cfg profile iso).peakQubits (coreOwned (configContext cfg)).toFinset =
      (configContext cfg).data.ownedQubits.length + (configContext cfg).work.ownedQubits.length + 2 := by
  rw [LowGate.peakQubits_eq_of_support _ (largestSquareCore_primOnly cfg profile iso) _
    (largestSquareCore_support cfg profile iso)]
  exact coreOwned_register_count iso

theorem largestSquareCore_peakFor_eq_owned {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (iso : FullControlIsolated (configContext cfg))
    (m : NegationMethod) :
    (largestSquareCore cfg profile iso).peakQubitsFor m (coreOwned (configContext cfg)).toFinset =
      (configContext cfg).data.ownedQubits.length + (configContext cfg).work.ownedQubits.length + 2 := by
  rw [LowGate.peakQubitsFor_eq_of_support m _ (largestSquareCore_primOnly cfg profile iso) _
    (largestSquareCore_support cfg profile iso)]
  exact coreOwned_register_count iso

/-- The concrete core from any live set. -/
theorem largestSquareCore_peak_le {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (iso : FullControlIsolated (configContext cfg))
    (L : Finset ℕ) :
    (largestSquareCore cfg profile iso).peakQubits L ≤ (L ∪ (coreOwned (configContext cfg)).toFinset).card :=
  LowGate.peakQubits_le_of_support _ (largestSquareCore_primOnly cfg profile iso) L _
    (largestSquareCore_support cfg profile iso)

/-- **The scratch of the old layout is never touched**: if the old allocation `coreOwned ∪ scratch` is kept live (as the
reference accounting keeps its scratch register live), the hybrid core's peak is that allocation and no more, and it is
exactly the old layout's width, so the saving against it is the scratch register. -/
theorem largestSquareCore_peak_old_layout {η : ℝ} (cfg : ModMulConfig η)
    (profile : FactoringProfile (configContext cfg)) (iso : FullControlIsolated (configContext cfg)) :
    (largestSquareCore cfg profile iso).peakQubits
        ((coreOwned (configContext cfg)).toFinset ∪ (configContext cfg).scratch.ownedQubits.toFinset) =
      (configContext cfg).data.ownedQubits.length + (configContext cfg).work.ownedQubits.length + 2 +
        (configContext cfg).scratch.ownedQubits.length := by
  have hs := LowGate.peakQubits_primOnly _ (largestSquareCore_primOnly cfg profile iso)
    ((coreOwned (configContext cfg)).toFinset ∪ (configContext cfg).scratch.ownedQubits.toFinset)
  rw [hs, Finset.union_eq_left.mpr
    (Finset.Subset.trans (largestSquareCore_support cfg profile iso) Finset.subset_union_left)]
  have := old_register_delta iso
  rw [← List.toFinset_append, this, coreOwned_register_count iso]

#print axioms hybridCore_peak_le
#print axioms hybridCore_peak_eq_owned
#print axioms hybridCore_peakFor_eq_owned
#print axioms largestSquareCore_peak_eq_owned
#print axioms largestSquareCore_peakFor_eq_owned
#print axioms largestSquareCore_peak_le
#print axioms largestSquareCore_peak_old_layout

end Hybrid
