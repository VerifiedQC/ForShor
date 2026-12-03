import ProviderCmpApprox
import PolicyQFTCore
import Hybrid.ScaledQFT
import ApproxQFT.Construction.Truncated

/-!
# Lemma 15 as a census theorem

## Transforms (truncated and exact)

* `ctSkeleton r`: the primitive gates of a Cooley–Tukey tree on `r` outside its twiddles: one `H`
  per width-1 leaf and one `RadixReverse node (|node|/2)` per split node. Its census is
  `{h := |r|, radixReverse := |r| − 1}` (`census_ctSkeleton`); `|ctSplits r| = |r| − 1`.
* `lowTally_scaledCT`: for **any** middle, every additive tally of `scaledCT m a r` is the sum over the
  split family `ctSplits r` of the middle's call at the split angle, plus the skeleton.
  `census_scaledCT_policy_split`: with the policy middle and fit on `ctSplits r`, the census of the
  transform is the sum of the censuses of the **policy products** `policyProduct L pl (fit p) θ_p` at
  the `|r| − 1` splits plus `{h := |r|, radixReverse := |r| − 1}`.
* `lowTally_approxCTWith`, **`census_approxCTWith_policy`**: the truncated transform
  `approxCTWith (policyMiddle L pl) t r` has the census of the policy products at the retained splits
  `approxSplits t r` (operands `highReg · t`, angle `2 / (2^|x'| 2^|z'|)`) plus the same skeleton.
* `approxCTWith_eq_scaledCT` (15c): with `t ≥ ⌈|r|/2⌉` the truncated transform is the exact one.

## The core as a site list

* `Slot`: the 14 call slots of the core (the fields of `CoreTerms`).
* `SiteProvider.calls S ctx`: every slot call of `S.coreFor ctx s` in execution order, with its
  executed direction (`true` = run as adjoint) and the slot's forward object: 26 calls for odd `N`
  (28 when `highWork ≠ ∅`). `coreSkeleton ctx`: the primitive gates outside the calls (Step 1/5
  Hadamards, Step 3 copies, flag flip and phase gradients, Step 4 masked copies).
  `coreFor_eq_interleaved`: the core is literally the interleaving of these (odd-`N` shape).
* **`lowTally_coreFor`**: every additive tally of the core is `Σ calls + Σ skeleton` (any provider,
  no premise). **`census_coreFor`**: `census core = Σ census(site_i) + {h := 2w, x := 5,
  phase := 2(d+2), cnot := 2, toffoli := 2}` (premise `0 < w`).
* `siteList S lab ctx`: the calls as `SiteEntry`s (slot, template label `lab slot`, widths
  `slotWidths d w v slot`, direction, gate). `siteList_rows`: the rows `(slot, template, xw, zw)` are
  the closed form `hybridRows lab d w v`; they depend on the provider only through `lab`, and on the
  policy not at all. Template widths follow ForShor's IR: transforms `(|r|, 0)`, products at the grown
  widths `(|x| + 1, |z| + 1)`.
* `IsForShorAt L pl template xw zw g`: `g` **is** ForShor's lowered object of that template at those
  widths on the pools: `lowerQFTPlan (L.qftPlan r pl.X pl.Z h)` (`qft`),
  `scaledQFTLowering L a r pl.X pl.Z h` (`scaledQft`, census = `qft`'s), `L.lowerGate
  (Gate.PhaseProdUsing θ x z ws) hws` (`phaseProduct`), `… (Gate.CPhaseProdUsing c θ x z ws) …`
  (`cphaseProduct`), `L.lowerGate (PhaseProductLowerer.Balanced.balance L R (…)) …` (balanced templates),
  `approxCTWith (policyMiddle L pl) t r` (`approxQft t`, census by `census_approxCTWith_policy`), `lowerPlan (leadingPlan r t)`
  (`leadingQft t`, ApproxQFT's lowered leading-bit plan); reserves equal to the pools.
* `SlotsForShor S lab L pl ctx` → every entry of `siteList S lab ctx` is ForShor's object
  (`siteList_forShor`). Instances: `policyProvider_slotsForShor` (policy), `balancedProvider_slotsForShor`
  (balanced), `SlotsForShor.withQFT` / `.withCmp` with `approx_forShor` / `leading_forShor` (approximate CT,
  approximate comparator members, stacked, fully stacked).

## Timeline

* `CoreTerms.get`, `siteTimeline t sites` (each entry with its slot's peak term), `timelineMax`.
  **`CoreTerms.total_eq_timelineMax`**: the provider's peak term is the maximum over the site list, so
  `SiteProvider.core_peak_timeline`: `peak = |hybridBase| + timelineMax t (siteList S lab ctx)`.
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

/-! ## Cooley–Tukey skeletons -/

/-- The skeleton of a Cooley–Tukey tree with fuel (as `ctSplitsFuel`). -/
def ctSkeletonFuel : ℕ → Reg → List LowGate
  | 0, _ => []
  | n + 1, r =>
    if regSize r ≤ 1 then
      (if h1 : regSize r = 1 then [.H (r.lowQubit (by omega))] else [])
    else ctSkeletonFuel n (rightReg r) ++ ctSkeletonFuel n (leftReg r) ++
      [.RadixReverse r (regSize r / 2)]

/-- The skeleton of the Cooley–Tukey tree on `r`: one `H` per leaf, one radix reversal per split. -/
def ctSkeleton (r : Reg) : List LowGate := ctSkeletonFuel (regSize r) r

/-- The angle `scaledCT m a` passes at the split `p = (leftReg node, rightReg node)`. -/
def ctAngle (a : ℤ) (p : Reg × Reg) : Angle := 2 * (a : ℚ) / ((ASize p.1 : ℚ) * (ASize p.2 : ℚ))

/-- The angle `approxCTWith m t` passes at the retained pair `p`. -/
def approxAngle (p : Reg × Reg) : Angle := 2 / ((ASize p.1 : ℚ) * (ASize p.2 : ℚ))

theorem ASize_split (r : Reg) : (ASize r : ℚ) = (ASize (leftReg r) : ℚ) * (ASize (rightReg r) : ℚ) := by
  have h : regSize r = regSize (leftReg r) + regSize (rightReg r) := by
    rw [regSize_leftReg, regSize_rightReg]; omega
  simp only [ASize, h, pow_add]
  push_cast
  ring

private theorem scaledCT_zero (m : Middle) (a : ℤ) (r : Reg) (h : regSize r = 0) :
    scaledCT m a r = .id := by
  rw [scaledCT]; simp [h]

private theorem scaledCT_one (m : Middle) (a : ℤ) (r : Reg) (h : regSize r = 1) :
    scaledCT m a r = .H (r.lowQubit (by omega)) := by
  rw [scaledCT]; simp [h]

private theorem approxCTWith_zero (m : Middle) (t : ℕ) (r : Reg) (h : regSize r = 0) :
    approxCTWith m t r = .id := by
  rw [approxCTWith, leadingPlan]; simp [h, QFTPlan.lowerWith]

private theorem approxCTWith_one (m : Middle) (t : ℕ) (r : Reg) (h : regSize r = 1) :
    approxCTWith m t r = .H (r.lowQubit (by omega)) := by
  rw [approxCTWith, leadingPlan]; simp [h, QFTPlan.lowerWith]

private theorem approxCTWith_split (m : Middle) (t : ℕ) (r : Reg) (h : ¬ regSize r ≤ 1) :
    approxCTWith m t r = (approxCTWith m t (rightReg r) ;; approxMiddleCall m t r ;;
      approxCTWith m t (leftReg r) ;; .RadixReverse r (regSize r / 2)) := by
  have h0 : regSize r ≠ 0 := by omega
  have h1 : regSize r ≠ 1 := by omega
  rw [approxCTWith, leadingPlan]
  simp [h0, h1, QFTPlan.lowerWith, approxCTWith]

section CTTally
variable {α : Type*} [AddCommMonoid α] (f : LowGate → α)

theorem lowTally_scaledCT_fuel (m : Middle) (a : ℤ) :
    ∀ (n : ℕ) (r : Reg), regSize r ≤ n →
      lowTally f (scaledCT m a r) =
        ((ctSplitsFuel n r).map fun p => lowTally f (m p.1 p.2 (ctAngle a p))).sum +
          ((ctSkeletonFuel n r).map (lowTally f)).sum := by
  intro n
  induction n with
  | zero =>
    intro r hr
    rw [scaledCT_zero m a r (by omega)]
    simp [ctSplitsFuel, ctSkeletonFuel]
  | succ n ih =>
    intro r hr
    by_cases hle : regSize r ≤ 1
    · by_cases h1 : regSize r = 1
      · rw [scaledCT_one m a r h1]
        simp [ctSplitsFuel, ctSkeletonFuel, h1]
      · rw [scaledCT_zero m a r (by omega)]
        simp [ctSplitsFuel, ctSkeletonFuel, hle, h1]
    have hR : regSize (rightReg r) ≤ n := by rw [regSize_rightReg]; omega
    have hL : regSize (leftReg r) ≤ n := by rw [regSize_leftReg]; omega
    rw [scaledCT_of_two_le m a r (by omega)]
    simp only [lowTally_seq, ih _ hR, ih _ hL, ctSplitsFuel, ctSkeletonFuel, hle, ↓reduceIte,
      List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_nil, List.sum_nil]
    have e : (2 * (a : ℚ) / (ASize r : ℚ)) = ctAngle a (leftReg r, rightReg r) := by
      rw [ctAngle, ASize_split r]
    rw [e]
    change _ + (lowTally f (m (leftReg r) (rightReg r) (ctAngle a (leftReg r, rightReg r))) + _) = _
    abel

/-- **Tally of a Cooley–Tukey transform with any middle**: the middle's calls at the split family
plus the skeleton. -/
theorem lowTally_scaledCT (m : Middle) (a : ℤ) (r : Reg) :
    lowTally f (scaledCT m a r) =
      ((ctSplits r).map fun p => lowTally f (m p.1 p.2 (ctAngle a p))).sum +
        ((ctSkeleton r).map (lowTally f)).sum :=
  lowTally_scaledCT_fuel f m a _ r le_rfl

theorem lowTally_approxCTWith_fuel (m : Middle) (t : ℕ) :
    ∀ (n : ℕ) (r : Reg), regSize r ≤ n →
      lowTally f (approxCTWith m t r) =
        (((ctSplitsFuel n r).map fun p => (highReg p.1 t, highReg p.2 t)).map
            fun p => lowTally f (m p.1 p.2 (approxAngle p))).sum +
          ((ctSkeletonFuel n r).map (lowTally f)).sum := by
  intro n
  induction n with
  | zero =>
    intro r hr
    rw [approxCTWith_zero m t r (by omega)]
    simp [ctSplitsFuel, ctSkeletonFuel]
  | succ n ih =>
    intro r hr
    by_cases hle : regSize r ≤ 1
    · by_cases h1 : regSize r = 1
      · rw [approxCTWith_one m t r h1]
        simp [ctSplitsFuel, ctSkeletonFuel, h1]
      · rw [approxCTWith_zero m t r (by omega)]
        simp [ctSplitsFuel, ctSkeletonFuel, hle, h1]
    have hR : regSize (rightReg r) ≤ n := by rw [regSize_rightReg]; omega
    have hL : regSize (leftReg r) ≤ n := by rw [regSize_leftReg]; omega
    rw [approxCTWith_split m t r hle]
    simp only [lowTally_seq, ih _ hR, ih _ hL, ctSplitsFuel, ctSkeletonFuel, hle, ↓reduceIte,
      List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_nil, List.sum_nil]
    change _ + (lowTally f (m (highReg (leftReg r) t) (highReg (rightReg r) t)
      (approxAngle (highReg (leftReg r) t, highReg (rightReg r) t))) + _) = _
    abel

/-- **Tally of the truncated transform with any middle**: the middle's calls at the retained pairs
`approxSplits t r` plus the same skeleton. -/
theorem lowTally_approxCTWith (m : Middle) (t : ℕ) (r : Reg) :
    lowTally f (approxCTWith m t r) =
      ((approxSplits t r).map fun p => lowTally f (m p.1 p.2 (approxAngle p))).sum +
        ((ctSkeleton r).map (lowTally f)).sum :=
  lowTally_approxCTWith_fuel f m t _ r le_rfl

end CTTally

/-! ## Census arithmetic -/

theorem Census.mk_add_mk (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : ℕ) :
    Census.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 +
        Census.mk b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 =
      Census.mk (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) (a7 + b7) (a8 + b8)
        (a9 + b9) (a10 + b10) (a11 + b11) (a12 + b12) (a13 + b13) (a14 + b14) := rfl

theorem Census.zero_eq : (0 : Census) = Census.mk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 := rfl

@[simp] theorem Census.add_h (a b : Census) : (a + b).h = a.h + b.h := rfl
@[simp] theorem Census.add_x (a b : Census) : (a + b).x = a.x + b.x := rfl
@[simp] theorem Census.add_phase (a b : Census) : (a + b).phase = a.phase + b.phase := rfl
@[simp] theorem Census.add_cnot (a b : Census) : (a + b).cnot = a.cnot + b.cnot := rfl
@[simp] theorem Census.add_toffoli (a b : Census) : (a + b).toffoli = a.toffoli + b.toffoli := rfl
@[simp] theorem Census.add_shiftL (a b : Census) : (a + b).shiftL = a.shiftL + b.shiftL := rfl
@[simp] theorem Census.add_shiftR (a b : Census) : (a + b).shiftR = a.shiftR + b.shiftR := rfl
@[simp] theorem Census.add_negate (a b : Census) : (a + b).negate = a.negate + b.negate := rfl
@[simp] theorem Census.add_addScaled (a b : Census) : (a + b).addScaled = a.addScaled + b.addScaled := rfl
@[simp] theorem Census.add_zeroExtend (a b : Census) : (a + b).zeroExtend = a.zeroExtend + b.zeroExtend := rfl
@[simp] theorem Census.add_signExtend (a b : Census) : (a + b).signExtend = a.signExtend + b.signExtend := rfl
@[simp] theorem Census.add_zeroDealloc (a b : Census) : (a + b).zeroDealloc = a.zeroDealloc + b.zeroDealloc := rfl
@[simp] theorem Census.add_signDealloc (a b : Census) : (a + b).signDealloc = a.signDealloc + b.signDealloc := rfl
@[simp] theorem Census.add_radixReverse (a b : Census) : (a + b).radixReverse = a.radixReverse + b.radixReverse := rfl
@[simp] theorem Census.zero_h : (0 : Census).h = 0 := rfl
@[simp] theorem Census.zero_x : (0 : Census).x = 0 := rfl
@[simp] theorem Census.zero_phase : (0 : Census).phase = 0 := rfl
@[simp] theorem Census.zero_cnot : (0 : Census).cnot = 0 := rfl
@[simp] theorem Census.zero_toffoli : (0 : Census).toffoli = 0 := rfl
@[simp] theorem Census.zero_shiftL : (0 : Census).shiftL = 0 := rfl
@[simp] theorem Census.zero_shiftR : (0 : Census).shiftR = 0 := rfl
@[simp] theorem Census.zero_negate : (0 : Census).negate = 0 := rfl
@[simp] theorem Census.zero_addScaled : (0 : Census).addScaled = 0 := rfl
@[simp] theorem Census.zero_zeroExtend : (0 : Census).zeroExtend = 0 := rfl
@[simp] theorem Census.zero_signExtend : (0 : Census).signExtend = 0 := rfl
@[simp] theorem Census.zero_zeroDealloc : (0 : Census).zeroDealloc = 0 := rfl
@[simp] theorem Census.zero_signDealloc : (0 : Census).signDealloc = 0 := rfl
@[simp] theorem Census.zero_radixReverse : (0 : Census).radixReverse = 0 := rfl

theorem census_H (q : ℕ) : census (.H q) = { h := 1 } := rfl
theorem census_X (q : ℕ) : census (.X q) = { x := 1 } := rfl
theorem census_Phase (q : ℕ) (θ : Angle) : census (.Phase q θ) = { phase := 1 } := rfl
theorem census_CNOT (a b : ℕ) : census (.CNOT a b) = { cnot := 1 } := rfl
theorem census_Toffoli (a b c : ℕ) : census (.Toffoli a b c) = { toffoli := 1 } := rfl
theorem census_RadixReverse (r : Reg) (m : ℕ) : census (.RadixReverse r m) = { radixReverse := 1 } :=
  rfl
theorem census_seq (U V : LowGate) : census (U ;; V) = census U + census V := rfl
theorem census_adj (U : LowGate) : census U.adj = census U := rfl
theorem census_id : census .id = 0 := rfl

theorem census_ctSkeleton_fuel :
    ∀ (n : ℕ) (r : Reg), regSize r ≤ n →
      ((ctSkeletonFuel n r).map census).sum = { h := regSize r, radixReverse := regSize r - 1 } ∧
        (ctSplitsFuel n r).length = regSize r - 1 := by
  intro n
  induction n with
  | zero =>
    intro r hr
    have h0 : regSize r = 0 := by omega
    refine ⟨?_, ?_⟩
    · simp only [ctSkeletonFuel, List.map_nil, List.sum_nil, h0]
      rfl
    · simp [ctSplitsFuel, h0]
  | succ n ih =>
    intro r hr
    by_cases hle : regSize r ≤ 1
    · by_cases h1 : regSize r = 1
      · simp only [ctSkeletonFuel, ctSplitsFuel, h1, ↓reduceDIte]
        exact ⟨rfl, rfl⟩
      · have h0 : regSize r = 0 := by omega
        simp only [ctSkeletonFuel, ctSplitsFuel, h0]
        exact ⟨rfl, rfl⟩
    have hR : regSize (rightReg r) ≤ n := by rw [regSize_rightReg]; omega
    have hL : regSize (leftReg r) ≤ n := by rw [regSize_leftReg]; omega
    obtain ⟨aR, bR⟩ := ih _ hR
    obtain ⟨aL, bL⟩ := ih _ hL
    simp only [regSize_rightReg, regSize_leftReg] at aR bR aL bL
    simp only [ctSkeletonFuel, ctSplitsFuel, hle, ↓reduceIte, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_append, aR, aL, bR, bL, census_RadixReverse, Census.mk_add_mk, Census.zero_eq,
      Census.mk.injEq]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> first | trivial | omega

/-- **Skeleton census of a transform on `r`**: `|r|` Hadamards and `|r| − 1` radix reversals; the
split family has `|r| − 1` members. -/
theorem census_ctSkeleton (r : Reg) :
    ((ctSkeleton r).map census).sum = { h := regSize r, radixReverse := regSize r - 1 } ∧
      (ctSplits r).length = regSize r - 1 :=
  census_ctSkeleton_fuel _ r le_rfl

/-- **The exact transform with the policy middle, as a census** (any `a`, in particular `a = −M`):
the policy products at the `|r| − 1` splits and the skeleton. -/
theorem census_scaledCT_policy_split (L : PhaseProductLowerer) (pl : PolicyPools) (a : ℤ) (r : Reg)
    (hfit : ∀ p ∈ ctSplits r, PoolFit L pl p.1 p.2) :
    census (scaledCT (policyMiddle L pl) a r) =
      ((ctSplits r).attach.map fun p => census (policyProduct L pl (hfit p.1 p.2) (ctAngle a p.1))).sum +
        { h := regSize r, radixReverse := regSize r - 1 } := by
  rw [census, lowTally_scaledCT, ← (census_ctSkeleton r).1]
  congr 1
  rw [← List.attach_map_val]
  congr 1
  apply List.map_congr_left
  intro p _
  change census _ = _
  rw [policyMiddle_of_fit L pl (hfit p.1 p.2)]

/-- **The truncated transform with the policy middle, as a census**: the policy products at
the retained splits `approxSplits t r` and the skeleton `{h := |r|, radixReverse := |r| − 1}`. -/
theorem census_approxCTWith_policy (L : PhaseProductLowerer) (pl : PolicyPools) (t : ℕ) (r : Reg)
    (hfit : ∀ p ∈ approxSplits t r, PoolFit L pl p.1 p.2) :
    census (approxCTWith (policyMiddle L pl) t r) =
      ((approxSplits t r).attach.map fun p =>
          census (policyProduct L pl (hfit p.1 p.2) (approxAngle p.1))).sum +
        { h := regSize r, radixReverse := regSize r - 1 } := by
  rw [census, lowTally_approxCTWith, ← (census_ctSkeleton r).1]
  congr 1
  rw [← List.attach_map_val]
  congr 1
  apply List.map_congr_left
  intro p _
  change census _ = _
  rw [policyMiddle_of_fit L pl (hfit p.1 p.2)]


/-! ## A cutoff at least the upper half width is the exact transform (15c) -/

theorem highReg_of_le {r : Reg} {t : ℕ} (h : regSize r ≤ t) : highReg r t = r := by
  apply reg_ext'
  have e : r.width - t = 0 := by
    change regSize r - t = 0
    omega
  simp only [highReg, Reg.drop, e, List.drop_zero]

theorem approxCTWith_eq_scaledCT_fuel (m : Middle) (t : ℕ) :
    ∀ (n : ℕ) (r : Reg), regSize r ≤ n → regSize r - regSize r / 2 ≤ t →
      approxCTWith m t r = scaledCT m 1 r := by
  intro n
  induction n with
  | zero =>
    intro r hr _
    rw [approxCTWith_zero m t r (by omega), scaledCT_zero m 1 r (by omega)]
  | succ n ih =>
    intro r hr ht
    by_cases hle : regSize r ≤ 1
    · by_cases h1 : regSize r = 1
      · rw [approxCTWith_one m t r h1, scaledCT_one m 1 r h1]
      · rw [approxCTWith_zero m t r (by omega), scaledCT_zero m 1 r (by omega)]
    have hL : regSize (leftReg r) ≤ t := by rw [regSize_leftReg]; omega
    have hR : regSize (rightReg r) ≤ t := by rw [regSize_rightReg]; omega
    have e : (2 * ((1 : ℤ) : ℚ) / (ASize r : ℚ)) =
        2 / ((ASize (leftReg r) : ℚ) * (ASize (rightReg r) : ℚ)) := by
      rw [ASize_split r]
      simp
    rw [approxCTWith_split m t r hle, scaledCT_of_two_le m 1 r (by omega), approxMiddleCall,
      highReg_of_le hL, highReg_of_le hR, e,
      ih (rightReg r) (by rw [regSize_rightReg]; omega) (by rw [regSize_rightReg]; omega),
      ih (leftReg r) (by rw [regSize_leftReg]; omega) (by rw [regSize_leftReg]; omega)]

/-- **15c.** With a cutoff at least `⌈|r|/2⌉` the truncated transform **is** the exact one (any
middle), so `approx_qft(w, t)` with `t ≥ ⌈w/2⌉` is `qft(w)` with the policy middle (rule R-S). -/
theorem approxCTWith_eq_scaledCT (m : Middle) (t : ℕ) (r : Reg) (ht : regSize r - regSize r / 2 ≤ t) :
    approxCTWith m t r = scaledCT m 1 r :=
  approxCTWith_eq_scaledCT_fuel m t _ r le_rfl ht

/-! ## The core's slots and calls -/

/-- The call slots of the core (the fields of `CoreTerms`). -/
inductive Slot
  | load | qft1 | qft2 | subtract | cmpWide | cmpCarry | site3 | cmpAccum | site4Low | cmpLowM
  | cmpLow | site4High | unload | qft5
deriving DecidableEq, Repr

/-- ForShor IR template labels of the site objects (the `template` names of the hybrid block). -/
inductive Template
  /-- `qft`: ForShor's lowered policy QFT plan on the pools. -/
  | qft
  /-- `scaled_qft`: the `a = −M` transform (lemma 10s; census of `qft`). -/
  | scaledQft
  /-- `approx_qft(t)`: the hybrid's leading-bit truncated CT with the policy middle. -/
  | approxQft (t : ℕ)
  /-- ApproxQFT's lowered leading-bit plan (direct `CPhase`s; its own label). -/
  | leadingQft (t : ℕ)
  /-- `classic_qft(m)`: ApproxQFT's lowered order-truncated plan `lowerPlan (truncPlan r m)` (direct
  `CPhase`s on the cross pairs of order `≤ m`; forshor_aqft's `classic m` in a hybrid slot). -/
  | classicQft (m : ℕ)
  /-- `phase_product`: ForShor's policy lowering of the unsigned macro. -/
  | phaseProduct
  /-- `cphase_product`: ForShor's policy lowering of the controlled unsigned macro. -/
  | cphaseProduct
  /-- `balanced_phase_product`: ForShor's `--balanced` lowering of the unsigned macro. -/
  | balancedPhaseProduct
  /-- `balanced_cphase_product`: the controlled one. -/
  | balancedCPhaseProduct
deriving DecidableEq, Repr

namespace SiteProvider

/-- **Every slot call of the core**, in execution order: `(slot, run as adjoint, forward object)`.
Steps 1–2: R1, C1†, C2, R2, C2†; Step 3: the `wide` transform four times (compare `A` and `A†`), the
`dataCarry` transform and P3; Step 4: the body and its adjoint (accumulator transform twice each, P4a/P4b,
the `a = −M` and `a = 1` `lowWork` transforms, P4c iff `highWork ≠ ∅`); Step 5: C5, R5†. -/
def calls (S : SiteProvider) (ctx : ArithmeticContext) : List (Slot × Bool × LowGate) :=
  let W := ctx.work.active
  let D := (ctx.data.grow 1).active
  let l := coreLayout ctx
  let Fw := S.cmpWide (wideOf ctx)
  let Fd := S.cmpCarry D
  let Fz := S.cmpAccum l.accum
  let Fa := S.cmpScaled (-(oddPart ctx : ℤ)) l.lowWork
  let F1 := S.cmpLow l.lowWork
  let p3 := S.site3 (qubitReg ctx.flag) D (2 * ((-(ctx.N : ℤ) : ℤ) : ℚ) / (ASize D : ℚ))
  let pa := S.site4 l.lowWork l.accum
    (2 * ((-(oddPart ctx : ℤ) : ℤ) : ℚ) / ((ASize l.lowWork : ℚ) * (ASize l.accum : ℚ)))
  let pb := S.site4 l.lowWork l.accum (-2 / ((ASize l.lowWork : ℚ) * (ASize l.accum : ℚ)))
  let ph := S.site4 l.highWork l.accum (2 * ((-(oddPart ctx : ℤ) : ℤ) : ℚ) / (ASize l.accum : ℚ))
  let hi : Bool → List (Slot × Bool × LowGate) := fun b =>
    if regSize l.highWork = 0 then [] else [(.site4High, b, ph)]
  [(.load, false, S.load), (.qft1, true, S.qft1 W), (.qft2, false, S.qft2 D),
    (.subtract, false, S.subtract), (.qft2, true, S.qft2 D),
    (.cmpWide, false, Fw), (.cmpWide, true, Fw), (.cmpWide, false, Fw), (.cmpWide, true, Fw),
    (.cmpCarry, false, Fd), (.site3, false, p3), (.cmpCarry, true, Fd)] ++
  ((.cmpAccum, false, Fz) :: hi false ++
    [(.site4Low, false, pa), (.cmpLowM, false, Fa), (.cmpLow, true, F1), (.site4Low, false, pb),
      (.cmpAccum, true, Fz)]) ++
  ([(.cmpAccum, false, Fz), (.site4Low, true, pb), (.cmpLow, false, F1), (.cmpLowM, true, Fa),
      (.site4Low, true, pa)] ++ hi true ++ [(.cmpAccum, true, Fz)]) ++
  [(.qft5, false, S.qft5 W), (.unload, true, S.unload)]

end SiteProvider

/-- The primitive gates of the core outside its slot calls: Step 1/5 Hadamards on `work`, Step 3's
two copies `CNOT helper flag`, two phase gradients on `wide` and the flag flip, Step 4's two masked
copies. -/
def coreSkeleton (ctx : ArithmeticContext) : List LowGate :=
  [retainedHadamards ctx.work.active.qubits, .CNOT (step3Helper ctx) ctx.flag,
    phaseGradient (wideOf ctx) (-(ctx.N : ℤ)), .CNOT (step3Helper ctx) ctx.flag,
    phaseGradient (wideOf ctx) (-(ctx.N : ℤ)), .X ctx.flag, maskedCopy (coreLayout ctx),
    maskedCopy (coreLayout ctx), retainedHadamards ctx.work.active.qubits]

/-- **The core as the interleaving** of the slot objects of `calls` with the skeleton gates of
`coreSkeleton` (odd-`N` shape, `highWork = ∅`; the definition unfolded). -/
theorem coreFor_eq_interleaved (S : SiteProvider) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag)
    (h0 : regSize (coreLayout ctx).highWork = 0) :
    S.coreFor ctx s =
      let W := ctx.work.active
      let D := (ctx.data.grow 1).active
      let l := coreLayout ctx
      let H := retainedHadamards W.qubits
      let C := LowGate.CNOT (step3Helper ctx) ctx.flag
      let G := phaseGradient (wideOf ctx) (-(ctx.N : ℤ))
      let Fw := S.cmpWide (wideOf ctx)
      let Fd := S.cmpCarry D
      let Fz := S.cmpAccum l.accum
      let Fa := S.cmpScaled (-(oddPart ctx : ℤ)) l.lowWork
      let F1 := S.cmpLow l.lowWork
      let p3 := S.site3 (qubitReg ctx.flag) D (2 * ((-(ctx.N : ℤ) : ℤ) : ℚ) / (ASize D : ℚ))
      let pa := S.site4 l.lowWork l.accum
        (2 * ((-(oddPart ctx : ℤ) : ℤ) : ℚ) / ((ASize l.lowWork : ℚ) * (ASize l.accum : ℚ)))
      let pb := S.site4 l.lowWork l.accum (-2 / ((ASize l.lowWork : ℚ) * (ASize l.accum : ℚ)))
      let A := Fw ;; G ;; Fw.adj
      let body := Fz ;; pa ;; (Fa ;; F1.adj) ;; pb ;; Fz.adj
      (H ;; S.load ;; (S.qft1 W).adj) ;; (S.qft2 D ;; S.subtract ;; (S.qft2 D).adj) ;;
        (((C ;; (A ;; C ;; A.adj)) ;; .X ctx.flag) ;; (Fd ;; p3 ;; Fd.adj)) ;;
        (maskedCopy l ;; (body ;; maskedCopy l ;; body.adj)) ;;
        (H ;; S.unload ;; (S.qft5 W).adj).adj := by
  have hw : Step3.wide s = wideOf ctx := wide_eq_wideOf ctx s
  simp only [SiteProvider.coreFor, SiteProvider.stage3, SiteProvider.stage4, load₂, subtract₂,
    Step3.step3G, Step3.comparisonG, constantTranslationG, scaledTranslationG, fourierTranslate,
    computeCopyUncompute, streamedComparatorG, streamBodyG, splitTransferWithHighG, hw, h0,
    ↓reduceIte, splitTransferG, splitActions, fourierMulG]

/-- **Site decomposition of the core** (any provider, any additive tally, no premise). -/
theorem lowTally_coreFor {α : Type*} [AddCommMonoid α] (f : LowGate → α) (S : SiteProvider)
    (ctx : ArithmeticContext) (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) :
    lowTally f (S.coreFor ctx s) =
      ((S.calls ctx).map fun c => lowTally f c.2.2).sum + ((coreSkeleton ctx).map (lowTally f)).sum := by
  have hw : Step3.wide s = wideOf ctx := wide_eq_wideOf ctx s
  simp only [SiteProvider.coreFor, SiteProvider.stage3, SiteProvider.stage4, load₂, subtract₂,
    Step3.step3G, Step3.comparisonG, constantTranslationG, scaledTranslationG, fourierTranslate,
    computeCopyUncompute, streamedComparatorG, streamBodyG, splitTransferWithHighG, hw, lowTally_seq,
    lowTally_adj, SiteProvider.calls, coreSkeleton]
  by_cases h0 : regSize (coreLayout ctx).highWork = 0
  · simp only [h0, ↓reduceIte, splitTransferG, splitActions, fourierMulG, lowTally_seq, lowTally_adj,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append]
    abel
  · simp only [h0, ↓reduceIte, splitTransferRegionG, splitActions, fourierMulG, lowTally_seq,
      lowTally_adj, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append,
      List.nil_append]
    abel

/-! ## Skeleton census -/

theorem census_foldl_H (qs : List ℕ) (acc : LowGate) :
    census (qs.foldl (fun acc q => LowGate.H q ;; acc) acc) = census acc + { h := qs.length } := by
  induction qs generalizing acc with
  | nil => rfl
  | cons q qs ih =>
    rw [List.foldl_cons, ih, census_seq, census_H, List.length_cons,
      show ({ h := qs.length + 1 } : Census) = { h := qs.length } + { h := 1 } from rfl]
    abel

theorem census_retainedHadamards (qs : List ℕ) : census (retainedHadamards qs) = { h := qs.length } := by
  rw [retainedHadamards, census_foldl_H, census_id, zero_add]

theorem census_gradientWires (l : List ℕ) (rate : ℚ) :
    census (gradientWires l rate) = { phase := l.length } := by
  induction l generalizing rate with
  | nil => rfl
  | cons q l ih =>
    rw [gradientWires, census_seq, census_Phase, ih, List.length_cons]
    ext <;> simp [Nat.add_comm]

theorem census_phaseGradient (r : Reg) (c : ℤ) : census (phaseGradient r c) = { phase := regSize r } :=
  census_gradientWires _ _

theorem census_maskedCopy (l : Layout) : census (maskedCopy l) = { x := 2, toffoli := 1 } := rfl

/-- **The skeleton's census**: `2w` H, 5 X, `2(d+2)` Phase, 2 CNOT, 2 Toffoli. -/
theorem census_coreSkeleton (ctx : ArithmeticContext) (hw : 0 < ctx.work.width) :
    ((coreSkeleton ctx).map census).sum =
      { h := 2 * ctx.work.width, x := 5, phase := 2 * (ctx.data.width + 2), cnot := 2, toffoli := 2 } := by
  have e : ctx.work.active.qubits.length = ctx.work.width := rfl
  simp only [coreSkeleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    census_retainedHadamards, census_phaseGradient, census_maskedCopy, census_CNOT, census_X,
    regSize_wideOf ctx hw, e]
  ext <;> simp <;> omega

/-! ## Site entries -/

/-- Template widths of a slot for data width `d`, work width `w`, valuation `v`: transforms
`(|r|, 0)`, products at the grown widths `(|x| + 1, |z| + 1)`. -/
def slotWidths (d w v : ℕ) : Slot → ℕ × ℕ
  | .load => (d + 1, w + 1)
  | .qft1 => (w, 0)
  | .qft2 => (d + 1, 0)
  | .subtract => (w + 1, d + 2)
  | .cmpWide => (d + 2, 0)
  | .cmpCarry => (d + 1, 0)
  | .site3 => (2, d + 2)
  | .cmpAccum => (d + 1, 0)
  | .site4Low => (w - v + 1, d + 2)
  | .cmpLowM => (w - v, 0)
  | .cmpLow => (w - v, 0)
  | .site4High => (v + 1, d + 2)
  | .unload => (d + 2, w + 1)
  | .qft5 => (w, 0)

/-- The slot widths of a context. -/
abbrev slotW (ctx : ArithmeticContext) (s : Slot) : ℕ × ℕ :=
  slotWidths ctx.data.width ctx.work.width (valuation ctx) s

/-- One site of the core: slot, ForShor template, widths, executed direction, forward object. -/
structure SiteEntry where
  slot : Slot
  template : Template
  xw : ℕ
  zw : ℕ
  adj : Bool
  gate : LowGate

/-- The census row of an entry. -/
def SiteEntry.row (e : SiteEntry) : Slot × Template × ℕ × ℕ := (e.slot, e.template, e.xw, e.zw)

/-- The census key of an entry (no slot). -/
def SiteEntry.key (e : SiteEntry) : Template × ℕ × ℕ := (e.template, e.xw, e.zw)

/-- **The site list of a provider's core**, labelled by `lab`. -/
def siteList (S : SiteProvider) (lab : Slot → Template) (ctx : ArithmeticContext) : List SiteEntry :=
  (S.calls ctx).map fun c =>
    { slot := c.1, template := lab c.1, xw := (slotW ctx c.1).1, zw := (slotW ctx c.1).2,
      adj := c.2.1, gate := c.2.2 }

/-- **Lemma 15a (census).** Every additive tally of the core is the sum over its site list plus the
skeleton. -/
theorem lowTally_coreFor_siteList {α : Type*} [AddCommMonoid α] (f : LowGate → α) (S : SiteProvider)
    (lab : Slot → Template) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) :
    lowTally f (S.coreFor ctx s) =
      ((siteList S lab ctx).map fun e => lowTally f e.gate).sum +
        ((coreSkeleton ctx).map (lowTally f)).sum := by
  rw [lowTally_coreFor, siteList, List.map_map]
  rfl

/-- **Lemma 15a (census by constructor).** `census core = Σ census(site) + census(skeleton)`, the
skeleton's census `2w` H, 5 X, `2(d+2)` Phase, 2 CNOT, 2 Toffoli. -/
theorem census_coreFor (S : SiteProvider) (lab : Slot → Template) (ctx : ArithmeticContext)
    (s : Step3.Layout (ctx.data.grow 1).active (step3Helper ctx) ctx.flag) (hw : 0 < ctx.work.width) :
    census (S.coreFor ctx s) =
      ((siteList S lab ctx).map fun e => census e.gate).sum +
        { h := 2 * ctx.work.width, x := 5, phase := 2 * (ctx.data.width + 2), cnot := 2, toffoli := 2 } := by
  rw [← census_coreSkeleton ctx hw]
  exact lowTally_coreFor_siteList censusAtom S lab ctx s

/-! ## Rows: the closed form in `(d, w, v)` -/

/-- The slots of the calls, for `highWork` empty (`hi = false`) or not. -/
def callSlots (hi : Bool) : List Slot :=
  [.load, .qft1, .qft2, .subtract, .qft2, .cmpWide, .cmpWide, .cmpWide, .cmpWide, .cmpCarry, .site3,
    .cmpCarry] ++
  (.cmpAccum :: (if hi then [.site4High] else []) ++
    [.site4Low, .cmpLowM, .cmpLow, .site4Low, .cmpAccum]) ++
  ([.cmpAccum, .site4Low, .cmpLow, .cmpLowM, .site4Low] ++ (if hi then [.site4High] else []) ++
    [.cmpAccum]) ++
  [.qft5, .unload]

theorem calls_slots (S : SiteProvider) (ctx : ArithmeticContext) :
    (S.calls ctx).map Prod.fst = callSlots (decide (regSize (coreLayout ctx).highWork ≠ 0)) := by
  by_cases h0 : regSize (coreLayout ctx).highWork = 0 <;>
    simp [SiteProvider.calls, callSlots, h0]

/-- **The census rows in closed form** (policy-independent; provider-dependent only via `lab`). -/
def hybridRows (lab : Slot → Template) (d w v : ℕ) : List (Slot × Template × ℕ × ℕ) :=
  (callSlots (decide (v ≠ 0))).map fun s => (s, lab s, (slotWidths d w v s).1, (slotWidths d w v s).2)

/-- The census keys (no slot) in closed form. -/
def hybridCallList (lab : Slot → Template) (d w v : ℕ) : List (Template × ℕ × ℕ) :=
  (hybridRows lab d w v).map fun r => r.2

/-- **Lemma 15d (rows).** The rows of the site list are the closed form. -/
theorem siteList_rows (S : SiteProvider) (lab : Slot → Template) (ctx : ArithmeticContext)
    (hv : valuation ctx ≤ ctx.work.width) :
    (siteList S lab ctx).map SiteEntry.row =
      hybridRows lab ctx.data.width ctx.work.width (valuation ctx) := by
  have e := calls_slots S ctx
  rw [regSize_highWork ctx hv] at e
  rw [hybridRows, ← e, siteList, List.map_map, List.map_map]
  rfl

theorem siteList_keys (S : SiteProvider) (lab : Slot → Template) (ctx : ArithmeticContext)
    (hv : valuation ctx ≤ ctx.work.width) :
    (siteList S lab ctx).map SiteEntry.key =
      hybridCallList lab ctx.data.width ctx.work.width (valuation ctx) := by
  rw [hybridCallList, ← siteList_rows S lab ctx hv, List.map_map]
  rfl

/-- Add one occurrence of `a` to a count table. -/
def bumpCount {β : Type} [DecidableEq β] : List (β × ℕ) → β → List (β × ℕ)
  | [], a => [(a, 1)]
  | p :: t, a => if p.1 = a then (p.1, p.2 + 1) :: t else p :: bumpCount t a

/-- Grouped counts, in order of first occurrence. -/
def tabulate {β : Type} [DecidableEq β] (l : List β) : List (β × ℕ) := l.foldl bumpCount []

/-! ## Labels of the providers -/

/-- The policy provider's templates. -/
def policyLabels : Slot → Template
  | .load | .unload => .cphaseProduct
  | .subtract | .site3 | .site4Low | .site4High => .phaseProduct
  | .cmpLowM => .scaledQft
  | _ => .qft

/-- The balanced provider's templates (roots and Step 4 products balanced; P3 and transforms not). -/
def balancedLabels : Slot → Template
  | .load | .unload => .balancedCPhaseProduct
  | .subtract | .site4Low | .site4High => .balancedPhaseProduct
  | s => policyLabels s

/-- Replace the `work`/`data` family labels. -/
def labelsWithQFT (lab : Slot → Template) (q1 q2 q5 : Template) : Slot → Template
  | .qft1 => q1
  | .qft2 => q2
  | .qft5 => q5
  | s => lab s

/-- Replace the four approximable comparator member labels. -/
def labelsWithCmp (lab : Slot → Template) (cw cd ca cl : Template) : Slot → Template
  | .cmpWide => cw
  | .cmpCarry => cd
  | .cmpAccum => ca
  | .cmpLow => cl
  | s => lab s

/-! ## The entries are ForShor's lowered objects -/

/-- `g` is ForShor's lowered object of the template at the widths, on the pools `pl`. -/
def IsForShorAt (L : PhaseProductLowerer) (pl : PolicyPools) : Template → ℕ → ℕ → LowGate → Prop
  | .qft, n, _, g => ∃ (r : Reg) (h : L.QFTWorkspaceOK r pl.X pl.Z),
      regSize r = n ∧ g = lowerQFTPlan (L.qftPlan r pl.X pl.Z h)
  | .scaledQft, n, _, g => ∃ (a : ℤ) (r : Reg) (h : L.QFTWorkspaceOK r pl.X pl.Z),
      regSize r = n ∧ g = scaledQFTLowering L a r pl.X pl.Z h
  | .approxQft t, n, _, g => ∃ r : Reg, regSize r = n ∧ g = approxCTWith (policyMiddle L pl) t r
  | .leadingQft t, n, _, g => ∃ r : Reg, regSize r = n ∧ g = lowerPlan (leadingPlan r t)
  | .classicQft m, n, _, g => ∃ r : Reg, regSize r = n ∧ g = lowerPlan (ArithmeticAQFT.truncPlan r m)
  | .phaseProduct, nx, nz, g => ∃ (θ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z)
      (hws : L.GateWorkspaceOK (Gate.PhaseProdUsing θ x z ws)),
      regSize x + 1 = nx ∧ regSize z + 1 = nz ∧ ws.xReserve = pl.X ∧ ws.zReserve = pl.Z ∧
        g = L.lowerGate (Gate.PhaseProdUsing θ x z ws) hws
  | .cphaseProduct, nx, nz, g => ∃ (c : ℕ) (θ : Angle) (x z : Reg) (ws : Gate.PhaseProdWorkspace x z)
      (hws : L.GateWorkspaceOK (Gate.CPhaseProdUsing c θ x z ws)),
      regSize x + 1 = nx ∧ regSize z + 1 = nz ∧ ws.xReserve = pl.X ∧ ws.zReserve = pl.Z ∧
        g = L.lowerGate (Gate.CPhaseProdUsing c θ x z ws) hws
  | .balancedPhaseProduct, nx, nz, g => ∃ (R : Balanced.Rule) (θ : Angle) (x z : Reg)
      (ws : Gate.PhaseProdWorkspace x z)
      (hws : L.GateWorkspaceOK (PhaseProductLowerer.Balanced.balance L R (Gate.PhaseProdUsing θ x z ws))),
      regSize x + 1 = nx ∧ regSize z + 1 = nz ∧ ws.xReserve = pl.X ∧ ws.zReserve = pl.Z ∧
        g = L.lowerGate (PhaseProductLowerer.Balanced.balance L R (Gate.PhaseProdUsing θ x z ws)) hws
  | .balancedCPhaseProduct, nx, nz, g => ∃ (R : Balanced.Rule) (c : ℕ) (θ : Angle) (x z : Reg)
      (ws : Gate.PhaseProdWorkspace x z)
      (hws : L.GateWorkspaceOK (PhaseProductLowerer.Balanced.balance L R (Gate.CPhaseProdUsing c θ x z ws))),
      regSize x + 1 = nx ∧ regSize z + 1 = nz ∧ ws.xReserve = pl.X ∧ ws.zReserve = pl.Z ∧
        g = L.lowerGate (PhaseProductLowerer.Balanced.balance L R (Gate.CPhaseProdUsing c θ x z ws)) hws

/-- The `scaled_qft` object's census is `qft`'s at the same register and pools. -/
theorem census_scaledQFTLowering (L : PhaseProductLowerer) (AF : PhaseProductLowerer.AngleFree L) (a : ℤ) (r X Z : Reg)
    (h : L.QFTWorkspaceOK r X Z) :
    census (scaledQFTLowering L a r X Z h) = census (lowerQFTPlan (L.qftPlan r X Z h)) := by
  rw [← scaledQFTLowering_one]
  exact census_eq_of_eraseAngles (eraseAngles_scaledQFTLowering L AF a 1 r X Z h)

/-- The slot's call `g` is ForShor's object of the slot's template at the slot's widths. -/
abbrev ForShorSlot (L : PhaseProductLowerer) (pl : PolicyPools) (lab : Slot → Template)
    (ctx : ArithmeticContext) (s : Slot) (g : LowGate) : Prop :=
  IsForShorAt L pl (lab s) (slotW ctx s).1 (slotW ctx s).2 g

/-- Per-slot certificate: every slot's object is ForShor's at its template and widths. -/
structure SlotsForShor (S : SiteProvider) (lab : Slot → Template) (L : PhaseProductLowerer)
    (pl : PolicyPools) (ctx : ArithmeticContext) : Prop where
  load : ForShorSlot L pl lab ctx .load S.load
  qft1 : ForShorSlot L pl lab ctx .qft1 (S.qft1 ctx.work.active)
  qft2 : ForShorSlot L pl lab ctx .qft2 (S.qft2 (ctx.data.grow 1).active)
  subtract : ForShorSlot L pl lab ctx .subtract S.subtract
  cmpWide : ForShorSlot L pl lab ctx .cmpWide (S.cmpWide (wideOf ctx))
  cmpCarry : ForShorSlot L pl lab ctx .cmpCarry (S.cmpCarry (ctx.data.grow 1).active)
  site3 : ∀ θ, ForShorSlot L pl lab ctx .site3 (S.site3 (qubitReg ctx.flag) (ctx.data.grow 1).active θ)
  cmpAccum : ForShorSlot L pl lab ctx .cmpAccum (S.cmpAccum (coreLayout ctx).accum)
  site4Low : ∀ θ, ForShorSlot L pl lab ctx .site4Low
    (S.site4 (coreLayout ctx).lowWork (coreLayout ctx).accum θ)
  cmpLowM : ForShorSlot L pl lab ctx .cmpLowM (S.cmpScaled (-(oddPart ctx : ℤ)) (coreLayout ctx).lowWork)
  cmpLow : ForShorSlot L pl lab ctx .cmpLow (S.cmpLow (coreLayout ctx).lowWork)
  site4High : regSize (coreLayout ctx).highWork ≠ 0 → ∀ θ, ForShorSlot L pl lab ctx .site4High
    (S.site4 (coreLayout ctx).highWork (coreLayout ctx).accum θ)
  unload : ForShorSlot L pl lab ctx .unload S.unload
  qft5 : ForShorSlot L pl lab ctx .qft5 (S.qft5 ctx.work.active)

/-- **Lemma 15a (objects).** Under a per-slot certificate every entry of the site list is ForShor's
lowered object of its template at its widths. -/
theorem siteList_forShor {S : SiteProvider} {lab : Slot → Template} {L : PhaseProductLowerer}
    {pl : PolicyPools} {ctx : ArithmeticContext} (h : SlotsForShor S lab L pl ctx) :
    ∀ e ∈ siteList S lab ctx, IsForShorAt L pl e.template e.xw e.zw e.gate := by
  suffices H : ∀ c ∈ S.calls ctx, ForShorSlot L pl lab ctx c.1 c.2.2 by
    intro e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact H c hc
  by_cases h0 : regSize (coreLayout ctx).highWork = 0
  · simp only [SiteProvider.calls, h0, ↓reduceIte, List.forall_mem_cons,
      List.cons_append, List.nil_append, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨h.load, h.qft1, h.qft2, h.subtract, h.qft2, h.cmpWide, h.cmpWide, h.cmpWide, h.cmpWide,
      h.cmpCarry, h.site3 _, h.cmpCarry, h.cmpAccum, h.site4Low _, h.cmpLowM, h.cmpLow, h.site4Low _,
      h.cmpAccum, h.cmpAccum, h.site4Low _, h.cmpLow, h.cmpLowM, h.site4Low _, h.cmpAccum, h.qft5,
      h.unload⟩
  · simp only [SiteProvider.calls, h0, ↓reduceIte, List.forall_mem_cons,
      List.cons_append, List.nil_append, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨h.load, h.qft1, h.qft2, h.subtract, h.qft2, h.cmpWide, h.cmpWide, h.cmpWide, h.cmpWide,
      h.cmpCarry, h.site3 _, h.cmpCarry, h.cmpAccum, h.site4High h0 _, h.site4Low _, h.cmpLowM,
      h.cmpLow, h.site4Low _, h.cmpAccum, h.cmpAccum, h.site4Low _, h.cmpLow, h.cmpLowM,
      h.site4Low _, h.site4High h0 _, h.cmpAccum, h.qft5, h.unload⟩

/-! ## Object lemmas -/

section Objects
variable {L : PhaseProductLowerer} {pl : PolicyPools}

theorem qftOK_of_pools {r : Reg} (hd : ∀ q ∈ pl.X.qubits ++ pl.Z.qubits, q ∉ r.qubits)
    (hfit : ∀ p ∈ ctSplits r, PoolFit L pl p.1 p.2) : L.QFTWorkspaceOK r pl.X pl.Z :=
  (qftWorkspaceOK_iff_ctSplits L pl r).mpr
    ⟨fun _ hr hx => hd _ (List.mem_append_left _ hx) hr,
      fun _ hr hz => hd _ (List.mem_append_right _ hz) hr, hfit⟩

theorem qft_forShor {r : Reg} {n m : ℕ} (h : L.QFTWorkspaceOK r pl.X pl.Z) (hn : regSize r = n) :
    IsForShorAt L pl .qft n m (scaledCT (policyMiddle L pl) 1 r) :=
  ⟨r, h, hn, scaledCT_policy_eq_lowerQFTPlan L pl r h⟩

theorem scaled_forShor {r : Reg} {n m : ℕ} (a : ℤ) (h : L.QFTWorkspaceOK r pl.X pl.Z)
    (hn : regSize r = n) : IsForShorAt L pl .scaledQft n m (scaledCT (policyMiddle L pl) a r) :=
  ⟨a, r, h, hn, scaledCT_policy_eq_scaledQFTLowering L pl a r h⟩

theorem approx_forShor {r : Reg} {n m : ℕ} (t : ℕ) (hn : regSize r = n) :
    IsForShorAt L pl (.approxQft t) n m (approxCTWith (policyMiddle L pl) t r) :=
  ⟨r, hn, rfl⟩

theorem leading_forShor {r : Reg} {n m : ℕ} (t : ℕ) (hn : regSize r = n) :
    IsForShorAt L pl (.leadingQft t) n m (aqftSlot t r) :=
  ⟨r, hn, rfl⟩

theorem classic_forShor {r : Reg} {n k : ℕ} (m : ℕ) (hn : regSize r = n) :
    IsForShorAt L pl (.classicQft m) n k (lowerPlan (ArithmeticAQFT.truncPlan r m)) :=
  ⟨r, hn, rfl⟩

theorem pp_forShor {x z : Reg} {nx nz : ℕ} (h : PoolFit L pl x z) (θ : Angle)
    (hx : regSize x + 1 = nx) (hz : regSize z + 1 = nz) :
    IsForShorAt L pl .phaseProduct nx nz (policyMiddle L pl x z θ) := by
  rw [policyMiddle_of_fit L pl h]
  exact ⟨θ, x, z, h.workspace, (PolicyRoot.gateWorkspaceOK_uncontrolled_iff L θ h.workspace).mpr
    h.workspaceOK, hx, hz, rfl, rfl, rfl⟩

theorem root_none_forShor {x z : Reg} {φ : Angle} {nx nz : ℕ} (r : PolicyRoot L x z none φ pl)
    (hx : regSize x + 1 = nx) (hz : regSize z + 1 = nz) :
    IsForShorAt L pl .phaseProduct nx nz r.circuit :=
  ⟨φ, x, z, r.ws, r.hws, hx, hz, r.xReserve_eq, r.zReserve_eq, rfl⟩

theorem root_some_forShor {x z : Reg} {c : ℕ} {φ : Angle} {nx nz : ℕ}
    (r : PolicyRoot L x z (some c) φ pl) (hx : regSize x + 1 = nx) (hz : regSize z + 1 = nz) :
    IsForShorAt L pl .cphaseProduct nx nz r.circuit :=
  ⟨c, φ, x, z, r.ws, r.hws, hx, hz, r.xReserve_eq, r.zReserve_eq, rfl⟩

theorem balancedRoot_none_forShor (R : Balanced.Rule) {x z : Reg} {φ : Angle} {nx nz : ℕ}
    (r : PolicyRoot L x z none φ pl) (hx : regSize x + 1 = nx) (hz : regSize z + 1 = nz) :
    IsForShorAt L pl .balancedPhaseProduct nx nz (r.balancedCircuit R) :=
  ⟨R, φ, x, z, r.ws, PhaseProductLowerer.Balanced.balance_ok L R _ r.hws, hx, hz, r.xReserve_eq, r.zReserve_eq, rfl⟩

theorem balancedRoot_some_forShor (R : Balanced.Rule) {x z : Reg} {c : ℕ} {φ : Angle} {nx nz : ℕ}
    (r : PolicyRoot L x z (some c) φ pl) (hx : regSize x + 1 = nx) (hz : regSize z + 1 = nz) :
    IsForShorAt L pl .balancedCPhaseProduct nx nz (r.balancedCircuit R) :=
  ⟨R, c, φ, x, z, r.ws, PhaseProductLowerer.Balanced.balance_ok L R _ r.hws, hx, hz, r.xReserve_eq, r.zReserve_eq, rfl⟩

theorem balancedPP_forShor (R : Balanced.Rule) {x z : Reg} {nx nz : ℕ} (h : PoolFit L pl x z)
    (θ : Angle) (hx : regSize x + 1 = nx) (hz : regSize z + 1 = nz) :
    IsForShorAt L pl .balancedPhaseProduct nx nz (balancedPolicyMiddle L R pl x z θ) := by
  rw [balancedPolicyMiddle_of_fit L R pl h]
  exact balancedRoot_none_forShor R (PolicyRoot.ofFit (φ := θ) h none (fun _ hc => by simp at hc))
    hx hz

end Objects

/-! ## Certificates of the providers -/

section Certificates
variable {L : PhaseProductLowerer} {ctx : ArithmeticContext} {pl : PolicyPools}
  (hpl : CorePools ctx pl) (hfit : CoreSitesFit L ctx pl) (r : PolicyPhases L ctx pl)
  (hw : 0 < ctx.work.width) (hv : valuation ctx ≤ ctx.work.width)
include hpl hfit hw hv

/-- **The policy provider's sites are ForShor's objects** (premises: the core's own `CorePools`,
`CoreSitesFit`, and the width facts `0 < w`, `v ≤ w` of every configuration). -/
theorem policyProvider_slotsForShor : SlotsForShor (policyProvider L pl r) policyLabels L pl ctx where
  load := root_some_forShor r.load rfl rfl
  qft1 := qft_forShor (qftOK_of_pools hpl.not_work hfit.ct_work) rfl
  qft2 := qft_forShor (qftOK_of_pools hpl.not_dataCarry hfit.ct_carry) (regSize_dataCarry ctx)
  subtract := root_none_forShor r.subtract rfl (by rw [regSize_dataCarry]; rfl)
  cmpWide := qft_forShor (qftOK_of_pools hpl.not_wideOf hfit.ct_wide) (regSize_wideOf ctx hw)
  cmpCarry := qft_forShor (qftOK_of_pools hpl.not_dataCarry hfit.ct_carry) (regSize_dataCarry ctx)
  site3 := fun θ => pp_forShor hfit.p3 θ rfl (by rw [regSize_dataCarry]; rfl)
  cmpAccum := qft_forShor (qftOK_of_pools hpl.not_accum hfit.ct_accum) (regSize_accum ctx)
  site4Low := fun θ => pp_forShor hfit.pLow θ (by rw [regSize_lowWork]; rfl) (by rw [regSize_accum]; rfl)
  cmpLowM := scaled_forShor _ (qftOK_of_pools hpl.not_lowWork hfit.ct_low) (regSize_lowWork ctx)
  cmpLow := qft_forShor (qftOK_of_pools hpl.not_lowWork hfit.ct_low) (regSize_lowWork ctx)
  site4High := fun h θ => pp_forShor (hfit.pHigh h) θ (by rw [regSize_highWork ctx hv]; rfl)
    (by rw [regSize_accum]; rfl)
  unload := root_some_forShor r.unload (by rw [regSize_dataCarry]; rfl) rfl
  qft5 := qft_forShor (qftOK_of_pools hpl.not_work hfit.ct_work) rfl

/-- **The balanced provider's sites are ForShor's objects** (balanced roots and Step 4 products:
ForShor's `--balanced` lowering; P3 and the transforms as in the policy provider). -/
theorem balancedProvider_slotsForShor (R : Balanced.Rule) :
    SlotsForShor (balancedProvider L R pl r) balancedLabels L pl ctx where
  load := balancedRoot_some_forShor R r.load rfl rfl
  qft1 := (policyProvider_slotsForShor hpl hfit r hw hv).qft1
  qft2 := (policyProvider_slotsForShor hpl hfit r hw hv).qft2
  subtract := balancedRoot_none_forShor R r.subtract rfl (by rw [regSize_dataCarry]; rfl)
  cmpWide := (policyProvider_slotsForShor hpl hfit r hw hv).cmpWide
  cmpCarry := (policyProvider_slotsForShor hpl hfit r hw hv).cmpCarry
  site3 := (policyProvider_slotsForShor hpl hfit r hw hv).site3
  cmpAccum := (policyProvider_slotsForShor hpl hfit r hw hv).cmpAccum
  site4Low := fun θ => balancedPP_forShor R hfit.pLow θ (by rw [regSize_lowWork]; rfl)
    (by rw [regSize_accum]; rfl)
  cmpLowM := (policyProvider_slotsForShor hpl hfit r hw hv).cmpLowM
  cmpLow := (policyProvider_slotsForShor hpl hfit r hw hv).cmpLow
  site4High := fun h θ => balancedPP_forShor R (hfit.pHigh h) θ (by rw [regSize_highWork ctx hv]; rfl)
    (by rw [regSize_accum]; rfl)
  unload := balancedRoot_some_forShor R r.unload (by rw [regSize_dataCarry]; rfl) rfl
  qft5 := (policyProvider_slotsForShor hpl hfit r hw hv).qft5

end Certificates

section Stacking
variable {S : SiteProvider} {lab : Slot → Template} {L : PhaseProductLowerer} {pl : PolicyPools}
  {ctx : ArithmeticContext}

/-- Replacing the `work`/`data` families keeps the certificate, given the new slots' objects. -/
theorem SlotsForShor.withQFT (h : SlotsForShor S lab L pl ctx) {q1 q2 q5 : QFTSlot}
    {T1 T2 T5 : Template}
    (h1 : IsForShorAt L pl T1 ctx.work.width 0 (q1 ctx.work.active))
    (h2 : IsForShorAt L pl T2 (ctx.data.width + 1) 0 (q2 (ctx.data.grow 1).active))
    (h5 : IsForShorAt L pl T5 ctx.work.width 0 (q5 ctx.work.active)) :
    SlotsForShor (S.withQFT q1 q2 q5) (labelsWithQFT lab T1 T2 T5) L pl ctx where
  load := h.load
  qft1 := h1
  qft2 := h2
  subtract := h.subtract
  cmpWide := h.cmpWide
  cmpCarry := h.cmpCarry
  site3 := h.site3
  cmpAccum := h.cmpAccum
  site4Low := h.site4Low
  cmpLowM := h.cmpLowM
  cmpLow := h.cmpLow
  site4High := h.site4High
  unload := h.unload
  qft5 := h5

/-- Replacing the four approximable comparator members keeps the certificate. -/
theorem SlotsForShor.withCmp (h : SlotsForShor S lab L pl ctx) {fw fd fz f1 : QFTSlot}
    {Tw Td Ta Tl : Template}
    (hw' : IsForShorAt L pl Tw (ctx.data.width + 2) 0 (fw (wideOf ctx)))
    (hd : IsForShorAt L pl Td (ctx.data.width + 1) 0 (fd (ctx.data.grow 1).active))
    (ha : IsForShorAt L pl Ta (ctx.data.width + 1) 0 (fz (coreLayout ctx).accum))
    (hl : IsForShorAt L pl Tl (ctx.work.width - valuation ctx) 0 (f1 (coreLayout ctx).lowWork)) :
    SlotsForShor (S.withCmp fw fd fz f1) (labelsWithCmp lab Tw Td Ta Tl) L pl ctx where
  load := h.load
  qft1 := h.qft1
  qft2 := h.qft2
  subtract := h.subtract
  cmpWide := hw'
  cmpCarry := hd
  site3 := h.site3
  cmpAccum := ha
  site4Low := h.site4Low
  cmpLowM := h.cmpLowM
  cmpLow := hl
  site4High := h.site4High
  unload := h.unload
  qft5 := h.qft5

end Stacking

section Instances
variable {L : PhaseProductLowerer} {ctx : ArithmeticContext} {pl : PolicyPools}
  (hpl : CorePools ctx pl) (hfit : CoreSitesFit L ctx pl) (r : PolicyPhases L ctx pl)
  (hw : 0 < ctx.work.width) (hv : valuation ctx ≤ ctx.work.width)
include hpl hfit hw hv

/-- The approximate-CT provider (lemma 8's core: cutoffs `t1`, `t2`, `t5` on Steps 1, 2, 5). -/
theorem approxProvider_slotsForShor (t1 t2 t5 : ℕ) :
    SlotsForShor ((policyProvider L pl r).withQFT (approxCTWith (policyMiddle L pl) t1)
        (approxCTWith (policyMiddle L pl) t2) (approxCTWith (policyMiddle L pl) t5))
      (labelsWithQFT policyLabels (.approxQft t1) (.approxQft t2) (.approxQft t5)) L pl ctx :=
  (policyProvider_slotsForShor hpl hfit r hw hv).withQFT (approx_forShor t1 rfl)
    (approx_forShor t2 (regSize_dataCarry ctx)) (approx_forShor t5 rfl)

/-- The approximate comparator provider (`approxCmpCoreWith`: approximate CT and the four
approximable comparator members leading-bit with the policy's products; `a = −M` exact). -/
theorem approxCmpProvider_slotsForShor (t1 t2 t5 tW tD tA tL : ℕ) :
    SlotsForShor (((policyProvider L pl r).withQFT (approxCTWith (policyMiddle L pl) t1)
        (approxCTWith (policyMiddle L pl) t2) (approxCTWith (policyMiddle L pl) t5)).withCmp
        (approxCTWith (policyMiddle L pl) tW) (approxCTWith (policyMiddle L pl) tD)
        (approxCTWith (policyMiddle L pl) tA) (approxCTWith (policyMiddle L pl) tL))
      (labelsWithCmp (labelsWithQFT policyLabels (.approxQft t1) (.approxQft t2) (.approxQft t5))
        (.approxQft tW) (.approxQft tD) (.approxQft tA) (.approxQft tL)) L pl ctx :=
  (approxProvider_slotsForShor hpl hfit r hw hv t1 t2 t5).withCmp
    (approx_forShor tW (regSize_wideOf ctx hw)) (approx_forShor tD (regSize_dataCarry ctx))
    (approx_forShor tA (regSize_accum ctx)) (approx_forShor tL (regSize_lowWork ctx))

/-- The stacked provider (balanced; ApproxQFT's leading-bit plan in `work`; approximate CT in
`data`). -/
theorem stackedProvider_slotsForShor (R : Balanced.Rule) (t1 t2 t5 : ℕ) :
    SlotsForShor (stackedProvider L R pl r t1 t2 t5)
      (labelsWithQFT balancedLabels (.leadingQft t1) (.approxQft t2) (.leadingQft t5)) L pl ctx :=
  (balancedProvider_slotsForShor hpl hfit r hw hv R).withQFT (leading_forShor t1 rfl)
    (approx_forShor t2 (regSize_dataCarry ctx)) (leading_forShor t5 rfl)

/-- **The classic provider** (forshor_aqft's `classic m` in the hybrid's `work` slots at `mw` and
its `data` slot at `md`; balanced): every site is ForShor's object, `classic_qft` at the three slots. -/
theorem classicProvider_slotsForShor (R : Balanced.Rule) (mw md : ℕ) :
    SlotsForShor ((balancedProvider L R pl r).withQFT (fun q => lowerPlan (ArithmeticAQFT.truncPlan q mw))
        (fun q => lowerPlan (ArithmeticAQFT.truncPlan q md)) (fun q => lowerPlan (ArithmeticAQFT.truncPlan q mw)))
      (labelsWithQFT balancedLabels (.classicQft mw) (.classicQft md) (.classicQft mw)) L pl ctx :=
  (balancedProvider_slotsForShor hpl hfit r hw hv R).withQFT (classic_forShor mw rfl)
    (classic_forShor md (regSize_dataCarry ctx)) (classic_forShor mw rfl)

/-- The fully stacked provider (`cmpStackedProvider`). -/
theorem cmpStackedProvider_slotsForShor (R : Balanced.Rule) (t1 t2 t5 tW tD tA tL : ℕ) :
    SlotsForShor (cmpStackedProvider L R pl r t1 t2 t5 tW tD tA tL)
      (labelsWithCmp (labelsWithQFT balancedLabels (.leadingQft t1) (.approxQft t2) (.leadingQft t5))
        (.approxQft tW) (.approxQft tD) (.approxQft tA) (.approxQft tL)) L pl ctx :=
  (stackedProvider_slotsForShor hpl hfit r hw hv R t1 t2 t5).withCmp
    (approx_forShor tW (regSize_wideOf ctx hw)) (approx_forShor tD (regSize_dataCarry ctx))
    (approx_forShor tA (regSize_accum ctx)) (approx_forShor tL (regSize_lowWork ctx))

end Instances

/-! ## Timeline -/

/-- A provider's peak term of a slot. -/
def CoreTerms.get (t : CoreTerms) : Slot → ℕ
  | .load => t.load
  | .qft1 => t.qft1
  | .qft2 => t.qft2
  | .subtract => t.subtract
  | .cmpWide => t.cmpWide
  | .cmpCarry => t.cmpCarry
  | .site3 => t.site3
  | .cmpAccum => t.cmpAccum
  | .site4Low => t.site4Low
  | .cmpLowM => t.cmpLowM
  | .cmpLow => t.cmpLow
  | .site4High => t.site4High
  | .unload => t.unload
  | .qft5 => t.qft5

/-- **The qubit timeline**: each entry of the site list with its slot's peak term (qubits above the
core's live base while that call runs). -/
def siteTimeline (t : CoreTerms) (sites : List SiteEntry) : List (Slot × ℕ) :=
  sites.map fun e => (e.slot, t.get e.slot)

/-- The timeline's maximum. -/
def timelineMax (t : CoreTerms) (sites : List SiteEntry) : ℕ :=
  ((siteTimeline t sites).map Prod.snd).foldr max 0

/-- **The provider's peak term is the timeline's maximum** over the site list. -/
theorem CoreTerms.total_eq_timelineMax (t : CoreTerms) (S : SiteProvider) (lab : Slot → Template)
    (ctx : ArithmeticContext) :
    t.total (coreLayout ctx).highWork = timelineMax t (siteList S lab ctx) := by
  by_cases h0 : regSize (coreLayout ctx).highWork = 0
  · simp only [timelineMax, siteTimeline, siteList, SiteProvider.calls, h0, ↓reduceIte,
      CoreTerms.total, bodyTerm, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.foldr, CoreTerms.get]
    apply le_antisymm <;> simp only [max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self, Nat.zero_le]
  · simp only [timelineMax, siteTimeline, siteList, SiteProvider.calls, h0, ↓reduceIte,
      CoreTerms.total, bodyTerm, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.foldr, CoreTerms.get]
    apply le_antisymm <;> simp only [max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self, Nat.zero_le]

/-- **Peak over the timeline** (equality, ForShor's `peakQubitsFor`): `|hybridBase| + timelineMax`. -/
theorem SiteProvider.core_peak_timeline {S : SiteProvider} (lab : Slot → Template) {m : NegationMethod}
    {t : CoreTerms} {η : ℝ} (cfg : ModMulConfig η) (profile : FactoringProfile (configContext cfg))
    (hW : S.Walks (configContext cfg) m t) :
    (S.core cfg profile).peakQubitsFor m (hybridBase (configContext cfg)) =
      (hybridBase (configContext cfg)).card + timelineMax t (siteList S lab (configContext cfg)) := by
  rw [SiteProvider.core_peak cfg profile hW, CoreTerms.total_eq_timelineMax t S lab]

#print axioms lowTally_scaledCT
#print axioms lowTally_approxCTWith
#print axioms census_ctSkeleton
#print axioms census_scaledCT_policy_split
#print axioms census_approxCTWith_policy
#print axioms approxCTWith_eq_scaledCT
#print axioms coreFor_eq_interleaved
#print axioms lowTally_coreFor
#print axioms census_coreSkeleton
#print axioms lowTally_coreFor_siteList
#print axioms census_coreFor
#print axioms siteList_rows
#print axioms siteList_keys
#print axioms census_scaledQFTLowering
#print axioms siteList_forShor
#print axioms policyProvider_slotsForShor
#print axioms balancedProvider_slotsForShor
#print axioms approxProvider_slotsForShor
#print axioms approxCmpProvider_slotsForShor
#print axioms stackedProvider_slotsForShor
#print axioms classicProvider_slotsForShor
#print axioms cmpStackedProvider_slotsForShor
#print axioms CoreTerms.total_eq_timelineMax
#print axioms SiteProvider.core_peak_timeline

end Hybrid
