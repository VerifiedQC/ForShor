import Hybrid.Construction
import Hybrid.StreamProof
import Hybrid.Step3
import Hybrid.PolicyRoot

/-!
# Two-slot (per-family) copies of the hybrid's constructions

The existing constructions pass **one** `Middle` both to `scaledCT` (every Fourier transform) and
to the direct product calls. Here the transform slot and the product slot are separate:

* every **transform call** a separate gate argument (`Fw`, `Fd` in Step 3; `Fz`, `Fa`, `F1` in
  Step 4: `accum`, `lowWork` at `a = -M`, `lowWork` at `a = 1`), and a **QFT slot**
  `F : QFTSlot = Reg → LowGate` for the Step 1/2/5 transforms;
* a **site slot** `site : Middle` for the direct products (P3 in Step 3, P4a/P4b/P4c in Step 4);
* the Step 1/2/5 roots as plain `LowGate`s.

Constructions: `fourierMulG`, `splitTransferG`, `splitTransferRegionG`, `splitTransferWithHighG`,
`streamBodyG`, `streamedComparatorG` (arguments `site l M Fz Fa` and `F1`), `scaledTranslationG`, `constantTranslationG`,
`Step3.comparisonG`, `Step3.step3G site s N Fw Fd` (the argument shape of the per-member
`streamedComparatorWith` / `step3With`), `load₂` (Step 1 shell, Step 5 = its adjoint) and `subtract₂`
(Step 2 shell). Each old construction is the **diagonal instance** (every transform
`scaledCT middle a r`, `site := middle`), by `rfl` (`*_eq_G`, `*_eq_two`).

Exactness is stated per call, on a code, by three laws:

* `ScaledLaw qs code T a r`: `T` is the scaled DFT `a` of `r` on the basis states of `code`
  (`scaledCT_basis`'s conclusion, `scaledCT_law`);
* `SiteLaw qs code site x z`: the diagonal product phase at the pair `(x, z)` (`MiddleExact`'s
  conclusion at one pair);
* (`Hybrid/SiteProvider.lean`) `RootLaw`: the macro's diagonal phase.

The basis lemmas (`*G_basis`, `*G_upstream_*`) are the old ones with the old `MiddleExact`
hypothesis replaced by exactly the laws of the calls the construction makes.
-/

namespace Hybrid

open Shor ArithmeticAQFT
open scoped BigOperators

/-! ## Slots and laws -/

/-- A family's scaled Fourier transform: `T a r` is the lowered scaled DFT `a` of `r`. -/
abbrev Transform := ℤ → Reg → LowGate

/-- A family's lowered QFT (`a = 1`). -/
abbrev QFTSlot := Reg → LowGate

/-- `T` is the scaled DFT `a` of `r` on every basis state of `code`. -/
def ScaledLaw (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (code : qs.Basis → Prop) (T : LowGate) (a : ℤ) (r : Reg) : Prop :=
  ∀ b, code b → LowerGateClass.evalL (qs := qs) T (qs.ket b) =
    fourierKet qs r (a * (RegEncoding.toNat r b : ℤ)) b

/-- The site slot is the diagonal product phase at the operand pair `(x, z)`, for every angle,
on every basis state of `code`. -/
def SiteLaw (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (code : qs.Basis → Prop) (site : Middle) (x z : Reg) : Prop :=
  ∀ (θ : Angle) (b : qs.Basis), code b →
    LowerGateClass.evalL (qs := qs) (site x z θ) (qs.ket b) =
      turnPhase (θ / 2 * RegEncoding.toNat x b * RegEncoding.toNat z b) • qs.ket b

theorem MiddleExact.siteLaw {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    {code : qs.Basis → Prop} {m : Middle} (h : MiddleExact qs code m) {x z : Reg}
    (hd : Shor.Disjoint x z) : SiteLaw qs code m x z :=
  fun θ b hb => h x z hd θ b hb

/-- The old transform satisfies the law wherever its middle is exact. -/
theorem scaledCT_law (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] {m : Middle} {code : qs.Basis → Prop} (hm : MiddleExact qs code m)
    {a : ℤ} (ha : Odd a) {r : Reg} (stable : WriteStable r code) :
    ScaledLaw qs code (scaledCT m a r) a r :=
  fun b hb => scaledCT_basis qs m code hm a ha r stable b hb

theorem ScaledLaw.mono {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    {code code' : qs.Basis → Prop} {T : LowGate} {a : ℤ} {r : Reg} (h : ScaledLaw qs code T a r)
    (hc : ∀ b, code' b → code b) : ScaledLaw qs code' T a r :=
  fun b hb => h b (hc b hb)

theorem SiteLaw.mono {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    {code code' : qs.Basis → Prop} {site : Middle} {x z : Reg} (h : SiteLaw qs code site x z)
    (hc : ∀ b, code' b → code b) : SiteLaw qs code' site x z :=
  fun θ b hb => h θ b (hc b hb)

/-! ## The constructions

Every transform call is a separate gate argument, in the order of the calls; the product slot is
a `Middle`. (The argument shape is that of `step3With m s N Fw Fd` and of
`streamedComparatorWith` with arguments `m l M Fz Fa` and `F1`.) -/

/-- `Fa ;; F1†`: multiplication by `a` through the Fourier basis. -/
def fourierMulG (Fa F1 : LowGate) : LowGate :=
  Fa ;; F1.adj

def splitTransferG (site : Middle) (a : ℤ) (x z : Reg) (Fz Fa F1 : LowGate) : LowGate :=
  splitActions Fz
    (site x z (2 * (a : ℚ) / (ASize x * ASize z)))
    (fourierMulG Fa F1)
    (site x z (-2 / (ASize x * ASize z)))

def splitTransferRegionG (site : Middle) (a : ℤ) (x high z : Reg) (Fz Fa F1 : LowGate) : LowGate :=
  splitActions Fz
    (site high z (2 * (a : ℚ) / ASize z) ;;
      site x z (2 * (a : ℚ) / (ASize x * ASize z)))
    (fourierMulG Fa F1)
    (site x z (-2 / (ASize x * ASize z)))

def splitTransferWithHighG (site : Middle) (a : ℤ) (x high z : Reg) (Fz Fa F1 : LowGate) :
    LowGate :=
  if regSize high = 0 then splitTransferG site a x z Fz Fa F1
  else splitTransferRegionG site a x high z Fz Fa F1

/-- Step 4's body: `Fz` the `accum` transform, `Fa` the `lowWork` transform at `a = -M`, `F1` the
`lowWork` transform at `a = 1`. -/
def streamBodyG (site : Middle) (l : Layout) (M : Nat) (Fz Fa F1 : LowGate) : LowGate :=
  splitTransferWithHighG site (-(M : ℤ)) l.lowWork l.highWork l.accum Fz Fa F1

def streamedComparatorG (site : Middle) (l : Layout) (M : Nat) (Fz Fa F1 : LowGate) : LowGate :=
  maskedCopy l ;; computeCopyUncompute (streamBodyG site l M Fz Fa F1) (maskedCopy l)

def scaledTranslationG (site : Middle) (a : ℤ) (source accum : Reg) (F : LowGate) : LowGate :=
  fourierTranslate F (site source accum (2 * (a : ℚ) / ASize accum))

def constantTranslationG (r : Reg) (c : ℤ) (F : LowGate) : LowGate :=
  fourierTranslate F (phaseGradient r c)

namespace Step3

/-- Step 3's comparison with `Fw` the transform of `wide layout`. -/
def comparisonG {data : Reg} {helper flag : Nat} (layout : Layout data helper flag) (N : Nat)
    (Fw : LowGate) : LowGate :=
  let A := constantTranslationG (wide layout) (-(N : ℤ)) Fw
  let C := LowGate.CNOT helper flag
  (C ;; computeCopyUncompute A C) ;; .X flag

/-- Step 3: `Fw` the `wide` transform (comparison), `Fd` the `data` transform (subtraction). -/
def step3G (site : Middle) {data : Reg} {helper flag : Nat} (layout : Layout data helper flag)
    (N : Nat) (Fw Fd : LowGate) : LowGate :=
  comparisonG layout N Fw ;;
    scaledTranslationG site (-(N : ℤ)) (qubitReg flag) data Fd

end Step3

/-- Step 1 shell (Step 5 is its adjoint): Hadamards on `z`, the root, the inverse QFT on `z`. -/
def load₂ (F : QFTSlot) (root : LowGate) (z : Reg) : LowGate :=
  retainedHadamards z.qubits ;; root ;; (F z).adj

/-- Step 2 shell: QFT on `z`, the root, the inverse QFT on `z`. -/
def subtract₂ (F : QFTSlot) (root : LowGate) (z : Reg) : LowGate :=
  F z ;; root ;; (F z).adj

/-! ## The old constructions are the diagonal instance -/

section Diagonal
variable (m : Middle)

theorem fourierMul_eq_G (a : ℤ) (r : Reg) :
    fourierMul m a r = fourierMulG (scaledCT m a r) (scaledCT m 1 r) := rfl

theorem splitTransfer_eq_G (a : ℤ) (x z : Reg) :
    splitTransfer m a x z = splitTransferG m a x z (scaledCT m 1 z) (scaledCT m a x) (scaledCT m 1 x) :=
  rfl

theorem splitTransferRegion_eq_G (a : ℤ) (x high z : Reg) :
    splitTransferRegion m a x high z =
      splitTransferRegionG m a x high z (scaledCT m 1 z) (scaledCT m a x) (scaledCT m 1 x) := rfl

theorem splitTransferWithHigh_eq_G (a : ℤ) (x high z : Reg) :
    splitTransferWithHigh m a x high z =
      splitTransferWithHighG m a x high z (scaledCT m 1 z) (scaledCT m a x) (scaledCT m 1 x) := rfl

theorem streamBody_eq_G (l : Layout) (M : Nat) :
    streamBody m l M = streamBodyG m l M (scaledCT m 1 l.accum) (scaledCT m (-(M : ℤ)) l.lowWork)
      (scaledCT m 1 l.lowWork) := rfl

theorem streamedComparator_eq_G (l : Layout) (M : Nat) :
    streamedComparator m l M = streamedComparatorG m l M (scaledCT m 1 l.accum)
      (scaledCT m (-(M : ℤ)) l.lowWork) (scaledCT m 1 l.lowWork) := rfl

theorem scaledTranslation_eq_G (a : ℤ) (source accum : Reg) :
    scaledTranslation m a source accum = scaledTranslationG m a source accum (scaledCT m 1 accum) :=
  rfl

theorem constantTranslation_eq_G (r : Reg) (c : ℤ) :
    constantTranslation m r c = constantTranslationG r c (scaledCT m 1 r) := rfl

theorem Step3.comparison_eq_G {data : Reg} {helper flag : Nat}
    (layout : Step3.Layout data helper flag) (N : Nat) :
    Step3.comparison m layout N = Step3.comparisonG layout N (scaledCT m 1 (Step3.wide layout)) := rfl

theorem Step3.step3_eq_G {data : Reg} {helper flag : Nat}
    (layout : Step3.Layout data helper flag) (N : Nat) :
    Step3.step3 m layout N =
      Step3.step3G m layout N (scaledCT m 1 (Step3.wide layout)) (scaledCT m 1 data) := rfl

theorem policyStep1_eq_two {L : PhaseProductLowerer} {pl : PolicyPools} (c N ctrl : Nat)
    (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot L data.active work.active (some ctrl) (step1Coefficient c N) pl) :
    policyStep1 m c N ctrl data work hw r = load₂ (scaledCT m 1) r.circuit work.active := rfl

theorem policyStep2_eq_two {L : PhaseProductLowerer} {pl : PolicyPools} (N : Nat)
    (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot L work.active (data.grow 1).active none (step2Coefficient N data work) pl) :
    policyStep2 m N data work hw r = subtract₂ (scaledCT m 1) r.circuit (data.grow 1).active := rfl

theorem policyStep5_eq_two {L : PhaseProductLowerer} {pl : PolicyPools} (k5 N ctrl : Nat)
    (data work : ExtReg) (hw : ModMulCircuitWorkspaceOK data work)
    (r : PolicyRoot L (data.grow 1).active work.active (some ctrl) (step5Coefficient k5 N) pl) :
    policyStep5 m k5 N ctrl data work hw r = (load₂ (scaledCT m 1) r.circuit work.active).adj := rfl

theorem retainedStep1_eq_two (c N ctrl : Nat) (data work : ExtReg)
    (hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id data.active work.active (some ctrl) (step1Coefficient c N)) :
    retainedStep1 m c N ctrl data work hw p = load₂ (scaledCT m 1) p.circuit work.active := rfl

theorem retainedStep2_eq_two (N : Nat) (data work : ExtReg)
    (hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id work.active (data.grow 1).active none (step2Coefficient N data work)) :
    retainedStep2 m N data work hw p = subtract₂ (scaledCT m 1) p.circuit (data.grow 1).active :=
  rfl

theorem retainedStep5_eq_two (k5 N ctrl : Nat) (data work : ExtReg)
    (hw : ModMulCircuitWorkspaceOK data work) {id : String}
    (p : RetainedPhase id (data.grow 1).active work.active (some ctrl) (step5Coefficient k5 N)) :
    retainedStep5 m k5 N ctrl data work hw p = (load₂ (scaledCT m 1) p.circuit work.active).adj :=
  rfl

end Diagonal

/-! ## Basis laws of the two-slot constructions -/

theorem fourierMulG_basis
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    {Fa F1 : LowGate} (code : qs.Basis → Prop) (a : ℤ) (r : Reg)
    (hTa : ScaledLaw qs code Fa a r) (hT1 : ScaledLaw qs code F1 1 r)
    (stable : WriteStable r code) (b : qs.Basis) (hb : code b) :
    LowerGateClass.evalL (qs := qs) (fourierMulG Fa F1) (qs.ket b) =
      qs.ket (RegEncoding.writeNat r ((a * (RegEncoding.toNat r b : ℤ)) % ASize r).toNat b) := by
  let x := a * (RegEncoding.toNat r b : ℤ)
  let k := (x % (ASize r : ℤ)).toNat
  have hpos : 0 < (ASize r : ℤ) := by
    exact_mod_cast (show 0 < ASize r by simp [ASize])
  have hcast : (k : ℤ) = x % ASize r := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hk : k < ASize r := by
    have h := Int.emod_lt_of_pos x hpos
    omega
  have he := hT1 (RegEncoding.writeNat r k b) (stable r (fun _ h => h) k b hk hb)
  rw [one_mul, RegEncoding.toNat_writeNat_of_lt r k b hk, fourierKet_write, hcast,
    fourierKet_periodic] at he
  simp only [fourierMulG, LowerGateClass.evalL_seq]
  rw [hTa b hb, ← he]
  exact LowerGateClass.evalL_adj_apply (qs := qs) _ _

set_option maxHeartbeats 1500000 in
theorem splitTransferG_basis
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    {Fz Fa F1 : LowGate} (site : Middle) (code : qs.Basis → Prop)
    (a : ℤ) (x z : Reg) (hdis : Shor.Disjoint x z)
    (hTz : ScaledLaw qs code Fz 1 z) (hTa : ScaledLaw qs code Fa a x)
    (hTx : ScaledLaw qs code F1 1 x) (hsite : SiteLaw qs code site x z)
    (xstable : WriteStable x code) (zstable : WriteStable z code)
    (b : qs.Basis) (hb : code b) :
    LowerGateClass.evalL (qs := qs) (splitTransferG site a x z Fz Fa F1) (qs.ket b) =
      qs.ket (RegEncoding.writeNat z
        (translatedLabel z (RegEncoding.toNat z b : ℤ) (splitQuotient (ASize x) a (RegEncoding.toNat x b)))
        (RegEncoding.writeNat x (splitRemainder (ASize x) a (RegEncoding.toNat x b)) b)) := by
  unfold splitTransferG
  apply splitActions_basis qs x z a _ _ _ _ b hdis
  · simpa only [one_mul] using hTz b hb
  · intro y
    have hs := hsite (2 * (a : ℚ) / (ASize x * ASize z))
      (RegEncoding.writeNat z y.val b) (zstable z (fun _ hp => hp) y.val b y.isLt hb)
    rw [RegEncoding.toNat_left_write_right _ _ hdis, RegEncoding.toNat_writeNat_of_lt _ _ _ y.isLt] at hs
    rw [hs]
    congr 2
    ring
  · intro y
    rw [fourierMulG_basis qs code a x hTa hTx xstable _
      (zstable z (fun _ hp => hp) y.val b y.isLt hb),
      RegEncoding.toNat_left_write_right _ _ hdis]
    exact congrArg qs.ket (RegEncoding.writeNat_comm_of_disjoint x z hdis _ _ _)
  · intro y
    dsimp only
    let lo := splitRemainder (ASize x) a (RegEncoding.toNat x b)
    let b' := RegEncoding.writeNat x lo b
    have hlo := splitRemainder_lt (show 0 < ASize x by simp [ASize]) a (RegEncoding.toNat x b)
    have hb' : code b' := xstable x (fun _ hp => hp) lo b hlo hb
    have hs := hsite (-2 / (ASize x * ASize z))
      (RegEncoding.writeNat z y.val b') (zstable z (fun _ hp => hp) y.val b' y.isLt hb')
    rw [RegEncoding.toNat_left_write_right _ _ hdis, RegEncoding.toNat_writeNat_of_lt _ _ _ y.isLt,
      show RegEncoding.toNat x b' = lo from RegEncoding.toNat_writeNat_of_lt x lo b hlo] at hs
    change LowerGateClass.evalL (qs := qs) _ (qs.ket (RegEncoding.writeNat z y.val b')) = _
    rw [hs]
    congr 2
    ring
  · intro k hk
    dsimp only
    let lo := splitRemainder (ASize x) a (RegEncoding.toNat x b)
    let b' := RegEncoding.writeNat x lo b
    have hlo := splitRemainder_lt (show 0 < ASize x by simp [ASize]) a (RegEncoding.toNat x b)
    have hb' : code b' := xstable x (fun _ hp => hp) lo b hlo hb
    change LowerGateClass.evalL (qs := qs) _ (qs.ket (RegEncoding.writeNat z k b')) = _
    rw [hTz _ (zstable z (fun _ hp => hp) k b' hk hb'), one_mul,
      RegEncoding.toNat_writeNat_of_lt _ _ _ hk]

set_option maxHeartbeats 1500000 in
theorem splitTransferRegionG_basis
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    {Fz Fa F1 : LowGate} (site : Middle) (code : qs.Basis → Prop)
    (a : ℤ) (x high z : Reg) (hdis : Shor.Disjoint x z) (hdisHigh : Shor.Disjoint high z)
    (hTz : ScaledLaw qs code Fz 1 z) (hTa : ScaledLaw qs code Fa a x)
    (hTx : ScaledLaw qs code F1 1 x) (hsite : SiteLaw qs code site x z)
    (hsiteHigh : SiteLaw qs code site high z)
    (xstable : WriteStable x code) (zstable : WriteStable z code)
    (b : qs.Basis) (hb : code b) :
    LowerGateClass.evalL (qs := qs) (splitTransferRegionG site a x high z Fz Fa F1) (qs.ket b) =
      qs.ket (RegEncoding.writeNat z
        (translatedLabel z (RegEncoding.toNat z b : ℤ) (splitQuotient (ASize x) a (RegEncoding.toNat x b) + a * (RegEncoding.toNat high b : ℤ)))
        (RegEncoding.writeNat x (splitRemainder (ASize x) a (RegEncoding.toNat x b)) b)) := by
  unfold splitTransferRegionG
  apply splitActions_shifted_basis qs x z a (a * (RegEncoding.toNat high b : ℤ)) _ _ _ _ b hdis
  · simpa only [one_mul] using hTz b hb
  · intro y
    have hs := hsite (2 * (a : ℚ) / (ASize x * ASize z))
      (RegEncoding.writeNat z y.val b) (zstable z (fun _ hp => hp) y.val b y.isLt hb)
    rw [RegEncoding.toNat_left_write_right _ _ hdis, RegEncoding.toNat_writeNat_of_lt _ _ _ y.isLt] at hs
    have hhigh := hsiteHigh (2 * (a : ℚ) / ASize z)
      (RegEncoding.writeNat z y.val b) (zstable z (fun _ hp => hp) y.val b y.isLt hb)
    rw [RegEncoding.toNat_left_write_right _ _ hdisHigh,
      RegEncoding.toNat_writeNat_of_lt _ _ _ y.isLt] at hhigh
    rw [LowerGateClass.evalL_seq, hhigh, LowerGateClass.evalL_smul, hs, smul_smul, ← turnPhase_add]
    congr 2
    push_cast
    ring
  · intro y
    rw [fourierMulG_basis qs code a x hTa hTx xstable _
      (zstable z (fun _ hp => hp) y.val b y.isLt hb),
      RegEncoding.toNat_left_write_right _ _ hdis]
    exact congrArg qs.ket (RegEncoding.writeNat_comm_of_disjoint x z hdis _ _ _)
  · intro y
    dsimp only
    let lo := splitRemainder (ASize x) a (RegEncoding.toNat x b)
    let b' := RegEncoding.writeNat x lo b
    have hlo := splitRemainder_lt (show 0 < ASize x by simp [ASize]) a (RegEncoding.toNat x b)
    have hb' : code b' := xstable x (fun _ hp => hp) lo b hlo hb
    have hs := hsite (-2 / (ASize x * ASize z))
      (RegEncoding.writeNat z y.val b') (zstable z (fun _ hp => hp) y.val b' y.isLt hb')
    rw [RegEncoding.toNat_left_write_right _ _ hdis, RegEncoding.toNat_writeNat_of_lt _ _ _ y.isLt,
      show RegEncoding.toNat x b' = lo from RegEncoding.toNat_writeNat_of_lt x lo b hlo] at hs
    change LowerGateClass.evalL (qs := qs) _ (qs.ket (RegEncoding.writeNat z y.val b')) = _
    rw [hs]
    congr 2
    ring
  · intro k hk
    dsimp only
    let lo := splitRemainder (ASize x) a (RegEncoding.toNat x b)
    let b' := RegEncoding.writeNat x lo b
    have hlo := splitRemainder_lt (show 0 < ASize x by simp [ASize]) a (RegEncoding.toNat x b)
    have hb' : code b' := xstable x (fun _ hp => hp) lo b hlo hb
    change LowerGateClass.evalL (qs := qs) _ (qs.ket (RegEncoding.writeNat z k b')) = _
    rw [hTz _ (zstable z (fun _ hp => hp) k b' hk hb'), one_mul,
      RegEncoding.toNat_writeNat_of_lt _ _ _ hk]

set_option maxHeartbeats 1500000 in
theorem splitTransferWithHighG_basis
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    {Fz Fa F1 : LowGate} (site : Middle) (code : qs.Basis → Prop)
    (a : ℤ) (x high z : Reg) (hdis : Shor.Disjoint x z) (hdisHigh : Shor.Disjoint high z)
    (hTz : ScaledLaw qs code Fz 1 z) (hTa : ScaledLaw qs code Fa a x)
    (hTx : ScaledLaw qs code F1 1 x) (hsite : SiteLaw qs code site x z)
    (hsiteHigh : regSize high ≠ 0 → SiteLaw qs code site high z)
    (xstable : WriteStable x code) (zstable : WriteStable z code)
    (b : qs.Basis) (hb : code b) :
    LowerGateClass.evalL (qs := qs) (splitTransferWithHighG site a x high z Fz Fa F1) (qs.ket b) =
      qs.ket (RegEncoding.writeNat z
        (translatedLabel z (RegEncoding.toNat z b : ℤ) (splitQuotient (ASize x) a (RegEncoding.toNat x b) + a * (RegEncoding.toNat high b : ℤ)))
        (RegEncoding.writeNat x (splitRemainder (ASize x) a (RegEncoding.toNat x b)) b)) := by
  unfold splitTransferWithHighG
  split
  · rename_i h0
    have hk := RegEncoding.toNat_lt_ASize high b
    have hread : RegEncoding.toNat high b = 0 := by
      simp [ASize, h0] at hk
      omega
    simp only [hread, Int.natCast_zero, mul_zero, Int.add_zero]
    exact splitTransferG_basis qs site code a x z hdis hTz hTa hTx hsite xstable zstable b hb
  · rename_i h0
    exact splitTransferRegionG_basis qs site code a x high z hdis hdisHigh hTz hTa hTx hsite
      (hsiteHigh h0) xstable zstable b hb

/-! ### Step 4: the streamed comparator -/

section Stream
variable (site : Middle) (code : Model.ModelBasis → Prop) (l : Layout)

/-- The laws the streamed comparator's body needs, on `code`: the accumulator CT, both `lowWork`
transforms (`a = 1` and `a = -M`), and the products `lowWork × accum` and (if present)
`highWork × accum`. -/
structure StreamLaws (M : Nat) (Fz Fa F1 : LowGate) : Prop where
  accum : ScaledLaw Model.qs code Fz 1 l.accum
  lowM : ScaledLaw Model.qs code Fa (-(M : ℤ)) l.lowWork
  low : ScaledLaw Model.qs code F1 1 l.lowWork
  siteLow : SiteLaw Model.qs code site l.lowWork l.accum
  siteHigh : regSize l.highWork ≠ 0 → SiteLaw Model.qs code site l.highWork l.accum

variable {site code l} {Fz Fa F1 : LowGate}

theorem streamBodyG_basis {M : Nat} (h : StreamLaws site code l M Fz Fa F1)
    (lowStable : WriteStable l.lowWork code) (accumStable : WriteStable l.accum code)
    (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (streamBodyG site l M Fz Fa F1) (Model.qs.ket b) =
      Model.qs.ket (streamBodyBasis l M b) :=
  splitTransferWithHighG_basis Model.qs site code _ l.lowWork l.highWork l.accum
    l.low_accum l.high_accum h.accum h.lowM h.low h.siteLow h.siteHigh lowStable accumStable b hb

set_option maxHeartbeats 1500000 in
theorem streamedComparatorG_basis {N M : Nat} (h : StreamLaws site code l M Fz Fa F1)
    (ad : StreamAdmission l N M)
    (lowStable : WriteStable l.lowWork code) (accumStable : WriteStable l.accum code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b l.flag v))
    (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (streamedComparatorG site l M Fz Fa F1) (Model.qs.ket b) =
      Model.qs.ket (streamedComparatorBasis l N b) := by
  let C := maskedCopyBasis l
  let L := streamBodyBasis l M
  let out := streamedComparatorBasis l N b
  have hC : code (C b) := flagStable _ _ hb
  have hO : code out := flagStable _ _ hb
  unfold streamedComparatorG
  apply doubleCopy_basis Model.qs (maskedCopy l) (streamBodyG site l M Fz Fa F1) C L b out
    (maskedCopy_basis l)
  · exact streamBodyG_basis h lowStable accumStable _ hC
  · exact streamBodyG_basis h lowStable accumStable _ hO
  · change maskedCopyBasis l (streamBodyBasis l M (maskedCopyBasis l b)) =
      streamBodyBasis l M (streamedComparatorBasis l N b)
    simp only [maskedCopyBasis, streamedComparatorBasis, streamBodyBasis_flag_update,
      Function.update_self, Function.update_of_ne l.flag_ne_top.symm,
      Function.update_of_ne l.flag_ne_helper.symm, Function.update_idem, streamBodyBasis_top]
    rw [maskFlag_body l ad b]

theorem streamedComparatorG_upstream_ket {N M : Nat} (h : StreamLaws site code l M Fz Fa F1)
    (ad : StreamAdmission l N M)
    {data work scratch : ExtReg} (hData : l.fullData = data.active) (hWork : l.work = work.active)
    (ws : CmpLtNWWorkspace N data work scratch l.flag)
    (lowStable : WriteStable l.lowWork code) (accumStable : WriteStable l.accum code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b l.flag v))
    (b : Model.ModelBasis) (hb : code b)
    (hDataFresh : data.FreshFor 1 b) (hWorkFresh : work.FreshFor 1 b)
    (hScratchZero : RegEncoding.toNat scratch.active b = 0) (hScratchFresh : scratch.FreshFor 1 b) :
    LowerGateClass.evalL (qs := Model.qs) (streamedComparatorG site l M Fz Fa F1) (Model.qs.ket b) =
      Model.qs.eval (cmpLtNW N data work scratch l.flag ws) (Model.qs.ket b) := by
  have hOld := eval_cmp_lt_nw_ket (qs := Model.qs) N data work scratch l.flag ws b
    hDataFresh hWorkFresh hScratchZero hScratchFresh
  rw [streamedComparatorG_basis h ad lowStable accumStable flagStable b hb]
  simp only [QSemantics.eval] at hOld ⊢
  rw [hOld]
  congr 1
  unfold streamedComparatorBasis
  rw [hData, hWork, Model.writeNat_eq]
  let compare := Model.mToNat data.active b * ASize work.active < N * Model.mToNat work.active b
  change Function.update b l.flag (xor (b l.flag) (decide compare)) =
    Model.mWriteNat (qubitReg l.flag)
      (if b l.flag then if compare then 0 else 1 else if compare then 1 else 0) b
  cases hf : b l.flag <;> by_cases hc : compare <;> simp [hc, Model.mWriteNat_qubitReg]

theorem streamedComparatorG_upstream_on_code {N M : Nat} (h : StreamLaws site code l M Fz Fa F1)
    (ad : StreamAdmission l N M)
    {data work scratch : ExtReg} (hData : l.fullData = data.active) (hWork : l.work = work.active)
    (ws : CmpLtNWWorkspace N data work scratch l.flag)
    (lowStable : WriteStable l.lowWork code) (accumStable : WriteStable l.accum code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b l.flag v))
    {pred : Model.ModelBasis → Prop}
    (ready : ∀ b, pred b → code b ∧ data.FreshFor 1 b ∧ work.FreshFor 1 b ∧
      RegEncoding.toNat scratch.active b = 0 ∧ scratch.FreshFor 1 b)
    {ψ : Model.State} (hψ : ψ ∈ Submodule.span ℂ (Model.qs.ket '' {b | pred b})) :
    LowerGateClass.evalL (qs := Model.qs) (streamedComparatorG site l M Fz Fa F1) ψ =
      Model.qs.eval (cmpLtNW N data work scratch l.flag ws) ψ := by
  induction hψ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨b, hb, rfl⟩ := hv
    obtain ⟨hc, hd, hw, hz, hs⟩ := ready b hb
    exact streamedComparatorG_upstream_ket h ad hData hWork ws
      lowStable accumStable flagStable b hc hd hw hz hs
  | zero =>
    rw [GateSemanticsCore.eval_zero]
    simp
  | add v w _ _ hv hw =>
    simp only [QSemantics.eval] at hv hw ⊢
    rw [LowerGateClass.evalL_add, GateSemanticsCore.eval_add, hv, hw]
  | smul a v _ hv =>
    simp only [QSemantics.eval] at hv ⊢
    rw [LowerGateClass.evalL_smul, GateSemanticsCore.eval_smul, hv]

end Stream

/-! ### Step 3 -/

set_option maxHeartbeats 1000000 in
theorem scaledTranslationG_basis
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    {F : LowGate} (site : Middle) (code : qs.Basis → Prop)
    (a : ℤ) (source accum : Reg) (hdis : Shor.Disjoint source accum)
    (hT : ScaledLaw qs code F 1 accum) (hsite : SiteLaw qs code site source accum)
    (stable : WriteStable accum code) (b : qs.Basis) (hb : code b) :
    LowerGateClass.evalL (qs := qs) (scaledTranslationG site a source accum F) (qs.ket b) =
      qs.ket (RegEncoding.writeNat accum
        (translatedLabel accum (RegEncoding.toNat accum b : ℤ)
          (a * (RegEncoding.toNat source b : ℤ))) b) := by
  unfold scaledTranslationG
  apply fourierTranslate_basis qs accum _ _ _ b
  · simpa only [one_mul] using hT b hb
  · intro y
    have hs := hsite (2 * (a : ℚ) / ASize accum)
      (RegEncoding.writeNat accum y.val b) (stable accum (fun _ h => h) y.val b y.isLt hb)
    rw [RegEncoding.toNat_left_write_right _ _ hdis, RegEncoding.toNat_writeNat_of_lt _ _ _ y.isLt] at hs
    rw [hs]
    congr 2
    push_cast
    ring
  · intro z hz
    rw [hT _ (stable accum (fun _ h => h) z b hz hb), one_mul,
      RegEncoding.toNat_writeNat_of_lt _ _ _ hz]

theorem constantTranslationG_basis {F : LowGate} (code : Model.ModelBasis → Prop) (r : Reg)
    (hT : ScaledLaw Model.qs code F 1 r) (stable : WriteStable r code)
    (c : ℤ) (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (constantTranslationG r c F) (Model.qs.ket b) =
      Model.qs.ket (RegEncoding.writeNat r (translatedLabel r (RegEncoding.toNat r b : ℤ) c) b) := by
  unfold constantTranslationG
  apply fourierTranslate_basis Model.qs r _ _ c b
  · simpa only [one_mul] using hT b hb
  · intro y
    rw [phaseGradient_basis, RegEncoding.toNat_writeNat_of_lt r y.val b y.isLt]
  · intro z hz
    rw [hT _ (stable r (fun _ h => h) z b hz hb), one_mul, RegEncoding.toNat_writeNat_of_lt _ _ _ hz]

namespace Step3

/-! Local copies of `Hybrid/Step3.lean`'s private helpers. -/

private theorem helperDisjoint₂ {data : Reg} {helper flag : Nat} (layout : Layout data helper flag) :
    Shor.Disjoint data (qubitReg helper) := by
  intro q hq h
  have hq' : q = helper := by simpa [qubitReg, Reg.singleton] using h
  exact layout.helperOutside (hq' ▸ hq)

private theorem read_update₂ {r : Reg} {q : Nat} (h : q ∉ r.qubits)
    (b : Model.ModelBasis) (v : Bool) :
    RegEncoding.toNat r (Function.update b q v) = RegEncoding.toNat r b := by
  change Model.toNatList r.qubits (Function.update b q v) = Model.toNatList r.qubits b
  apply Model.toNatList_congr
  intro i hi
  have hne : i ≠ q := by
    intro he
    subst i
    exact h hi
  exact Function.update_of_ne hne _ _

private theorem add_update₂ {r : Reg} {q : Nat} (hq : q ∉ r.qubits)
    (c : ℤ) (b : Model.ModelBasis) (v : Bool) :
    addBasis r c (Function.update b q v) = Function.update (addBasis r c b) q v := by
  unfold addBasis
  rw [read_update₂ hq]
  repeat rw [Model.writeNat_eq]
  funext i
  by_cases he : i = q
  · subst i
    simp [Model.mWriteNat, hq]
  · simp [Model.mWriteNat, he]

private theorem cnot_update₂ {h f : Nat} (hd : h ≠ f) (b : Model.ModelBasis) :
    cnotBasis h f b = Function.update b f (xor (b f) (b h)) := by
  rw [Model.cnotBasis_eq]
  cases hh : b h <;> cases hf : b f <;> simp [hd, hf]

private theorem single_read₂ (q : Nat) (b : Model.ModelBasis) :
    RegEncoding.toNat (qubitReg q) b = if b q then 1 else 0 := by
  change Model.toNatList [q] b = _
  cases hb : b q <;> simp [Model.toNatList, Nat.bit, hb]

private theorem wide_read₂ {data : Reg} {helper flag : Nat}
    (layout : Layout data helper flag) (b : Model.ModelBasis) :
    RegEncoding.toNat (wide layout) b =
      RegEncoding.toNat data b + if b helper then ASize data else 0 := by
  have hp : RegEncoding.toNat (wide layout) b =
      RegEncoding.toNat data b + ASize data * RegEncoding.toNat (qubitReg helper) b :=
    RegEncoding.toNat_append data (qubitReg helper) (helperDisjoint₂ layout) b
  rw [hp, single_read₂]
  cases hb : b helper <;> simp

private theorem add_helper₂ {data : Reg} {helper flag : Nat}
    (layout : Layout data helper flag) (N : Nat) (b : Model.ModelBasis) :
    addBasis (wide layout) (-(N : ℤ)) b helper =
      decide ((ASize data : ℤ) ≤
        ((RegEncoding.toNat data b : ℤ) + (if b helper then (ASize data : ℤ) else 0) -
          (N : ℤ)) % (2 * (ASize data : ℤ))) := by
  let W := wide layout
  let L := addBasis W (-(N : ℤ)) b
  have hp : RegEncoding.toNat W L =
      translatedLabel W (RegEncoding.toNat W b : ℤ) (-(N : ℤ)) := by
    unfold L addBasis
    exact RegEncoding.toNat_writeNat_of_lt _ _ _ (translatedLabel_lt ..)
  have hz := wide_read₂ layout L
  have hl := RegEncoding.toNat_lt_ASize data L
  have hp' : (RegEncoding.toNat W L : ℤ) =
      ((RegEncoding.toNat data b : ℤ) + (if b helper then (ASize data : ℤ) else 0) -
        (N : ℤ)) % (2 * (ASize data : ℤ)) := by
    rw [hp, translatedLabel]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by
      exact_mod_cast (show 0 < ASize W by simp [ASize]).ne'))]
    change ((RegEncoding.toNat (wide layout) b : ℤ) + -(N : ℤ)) % _ = _
    rw [wide_read₂, wide_asize]
    cases hh : b helper <;> push_cast <;> simp [sub_eq_add_neg]
  change L helper = _
  rw [← hp']
  have he : ((ASize data : ℤ) ≤ (RegEncoding.toNat W L : ℤ)) ↔ L helper = true := by
    change ((ASize data : ℤ) ≤ (RegEncoding.toNat (wide layout) L : ℤ)) ↔ _
    rw [hz]
    cases hh : L helper <;> simp
    omega
  cases hq : L helper <;> simp [hq] at he ⊢ <;> simp [he]

set_option maxHeartbeats 1500000 in
theorem comparisonG_basis {Fw : LowGate} (code : Model.ModelBasis → Prop)
    {data : Reg} {helper flag : Nat} (layout : Layout data helper flag)
    (hT : ScaledLaw Model.qs code Fw 1 (wide layout))
    (N : Nat) (hN : N < ASize data)
    (stable : WriteStable (wide layout) code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b flag v))
    (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (comparisonG layout N Fw) (Model.qs.ket b) =
      Model.qs.ket (flagBasis data flag N b) := by
  let A := constantTranslationG (wide layout) (-(N : ℤ)) Fw
  let L := addBasis (wide layout) (-(N : ℤ))
  let C := fun b : Model.ModelBasis => cnotBasis helper flag b
  let o := Function.update b flag (xor (xor (b flag) (b helper)) (L b helper))
  have hcopy (s : Model.ModelBasis) :
      LowerGateClass.evalL (qs := Model.qs) (.CNOT helper flag) (Model.qs.ket s) = Model.qs.ket (C s) :=
    LowerGateClass.evalL_CNOT_ket (qs := Model.qs) helper flag s
  have hC : code (C b) := by
    change code (cnotBasis helper flag b)
    rw [cnot_update₂ layout.distinct]
    exact flagStable _ _ hb
  have hO : code o := flagStable _ _ hb
  have hCov : C (L (C b)) = L o := by
    change cnotBasis helper flag (addBasis (wide layout) (-(N : ℤ)) (cnotBasis helper flag b)) =
      addBasis (wide layout) (-(N : ℤ)) o
    simp only [cnot_update₂ layout.distinct, add_update₂ (flag_outside_wide layout),
      Function.update_self, Function.update_of_ne layout.distinct, Function.update_idem, o, L]
  have hSand := doubleCopy_basis Model.qs (.CNOT helper flag) A C L b o hcopy
    (constantTranslationG_basis code (wide layout) hT stable _ _ hC)
    (constantTranslationG_basis code (wide layout) hT stable _ _ hO) hCov
  unfold comparisonG
  rw [LowerGateClass.evalL_seq, hSand, LowerGateClass.evalL_X_ket]
  change Model.qs.ket (Model.xBasis flag o) = _
  rw [Model.xBasis_eq]
  congr 1
  unfold flagBasis o
  simp only [Function.update_self, Function.update_idem]
  have hm : 0 < (ASize data : ℤ) := by
    exact_mod_cast (show 0 < ASize data by simp [ASize])
  have hd : (0 : ℤ) ≤ (RegEncoding.toNat data b : ℤ) ∧
      (RegEncoding.toNat data b : ℤ) < ASize data := by
    exact ⟨by positivity, by exact_mod_cast RegEncoding.toNat_lt_ASize data b⟩
  have hn : (0 : ℤ) ≤ (N : ℤ) ∧ (N : ℤ) < ASize data := ⟨by positivity, by exact_mod_cast hN⟩
  have hHelper := add_helper₂ layout N b
  change L b helper = _ at hHelper
  rw [hHelper]
  congr 1
  let p := xor (xor (b flag) (b helper))
    (decide ((ASize data : ℤ) ≤
      ((RegEncoding.toNat data b : ℤ) + (if b helper then (ASize data : ℤ) else 0) -
        (N : ℤ)) % (2 * (ASize data : ℤ))))
  let q := xor (b flag) (decide (N ≤ RegEncoding.toNat data b))
  change (!p) = q
  have hneq : (!decide (p = q)) = true := by
    simpa only [Int.ofNat_le, p, q] using StreamArithmetic.step3_flag hm hd hn (b flag) (b helper)
  cases hp : p <;> cases hq : q <;> simp [hp, hq] at hneq ⊢

theorem step3G_basis {Fw Fd : LowGate} (site : Middle) (code : Model.ModelBasis → Prop)
    {data : Reg} {helper flag : Nat} (layout : Layout data helper flag)
    (hTw : ScaledLaw Model.qs code Fw 1 (wide layout))
    (hTd : ScaledLaw Model.qs code Fd 1 data)
    (hsite : SiteLaw Model.qs code site (qubitReg flag) data)
    (N : Nat) (hN : N < ASize data)
    (stable : WriteStable (wide layout) code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b flag v))
    (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (step3G site layout N Fw Fd) (Model.qs.ket b) =
      Model.qs.ket (step3Basis data flag N b) := by
  have hdis : Shor.Disjoint (qubitReg flag) data := by
    intro q hq h
    have he : q = flag := by simpa [qubitReg, Reg.singleton] using hq
    exact layout.flagOutside (he ▸ h)
  have dstable : WriteStable data code := by
    intro r hr n s hn hs
    exact stable r (fun q hq => List.mem_append_left _ (hr hq)) n s hn hs
  have hflag : code (flagBasis data flag N b) := flagStable _ _ hb
  unfold step3G step3Basis
  rw [LowerGateClass.evalL_seq, comparisonG_basis code layout hTw N hN stable flagStable b hb,
    scaledTranslationG_basis Model.qs site code _ _ _ hdis hTd hsite dstable _ hflag]
  unfold addBasis
  rw [single_read₂]
  cases hb' : flagBasis data flag N b flag <;> simp [hb']

set_option maxHeartbeats 1500000 in
theorem step3G_upstream_ket {Fw Fd : LowGate} (site : Middle) (code : Model.ModelBasis → Prop)
    {data work : ExtReg} {helper flag : Nat} (layout : Layout data.active helper flag)
    (hTw : ScaledLaw Model.qs code Fw 1 (wide layout))
    (hTd : ScaledLaw Model.qs code Fd 1 data.active)
    (hsite : SiteLaw Model.qs code site (qubitReg flag) data.active)
    (N : Nat) (hN : N < ASize data.active)
    (stable : WriteStable (wide layout) code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b flag v))
    (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (step3G site layout N Fw Fd) (Model.qs.ket b) =
      Model.qs.eval (Shor.step3 N data work flag) (Model.qs.ket b) := by
  rw [step3G_basis site code layout hTw hTd hsite N hN stable flagStable b hb,
    step3Basis_upstream layout.flagOutside]
  simp only [Shor.step3, QSemantics.eval, GateSemanticsCore.eval_seq,
    ModularArithmeticSemantics.eval_CmpGeConst_ket, ModularArithmeticSemantics.eval_CSubConst_ket]

set_option maxHeartbeats 1500000 in
theorem step3G_upstream_on_code {Fw Fd : LowGate} (site : Middle) (code : Model.ModelBasis → Prop)
    {data scratch : ExtReg} {helper flag : Nat} (layout : Layout data.active helper flag)
    (hTw : ScaledLaw Model.qs code Fw 1 (wide layout))
    (hTd : ScaledLaw Model.qs code Fd 1 data.active)
    (hsite : SiteLaw Model.qs code site (qubitReg flag) data.active)
    (N : Nat) (hN : N < ASize data.active)
    (stable : WriteStable (wide layout) code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b flag v))
    {ψ : Model.State} (hψ : ψ ∈ Submodule.span ℂ (Model.qs.ket '' {b | code b})) :
    LowerGateClass.evalL (qs := Model.qs) (step3G site layout N Fw Fd) ψ =
      Model.qs.eval (Shor.step3 N data scratch flag) ψ := by
  induction hψ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨b, hb, rfl⟩ := hv
    exact step3G_upstream_ket site code layout hTw hTd hsite N hN stable flagStable b hb
  | zero =>
    rw [GateSemanticsCore.eval_zero]
    simp
  | add v w _ _ hv hw =>
    simp only [QSemantics.eval] at hv hw ⊢
    rw [LowerGateClass.evalL_add, GateSemanticsCore.eval_add, hv, hw]
  | smul a v _ hv =>
    simp only [QSemantics.eval] at hv ⊢
    rw [LowerGateClass.evalL_smul, GateSemanticsCore.eval_smul, hv]

end Step3

#print axioms fourierMulG_basis
#print axioms splitTransferG_basis
#print axioms splitTransferRegionG_basis
#print axioms splitTransferWithHighG_basis
#print axioms streamBodyG_basis
#print axioms streamedComparatorG_basis
#print axioms streamedComparatorG_upstream_on_code
#print axioms scaledTranslationG_basis
#print axioms constantTranslationG_basis
#print axioms Step3.comparisonG_basis
#print axioms Step3.step3G_basis
#print axioms Step3.step3G_upstream_on_code
#print axioms streamedComparator_eq_G
#print axioms Step3.step3_eq_G
#print axioms policyStep5_eq_two

end Hybrid
