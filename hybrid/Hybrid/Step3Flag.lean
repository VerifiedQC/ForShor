import Hybrid.SiteProvider
import Hybrid.ComparatorApprox

/-!
# The flag-carry Step 3 over two slots

Port of `forshor_step3_optimized` (`integration/OptimizedStep3.lean`, `Hybrid.Optimized.step3`) to the
two-slot form of `Hybrid/TwoSlot.lean`, so that the submission policy fills its transforms and its
product. For a data word `data` (in the core `dataCarry`, width d+1), a flag outside it
and `N < 2^|data|`:

1. constant translation by `−N` on `flagWord = data ++ [flag]` (transform `Fw` at width d+2);
2. translation by `+N` on `data`, controlled by the flag, through the product site `flag × data`
   (transform `Fd` at width d+1);
3. `X flag`.

**Interface**: that of `Step3.step3G` (same `Step3.Layout`, same code premises, same basis endpoint
`Step3.step3Basis`), except that the `comparator` slot `Fw` acts on `flagWord` instead of
`wide = data ++ [helper]`. The helper is never addressed. **Spec**: `Shor.step3 N data scratch flag` on
the code (`step3FlagG_upstream_on_code`, the conclusion of `step3G_upstream_on_code`). **Grade**: exact
(0); with approximate slots `2·εw + 2·εd` (`step3FlagWith_error`, against `4·εw + 2·εd` for
`step3With`): there is no compute–copy–uncompute, so there is no helper-restoration term. **Cost**: the
walk term `max cW (max cD s3)` (`step3FlagG_fact`, the same as `step3G_fact`); calls per Step 3: `Fw` ×2,
`Fd` ×2, site ×1 (was 4, 2, 1); skeleton one `phaseGradient(flagWord)` and one `X` (was two gradients,
two CNOTs, one X); footprint without the helper (`step3FlagG_ownedFoot_sub`).

The private arithmetic helpers of the EXT proof are re-proved here (proved files are not edited).
-/

namespace Hybrid

open Shor ArithmeticAQFT
open Shor.QubitCount

namespace Step3

private theorem flagDisjointF {data : Reg} {flag : Nat} (hf : flag ∉ data.qubits) :
    Shor.Disjoint data (qubitReg flag) := by
  intro q hq h
  have he : q = flag := by simpa [qubitReg, Reg.singleton] using h
  exact hf (he ▸ hq)

/-- `data ++ [flag]`: the register of the flag-carry comparison (width `|data| + 1`). -/
def flagWord (data : Reg) (flag : Nat) (hf : flag ∉ data.qubits) : Reg :=
  Reg.append data (qubitReg flag) (flagDisjointF hf)

/-- **The flag-carry Step 3 over two slots.** `Fw` is the transform of `flagWord`, `Fd` the transform
of `data`, `site` the product `flag × data`. -/
def step3FlagG (site : Middle) {data : Reg} {helper flag : Nat} (layout : Layout data helper flag)
    (N : Nat) (Fw Fd : LowGate) : LowGate :=
  constantTranslationG (flagWord data flag layout.flagOutside) (-(N : ℤ)) Fw ;;
    scaledTranslationG site (N : ℤ) (qubitReg flag) data Fd ;;
    .X flag

/-- With the exact `scaledCT` slots of one middle it is `forshor_step3_optimized`'s circuit
(`Hybrid.Optimized.step3`, unfolded: that file is not vendored here). -/
theorem step3FlagG_scaledCT (middle : Middle) {data : Reg} {helper flag : Nat}
    (layout : Layout data helper flag) (N : Nat) :
    step3FlagG middle layout N (scaledCT middle 1 (flagWord data flag layout.flagOutside))
        (scaledCT middle 1 data) =
      (constantTranslation middle (flagWord data flag layout.flagOutside) (-(N : ℤ)) ;;
        scaledTranslation middle (N : ℤ) (qubitReg flag) data ;; .X flag) := rfl

/-! ## Local arithmetic helpers (copies of the EXT file's private lemmas) -/

private theorem single_readF (flag : Nat) (b : Model.ModelBasis) :
    RegEncoding.toNat (qubitReg flag) b = if b flag then 1 else 0 := by
  change Model.toNatList [flag] b = _
  cases hb : b flag <;> simp [Model.toNatList, Nat.bit, hb]

private theorem word_sizeF {data : Reg} {flag : Nat} (hf : flag ∉ data.qubits) :
    ASize (flagWord data flag hf) = 2 * ASize data := by
  simp [ASize, regSize, Reg.width, flagWord, Reg.append, qubitReg, Reg.singleton, pow_succ,
    Nat.mul_comm]

private theorem word_readF {data : Reg} {flag : Nat} (hf : flag ∉ data.qubits)
    (b : Model.ModelBasis) :
    (RegEncoding.toNat (flagWord data flag hf) b : ℤ) =
      (RegEncoding.toNat data b : ℤ) + if b flag then (ASize data : ℤ) else 0 := by
  change (RegEncoding.toNat (Reg.append data (qubitReg flag) (flagDisjointF hf)) b : ℤ) = _
  rw [RegEncoding.toNat_append, single_readF]
  cases h : b flag <;> simp [h]

private theorem corrected_modF (B D N x : ℤ) (p : Bool)
    (hx : x = (D-N) % B) :
    (x + (if p then N else 0)) % B = (D + (if !p then -N else 0)) % B := by
  cases p
  · simp [hx, sub_eq_add_neg]
  · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, add_zero, hx]
    rw [Int.emod_add_emod]
    ring_nf

private theorem bit_not_thresholdF {B D N : ℤ} (hB : 0 < B)
    (hD : 0 ≤ D ∧ D < B) (hN : 0 ≤ N ∧ N < B) (f : Bool) :
    Bool.not (decide (B ≤ (D + (if f then B else 0) - N) % (2*B))) =
      xor f (decide (N ≤ D)) := by
  rw [StreamedComparator.StreamMath.dirty_high_borrow hB hD hN]
  by_cases h : D < N <;> cases f <;> simp [h] <;> omega

private theorem mod_drop_highF (B D N : ℤ) (f : Bool) :
    ((D + (if f then B else 0) - N) % (2*B)) % B = (D-N) % B := by
  rw [Int.emod_emod_of_dvd _ (show B ∣ 2*B from ⟨2, by ring⟩)]
  cases f
  · simp
  · change (D+B-N) % B = _
    rw [show D+B-N = D-N+B*1 by ring, Int.add_mul_emod_self_left]

/-! ## The judgment (exact) -/

set_option maxHeartbeats 1500000 in
/-- **Basis form.** On every code basis state the flag-carry Step 3 is the Step 3 basis map. -/
theorem step3FlagG_basis {Fw Fd : LowGate} (site : Middle) (code : Model.ModelBasis → Prop)
    {data : Reg} {helper flag : Nat} (layout : Layout data helper flag)
    (hTw : ScaledLaw Model.qs code Fw 1 (flagWord data flag layout.flagOutside))
    (hTd : ScaledLaw Model.qs code Fd 1 data)
    (hsite : SiteLaw Model.qs code site (qubitReg flag) data)
    (N : Nat) (hN : N < ASize data)
    (stable : WriteStable (flagWord data flag layout.flagOutside) code)
    (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (step3FlagG site layout N Fw Fd) (Model.qs.ket b) =
      Model.qs.ket (step3Basis data flag N b) := by
  have hf := layout.flagOutside
  let r := flagWord data flag hf
  let B : ℤ := ASize data
  let D : ℤ := RegEncoding.toNat data b
  let u := RegEncoding.writeNat r (translatedLabel r (RegEncoding.toNat r b : ℤ) (-(N : ℤ))) b
  let x : ℤ := RegEncoding.toNat data u
  let y := translatedLabel data x ((N : ℤ) * (RegEncoding.toNat (qubitReg flag) u : ℤ))
  let v := RegEncoding.writeNat data y u
  have hB : 0 < B := by dsimp [B]; exact_mod_cast (show 0 < ASize data by simp [ASize])
  have hD : 0 ≤ D ∧ D < B := by
    dsimp [D, B]
    exact ⟨by positivity, by exact_mod_cast RegEncoding.toNat_lt_ASize data b⟩
  have hN' : (0 : ℤ) ≤ N ∧ (N : ℤ) < B := by
    exact ⟨by positivity, by dsimp [B]; exact_mod_cast hN⟩
  have hu : (RegEncoding.toNat r u : ℤ) =
      (D + (if b flag then B else 0) - (N : ℤ)) % (2*B) := by
    change (RegEncoding.toNat r (RegEncoding.writeNat r _ b) : ℤ) = _
    rw [RegEncoding.toNat_writeNat_of_lt _ _ _ (translatedLabel_lt ..)]
    unfold translatedLabel
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by
      exact_mod_cast (show 0 < ASize r by simp [ASize]).ne'))]
    rw [show (RegEncoding.toNat r b : ℤ) = D + (if b flag then B else 0) from word_readF hf b,
      show ASize r = 2 * ASize data from word_sizeF hf]
    simp [B, sub_eq_add_neg]
  have hut : (RegEncoding.toNat r u : ℤ) = x + (if u flag then B else 0) := word_readF hf u
  have hxB : 0 ≤ x ∧ x < B := by
    dsimp [x, B]
    exact ⟨by positivity, by exact_mod_cast RegEncoding.toNat_lt_ASize data u⟩
  have hx : x = (D-(N : ℤ)) % B := by
    rw [← mod_drop_highF B D (N : ℤ) (b flag), ← hu, hut]
    cases hh : u flag
    · simp [hh, Int.emod_eq_of_lt hxB.1 hxB.2]
    · simp only [hh, ite_true]
      rw [show x+B = x+B*1 by ring, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hxB.1 hxB.2]
  have hp : u flag = decide (B ≤ (D + (if b flag then B else 0) - (N : ℤ)) % (2*B)) := by
    rw [← hu, hut]
    cases hh : u flag <;> simp [hh] <;> omega
  have hflag : Bool.not (u flag) = flagBasis data flag N b flag := by
    rw [hp, bit_not_thresholdF hB hD hN', flagBasis, Function.update_self]
    have hcmp : (N : ℤ) ≤ D ↔ N ≤ RegEncoding.toNat data b := by dsimp [D]; exact_mod_cast Iff.rfl
    simp [hcmp]
  have hv : v flag = u flag := RegEncoding.bit_writeNat_out data y u flag hf
  have hlabel : y =
      translatedLabel data (RegEncoding.toNat data (flagBasis data flag N b) : ℤ)
        (if flagBasis data flag N b flag then -(N : ℤ) else 0) := by
    have hread : RegEncoding.toNat data (flagBasis data flag N b) = RegEncoding.toNat data b := by
      change Model.toNatList data.qubits (Function.update b flag _) = Model.toNatList data.qubits b
      apply Model.toNatList_congr
      intro q hq
      exact Function.update_of_ne (fun he : q = flag => hf (he ▸ hq)) _ _
    unfold y
    rw [hread, ← hflag, single_readF]
    unfold translatedLabel
    apply congrArg Int.toNat
    change (x + (N : ℤ) * ((if u flag then (1 : ℕ) else 0 : ℕ) : ℤ)) % B =
      (D + (if !u flag then -(N : ℤ) else 0)) % B
    have ha : (N : ℤ) * ((if u flag then (1 : ℕ) else 0 : ℕ) : ℤ) =
        (if u flag then (N : ℤ) else 0) := by cases u flag <;> simp
    rw [ha]
    exact corrected_modF B D (N : ℤ) x (u flag) hx
  have hbas : Model.xBasis flag v = step3Basis data flag N b := by
    rw [Model.xBasis_eq]
    unfold step3Basis addBasis
    dsimp only
    rw [← hlabel]
    funext q
    change Function.update v flag (!v flag) q = RegEncoding.writeNat data y (flagBasis data flag N b) q
    by_cases hq : q = flag
    · subst q
      rw [Function.update_self, hv, hflag]
      exact (RegEncoding.bit_writeNat_out data y (flagBasis data flag N b) flag hf).symm
    · rw [Function.update_of_ne hq]
      by_cases hd : q ∈ data.qubits
      · exact RegEncoding.bit_writeNat_in data y u _ q hd
      · have hr : q ∉ r.qubits := by simp [r, flagWord, Reg.append, qubitReg, Reg.singleton, hd, hq]
        change RegEncoding.writeNat data y u q = _
        have hleft : RegEncoding.writeNat data y u q = u q :=
          RegEncoding.bit_writeNat_out data y u q hd
        have hright : RegEncoding.writeNat data y (flagBasis data flag N b) q =
            flagBasis data flag N b q :=
          RegEncoding.bit_writeNat_out data y (flagBasis data flag N b) q hd
        rw [hleft, hright]
        exact (RegEncoding.bit_writeNat_out r _ b q hr).trans (Function.update_of_ne hq _ _).symm
  have hdis : Shor.Disjoint (qubitReg flag) data := by
    intro q hq h
    have he : q = flag := by simpa [qubitReg, Reg.singleton] using hq
    exact hf (he ▸ h)
  have dstable : WriteStable data code := by
    intro r' hr' n s hn hs
    exact stable r' (fun q hq => List.mem_append_left _ (hr' hq)) n s hn hs
  have hucode : code u := stable r (fun _ h => h) _ b (translatedLabel_lt ..) hb
  simp only [step3FlagG, LowerGateClass.evalL_seq]
  rw [constantTranslationG_basis code _ hTw stable _ b hb]
  change LowerGateClass.evalL (qs := Model.qs) (.X flag)
     (LowerGateClass.evalL (qs := Model.qs) (scaledTranslationG site (N : ℤ) (qubitReg flag) data Fd)
       (Model.qs.ket u)) = _
  rw [scaledTranslationG_basis Model.qs site code _ _ _ hdis hTd hsite dstable u hucode,
    LowerGateClass.evalL_X_ket]
  change Model.qs.ket (Model.xBasis flag v) = _
  rw [hbas]

set_option maxHeartbeats 1500000 in
theorem step3FlagG_upstream_ket {Fw Fd : LowGate} (site : Middle) (code : Model.ModelBasis → Prop)
    {data work : ExtReg} {helper flag : Nat} (layout : Layout data.active helper flag)
    (hTw : ScaledLaw Model.qs code Fw 1 (flagWord data.active flag layout.flagOutside))
    (hTd : ScaledLaw Model.qs code Fd 1 data.active)
    (hsite : SiteLaw Model.qs code site (qubitReg flag) data.active)
    (N : Nat) (hN : N < ASize data.active)
    (stable : WriteStable (flagWord data.active flag layout.flagOutside) code)
    (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (step3FlagG site layout N Fw Fd) (Model.qs.ket b) =
      Model.qs.eval (Shor.step3 N data work flag) (Model.qs.ket b) := by
  rw [step3FlagG_basis site code layout hTw hTd hsite N hN stable b hb,
    step3Basis_upstream layout.flagOutside]
  simp only [Shor.step3, QSemantics.eval, GateSemanticsCore.eval_seq,
    ModularArithmeticSemantics.eval_CmpGeConst_ket, ModularArithmeticSemantics.eval_CSubConst_ket]

set_option maxHeartbeats 1500000 in
/-- **Exact form.** The conclusion of `step3G_upstream_on_code`: the swap target. -/
theorem step3FlagG_upstream_on_code {Fw Fd : LowGate} (site : Middle) (code : Model.ModelBasis → Prop)
    {data scratch : ExtReg} {helper flag : Nat} (layout : Layout data.active helper flag)
    (hTw : ScaledLaw Model.qs code Fw 1 (flagWord data.active flag layout.flagOutside))
    (hTd : ScaledLaw Model.qs code Fd 1 data.active)
    (hsite : SiteLaw Model.qs code site (qubitReg flag) data.active)
    (N : Nat) (hN : N < ASize data.active)
    (stable : WriteStable (flagWord data.active flag layout.flagOutside) code)
    {ψ : Model.State} (hψ : ψ ∈ Submodule.span ℂ (Model.qs.ket '' {b | code b})) :
    LowerGateClass.evalL (qs := Model.qs) (step3FlagG site layout N Fw Fd) ψ =
      Model.qs.eval (Shor.step3 N data scratch flag) ψ := by
  induction hψ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨b, hb, rfl⟩ := hv
    exact step3FlagG_upstream_ket site code layout hTw hTd hsite N hN stable b hb
  | zero =>
    rw [GateSemanticsCore.eval_zero]
    simpa using LowerGateClass.evalL_smul (qs := Model.qs) (step3FlagG site layout N Fw Fd)
      (0 : ℂ) (0 : Model.State)
  | add v w _ _ hv hw =>
    simp only [QSemantics.eval] at hv hw ⊢
    rw [LowerGateClass.evalL_add, GateSemanticsCore.eval_add, hv, hw]
  | smul a v _ hv =>
    simp only [QSemantics.eval] at hv ⊢
    rw [LowerGateClass.evalL_smul, GateSemanticsCore.eval_smul, hv]

/-- **Stage-level swap.** On the code, the flag-carry Step 3 and the borrowed-helper Step 3 (`step3G`)
are the same operator (both are `Step3.step3Basis` on code basis states). -/
theorem step3FlagG_eq_step3G {Fw Fw' Fd : LowGate} (site : Middle) (code : Model.ModelBasis → Prop)
    {data : Reg} {helper flag : Nat} (layout : Layout data helper flag)
    (hTf : ScaledLaw Model.qs code Fw 1 (flagWord data flag layout.flagOutside))
    (hTw : ScaledLaw Model.qs code Fw' 1 (wide layout))
    (hTd : ScaledLaw Model.qs code Fd 1 data)
    (hsite : SiteLaw Model.qs code site (qubitReg flag) data)
    (N : Nat) (hN : N < ASize data)
    (stableF : WriteStable (flagWord data flag layout.flagOutside) code)
    (stableW : WriteStable (wide layout) code)
    (flagStable : ∀ (b : Model.ModelBasis) (v : Bool), code b → code (Function.update b flag v))
    (b : Model.ModelBasis) (hb : code b) :
    LowerGateClass.evalL (qs := Model.qs) (step3FlagG site layout N Fw Fd) (Model.qs.ket b) =
      LowerGateClass.evalL (qs := Model.qs) (step3G site layout N Fw' Fd) (Model.qs.ket b) := by
  rw [step3FlagG_basis site code layout hTf hTd hsite N hN stableF b hb,
    step3G_basis site code layout hTw hTd hsite N hN stableW flagStable b hb]

/-! ## The grade with approximate slots -/

open ComparatorApprox in
/-- **Grade.** With the `flagWord` transform within `εw` and the `data` transform within `εd` of
the exact `scaledCT` transforms on the code, the flag-carry Step 3 is within `2 εw + 2 εd` of the exact
flag-carry Step 3 on the code (each transform is charged twice; no helper term). -/
theorem step3FlagWith_error {middle : Middle} {code : Model.ModelBasis → Prop}
    (hm : MiddleExact Model.qs code middle) {data : Reg} {helper flag : Nat}
    (layout : Layout data helper flag) (N : Nat)
    (flagOut : OutsideStable (flagWord data flag layout.flagOutside).qubits code)
    (dataOut : OutsideStable data.qubits code)
    {Fw Fd : LowGate} {εw εd : ℚ}
    (hw : GateErrorOn (retainedCode code) Fw (scaledCT middle 1 (flagWord data flag layout.flagOutside)) εw)
    (hd : GateErrorOn (retainedCode code) Fd (scaledCT middle 1 data) εd) :
    GateErrorOn (retainedCode code) (step3FlagG middle layout N Fw Fd)
      (step3FlagG middle layout N (scaledCT middle 1 (flagWord data flag layout.flagOutside))
        (scaledCT middle 1 data))
      (2 * εw + 2 * εd) := by
  have hdis : Shor.Disjoint (qubitReg flag) data := by
    intro q hq h
    have he : q = flag := by simpa [qubitReg, Reg.singleton] using hq
    exact layout.flagOutside (he ▸ h)
  have kW := keeps_ct hm flagOut
  have kD := keeps_ct hm dataOut
  have kA : Keeps (retainedCode code)
      (fourierTranslate (scaledCT middle 1 (flagWord data flag layout.flagOutside))
        (phaseGradient (flagWord data flag layout.flagOutside) (-(N : ℤ)))) :=
    kW.seq ((keeps_phaseGradient _ _).seq (keeps_ct_adj hm flagOut))
  have kB : Keeps (retainedCode code)
      (fourierTranslate (scaledCT middle 1 data)
        (middle (qubitReg flag) data (2 * ((N : ℤ) : ℚ) / ASize data))) :=
    kD.seq ((keeps_middle hm hdis _).seq (keeps_ct_adj hm dataOut))
  have hA := fourierTranslate_error hw kW kA
  have hB := fourierTranslate_error hd kD kB
  have h := hA.seq_on (hB.seq_on (GateErrorOn.refl _ (LowGate.X flag)) kB) kA
  unfold step3FlagG constantTranslationG scaledTranslationG
  exact h.le (le_of_eq (by ring))

open ComparatorApprox in
/-- **Grade, two-slot form** (the form of `step3G_error`, with the calls' laws in place of
`MiddleExact`). With `Fw'` within `εw` of a law-abiding `flagWord` transform `Fw` and `Fd'` within `εd` of
a law-abiding `data` transform `Fd`, the flag-carry Step 3 moves by at most `2 εw + 2 εd` on the code. -/
theorem step3FlagG_error (site : Middle) {code : Model.ModelBasis → Prop} {data : Reg} {helper flag : Nat}
    (layout : Layout data helper flag) (N : Nat) {Fw' Fw Fd' Fd : LowGate} {εw εd : ℚ}
    (hTw : ScaledLaw Model.qs code Fw 1 (flagWord data flag layout.flagOutside))
    (hTd : ScaledLaw Model.qs code Fd 1 data)
    (hsite : SiteLaw Model.qs code site (qubitReg flag) data)
    (flagOut : OutsideStable (flagWord data flag layout.flagOutside).qubits code)
    (dataOut : OutsideStable data.qubits code)
    (hw : GateErrorOn (retainedCode code) Fw' Fw εw)
    (hd : GateErrorOn (retainedCode code) Fd' Fd εd) :
    GateErrorOn (retainedCode code) (step3FlagG site layout N Fw' Fd') (step3FlagG site layout N Fw Fd)
      (2 * εw + 2 * εd) := by
  have cW := ctOn_of_law (ExtReg.ofReg (flagWord data flag layout.flagOutside)) hTw (fun _ h => h) flagOut
  have cD := ctOn_of_law (ExtReg.ofReg data) hTd (fun _ h => h) dataOut
  have kW : Keeps (retainedCode code) Fw := fun ψ hψ => cW.preserves hψ
  have kWa : Keeps (retainedCode code) Fw.adj := fun ψ hψ => cW.adj_preserves hψ
  have kD : Keeps (retainedCode code) Fd := fun ψ hψ => cD.preserves hψ
  have kDa : Keeps (retainedCode code) Fd.adj := fun ψ hψ => cD.adj_preserves hψ
  have kS : Keeps (retainedCode code) (site (qubitReg flag) data (2 * ((N : ℤ) : ℚ) / ASize data)) :=
    keeps_of_diag fun b hb => ⟨_, hsite _ b hb⟩
  have kA : Keeps (retainedCode code)
      (fourierTranslate Fw (phaseGradient (flagWord data flag layout.flagOutside) (-(N : ℤ)))) :=
    kW.seq ((keeps_phaseGradient _ _).seq kWa)
  have kB : Keeps (retainedCode code)
      (fourierTranslate Fd (site (qubitReg flag) data (2 * ((N : ℤ) : ℚ) / ASize data))) :=
    kD.seq (kS.seq kDa)
  have hA := fourierTranslate_error hw kW kA
  have hB := fourierTranslate_error hd kD kB
  have h := hA.seq_on (hB.seq_on (GateErrorOn.refl _ (LowGate.X flag)) kB) kA
  unfold step3FlagG constantTranslationG scaledTranslationG
  exact h.le (le_of_eq (by ring))

end Step3

/-! ## The cost grade (walk and footprint) -/

section Walk
variable (m : NegationMethod) {L : Finset ℕ}

/-- **Walk.** The walk term is `max cW (max cD s3)`, the term of `step3G_fact`. -/
theorem Step3.step3FlagG_fact {Fw Fd : LowGate} {site : Middle} {data : Reg} {helper flag : ℕ}
    (layout : Step3.Layout data helper flag) (N : ℕ) {cW cD s3 : ℕ}
    (hw : WalkFact (scratchFor m) L Fw cW)
    (hd : WalkFact (scratchFor m) L Fd cD)
    (hs : ∀ θ, WalkFact (scratchFor m) L (site (qubitReg flag) data θ) s3)
    (hfL : regQubitSet (Step3.flagWord data flag layout.flagOutside) ⊆ L) (hf : flag ∈ L) :
    WalkFact (scratchFor m) L (Step3.step3FlagG site layout N Fw Fd) (max cW (max cD s3)) := by
  have hA : WalkFact (scratchFor m) L
      (constantTranslationG (Step3.flagWord data flag layout.flagOutside) (-(N : ℤ)) Fw) cW :=
    (hw.seq ((phaseGradient_fact m (-(N : ℤ)) hfL).seq hw.adj)).congr (by simp)
  have hT : WalkFact (scratchFor m) L (scaledTranslationG site (N : ℤ) (qubitReg flag) data Fd)
      (max cD s3) := by
    unfold scaledTranslationG fourierTranslate
    exact (hd.seq ((hs _).seq hd.adj)).congr (by
      apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega)
  unfold Step3.step3FlagG
  exact (hA.seq (hT.seq (WalkFact.X m hf))).congr (by
    apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega)

end Walk

section Foot
variable {S : Finset ℕ}

private theorem regFoot_subF {r : Reg} (h : ∀ q ∈ r.qubits, q ∈ S) : r.qubits.toFinset ⊆ S :=
  fun q hq => h q (List.mem_toFinset.mp hq)

/-- **Footprint.** No premise on the helper: the helper is never addressed. -/
theorem Step3.step3FlagG_ownedFoot_sub {Fw Fd : LowGate} {site : Middle} {data : Reg} {helper flag : ℕ}
    (layout : Step3.Layout data helper flag) (N : ℕ)
    (hw : Fw.ownedFoot ⊆ S) (hwq : ∀ q ∈ (Step3.flagWord data flag layout.flagOutside).qubits, q ∈ S)
    (hd : Fd.ownedFoot ⊆ S) (hs : ∀ θ, (site (qubitReg flag) data θ).ownedFoot ⊆ S)
    (hf : flag ∈ S) :
    (Step3.step3FlagG site layout N Fw Fd).ownedFoot ⊆ S := by
  have hA : (constantTranslationG (Step3.flagWord data flag layout.flagOutside) (-(N : ℤ)) Fw).ownedFoot
      ⊆ S := by
    simp only [constantTranslationG, fourierTranslate, LowGate.ownedFoot, Finset.union_subset_iff]
    exact ⟨hw, (phaseGradient_ownedFoot _ _).trans (regFoot_subF hwq), hw⟩
  have hT : (scaledTranslationG site (N : ℤ) (qubitReg flag) data Fd).ownedFoot ⊆ S := by
    simp only [scaledTranslationG, fourierTranslate, LowGate.ownedFoot, Finset.union_subset_iff]
    exact ⟨hd, hs _, hd⟩
  simp only [Step3.step3FlagG, LowGate.ownedFoot, Finset.union_subset_iff]
  exact ⟨hA, hT, by simpa using hf⟩

end Foot

#print axioms Step3.step3FlagG_scaledCT
#print axioms Step3.step3FlagG_basis
#print axioms Step3.step3FlagG_upstream_ket
#print axioms Step3.step3FlagG_upstream_on_code
#print axioms Step3.step3FlagG_eq_step3G
#print axioms Step3.step3FlagWith_error
#print axioms Step3.step3FlagG_error
#print axioms Step3.step3FlagG_fact
#print axioms Step3.step3FlagG_ownedFoot_sub

end Hybrid
