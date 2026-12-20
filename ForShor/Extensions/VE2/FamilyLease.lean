import ForShor.Extensions.VE2.FamilyBody
import ForShor.Extensions.VE2.FamilyLedger

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open Borrowed Leaf NativeBody BasisTrace
open scoped Classical
noncomputable section

section ELease
variable (τ : ℚ) (w wz A : ℕ) (H : Wired.Heap)

theorem same_lease (hw : 77 ≤ w) (hA : w + 40 ≤ A) (hr : Realized τ wz A H)
    (x z : ℕ → Bool) (s : Model.qs.Basis) (L : ℕ) (hs : Live w wz H x z s)
    (hl : Low (view w A H 0) s L) :
    let Y := encY τ wz A z
    let p := program w A H
    let u := sf_runB H.prog s
    let v := sf_runB (body w A H) u
    let t := sf_runB (NProg.adj H.prog) v
    EncodeY.Runs Model.qs H.prog s u ∧ EncodeY.Runs Model.qs (NProg.adj H.prog) v t ∧
      t = sf_runB p s ∧ Frame (view w A H 0) s t ∧ Live w wz H x z t ∧
      Low (view w A H 0) t ((L + shiftAmount w A Y x) % 2 ^ 30) ∧
      p.Pure ∧ AndOK p (Model.qs.ket s) ∧ Forward.CohOK p (Model.qs.ket s) ∧
      LowerGateClass.evalL (qs := Model.qs) p.coh (Model.qs.ket s) =
        bodyFactor w A Y L x • Model.qs.ket t := by
  intro Y p u v t
  obtain ⟨run, outside, reads, low⟩ := live_forward τ w wz A H hr x z s L hs hl
  obtain ⟨trace, frame, finalLow⟩ := body_trace w A H Y L x u hw hA hr.ports reads low
  have agree : ∀ q < H.next, RegEncoding.bit q v = RegEncoding.bit q u := by
    intro q hq
    apply frame q
    intro d hd
    rw [low_port w A H 0 d hd, catStart]
    omega
  obtain ⟨undo, restored, above⟩ := EncodeY.Runs.transport_adjoint run hr.cl hr.bound agree
  have full : Frame (view w A H 0) s t := by
    intro q hq
    by_cases h : q < H.next
    · exact restored q h
    · have hn := Nat.le_of_not_lt h
      exact (above q hn).trans ((frame q hq).trans (outside q hn))
  have live : Live w wz H x z t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      refine (full (xWire w H i) ?_).trans (hs.control i hi)
      intro d hd
      rw [low_port w A H 0 d hd, xWire, catStart]
      omega
    · intro j hj
      have hz : zWire wz j < wz := by unfold zWire; omega
      exact (restored _ (lt_of_lt_of_le hz hr.mono)).trans (hs.source j hj)
    · intro q hq hn
      exact (restored q hn).trans (hs.clean q hq hn)
    · intro i hi
      refine (full (catStart w H + 33 + i) ?_).trans (hs.scratch i hi)
      intro d hd
      rw [low_port w A H 0 d hd]
      omega
  refine ⟨run, undo, ?_, full, live, ?_,
    Fused60.compose_words H.prog (body w A H) s u v t _ run hr.pure trace undo⟩
  · unfold p program
    rw [sf_runB_append, sf_runB_append]
  · have shift : (PhaseFuse.run L (PhaseFamily.inputs w A Y x)).1 =
        (L + shiftAmount w A Y x) % 2 ^ 30 :=
      (PhaseFamily.all_rows τ w wz A x z L (by omega) (by omega) hl.bound).2.2.2.1
    rw [← shift]
    refine ⟨finalLow.bound, ?_⟩
    intro d hd
    have hn : H.next ≤ view w A H 0 (226 - d) := by
      rw [low_port w A H 0 d hd, catStart]
      omega
    exact (above _ hn).trans (finalLow.bits d hd)

theorem cat_ports :
    (cat w H).width = 33 ∧
    (∀ i < 33, W1.Lookup.qAt (cat w H) i = catStart w H + (32 - i)) ∧
    (∀ d < 30, view w A H 0 (226 - d) = W1.Lookup.qAt (cat w H) d) := by
  have width : (Reg.interval (catStart w H) 33).width = 33 := by
    simp [Reg.width, Reg.interval]
  have port : ∀ i < 33, W1.Lookup.qAt (cat w H) i = catStart w H + (32 - i) := by
    intro i hi
    have hi' : i < (Reg.interval (catStart w H) 33).width := by rw [width]; exact hi
    rw [cat, qAt_revReg _ hi', width]
    exact W1.RunENV.qAt_interval _ 33 (32 - i) (by omega)
  refine ⟨(width_revReg _).trans width, port, ?_⟩
  intro d hd
  rw [low_port w A H 0 d hd, port d (by omega)]

theorem cat_endpoint (b t : Model.qs.Basis) (a k : ℕ) (hk : k < 2 ^ 33)
    (hf : Frame (view w A H 0) (RegEncoding.writeNat (cat w H) k b) t)
    (hl : Low (view w A H 0) t ((k % 2 ^ 30 + a) % 2 ^ 30)) :
    t = RegEncoding.writeNat (cat w H) (Fused60.shiftLow30 a k) b := by
  obtain ⟨width, port, lowPort⟩ := cat_ports w A H
  have hj : Fused60.shiftLow30 a k < 2 ^ (cat w H).width := by
    rw [width]
    exact Finset.mem_range.mp ((Fused60.shiftLow30_bij a).mapsTo (Finset.mem_range.mpr hk))
  have hmod : Fused60.shiftLow30 a k % 2 ^ 30 = (k % 2 ^ 30 + a) % 2 ^ 30 := by
    rw [Fused60.shiftLow30, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hdiv : Fused60.shiftLow30 a k / 2 ^ 30 = k / 2 ^ 30 := by
    rw [Fused60.shiftLow30, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hl.bound, Nat.zero_add]
  apply RegEncoding.basis_ext
  intro q
  by_cases hq : q ∈ (cat w H).qubits
  · obtain ⟨i, hi, rfl⟩ := (W1.Lookup.mem_iff_qAt (cat w H)).mp hq
    have hi33 : i < 33 := width ▸ hi
    rw [Grad.sf_bit_qAt_writeNat (qs := Model.qs) (cat w H) i _ b hi hj]
    by_cases hi30 : i < 30
    · rw [← lowPort i hi30, hl.bits i hi30, ← hmod, Nat.testBit_mod_two_pow]
      simp [hi30]
    · have sep : ∀ d < 30, W1.Lookup.qAt (cat w H) i ≠ view w A H 0 (226 - d) := by
        intro d hd
        rw [lowPort d hd, port i hi33, port d (by omega)]
        omega
      rw [hf _ sep, Grad.sf_bit_qAt_writeNat (qs := Model.qs) (cat w H) i k b hi
        (by rw [width]; exact hk)]
      rw [show i = i - 30 + 30 by omega, ← Nat.testBit_div_two_pow,
        ← Nat.testBit_div_two_pow, hdiv]
  · have sep : ∀ d < 30, q ≠ view w A H 0 (226 - d) := by
      intro d hd e
      apply hq
      exact (W1.Lookup.mem_iff_qAt (cat w H)).mpr
        ⟨d, by rw [width]; omega, (lowPort d hd).symm.trans e.symm⟩
    rw [hf q sep, RegEncoding.bit_writeNat_out _ k b q hq,
      RegEncoding.bit_writeNat_out _ (Fused60.shiftLow30 a k) b q hq]

theorem weighted_term (hw : 77 ≤ w) (hA : w + 40 ≤ A) (hr : Realized τ wz A H)
    (b : Model.qs.Basis) (x z : ℕ → Bool) (hb : Live w wz H x z b) (k : ℕ) (hk : k < 2 ^ 33) :
    let p := program w A H
    let j := Fused60.shiftLow30 (shiftAmount w A (encY τ wz A z) x) k
    let target := Borrowed.word 33 (leafTurn τ w wz A 32 x z)
    let φ := Grad.sf_c 33 33 k • Model.qs.ket (RegEncoding.writeNat (cat w H) k b)
    p.Pure ∧ AndOK p φ ∧ Forward.CohOK p φ ∧
      LowerGateClass.evalL (qs := Model.qs) p.coh φ =
        (Grad.kick 33 target * Grad.sf_c 33 33 j) •
          Model.qs.ket (RegEncoding.writeNat (cat w H) j b) := by
  intro p j target φ
  let Y := encY τ wz A z
  let s := RegEncoding.writeNat (cat w H) k b
  let L := k % 2 ^ 30
  let a := shiftAmount w A Y x
  obtain ⟨width, port, lowPort⟩ := cat_ports w A H
  have outside (q : ℕ) (hq : q < catStart w H ∨ catStart w H + 33 ≤ q) :
      RegEncoding.bit q s = RegEncoding.bit q b := by
    apply RegEncoding.bit_writeNat_out (cat w H) k b q
    intro mem
    obtain ⟨i, hi, eq⟩ := (W1.Lookup.mem_iff_qAt (cat w H)).mp mem
    rw [width] at hi
    rw [port i hi] at eq
    omega
  have live : Live w wz H x z s := by
    have hn := hr.mono
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      exact (outside (xWire w H i) (by unfold xWire catStart; omega)).trans (hb.control i hi)
    · intro i hi
      exact (outside (zWire wz i) (by unfold zWire catStart; omega)).trans (hb.source i hi)
    · intro q hq hq'
      exact (outside q (by unfold catStart; omega)).trans (hb.clean q hq hq')
    · intro d hd
      exact (outside (catStart w H + 33 + d) (by omega)).trans (hb.scratch d hd)
  have low : Low (view w A H 0) s L := by
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    intro d hd
    rw [lowPort d hd]
    unfold s L
    rw [Grad.sf_bit_qAt_writeNat (qs := Model.qs) (cat w H) d k b
      (by rw [width]; omega) (by rw [width]; exact hk), Nat.testBit_mod_two_pow]
    simp [hd]
  obtain ⟨_, _, _, frame, _, finalLow, pure, adj, coh, eval⟩ :=
    same_lease τ w wz A H hw hA hr x z s L live low
  refine ⟨pure, andOK_smul p (Grad.sf_c 33 33 k) adj,
    Forward.coh_smul p (Grad.sf_c 33 33 k) coh, ?_⟩
  let t := sf_runB (NProg.adj H.prog) (sf_runB (body w A H) (sf_runB H.prog s))
  have endpoint : t = RegEncoding.writeNat (cat w H) j b :=
    cat_endpoint w A H b t a k hk frame finalLow
  let out := PhaseFuse.run L (PhaseFamily.inputs w A Y x)
  let parityWord := (PhaseFamily.finalParity w A Y : ℤ) * 2 ^ 32
  obtain ⟨_, _, _, shift, phase⟩ :=
    PhaseFamily.all_rows τ w wz A x z L (by omega) (by omega) low.bound
  change out.1 = (L + a) % 2 ^ 30 at shift
  change Grad.kick 33 (-(L : ℤ)) * out.2 * Grad.kick 33 parityWord =
    Grad.kick 33 target * Grad.kick 33 (-(out.1 : ℤ)) at phase
  have hmod : j % 2 ^ 30 = (L + a) % 2 ^ 30 := by
    change Fused60.shiftLow30 a k % 2 ^ 30 = (k % 2 ^ 30 + a) % 2 ^ 30
    rw [Fused60.shiftLow30, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hdiv : j / 2 ^ 30 = k / 2 ^ 30 := by
    change Fused60.shiftLow30 a k / 2 ^ 30 = k / 2 ^ 30
    rw [Fused60.shiftLow30, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt finalLow.bound, Nat.zero_add]
  have weight : Grad.sf_c 33 33 k * bodyFactor w A Y L x =
      Grad.kick 33 target * Grad.sf_c 33 33 j := by
    let D := ((1 / Real.sqrt (2 ^ 33) : ℝ) : ℂ) *
      Grad.kick 33 (-((2 ^ 30 * (k / 2 ^ 30) : ℕ) : ℤ))
    rw [Fused60.catalyst33_coeff k]
    change (D * Grad.kick 33 (-(L : ℤ))) * (out.2 * Grad.kick 33 parityWord) = _
    rw [mul_assoc D, ← mul_assoc (Grad.kick 33 (-(L : ℤ))), phase, shift,
      Fused60.catalyst33_coeff j, hdiv, hmod]
    exact mul_left_comm _ _ _
  change LowerGateClass.evalL (qs := Model.qs) p.coh (Model.qs.ket s) =
    bodyFactor w A Y L x • Model.qs.ket t at eval
  change LowerGateClass.evalL (qs := Model.qs) p.coh (Grad.sf_c 33 33 k • Model.qs.ket s) = _
  rw [LowerGateClass.evalL_smul, eval, endpoint, smul_smul, weight]
end ELease

end
end Shor.VE2.Native.GeneralLeaf
