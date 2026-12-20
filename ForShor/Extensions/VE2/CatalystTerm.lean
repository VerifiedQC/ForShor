import ForShor.Extensions.VE2.CatalystIndex

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Fused60

open Borrowed Leaf NativeBody
open scoped Classical

/- B: recover the weighted coherent action from public measured semantics. -/

theorem catalyst_leaf_pure : leaf.Pure := by
  obtain ⟨_, _, _, _, good, _⟩ := Wired.wired60_witness (qs := Model.qs)
  have heapPure : heap.prog.Pure := good.pure
  let s : Model.qs.Basis := RegEncoding.zero
  let q := place heap.bits
  have zero (r : ℕ) : RegEncoding.bit r s = false := RegEncoding.bit_zero r
  have reads : Reads q (fun _ => false) 0 s := by
    refine ⟨fun _ _ => zero _, ?_, zero _, fun _ _ => zero _⟩
    intro j hj
    rw [zero, Nat.zero_testBit]
  have low : Low q s 0 := by
    refine ⟨by decide, ?_⟩
    intro d hd
    rw [zero, Nat.zero_testBit]
  obtain ⟨trace, _, _⟩ := body_trace q 0 0 (fun _ => false) s heap_ports.2.2.2 reads low
  have bodyPure := (BasisTrace.Trace.sound (qs := Model.qs) trace).1
  exact pure_append (pure_append heapPure bodyPure) (pure_adj heapPure)

theorem catalyst33_endpoint (b t : Model.qs.Basis) (a k : ℕ) (hk : k < 2 ^ 33)
    (frame : Frame (place heap.bits) (RegEncoding.writeNat catalyst33 k b) t)
    (low : Low (place heap.bits) t ((k % 2 ^ 30 + a) % 2 ^ 30)) :
    t = RegEncoding.writeNat catalyst33 (shiftLow30 a k) b := by
  obtain ⟨width, port, placePort⟩ := catalyst33_ports
  let R := (k % 2 ^ 30 + a) % 2 ^ 30
  have hR : R < 2 ^ 30 := low.bound
  have hj : shiftLow30 a k < 2 ^ catalyst33.width := by
    rw [width]
    change R + 1073741824 * (k / 1073741824) < 8589934592
    change R < 1073741824 at hR
    change k < 8589934592 at hk
    omega
  have hmod : shiftLow30 a k % 2 ^ 30 = R := by
    change (R + 2 ^ 30 * (k / 2 ^ 30)) % 2 ^ 30 = R
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hR]
  have hdiv : shiftLow30 a k / 2 ^ 30 = k / 2 ^ 30 := by
    change (R + 2 ^ 30 * (k / 2 ^ 30)) / 2 ^ 30 = k / 2 ^ 30
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hR, Nat.zero_add]
  apply RegEncoding.basis_ext
  intro r
  by_cases hr : r ∈ catalyst33.qubits
  · obtain ⟨i, hi, rfl⟩ := (W1.Lookup.mem_iff_qAt catalyst33).mp hr
    have hi33 : i < 33 := width ▸ hi
    rw [Grad.sf_bit_qAt_writeNat (qs := Model.qs) catalyst33 i _ b hi hj]
    by_cases hi30 : i < 30
    · rw [← placePort i hi30, low.bits i hi30]
      have digit := Nat.testBit_mod_two_pow (shiftLow30 a k) 30 i
      rw [hmod] at digit
      simpa only [hi30, decide_true, Bool.true_and] using digit
    · have sep : ∀ d < 30, W1.Lookup.qAt catalyst33 i ≠ place heap.bits (226 - d) := by
        intro d hd
        rw [placePort d hd, port i hi33, port d (by omega)]
        omega
      rw [frame _ sep, Grad.sf_bit_qAt_writeNat (qs := Model.qs) catalyst33 i k b hi
        (by rw [width]; exact hk)]
      rw [show i = i - 30 + 30 by omega, ← Nat.testBit_div_two_pow,
        ← Nat.testBit_div_two_pow, hdiv]
  · have sep : ∀ d < 30, r ≠ place heap.bits (226 - d) := by
      intro d hd e
      apply hr
      exact (W1.Lookup.mem_iff_qAt catalyst33).mpr
        ⟨d, by rw [width]; omega, (placePort d hd).symm.trans e.symm⟩
    rw [frame r sep, RegEncoding.bit_writeNat_out _ k b r hr,
      RegEncoding.bit_writeNat_out _ (shiftLow30 a k) b r hr]

-- Cancel the branch weight before instantiating the full compiled heap.
private theorem coherent_of_branch (p : NProg) (hp : p.Pure) (n : ℕ) (count : p.numMeas = n)
    (Ω : MState Model.qs) (φ χ : Model.qs.State) (occupied : Ω [] = φ)
    (support : ∀ u : Record, u.length ≠ 0 → Ω u = 0)
    (legal : ∀ u : Record, AndOK p (Ω u)) (bits : Record) (len : bits.length = n)
    (measured : p.toX.eval Ω bits = ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ n • χ) :
    LowerGateClass.evalL (qs := Model.qs) p.coh φ = χ := by
  obtain ⟨branch, _⟩ := pureAnd (qs := Model.qs) p hp 0 Ω support legal
  rw [count] at branch
  have h := branch [] bits rfl len
  rw [List.nil_append, occupied] at h
  let β := ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ n
  have scale_ne : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro zero
    have real_ne : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    exact real_ne (Complex.ofReal_eq_zero.mp zero)
  have nonzero : β ≠ 0 := pow_ne_zero n scale_ne
  have cancel (v : Model.qs.State) : β⁻¹ • (β • v) = v := by
    rw [smul_smul, inv_mul_cancel₀ nonzero, one_smul]
  have eq := congrArg (fun v : Model.qs.State => β⁻¹ • v) (h.symm.trans measured)
  exact (cancel _).symm.trans (eq.trans (cancel _))

set_option maxRecDepth 8192 in
theorem catalyst33_term (b : Model.qs.Basis) (x z : ℕ → Bool)
    (hx : ∀ i < 77, RegEncoding.bit (8996 + (76 - i)) b = x i)
    (hz : ∀ j < 77, RegEncoding.bit (76 - j) b = z j)
    (clean : ∀ r, 77 ≤ r → r < 8996 → RegEncoding.bit r b = false)
    (he : RegEncoding.bit 9106 b = false)
    (hc : ∀ d < 30, RegEncoding.bit (9107 + d) b = false)
    (k : ℕ) (hk : k < 2 ^ 33) :
    let ps := PhaseJoint.inputs (encY rec60.τ rec60.wz rec60.A z) x
    let j := shiftLow30 (ps.map fun p => p.1 + p.2.toNat).sum k
    let target := Borrowed.word 33 (leafTurn rec60.τ rec60.wx rec60.wz rec60.A rec60.b x z)
    let φ := Grad.sf_c 33 33 k • Model.qs.ket (RegEncoding.writeNat catalyst33 k b)
    AndOK leaf φ ∧ Forward.CohOK leaf φ ∧
      LowerGateClass.evalL (qs := Model.qs) leaf.coh φ =
        (Grad.kick 33 target * Grad.sf_c 33 33 j) •
          Model.qs.ket (RegEncoding.writeNat catalyst33 j b) := by
  intro ps j target φ
  let s := RegEncoding.writeNat catalyst33 k b
  let L := k % 2 ^ 30
  let a := (ps.map fun p => p.1 + p.2.toNat).sum
  let R := (L + a) % 2 ^ 30
  obtain ⟨width, port, placePort⟩ := catalyst33_ports
  have outside (r : ℕ) (hr : r < 9073 ∨ 9105 < r) :
      RegEncoding.bit r s = RegEncoding.bit r b := by
    apply RegEncoding.bit_writeNat_out catalyst33 k b r
    intro mem
    obtain ⟨i, hi, eq⟩ := (W1.Lookup.mem_iff_qAt catalyst33).mp mem
    rw [width] at hi
    rw [port i hi] at eq
    omega
  have low : Low (place heap.bits) s L := by
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    intro d hd
    rw [placePort d hd]
    change RegEncoding.bit (W1.Lookup.qAt catalyst33 d) (RegEncoding.writeNat catalyst33 k b) =
      (k % 2 ^ 30).testBit d
    rw [Grad.sf_bit_qAt_writeNat (qs := Model.qs) catalyst33 d k b
      (by rw [width]; omega) (by rw [width]; exact hk)]
    rw [Nat.testBit_mod_two_pow]
    simp [hd]
  let D := ((1 / Real.sqrt (2 ^ 33) : ℝ) : ℂ) *
    Grad.kick 33 (-((2 ^ 30 * (k / 2 ^ 30) : ℕ) : ℤ))
  let out := PhaseFuse.run L ps
  let t := sf_runB (NProg.adj heap.prog) (sf_runB (body (place heap.bits)) (sf_runB heap.prog s))
  let Ω : MState Model.qs := fun r => if r = [] then
    (D * Grad.kick 33 (-(L : ℤ))) • Model.qs.ket s else 0
  obtain ⟨_, _, _, frame, finalLow, _, _, _, _, _, shift, _, adj, coh, _, branches⟩ :=
    sameLease s x z L
      (fun i hi => (outside (8996 + (76 - i)) (by omega)).trans (hx i hi))
      (fun i hi => (outside (76 - i) (by omega)).trans (hz i hi))
      (fun r h₁ h₂ => (outside r (by omega)).trans (clean r h₁ h₂))
      ((outside 9106 (by omega)).trans he)
      (fun d hd => (outside (9107 + d) (by omega)).trans (hc d hd)) low [] D
  have legal : AndOK leaf φ := andOK_smul leaf (Grad.sf_c 33 33 k) adj
  refine ⟨legal, Forward.coh_smul leaf (Grad.sf_c 33 33 k) coh, ?_⟩
  change out.1 = R at shift
  change Low (place heap.bits) t out.1 at finalLow
  rw [shift] at finalLow
  have endpoint : t = RegEncoding.writeNat catalyst33 j b :=
    catalyst33_endpoint b t a k hk frame finalLow
  have hR : R < 2 ^ 30 := finalLow.bound
  have hmod : j % 2 ^ 30 = R := by
    change (R + 2 ^ 30 * (k / 2 ^ 30)) % 2 ^ 30 = R
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hR]
  have hdiv : j / 2 ^ 30 = k / 2 ^ 30 := by
    change (R + 2 ^ 30 * (k / 2 ^ 30)) / 2 ^ 30 = k / 2 ^ 30
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hR, Nat.zero_add]
  have weight : D * (Grad.kick 33 target * Grad.kick 33 (-(out.1 : ℤ))) =
      Grad.kick 33 target * Grad.sf_c 33 33 j := by
    rw [shift, catalyst33_coeff j, hdiv, hmod]
    exact mul_left_comm _ _ _
  have occupied : Ω [] = φ := by
    unfold Ω
    rw [if_pos rfl]
    exact congrArg (fun c : ℂ => c • Model.qs.ket s) (catalyst33_coeff k).symm
  have empty (u : Record) (hu : u ≠ []) : Ω u = 0 := if_neg hu
  have support (u : Record) (hu : u.length ≠ 0) : Ω u = 0 :=
    empty u (fun e => hu (congrArg List.length e))
  have allAdj (u : Record) : AndOK leaf (Ω u) := by
    by_cases hu : u = []
    · rw [hu, occupied]
      exact legal
    · rw [empty u hu]
      exact andOK_zero_of leaf adj
  -- Compare amplitudes on one record, cancelling only the measurement scale.
  let bits : Record := List.replicate 5248 false
  let β := ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 5248
  have len : bits.length = 5248 := List.length_replicate
  have measured : leaf.toX.eval Ω bits =
      β • ((D * (Grad.kick 33 target * Grad.kick 33 (-(out.1 : ℤ)))) • Model.qs.ket t) := by
    have h := branches bits
    rw [if_pos (show bits.length = ([] : Record).length + 5248 ∧
      bits.take ([] : Record).length = [] from ⟨len, rfl⟩)] at h
    exact h
  rw [weight, endpoint] at measured
  exact coherent_of_branch leaf catalyst_leaf_pure 5248 leaf_counts.2 Ω φ _ occupied
    support allAdj bits len measured

end Shor.VE2.Native.Fused60
