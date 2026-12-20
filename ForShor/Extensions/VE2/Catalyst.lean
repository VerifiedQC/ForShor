import ForShor.Extensions.VE2.CatalystTerm

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Fused60

open Borrowed Leaf NativeBody
open scoped Classical

-- The first term supplies the wire conditions even for the empty partial sum.
theorem catalyst_linear (p : NProg) (n : ℕ) (hn : 0 < n)
    (f g : ℕ → Model.qs.State)
    (term : ∀ k < n, AndOK p (f k) ∧ Forward.CohOK p (f k) ∧
      LowerGateClass.evalL (qs := Model.qs) p.coh (f k) = g k) :
    AndOK p (∑ k ∈ Finset.range n, f k) ∧
    Forward.CohOK p (∑ k ∈ Finset.range n, f k) ∧
    LowerGateClass.evalL (qs := Model.qs) p.coh (∑ k ∈ Finset.range n, f k) =
      ∑ k ∈ Finset.range n, g k := by
  have legal (s : Finset ℕ) : (∀ k ∈ s, k < n) →
      AndOK p (∑ k ∈ s, f k) ∧ Forward.CohOK p (∑ k ∈ s, f k) := by
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty]
      exact ⟨andOK_zero_of p (term 0 hn).1, Forward.coh_zero p (term 0 hn).2.1⟩
    | insert k s hk ih =>
      intro bound
      have head := term k (bound k (Finset.mem_insert_self k s))
      have tail := ih (fun i hi => bound i (Finset.mem_insert.mpr (Or.inr hi)))
      rw [Finset.sum_insert hk]
      exact ⟨andOK_add p head.1 tail.1, Forward.coh_add p head.2.1 tail.2⟩
  have both := legal (Finset.range n) (fun _ hk => Finset.mem_range.mp hk)
  refine ⟨both.1, both.2, ?_⟩
  rw [Grad.sf_evalL_sum]
  exact Finset.sum_congr rfl fun k hk => (term k (Finset.mem_range.mp hk)).2.2

theorem catalyst_records (p : NProg) (hp : p.Pure) (φ χ : Model.qs.State)
    (ha : AndOK p φ) (hf : Forward.CohOK p φ)
    (action : LowerGateClass.evalL (qs := Model.qs) p.coh φ = χ)
    (pre : Record) (c : ℂ) :
    let Ψ : MState Model.qs := fun r => if r = pre then c • φ else 0
    Forward.OK p Ψ ∧ ∀ r : Record, p.toX.eval Ψ r =
      if r.length = pre.length + p.numMeas ∧ r.take pre.length = pre then
        ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ p.numMeas • (c • χ)
      else 0 := by
  intro Ψ
  have occupied : Ψ pre = c • φ := if_pos rfl
  have empty (r : Record) (hr : r ≠ pre) : Ψ r = 0 := if_neg hr
  have support (r : Record) (hr : r.length ≠ pre.length) : Ψ r = 0 :=
    empty r (fun e => hr (congrArg List.length e))
  have legal (r : Record) : AndOK p (Ψ r) ∧ Forward.CohOK p (Ψ r) := by
    by_cases hr : r = pre
    · rw [hr, occupied]
      exact ⟨andOK_smul p c ha, Forward.coh_smul p c hf⟩
    · rw [empty r hr]
      exact ⟨andOK_zero_of p ha, Forward.coh_zero p hf⟩
  have adj : ∀ r, AndOK p (Ψ r) := fun r => (legal r).1
  refine ⟨Forward.of_pure p hp (k := pre.length) (Ψ := Ψ) support adj (fun r => (legal r).2), ?_⟩
  obtain ⟨branch, offLength⟩ := pureAnd (qs := Model.qs) p hp pre.length Ψ support adj
  intro r
  by_cases hl : r.length = pre.length + p.numMeas
  · have h := branch (r.take pre.length) (r.drop pre.length)
      (by rw [List.length_take]; omega) (by rw [List.length_drop]; omega)
    rw [List.take_append_drop] at h
    rw [h]
    by_cases ht : r.take pre.length = pre
    · rw [if_pos (And.intro hl ht), ht, occupied, LowerGateClass.evalL_smul, action]
    · rw [empty _ ht, MGate.lowGate_evalL_zero_state, smul_zero]
      simp [ht]
  · rw [offLength r hl]
    simp [hl]

/- C: the measured claim and a nonempty, nonzero instance. -/

private theorem catalyst_total (p : NProg) (hp : p.Pure) (count : p.numMeas = 5248)
    (n : ℕ) (hn : 0 < n) (f g : ℕ → Model.qs.State) (φ χ : Model.qs.State)
    (input : (∑ k ∈ Finset.range n, f k) = φ)
    (output : (∑ k ∈ Finset.range n, g k) = χ)
    (term : ∀ k < n, AndOK p (f k) ∧ Forward.CohOK p (f k) ∧
      LowerGateClass.evalL (qs := Model.qs) p.coh (f k) = g k)
    (pre : Record) (c : ℂ) :
    let Ψ : MState Model.qs := fun r => if r = pre then c • φ else 0
    Forward.OK p Ψ ∧ ∀ r : Record, p.toX.eval Ψ r =
      if r.length = pre.length + 5248 ∧ r.take pre.length = pre then
        ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 5248 • (c • χ)
      else 0 := by
  have whole := catalyst_linear p n hn f g term
  rw [input, output] at whole
  have measured := catalyst_records p hp φ χ whole.1 whole.2.1 whole.2.2 pre c
  rw [count] at measured
  exact measured

-- Match catalyst33_term before specializing p to the compiled leaf.
set_option maxHeartbeats 800000 in
private theorem assemble (p : NProg) (hp : p.Pure) (count : p.numMeas = 5248)
    (b : Model.qs.Basis) (x z : ℕ → Bool)
    (term : ∀ (k : ℕ) (hk : k < 2 ^ 33),
      let ps := PhaseJoint.inputs (encY rec60.τ rec60.wz rec60.A z) x
      let j := shiftLow30 (ps.map fun p => p.1 + p.2.toNat).sum k
      let target := Borrowed.word 33 (leafTurn rec60.τ rec60.wx rec60.wz rec60.A rec60.b x z)
      let φ := Grad.sf_c 33 33 k • Model.qs.ket (RegEncoding.writeNat catalyst33 k b)
      AndOK p φ ∧ Forward.CohOK p φ ∧
        LowerGateClass.evalL (qs := Model.qs) p.coh φ =
          (Grad.kick 33 target * Grad.sf_c 33 33 j) •
            Model.qs.ket (RegEncoding.writeNat catalyst33 j b))
    (pre : Record) (c : ℂ) :
    let target := Borrowed.word 33 (leafTurn rec60.τ rec60.wx rec60.wz rec60.A rec60.b x z)
    let Ψ : MState Model.qs := fun r => if r = pre then
      c • Grad.gradState (qs := Model.qs) catalyst33 b else 0
    p.numMeas = 5248 ∧ Forward.OK p Ψ ∧
      ∀ r : Record, p.toX.eval Ψ r =
        if r.length = pre.length + 5248 ∧ r.take pre.length = pre then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 5248 •
            (c • (Grad.kick 33 target • Grad.gradState (qs := Model.qs) catalyst33 b))
        else 0 := by
  intro target
  let ps := PhaseJoint.inputs (encY rec60.τ rec60.wz rec60.A z) x
  let a := (ps.map fun p => p.1 + p.2.toNat).sum
  exact ⟨count, catalyst_total p hp count (2 ^ 33) (by positivity)
    (fun k => Grad.sf_c 33 33 k • Model.qs.ket (RegEncoding.writeNat catalyst33 k b))
    (fun k => (Grad.kick 33 target * Grad.sf_c 33 33 (shiftLow30 a k)) •
      Model.qs.ket (RegEncoding.writeNat catalyst33 (shiftLow30 a k) b))
    _ _ (catalyst33_sum b).symm (catalyst33_reindex b a target) term pre c⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 32768 in
/-- Catalyst: every continuation of the specified prefix, and zero elsewhere. -/
theorem catalyst (b : Model.qs.Basis) (x z : ℕ → Bool)
    (hx : ∀ i < 77, RegEncoding.bit (8996 + (76 - i)) b = x i)
    (hz : ∀ j < 77, RegEncoding.bit (76 - j) b = z j)
    (clean : ∀ r, 77 ≤ r → r < 8996 → RegEncoding.bit r b = false)
    (he : RegEncoding.bit 9106 b = false)
    (hc : ∀ d < 30, RegEncoding.bit (9107 + d) b = false)
    (pre : Record) (c : ℂ) :
    let target := Borrowed.word 33 (leafTurn rec60.τ rec60.wx rec60.wz rec60.A rec60.b x z)
    let Ψ : MState Model.qs := fun r => if r = pre then
      c • Grad.gradState (qs := Model.qs) catalyst33 b else 0
    leaf.numMeas = 5248 ∧ Forward.OK leaf Ψ ∧
      ∀ r : Record, leaf.toX.eval Ψ r =
        if r.length = pre.length + 5248 ∧ r.take pre.length = pre then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 5248 •
            (c • (Grad.kick 33 target • Grad.gradState (qs := Model.qs) catalyst33 b))
        else 0 := by
  exact assemble leaf catalyst_leaf_pure leaf_counts.2 b x z
    (catalyst33_term b x z hx hz clean he hc) pre c

theorem catalyst_nonvacuous :
    let b : Model.qs.Basis := fun q => decide (q = 0 ∨ q = 8996 ∨ q = 9137)
    let pre : Record := [true, false]
    let Ψ : MState Model.qs := fun r => if r = pre then
      Grad.gradState (qs := Model.qs) catalyst33 b else 0
    (∀ i < 77, RegEncoding.bit (8996 + (76 - i)) b = decide (i = 76)) ∧
    (∀ j < 77, RegEncoding.bit (76 - j) b = decide (j = 76)) ∧
    (∀ r, 77 ≤ r → r < 8996 → RegEncoding.bit r b = false) ∧
    RegEncoding.bit 9106 b = false ∧
    (∀ d < 30, RegEncoding.bit (9107 + d) b = false) ∧
    RegEncoding.bit 9137 b = true ∧ Ψ pre ≠ 0 ∧ Forward.OK leaf Ψ ∧
    leaf.toX.eval Ψ (pre ++ List.replicate 5248 true) ≠ 0 := by
  intro b pre Ψ
  have bit (q : ℕ) : RegEncoding.bit q b = decide (q = 0 ∨ q = 8996 ∨ q = 9137) := rfl
  let sign := fun i : ℕ => decide (i = 76)
  have hx : ∀ i < 77, RegEncoding.bit (8996 + (76 - i)) b = sign i := by
    intro i hi
    dsimp only [sign]
    rw [bit, decide_eq_decide]
    omega
  have hz : ∀ j < 77, RegEncoding.bit (76 - j) b = sign j := by
    intro j hj
    dsimp only [sign]
    rw [bit, decide_eq_decide]
    omega
  have clean : ∀ r, 77 ≤ r → r < 8996 → RegEncoding.bit r b = false := by
    intro r lo hi
    rw [bit]
    exact decide_eq_false (by omega)
  have he : RegEncoding.bit 9106 b = false := rfl
  have hc : ∀ d < 30, RegEncoding.bit (9107 + d) b = false := by
    intro d hd
    rw [bit]
    exact decide_eq_false (by omega)
  have result := catalyst b sign sign hx hz clean he hc pre 1
  have ok := result.2.1
  have branch := result.2.2 (pre ++ List.replicate 5248 true)
  have guard : (pre ++ List.replicate 5248 true).length = pre.length + 5248 ∧
      (pre ++ List.replicate 5248 true).take pre.length = pre :=
    ⟨by rw [List.length_append, List.length_replicate], rfl⟩
  rw [if_pos guard] at branch
  simp only [one_smul] at ok branch
  refine ⟨hx, hz, clean, he, hc, rfl, ?_, ok, ?_⟩
  · have occupied : Ψ pre = Grad.gradState (qs := Model.qs) catalyst33 b := if_pos rfl
    rw [occupied]
    exact catalyst33_ne_zero b
  · refine ne_of_eq_of_ne branch ?_
    have scale : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have kick (t : ℤ) : Grad.kick 33 t ≠ 0 := Complex.exp_ne_zero _
    exact smul_ne_zero (pow_ne_zero 5248 scale) (smul_ne_zero (kick _) (catalyst33_ne_zero b))

end Shor.VE2.Native.Fused60
