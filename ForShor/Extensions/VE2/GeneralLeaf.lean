import ForShor.Extensions.VE2.FamilyLease

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open Borrowed Leaf NativeBody BasisTrace
open scoped Classical
noncomputable section

section FMeasured
variable (τ : ℚ) (w wz A : ℕ) (H : Wired.Heap)

theorem grad_sum (R : Reg) (hR : R.width = 33) (b : Model.qs.Basis) :
    Grad.gradState (qs := Model.qs) R b =
      ∑ k ∈ Finset.range (2 ^ 33), Grad.sf_c 33 33 k • Model.qs.ket (RegEncoding.writeNat R k b) := by
  simp only [Grad.gradState, hR, Grad.sf_c, Grad.sf_sqrt_norm]

theorem grad_reindex (R : Reg) (hR : R.width = 33) (b : Model.qs.Basis) (a : ℕ) (target : ℤ) :
    (∑ k ∈ Finset.range (2 ^ 33),
      (Grad.kick 33 target * Grad.sf_c 33 33 (Fused60.shiftLow30 a k)) •
        Model.qs.ket (RegEncoding.writeNat R (Fused60.shiftLow30 a k) b)) =
      Grad.kick 33 target • Grad.gradState (qs := Model.qs) R b := by
  rw [grad_sum R hR b, Finset.smul_sum]
  simp_rw [smul_smul]
  have hb := Fused60.shiftLow30_bij a
  exact Finset.sum_nbij (Fused60.shiftLow30 a) hb.mapsTo hb.injOn hb.surjOn (fun k _ => rfl)

theorem measured_realized (hw : 77 ≤ w) (hA : w + 40 ≤ A) (hr : Realized τ wz A H) :
    let p := program w A H
    Within (fun q => q < catStart w H + 64) p ∧
      p.tcost = H.prog.tcost + 122 * (w + 1) + (NProg.adj H.prog).tcost ∧
      p.numMeas = H.prog.numMeas + 30 * (w + 1) + (NProg.adj H.prog).numMeas ∧
      Measured τ w wz A 32 H p.numMeas := by
  intro p
  obtain ⟨bound, cost, count⟩ := program_ledger w A H τ wz hw hA hr
  refine ⟨bound, cost, count, ?_⟩
  intro b x z hb pre c
  let target := Borrowed.word 33 (leafTurn τ w wz A 32 x z)
  let a := shiftAmount w A (encY τ wz A z) x
  have width := (cat_ports w A H).1
  have term := weighted_term τ w wz A H hw hA hr b x z hb
  have hn : 0 < (2 : ℕ) ^ 33 := by positivity
  have hp : p.Pure := (term 0 hn).1
  have whole := Fused60.catalyst_linear p (2 ^ 33) hn
    (fun k => Grad.sf_c 33 33 k • Model.qs.ket (RegEncoding.writeNat (cat w H) k b))
    (fun k => (Grad.kick 33 target * Grad.sf_c 33 33 (Fused60.shiftLow30 a k)) •
      Model.qs.ket (RegEncoding.writeNat (cat w H) (Fused60.shiftLow30 a k) b))
    (fun k hk => (term k hk).2)
  rw [← grad_sum (cat w H) width b, grad_reindex (cat w H) width b a target] at whole
  exact ⟨hp, whole.1, whole.2.1, whole.2.2,
    Fused60.catalyst_records p hp _ _ whole.1 whole.2.1 whole.2.2 pre c⟩

theorem measured_direct (hw : 77 ≤ w) (hA : w + 40 ≤ A) : DirectClaim τ w wz A 32 := by
  obtain ⟨hr, forwardT, inverseT, forwardM, inverseM⟩ := direct_realized τ wz A (by omega)
  obtain ⟨bound, cost, count, measured⟩ := measured_realized τ w wz A (direct τ wz A) hw hA hr
  rw [forwardT, inverseT, Nat.add_zero] at cost
  rw [forwardM, inverseM, Nat.zero_add, Nat.add_comm (30 * (w + 1))] at count
  rw [count] at measured
  exact ⟨hr, bound, cost, count, measured⟩

theorem selected31_measured :
    Leaf.selected31Records.length = 155 ∧ ∀ r ∈ Leaf.selected31Records,
      DirectClaim r.τ r.wx r.wz r.A r.b := by
  constructor
  · simpa only [List.length_map] using selected_shapes.1
  · intro r hr
    have mem : dimensions r ∈ Leaf.selected31Records.map dimensions :=
      List.mem_map.mpr ⟨r, hr, rfl⟩
    have ok := List.all_eq_true.mp selected_shapes.2 (dimensions r) mem
    change decide (77 ≤ r.wx ∧ 0 < r.wz ∧ r.wx + 40 ≤ r.A ∧ r.b = 32) = true at ok
    obtain ⟨hw, _, hA, hb⟩ := of_decide_eq_true ok
    rw [hb]
    exact measured_direct r.τ r.wx r.wz r.A hw hA

theorem grad_nonzero (R : Reg) (hR : R.width = 33) (b : Model.qs.Basis) :
    Grad.gradState (qs := Model.qs) R b ≠ 0 := by
  have readBack (k : ℕ) (hk : k < 2 ^ 33) :
      RegEncoding.toNat R (RegEncoding.writeNat R k b) = k := by
    apply RegEncoding.toNat_writeNat_of_lt
    change k < 2 ^ R.width
    rwa [hR]
  have amplitude : inner ℂ (Model.qs.ket (RegEncoding.writeNat R 0 b))
      (Grad.gradState (qs := Model.qs) R b) = Grad.sf_c 33 33 0 := by
    rw [grad_sum R hR b, inner_sum, Finset.sum_eq_single 0]
    · rw [inner_smul_right, Shor.ket_inner_self Model.qs, mul_one]
    · intro k hk hne
      have distinct : RegEncoding.writeNat R 0 b ≠ RegEncoding.writeNat R k b := by
        intro he
        have eq := congrArg (RegEncoding.toNat R) he
        rw [readBack 0 (by positivity), readBack k (Finset.mem_range.mp hk)] at eq
        exact hne eq.symm
      rw [inner_smul_right, Shor.ket_inner_ne Model.qs distinct, mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr (by positivity))).elim
  intro hz
  rw [hz, inner_zero_right] at amplitude
  have nonzero : Grad.sf_c 33 33 0 ≠ 0 := by
    unfold Grad.sf_c
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)
  exact nonzero amplitude.symm

theorem nonvacuous :
    let H := direct (1 / 4) 1 118
    let p := program 78 118 H
    let b : Model.qs.Basis := fun q => decide (q = 0 ∨ q = H.next ∨ q = catStart 78 H + 64)
    let pre : Record := [true, false]
    let Ψ : MState Model.qs := fun r => if r = pre then
      Grad.gradState (qs := Model.qs) (cat 78 H) b else 0
    Live 78 1 H (fun i => decide (i = 77)) (fun j => decide (j = 0)) b ∧
      RegEncoding.bit (catStart 78 H + 64) b = true ∧ Ψ pre ≠ 0 ∧ Forward.OK p Ψ ∧
      p.toX.eval Ψ (pre ++ List.replicate p.numMeas true) ≠ 0 := by
  have hr : Realized (1 / 4) 1 118 (direct (1 / 4) 1 118) :=
    (direct_realized (1 / 4) 1 118 (by decide)).1
  -- Keep the compiled frontier symbolic throughout the wire and branch proofs.
  generalize direct (1 / 4) 1 118 = D at hr ⊢
  intro H p b pre Ψ
  have mono : 1 ≤ H.next := hr.mono
  have bit (q : ℕ) : RegEncoding.bit q b =
      decide (q = 0 ∨ q = H.next ∨ q = catStart 78 H + 64) := rfl
  have live : Live 78 1 H (fun i => decide (i = 77)) (fun j => decide (j = 0)) b := by
    constructor
    · intro i hi
      rw [bit, decide_eq_decide, xWire, catStart]
      omega
    · intro j hj
      rw [bit, decide_eq_decide, zWire, catStart]
      omega
    · intro q lo hi
      rw [bit, catStart]
      exact decide_eq_false (by omega)
    · intro d hd
      rw [bit, catStart]
      exact decide_eq_false (by omega)
  have spectator : RegEncoding.bit (catStart 78 H + 64) b = true := by
    rw [bit]
    exact decide_eq_true (Or.inr (Or.inr rfl))
  have nz := grad_nonzero (cat 78 H) (cat_ports 78 118 H).1 b
  have measured := (measured_realized (1 / 4) 78 1 118 H (by decide) (by decide) hr).2.2.2
  have result := measured b _ _ live pre 1
  have ok := result.2.2.2.2.1
  have branch := result.2.2.2.2.2 (pre ++ List.replicate p.numMeas true)
  have guard : (pre ++ List.replicate p.numMeas true).length = pre.length + p.numMeas ∧
      (pre ++ List.replicate p.numMeas true).take pre.length = pre :=
    ⟨by rw [List.length_append, List.length_replicate], rfl⟩
  rw [if_pos guard] at branch
  simp only [one_smul] at ok branch
  refine ⟨live, spectator, ?_, ok, ?_⟩
  · have occupied : Ψ pre = Grad.gradState (qs := Model.qs) (cat 78 H) b := if_pos rfl
    rw [occupied]
    exact nz
  · refine ne_of_eq_of_ne branch ?_
    have scale : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have kick (t : ℤ) : Grad.kick 33 t ≠ 0 := Complex.exp_ne_zero _
    exact smul_ne_zero (pow_ne_zero p.numMeas scale) (smul_ne_zero (kick _) nz)
end FMeasured

end
end Shor.VE2.Native.GeneralLeaf
