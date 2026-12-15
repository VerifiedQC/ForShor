import ForShor.ShorVerification.Implementation.AF.Proofs.Kick
import ForShor.ShorVerification.Implementation.AF.Proofs.KickReg
import ForShor.ShorVerification.Implementation.AF.Proofs.Transport
import ForShor.ShorVerification.Implementation.AF.KickCert

/-!
# The four kick lemmas of the board layout (package P-AF15a, promoted; `sf_runs/P-AF15a/run1`, 4/4)

* `AF.siteKick_gradientLow` (`thm:siteLow`, O-1): the site kick on the low `W − 3` gradient qubits (AF-B2u's catalyst);
* `AF.regKick_gradientW2` (`thm:regW2`, O-2): the register kick with `W − 2` carries;
* `AF.kick_roundingG` (`thm:roundG`, O-3): the rounding bound with a per-register guard;
* `AF.leafKick_run` (`thm:leafRun`, O-7): the leaf, controlled or not, restores every wire and adds its phase.

The run's declarations are kept under their names (`Shor.AF11.*`, `Shor.sf15_*`); the reference names are aliases at
the end. Adaptations of P-AF11's proofs; no `sorry`.
-/

open Shor Shor.AF Shor.AF.KickForm Shor.AF.Kick
namespace Shor.AF11
namespace SFS

theorem sfl_A6 (W K qb : ℕ) (hW : 4 ≤ W) (hqb : qb ≤ 1) :
    (∀ k < 2 ^ (W - 3), sf_sigmaSite W K qb k < 2 ^ (W - 3)) ∧
    (∀ k < 2 ^ (W - 3), ∀ k' < 2 ^ (W - 3), sf_sigmaSite W K qb k = sf_sigmaSite W K qb k' → k = k') ∧
    (∀ k < 2 ^ (W - 3),
      ((2 ^ W : ℕ) : ℤ) ∣
        ((2 ^ (W - 3) * ((k % 2 ^ (W - 3) + qb * (K % 2 ^ W % 2 ^ (W - 3))) / 2 ^ (W - 3) +
            qb * (K % 2 ^ W / 2 ^ (W - 3))) : ℕ) : ℤ) - (k : ℤ) + (sf_sigmaSite W K qb k : ℤ) -
          ((qb * K : ℕ) : ℤ)) := by
  obtain ⟨-, hb, hc⟩ := sf_A6_site_arith W K qb hW hqb
  have hle : 2 ^ (W - 3) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 0 < 2 ^ (W - 3) := by positivity
  refine ⟨?_, fun k hk k' hk' h => hb k (by omega) k' (by omega) h, fun k hk => hc k (by omega)⟩
  intro k hk
  unfold sf_sigmaSite
  have h1 : k % 2 ^ (W - 3) = k := Nat.mod_eq_of_lt hk
  have h2 : k - k % 2 ^ (W - 3) = 0 := by omega
  rw [h2, zero_add]
  exact Nat.mod_lt _ hP

end SFS
namespace SFS

theorem sfl_A2_transport (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    (W : ℕ) (g : Reg) (b : qs.Basis) (ops : List KG)
    (sigma : ℕ → ℕ) (phi : ℕ → ℚ) (T : ℚ)
    (ha : ∀ k < 2 ^ g.width,
      (sf_simK W ops (sf_bits (RegEncoding.writeNat g k b))).1 = sf_bits (RegEncoding.writeNat g (sigma k) b) ∧
      (sf_simK W ops (sf_bits (RegEncoding.writeNat g k b))).2 = phi k)
    (hb : ∀ k < 2 ^ g.width, sigma k < 2 ^ g.width)
    (hinj : ∀ k < 2 ^ g.width, ∀ k' < 2 ^ g.width, sigma k = sigma k' → k = k')
    (hc : ∀ k : ℕ, k < 2 ^ g.width →
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) *
          Complex.exp (Real.pi * Complex.I * ((phi k : ℚ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((T : ℚ) : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (sigma k : ℂ) / 2 ^ W)) :
    LowerGateClass.evalL (qs := qs) (lower W ops) (gradientLow qs W g b) =
      Complex.exp (2 * Real.pi * Complex.I * ((T : ℚ) : ℂ)) • gradientLow qs W g b := by
  set E := Complex.exp (2 * Real.pi * Complex.I * ((T : ℚ) : ℂ)) with hE
  set cf : ℕ → ℂ := fun k => ((Real.sqrt (2 ^ g.width))⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) : ℂ)
    with hcf
  have hterm : ∀ k ∈ Finset.range (2 ^ g.width),
      LowerGateClass.evalL (qs := qs) (lower W ops) (cf k • qs.ket (RegEncoding.writeNat g k b)) =
        E • (cf (sigma k) • qs.ket (RegEncoding.writeNat g (sigma k) b)) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    obtain ⟨b', hb', he⟩ := sf_A1_ket_law qs W ops (RegEncoding.writeNat g k b)
    have hbb : b' = RegEncoding.writeNat g (sigma k) b := by
      apply RegEncoding.basis_ext
      intro q
      rw [hb' q, (ha k hk').1]
      rfl
    rw [hbb, (ha k hk').2] at he
    rw [LowerGateClass.evalL_smul, he, smul_smul, smul_smul]
    congr 1
    have := hc k hk'
    simp only [hcf]
    calc (((Real.sqrt (2 ^ g.width))⁻¹ : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) *
          Complex.exp (Real.pi * Complex.I * ((phi k : ℚ) : ℂ))
        = (((Real.sqrt (2 ^ g.width))⁻¹ : ℝ) : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 2 ^ W) *
          Complex.exp (Real.pi * Complex.I * ((phi k : ℚ) : ℂ))) := by ring
      _ = _ := by rw [this]; ring
  have himg : (Finset.range (2 ^ g.width)).image sigma = Finset.range (2 ^ g.width) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (hb k (Finset.mem_range.1 hk))
    · rw [Finset.card_image_of_injOn]
      intro k hk k' hk' h
      exact hinj k (Finset.mem_range.1 hk) k' (Finset.mem_range.1 hk') h
  have hsum : ∑ k ∈ Finset.range (2 ^ g.width), cf (sigma k) • qs.ket (RegEncoding.writeNat g (sigma k) b) =
      gradientLow qs W g b := by
    have := Finset.sum_image (s := Finset.range (2 ^ g.width))
      (g := sigma) (f := fun k' => cf k' • qs.ket (RegEncoding.writeNat g k' b))
      (fun x hx y hy h => hinj x (Finset.mem_range.1 hx) y (Finset.mem_range.1 hy) h)
    rw [himg] at this
    exact this.symm
  calc LowerGateClass.evalL (qs := qs) (lower W ops) (gradientLow qs W g b)
      = ∑ k ∈ Finset.range (2 ^ g.width),
          LowerGateClass.evalL (qs := qs) (lower W ops) (cf k • qs.ket (RegEncoding.writeNat g k b)) :=
        sf_evalL_sum qs _ _ _
    _ = ∑ k ∈ Finset.range (2 ^ g.width), E • (cf (sigma k) • qs.ket (RegEncoding.writeNat g (sigma k) b)) :=
        Finset.sum_congr rfl hterm
    _ = E • ∑ k ∈ Finset.range (2 ^ g.width), cf (sigma k) • qs.ket (RegEncoding.writeNat g (sigma k) b) := by
        rw [Finset.smul_sum]
    _ = E • gradientLow qs W g b := by rw [hsum]

theorem sfl_siteKickLow (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    AF.Kick.SiteKickLowStmt qs := by
  intro W K q g car b hW hgw hqg hqc hdis hcar hclean
  have hL1 : 1 ≤ W - 3 := by omega
  have hgl : g.qubits.length = W - 3 := hgw
  have hcl : W - 3 ≤ car.qubits.length := hcar
  have hk2 : ∀ k < 2 ^ (W - 3), k < 2 ^ g.width := fun k hk => by rw [hgw]; exact hk
  have hkP : ∀ k, k < 2 ^ g.width → k < 2 ^ (W - 3) := fun k hk => by rw [hgw] at hk; exact hk
  have hgspec : ∀ i < W - 3, qAt g.qubits i ∈ g.qubits ∧ g.qubits.idxOf (qAt g.qubits i) = i :=
    fun i hi => sf_qAt_spec g.qubits g.nodup i (by omega)
  have hcspec : ∀ j, 1 ≤ j → j ≤ W - 3 → qAt car.qubits (j - 1) ∈ car.qubits ∧
      car.qubits.idxOf (qAt car.qubits (j - 1)) = j - 1 :=
    fun j hj1 hj2 => sf_qAt_spec car.qubits car.nodup (j - 1) (by omega)
  obtain ⟨qb, hqbdef⟩ : ∃ qb : ℕ, qb = if RegEncoding.bit q b then 1 else 0 := ⟨_, rfl⟩
  rw [← hqbdef]
  have hqb1 : qb ≤ 1 := by rw [hqbdef]; split <;> omega
  obtain ⟨hA6a, hA6b, hA6c⟩ := sfl_A6 W K qb hW hqb1
  have key : ∀ k < 2 ^ (W - 3),
      (sf_simK W (siteKickOps q K W (qAt g.qubits) (fun i => qAt car.qubits (i - 1)))
          (sf_bits (RegEncoding.writeNat g k b))).1 =
        sf_bits (RegEncoding.writeNat g (sf_sigmaSite W K qb k) b) ∧
      (sf_simK W (siteKickOps q K W (qAt g.qubits) (fun i => qAt car.qubits (i - 1)))
          (sf_bits (RegEncoding.writeNat g k b))).2 =
        ((2 * 2 ^ (W - 3) * ((k % 2 ^ (W - 3) + qb * (K % 2 ^ W % 2 ^ (W - 3))) / 2 ^ (W - 3) +
            qb * (K % 2 ^ W / 2 ^ (W - 3))) : ℕ) : ℚ) / 2 ^ W := by
    intro k hk
    have hsg : ∀ i < W - 3, sf_bits (RegEncoding.writeNat g k b) (qAt g.qubits i) = k.testBit i := by
      intro i hi
      show RegEncoding.bit _ _ = _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_left (hgspec i hi).1, (hgspec i hi).2]
    have hsq0 : sf_bits (RegEncoding.writeNat g k b) q = RegEncoding.bit q b := by
      show RegEncoding.bit _ _ = _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_right hqg]
    have hsq : (sf_bits (RegEncoding.writeNat g k b) q).toNat = qb := by
      rw [hsq0, hqbdef]; cases RegEncoding.bit q b <;> rfl
    have hsc : ∀ j, 1 ≤ j → j ≤ W - 3 →
        sf_bits (RegEncoding.writeNat g k b) (qAt car.qubits (j - 1)) = false := by
      intro j hj1 hj2
      show RegEncoding.bit _ _ = _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_right (fun hm => hdis hm (hcspec j hj1 hj2).1)]
      exact hclean _ (hcspec j hj1 hj2).1
    have hval : sf_val (W - 3) (fun i => sf_bits (RegEncoding.writeNat g k b) (qAt g.qubits i)) =
        k % 2 ^ (W - 3) := by
      rw [sf_val_congr (W - 3) (f' := fun i => k.testBit i) (fun i hi => hsg i hi), sf_val_testBit_self]
    obtain ⟨t, φ, hsim, ht1, ht2, hφ⟩ := sf_A5_site_action W K q (qAt g.qubits)
      (fun i => qAt car.qubits (i - 1)) (sf_bits (RegEncoding.writeNat g k b)) hW
      (fun i hi j hj h => by
        have a1 := (hgspec i hi).2
        have a2 := (hgspec j hj).2
        rw [h] at a1
        omega)
      (fun i j hi1 hi2 hj1 hj2 h => by
        have a1 := (hcspec i hi1 hi2).2
        have a2 := (hcspec j hj1 hj2).2
        have h' : qAt car.qubits (i - 1) = qAt car.qubits (j - 1) := h
        rw [h'] at a1
        omega)
      (fun i hi j hj1 hj2 h => by
        have h' : qAt g.qubits i = qAt car.qubits (j - 1) := h
        exact hdis (hgspec i hi).1 (by rw [h']; exact (hcspec j hj1 hj2).1))
      (fun i hi h => hqg (by rw [h]; exact (hgspec i hi).1))
      (fun j hj1 hj2 h => hqc (by
        have h' : q = qAt car.qubits (j - 1) := h
        rw [h']; exact (hcspec j hj1 hj2).1))
      (fun j hj1 hj2 => hsc j hj1 hj2)
    rw [hval, hsq] at hφ
    rw [hsim]
    refine ⟨?_, hφ⟩
    show t = _
    funext p
    show t p = RegEncoding.bit p (RegEncoding.writeNat g (sf_sigmaSite W K qb k) b)
    rw [sf_A2a_bit_writeNat g _ b (hk2 _ (hA6a k hk)) p]
    have hP : 0 < 2 ^ (W - 3) := by positivity
    have hr : (k % 2 ^ (W - 3) + qb * (K % 2 ^ W % 2 ^ (W - 3))) % 2 ^ (W - 3) < 2 ^ (W - 3) :=
      Nat.mod_lt _ hP
    have hσ : sf_sigmaSite W K qb k = 2 ^ (W - 3) * (k / 2 ^ (W - 3)) +
        (k % 2 ^ (W - 3) + qb * (K % 2 ^ W % 2 ^ (W - 3))) % 2 ^ (W - 3) := by
      have := Nat.div_add_mod k (2 ^ (W - 3))
      unfold sf_sigmaSite
      omega
    by_cases hp : p ∈ g.qubits
    · rw [ite_eq_left hp]
      have hidx : g.qubits.idxOf p < W - 3 := hgl ▸ List.idxOf_lt_length_iff.2 hp
      have hpg := sf_qAt_idxOf g.qubits p hp
      by_cases hlt : g.qubits.idxOf p < W - 3
      · have := ht1 _ hlt
        rw [hpg, hval, hsq] at this
        rw [this, hσ, Nat.testBit_two_pow_mul_add _ hr, ite_eq_left hlt]
      · rw [ht2 p (fun i hi h => by
            have := (hgspec i hi).2
            rw [← h] at this
            omega)]
        show RegEncoding.bit p _ = _
        rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_left hp, hσ,
          Nat.testBit_two_pow_mul_add _ hr, ite_eq_right hlt, Nat.testBit_div_two_pow]
        congr 1
        omega
    · rw [ite_eq_right hp]
      rw [ht2 p (fun i hi h => hp (by rw [h]; exact (hgspec i hi).1))]
      show RegEncoding.bit p _ = _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_right hp]
  have hT : ((((qb * K : ℕ) : ℚ) / 2 ^ W : ℚ) : ℂ) = ((K * qb : ℕ) : ℂ) / 2 ^ W := by
    push_cast; ring
  have main := sfl_A2_transport qs W g b
    (siteKickOps q K W (qAt g.qubits) (fun i => qAt car.qubits (i - 1)))
    (sf_sigmaSite W K qb)
    (fun k => ((2 * 2 ^ (W - 3) * ((k % 2 ^ (W - 3) + qb * (K % 2 ^ W % 2 ^ (W - 3))) / 2 ^ (W - 3) +
            qb * (K % 2 ^ W / 2 ^ (W - 3))) : ℕ) : ℚ) / 2 ^ W)
    (((qb * K : ℕ) : ℚ) / 2 ^ W) (fun k hk => key k (hkP k hk)) (fun k hk => hk2 _ (hA6a k (hkP k hk))) (fun k hk k' hk' h => hA6b k (hkP k hk) k' (hkP k' hk') h) ?_
  · rw [hT] at main
    rw [mul_div_assoc]
    exact main
  · intro k hk
    obtain ⟨m, hm⟩ := hA6c k (hkP k hk)
    generalize ((k % 2 ^ (W - 3) + qb * (K % 2 ^ W % 2 ^ (W - 3))) / 2 ^ (W - 3) +
      qb * (K % 2 ^ W / 2 ^ (W - 3))) = X at hm ⊢
    generalize sf_sigmaSite W K qb k = σ at hm ⊢
    have hmC := congrArg (Int.cast : ℤ → ℂ) hm
    push_cast at hmC
    have hD : (2 : ℂ) ^ W ≠ 0 := pow_ne_zero _ (by norm_num)
    have hDi : (2 : ℂ) ^ W * ((2 : ℂ) ^ W)⁻¹ = 1 := mul_inv_cancel₀ hD
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hrel : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / 2 ^ W +
        Real.pi * Complex.I * ((((2 * 2 ^ (W - 3) * X : ℕ) : ℚ) / 2 ^ W : ℚ) : ℂ) =
        (2 * Real.pi * Complex.I * ((((qb * K : ℕ) : ℚ) / 2 ^ W : ℚ) : ℂ) +
          -2 * Real.pi * Complex.I * (σ : ℂ) / 2 ^ W) +
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      linear_combination (2 * (Real.pi : ℂ) * Complex.I * ((2 : ℂ) ^ W)⁻¹) * hmC +
        (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * hDi
    rw [hrel, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end SFS
end Shor.AF11


open Shor Shor.AF Shor.AF.Kick

namespace Shor.AF11.SFS
theorem sfr_regOK_W2 (W : ℕ) (V g car : Reg) (hgw : g.width = W) (hcar : W - 2 ≤ car.width)
    (hVg : Disjoint V g) (hVc : Disjoint V car) (hgc : Disjoint g car) :
    sf_RegOK W V.qubits (qAt g.qubits) (fun i => qAt car.qubits (i - 1)) := by
  have hgl : g.qubits.length = W := hgw
  have hcl : W - 2 ≤ car.qubits.length := hcar
  have hgspec : ∀ i < W, qAt g.qubits i ∈ g.qubits ∧ g.qubits.idxOf (qAt g.qubits i) = i :=
    fun i hi => sf_qAt_spec g.qubits g.nodup i (by omega)
  have hcspec : ∀ j, 1 ≤ j → j ≤ W - 2 → qAt car.qubits (j - 1) ∈ car.qubits ∧
      car.qubits.idxOf (qAt car.qubits (j - 1)) = j - 1 :=
    fun j hj1 hj2 => sf_qAt_spec car.qubits car.nodup (j - 1) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi j hj h
    have a1 := (hgspec i hi).2
    have a2 := (hgspec j hj).2
    rw [h] at a1
    omega
  · intro i j hi1 hi2 hj1 hj2 h
    have a1 := (hcspec i hi1 hi2).2
    have a2 := (hcspec j hj1 hj2).2
    have h' : qAt car.qubits (i - 1) = qAt car.qubits (j - 1) := h
    rw [h'] at a1
    omega
  · intro i hi j hj1 hj2 h
    have h' : qAt g.qubits i = qAt car.qubits (j - 1) := h
    exact hgc (hgspec i hi).1 (by rw [h']; exact (hcspec j hj1 hj2).1)
  · intro p hp
    refine ⟨fun i hi h => hVg hp (by rw [h]; exact (hgspec i hi).1), fun j hj1 hj2 h => ?_⟩
    have h' : p = qAt car.qubits (j - 1) := h
    exact hVc hp (by rw [h']; exact (hcspec j hj1 hj2).1)

theorem sfr_regKick_W2 (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    AF.Kick.RegKickW2Stmt qs := by
  intro W G V signed K g car b hW hgw hV hVg hVc hgc hcar hclean
  have hgl : g.qubits.length = W := hgw
  have hcl : W - 2 ≤ car.qubits.length := hcar
  have hk2 : ∀ k < 2 ^ W, k < 2 ^ g.width := fun k hk => by rw [hgw]; exact hk
  have hgspec : ∀ i < W, qAt g.qubits i ∈ g.qubits ∧ g.qubits.idxOf (qAt g.qubits i) = i :=
    fun i hi => sf_qAt_spec g.qubits g.nodup i (by omega)
  have hcspec : ∀ j, 1 ≤ j → j ≤ W - 2 → qAt car.qubits (j - 1) ∈ car.qubits ∧
      car.qubits.idxOf (qAt car.qubits (j - 1)) = j - 1 :=
    fun j hj1 hj2 => sf_qAt_spec car.qubits car.nodup (j - 1) (by omega)
  have hok := sfr_regOK_W2 W V g car hgw hcar hVg hVc hgc
  obtain ⟨-, hrows⟩ := SFA.sf_A9_rows K W G
  rw [← sfr_vOf_bits V signed b]
  obtain ⟨v, hvdef⟩ : ∃ v, sf_vOf V signed (sf_bits b) = v := ⟨_, rfl⟩
  rw [hvdef]
  obtain ⟨tot, htot⟩ : ∃ tot : ℤ,
      ((rowsOfK K W G).map fun r => r.2 * sf_rowTerm v G r.1).sum = tot := ⟨_, rfl⟩
  have hreal : realisedTurns v (rowsOfK K W G) W G = ((tot % 2 ^ W : ℤ) : ℚ) / 2 ^ W := by
    rw [SF.sf_realised_eq, ← htot]
    rfl
  have key : ∀ k < 2 ^ W, ∃ (n : ℕ) (Pf : ℕ),
      (sf_simK W (regKickOps V.qubits signed (rowsOfK K W G) W G (qAt g.qubits)
          (fun i => qAt car.qubits (i - 1))) (sf_bits (RegEncoding.writeNat g k b))).1 =
        sf_bits (RegEncoding.writeNat g (sf_sigmaReg W (tot % 2 ^ W).toNat k) b) ∧
      (sf_simK W (regKickOps V.qubits signed (rowsOfK K W G) W G (qAt g.qubits)
          (fun i => qAt car.qubits (i - 1))) (sf_bits (RegEncoding.writeNat g k b))).2 = (n : ℚ) ∧
      Pf < 2 ^ (W - 1) ∧
      ((Pf : ℤ) + 2 ^ (W - 1) * n ≡ ((k % 2 ^ (W - 1) : ℕ) : ℤ) + tot [ZMOD 2 ^ W]) := by
    intro k hk
    have hsg : ∀ i < W, sf_bits (RegEncoding.writeNat g k b) (qAt g.qubits i) = k.testBit i := by
      intro i hi
      show RegEncoding.bit _ _ = _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_left (hgspec i hi).1, (hgspec i hi).2]
    have hsc : ∀ j, 1 ≤ j → j ≤ W - 2 →
        sf_bits (RegEncoding.writeNat g k b) (qAt car.qubits (j - 1)) = false := by
      intro j hj1 hj2
      show RegEncoding.bit _ _ = _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_right (fun hm => hgc hm (hcspec j hj1 hj2).1)]
      exact hclean _ (hcspec j hj1 hj2).1
    have hval : sf_val (W - 1) (fun i => sf_bits (RegEncoding.writeNat g k b) (qAt g.qubits i)) =
        k % 2 ^ (W - 1) := by
      rw [sf_val_congr (W - 1) (f' := fun i => k.testBit i) (fun i hi => hsg i (by omega)),
        sf_val_testBit_self]
    have hVk : ∀ q ∈ V.qubits, sf_bits (RegEncoding.writeNat g k b) q = sf_bits b q := by
      intro q hq
      show RegEncoding.bit _ _ = RegEncoding.bit _ _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_right (fun hm => hVg hq hm)]
    obtain ⟨t, n, hsim, hfr, hcg⟩ := sfr_rows_action W G hW V signed hV (qAt g.qubits)
      (fun i => qAt car.qubits (i - 1)) hok (rowsOfK K W G) hrows
      (sf_bits (RegEncoding.writeNat g k b)) hsc
    rw [sfr_vOf_congr V signed (sf_bits b) _ hVk, hvdef, htot, hval] at hcg
    have hsim' : sf_simK W (regKickOps V.qubits signed (rowsOfK K W G) W G (qAt g.qubits)
          (fun i => qAt car.qubits (i - 1))) (sf_bits (RegEncoding.writeNat g k b)) = (t, (n : ℚ)) :=
      hsim
    have hPf := sf_val_lt (W - 1) (fun i => t (qAt g.qubits i))
    obtain ⟨V', hV'⟩ : ∃ V', W = V' + 1 := ⟨W - 1, by omega⟩
    have hcg' : ((sf_val (W - 1) (fun i => t (qAt g.qubits i)) : ℕ) : ℤ) + 2 ^ (W - 1) * n ≡
        ((k % 2 ^ (W - 1) : ℕ) : ℤ) + tot [ZMOD 2 ^ W] := hcg
    have hPfeq : sf_val (W - 1) (fun i => t (qAt g.qubits i)) =
        (k % 2 ^ (W - 1) + (tot % 2 ^ W).toNat) % 2 ^ (W - 1) := by
      subst hV'
      simp only [Nat.add_sub_cancel] at hPf hcg' ⊢
      exact sfr_Pf_eq V' n k tot _ hPf hcg'
    refine ⟨n, sf_val (W - 1) (fun i => t (qAt g.qubits i)), ?_, by rw [hsim'], hPf, hcg'⟩
    rw [hsim']
    show t = _
    funext p
    show t p = RegEncoding.bit p (RegEncoding.writeNat g (sf_sigmaReg W (tot % 2 ^ W).toNat k) b)
    have hP : 0 < 2 ^ (W - 1) := by positivity
    have hr : (k % 2 ^ (W - 1) + (tot % 2 ^ W).toNat) % 2 ^ (W - 1) < 2 ^ (W - 1) :=
      Nat.mod_lt _ hP
    have hσ : sf_sigmaReg W (tot % 2 ^ W).toNat k = 2 ^ (W - 1) * (k / 2 ^ (W - 1)) +
        (k % 2 ^ (W - 1) + (tot % 2 ^ W).toNat) % 2 ^ (W - 1) := by
      unfold sf_sigmaReg
      omega
    have hσlt : sf_sigmaReg W (tot % 2 ^ W).toNat k < 2 ^ W :=
      (sfr_sigmaReg_bij W (tot % 2 ^ W).toNat (by omega)).1 k hk
    rw [sf_A2a_bit_writeNat g _ b (hk2 _ hσlt) p]
    by_cases hp : p ∈ g.qubits
    · rw [ite_eq_left hp]
      have hidx : g.qubits.idxOf p < W := hgl ▸ List.idxOf_lt_length_iff.2 hp
      have hpg := sf_qAt_idxOf g.qubits p hp
      by_cases hlt : g.qubits.idxOf p < W - 1
      · have := sf_val_testBit (W - 1) (fun i => t (qAt g.qubits i)) _ hlt
        rw [hpg] at this
        rw [← this, hPfeq, hσ, Nat.testBit_two_pow_mul_add _ hr, ite_eq_left hlt]
      · rw [hfr p (fun i hi h => by
            have := (hgspec i (by omega)).2
            rw [← h] at this
            omega)]
        show RegEncoding.bit p _ = _
        rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_left hp, hσ,
          Nat.testBit_two_pow_mul_add _ hr, ite_eq_right hlt, Nat.testBit_div_two_pow]
        congr 1
        omega
    · rw [ite_eq_right hp]
      rw [hfr p (fun i hi h => hp (by rw [h]; exact (hgspec i (by omega)).1))]
      show RegEncoding.bit p _ = _
      rw [sf_A2a_bit_writeNat g k b (hk2 k hk), ite_eq_right hp]
  have hbij := sfr_sigmaReg_bij W (tot % 2 ^ W).toNat (by omega)
  have main := sf_A2_transport qs W g hgw b
    (regKickOps V.qubits signed (rowsOfK K W G) W G (qAt g.qubits) (fun i => qAt car.qubits (i - 1)))
    (sf_sigmaReg W (tot % 2 ^ W).toNat)
    (fun k => (sf_simK W (regKickOps V.qubits signed (rowsOfK K W G) W G (qAt g.qubits)
          (fun i => qAt car.qubits (i - 1))) (sf_bits (RegEncoding.writeNat g k b))).2)
    (((tot % 2 ^ W : ℤ) : ℚ) / 2 ^ W)
    (fun k hk => by
      obtain ⟨n, Pf, h1, -, -, -⟩ := key k hk
      exact ⟨h1, rfl⟩)
    hbij.1 hbij.2 ?_
  · rw [hreal]
    exact main
  · intro k hk
    obtain ⟨n, Pf, -, h2, h3, h4⟩ := key k hk
    rw [h2]
    exact sfr_reg_phase W n (by omega) k hk tot Pf h3 h4

end Shor.AF11.SFS


open Shor Shor.AF Shor.AF.KickForm Shor.AF.Kick
namespace Shor.AF11
namespace SF

noncomputable def sfg_err (W : ℕ) (Gf : ℕ → Bool → ℕ) : KOp → ℚ
  | .kick _ _ => 2 * (1 / 2) / 2 ^ W
  | .kreg Q sg _ => 2 * unitsStar Q.length sg (Gf Q.length sg) / 2 ^ W
  | _ => 0

theorem sfg_op_err {σ : Type} (get : σ → ℕ → Bool) (fl : ℕ → σ → σ) (W : ℕ) (Gf : ℕ → Bool → ℕ) (s : σ) (o : KOp) :
    circDist
      (stepOn get fl (fun θ => 2 * roundTurn W (θ / 2))
        (fun Q sg coef v => 2 * realisedTurns v (rowsOfK (kConst (coef / 2) W (Gf Q.length sg)) W (Gf Q.length sg)) W (Gf Q.length sg)) (s, 0) o).2
      (stepOn get fl id (fun _ _ coef v => coef * (v : ℚ)) (s, 0) o).2 ≤ sfg_err W Gf o := by
  have hp : (0 : ℚ) ≤ 2 * (1 / 2) / 2 ^ W := by positivity
  cases o with
  | cnot c t => simp [stepOn, sfg_err, sf_circDist_self]
  | tof a c t => simp [stepOn, sfg_err, sf_circDist_self]
  | kick q θ =>
    simp only [stepOn, sfg_err]
    split_ifs
    · simp only [zero_add, id]
      exact sf_kick_step W θ
    · rw [sf_circDist_self]; exact hp
  | kreg Q sg coef =>
    rw [sf_stepOn_kreg, sf_stepOn_kreg]
    simp only [zero_add, sfg_err]
    exact sf_kreg_step W (Gf Q.length sg) _ Q sg coef
  | child θ X Z => simp [stepOn, sfg_err, sf_circDist_self]
  | cchild c θ X Z =>
    simp only [stepOn, sfg_err]
    split_ifs <;> simp [sf_circDist_self]

/-! ## C11: stream accumulation -/
theorem sfg_stream_aux {σ : Type} (get : σ → ℕ → Bool) (fl : ℕ → σ → σ) (W : ℕ) (Gf : ℕ → Bool → ℕ) (ops : List KOp) :
    ∀ (s : σ) (p1 p2 : ℚ),
    (ops.foldl (stepOn get fl (fun θ => 2 * roundTurn W (θ / 2))
        (fun Q sg coef v => 2 * realisedTurns v (rowsOfK (kConst (coef / 2) W (Gf Q.length sg)) W (Gf Q.length sg)) W (Gf Q.length sg))) (s, p2)).1 =
      (ops.foldl (stepOn get fl id (fun _ _ coef v => coef * (v : ℚ))) (s, p1)).1 ∧
    circDist
      (ops.foldl (stepOn get fl (fun θ => 2 * roundTurn W (θ / 2))
        (fun Q sg coef v => 2 * realisedTurns v (rowsOfK (kConst (coef / 2) W (Gf Q.length sg)) W (Gf Q.length sg)) W (Gf Q.length sg))) (s, p2)).2
      (ops.foldl (stepOn get fl id (fun _ _ coef v => coef * (v : ℚ))) (s, p1)).2 ≤
      circDist p2 p1 + 2 * (((ops.filter fun o => match o with | .kick _ _ => true | _ => false).length : ℚ) / 2 +
        (ops.filterMap fun o => match o with
          | .kreg Q sg _ => some (unitsStar Q.length sg (Gf Q.length sg)) | _ => none).sum) / 2 ^ W := by
  induction ops with
  | nil =>
    intro s p1 p2
    simp
  | cons o t ih =>
    intro s p1 p2
    rw [List.foldl_cons, List.foldl_cons]
    set R := stepOn get fl (fun θ => 2 * roundTurn W (θ / 2))
        (fun Q sg coef v => 2 * realisedTurns v (rowsOfK (kConst (coef / 2) W (Gf Q.length sg)) W (Gf Q.length sg)) W (Gf Q.length sg)) with hR
    set E := stepOn get fl id (fun _ _ coef v => coef * (v : ℚ)) with hE
    have hRs := sf_stepOn_shift get fl (fun θ => 2 * roundTurn W (θ / 2))
        (fun Q sg coef v => 2 * realisedTurns v (rowsOfK (kConst (coef / 2) W (Gf Q.length sg)) W (Gf Q.length sg)) W (Gf Q.length sg)) s p2 o
    have hEs := sf_stepOn_shift get fl id (fun _ _ coef v => coef * (v : ℚ)) s p1 o
    have hb := sf_stepOn_bits get fl (fun θ => 2 * roundTurn W (θ / 2))
        (id) (fun Q sg coef v => 2 * realisedTurns v (rowsOfK (kConst (coef / 2) W (Gf Q.length sg)) W (Gf Q.length sg)) W (Gf Q.length sg))
        (fun _ _ coef v => coef * (v : ℚ)) s 0 0 o
    have hoe := sfg_op_err get fl W Gf s o
    rw [← hR] at hRs
    rw [← hE] at hEs
    rw [hRs, hEs, ← hb]
    obtain ⟨ih1, ih2⟩ := ih (R (s, 0) o).1 (p1 + (E (s, 0) o).2) (p2 + (R (s, 0) o).2)
    refine ⟨ih1, ?_⟩
    have hc := sf_circDist_add p2 p1 (R (s, 0) o).2 (E (s, 0) o).2
    have hp : (0 : ℚ) < 2 ^ W := by positivity
    have key : sfg_err W Gf o + 2 * (((t.filter fun o => match o with | .kick _ _ => true | _ => false).length : ℚ) / 2 +
        (t.filterMap fun o => match o with
          | .kreg Q sg _ => some (unitsStar Q.length sg (Gf Q.length sg)) | _ => none).sum) / 2 ^ W =
        2 * ((((o :: t).filter fun o => match o with | .kick _ _ => true | _ => false).length : ℚ) / 2 +
        ((o :: t).filterMap fun o => match o with
          | .kreg Q sg _ => some (unitsStar Q.length sg (Gf Q.length sg)) | _ => none).sum) / 2 ^ W := by
      cases o <;> simp [sfg_err] <;> field_simp <;> ring
    linarith

theorem sfg_rounding : AF.KickForm.RoundingGStmt := by
  intro W Gf ops s
  have h := (sfg_stream_aux id flip W Gf ops s 0 0).2
  rw [sf_circDist_self, zero_add] at h
  exact h

end SF
end Shor.AF11


open Shor Shor.AF Shor.AF.KickForm Shor.AF.Kick
namespace Shor.AF11
namespace SFB

theorem sfc_evRun_blks (ctrl : Option ℕ) (Z : List ℕ) (sz : Bool) (g : ℕ → ℕ) (c : ℕ → ℚ) (s : ℕ → Bool) :
    ∀ l : List ℕ,
    sf_evRun ctrl (l.map fun i => Ev.blk (g i) [(Z, sz, c i)]) s =
      (s, (l.map fun i => sdCtrl ctrl s * ((if s (g i) then 1 else 0) * (c i * (sf_valZ Z sz s : ℚ)))).sum) := by
  intro l
  induction l with
  | nil => simp [sf_evRun]
  | cons i l ih =>
    simp only [List.map_cons, sf_evRun]
    have h : sf_evStep ctrl (Ev.blk (g i) [(Z, sz, c i)]) s =
        (s, sdCtrl ctrl s * ((if s (g i) then 1 else 0) * (c i * (sf_valZ Z sz s : ℚ)))) := by
      simp [sf_evStep]
    rw [h]
    dsimp only
    rw [ih]
    simp

theorem sfc_leaf_run (cfg : Cfg) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) (hXZ : Disjoint X Z)
    (hc : ∀ c, ctrl = some c → c ∉ X.qubits ∧ c ∉ Z.qubits ∧ c ≠ cfg.t)
    (ht1 : cfg.t ∉ X.qubits) (ht2 : cfg.t ∉ Z.qubits)
    (s : ℕ → Bool) (hs : s cfg.t = false) :
    KickForm.run (realise cfg ctrl (leafK a X Z sx sz)) s =
      (s, sdCtrl ctrl s * (a * ((List.range X.width).map fun i =>
          if s (qAt X.qubits i) then ((wts X.width sx).getD i 0 : ℚ) else 0).sum *
        (sf_valZ Z.qubits sz s : ℚ))) := by
  let evs : List Ev := (List.range X.width).map fun i =>
    Ev.blk (qAt X.qubits i) [(Z.qubits, sz, a * ((wts X.width sx).getD i 0 : ℚ))]
  have hsz : ∀ e ∈ evs, ∀ b regs, e = Ev.blk b regs → ∀ R ∈ regs, R.2.1 = sz ∧ R.1 = Z.qubits := by
    intro e he b regs he' R hR
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
    injection he' with h1 h2
    subst h2
    simp at hR
    subst hR
    exact ⟨rfl, rfl⟩
  have hev : sf_EvOK cfg ctrl Z.qubits evs := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    refine ⟨?_, ?_, ?_⟩
    · intro hb
      exact hXZ (sf_qAt_mem X.qubits i (List.mem_range.1 hi)) hb
    · intro R hR
      simp only [List.mem_singleton] at hR
      subst hR
      exact ⟨fun q hq => hq, Z.nodup⟩
    · intro c hcc
      obtain ⟨h1, h2, h3⟩ := hc c hcc
      refine ⟨h2, ?_, fun _ => ⟨ht2, ?_, h3⟩⟩
      · intro hh; exact h1 (hh ▸ sf_qAt_mem X.qubits i (List.mem_range.1 hi))
      · intro hh; exact ht1 (hh ▸ sf_qAt_mem X.qubits i (List.mem_range.1 hi))
  have hcons : sf_FlagCons evs {} := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he b regs he' R hR R' hR' _
      rw [(hsz e he b regs he' R hR).1, (hsz e he b regs he' R' hR').1]
    · intro e he e' he' b regs b' regs' h1 h2 R hR R' hR' _
      rw [(hsz e he b regs h1 R hR).1, (hsz e' he' b' regs' h2 R' hR').1]
    · intro e he b regs _ R hR d hd; simp at hd
    · intro d hd; simp at hd
  have hF := sf_segment_flush cfg ctrl Z.qubits evs hev hcons s (fun _ _ => hs)
  have hl : leafK a X Z sx sz = evs ++ [Ev.fl] := rfl
  rw [sf_realise_eq, hl, hF.1]
  have hb := sfc_evRun_blks ctrl Z.qubits sz (fun i => qAt X.qubits i)
    (fun i => a * ((wts X.width sx).getD i 0 : ℚ)) s (List.range X.width)
  change sf_evRun ctrl _ s = _ at hb
  rw [show sf_evRun ctrl evs s = _ from hb]
  refine Prod.ext rfl ?_
  dsimp only
  have := sf_leaf_sum X.qubits a (sf_valZ Z.qubits sz s : ℚ) (fun i => (wts X.width sx).getD i 0) s (List.range X.width)
  rw [← this, ← List.sum_map_mul_left]

theorem sfc_leafRun : AF.KickForm.LeafRunStmt := by
  intro cfg ctrl a X Z sx sz hXZ hc ht1 ht2 s hs
  rw [sfc_leaf_run cfg ctrl a X Z sx sz hXZ hc ht1 ht2 s hs]
  have hw : Z.width = Z.qubits.length := rfl
  have hv : (sf_valZ Z.qubits sz s : ℚ) = valOn Z sz s := by
    simp only [sf_valZ, hw, Int.cast_list_sum, List.map_map, Function.comp_def, valOn]
    congr 1
    apply List.map_congr_left
    intro i _
    split_ifs <;> simp
  have hx : ((List.range X.width).map fun i =>
      if s (qAt X.qubits i) then ((wts X.width sx).getD i 0 : ℚ) else 0).sum = valOn X sx s := rfl
  rw [hv, hx]
  cases ctrl <;> simp [sdCtrl, Option.all]

end SFB
end Shor.AF11

namespace Shor

theorem sf15_siteLow (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    AF.Kick.SiteKickLowStmt qs := AF11.SFS.sfl_siteKickLow qs

theorem sf15_regW2 (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    AF.Kick.RegKickW2Stmt qs := AF11.SFS.sfr_regKick_W2 qs

theorem sf15_roundG : AF.KickForm.RoundingGStmt := AF11.SF.sfg_rounding

theorem sf15_leafRun : AF.KickForm.LeafRunStmt := AF11.SFB.sfc_leafRun

end Shor

namespace Shor
namespace AF

/-- `thm:siteLow` (O-1). -/
theorem siteKick_gradientLow (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    Kick.SiteKickLowStmt qs := sf15_siteLow qs

/-- `thm:regW2` (O-2). -/
theorem regKick_gradientW2 (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    Kick.RegKickW2Stmt qs := sf15_regW2 qs

/-- `thm:roundG` (O-3). -/
theorem kick_roundingG : KickForm.RoundingGStmt := sf15_roundG

/-- `thm:leafRun` (O-7). -/
theorem leafKick_run : KickForm.LeafRunStmt := sf15_leafRun

end AF
end Shor
