import ForShor.Extensions.VE2.WinParts
import ForShor.Extensions.VE2.Proofs.U4Circuit

/- VE2l: use P7 on the actual rational label error. The analysis threshold ε
   stays real throughout; P21 is an input, not a conclusion of this file. -/

open Shor Shor.W1

namespace Shor.VE2.U4

/-- P7 and the exact comparison lemma at the same rational label error.
    No rationality assumption on the enclosing real threshold. -/
theorem u4Pred_eq_cmp_of_margin {N m g x β t : ℕ} {ε : ℝ}
    (hx1 : 1 ≤ x) (hx : x < N) (hβ : β < N)
    (hgood : |(N : ℝ) * t / 2 ^ m - β| ≤ ε)
    (hm : ε + ((qPlus N m g : ℝ) + qMinus N m g) / 2 ^ g < 1) :
    u4Pred N m g ((x + β) % N) t = decide ((x + β) % N * 2 ^ m < N * t) := by
  let δ : ℚ := |(N : ℚ) * t / 2 ^ m - β|
  have hd : (δ : ℝ) ≤ ε := by
    unfold δ
    push_cast
    exact hgood
  have hr : δ + ((qPlus N m g : ℚ) + qMinus N m g) / 2 ^ g < 1 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact lt_of_le_of_lt (add_le_add_left hd _) hm
  have hlt : δ < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hr
  have hδ : |(N : ℚ) * t / 2 ^ m - β| ≤ δ := le_rfl
  rw [Shor.VE2.Reference.ve_p7_main N m g x β t δ hx1 hx hβ (abs_nonneg _) hδ hr,
    cmp_eq_overflow hx1 hx hβ hδ hlt]

/-- A sufficient threshold independent of the work width. Includes the closed
    half-unit band and, in particular, the whole open `WinOK` band. -/
theorem margin_uniform {N g : ℕ} (hN : N ≤ 2 ^ 2048) (m : ℕ) (hg : 14 ≤ g)
    {ε : ℝ} (hε : ε < 1 - 1025 / 2 ^ 14) :
    ε + ((qPlus N m g : ℝ) + qMinus N m g) / 2 ^ g < 1 := by
  have hc : qPlus N m g + qMinus N m g ≤ 1025 :=
    le_trans (Budget.qPlus_add_qMinus_le N m g) (Budget.length_naf_le hN)
  have hcr : (qPlus N m g : ℝ) + qMinus N m g ≤ 1025 := by exact_mod_cast hc
  have hp : (2 : ℝ) ^ 14 ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hg
  have hdiv : ((qPlus N m g : ℝ) + qMinus N m g) / 2 ^ g ≤ 1025 / 2 ^ 14 :=
    (div_le_div_of_nonneg_right hcr (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hp)
  exact lt_of_le_of_lt (add_le_add_right hdiv ε) (lt_sub_iff_add_lt.mp hε)

end Shor.VE2.U4

namespace Shor.VE2.Setup

variable {η : ℝ} (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

/-- The ket law used at the swap. The `t = 0` branch includes x = 0. -/
theorem signedU4_goodK_of_margin {ε : ℝ}
    (hm : ε + ((U4.qPlus s.w.env.N (regSize s.w.env.work.active) s.g : ℝ) +
      U4.qMinus s.w.env.N (regSize s.w.env.work.active) s.g) / 2 ^ s.g < 1)
    (hu : U4.SignedU4Spec qs s.sU4 s.w.env.N (regSize s.w.env.work.active) s.g
      (s.w.env.data.grow 1) s.w.env.work s.w.flag (s.U4Clean qs))
    (b : qs.Basis) (hb : s.w.GoodK ε b) (hc : s.U4Clean qs b) :
    qs.eval s.sU4 (qs.ket b) = qs.eval s.w.G4 (qs.ket b) := by
  obtain ⟨hd, hw, hz, hs, x, β, hx, hβ, hdc, hpos, hgood⟩ := hb
  change qs.eval s.sU4 (qs.ket b) = qs.eval (cmpLtNW _ _ _ _ _ s.w.step4) (qs.ket b)
  rw [hu b hc, eval_cmp_lt_nw_ket _ _ _ _ _ s.w.step4 b hd hw hz hs]
  rcases hpos with hx1 | ht
  · rw [hdc, U4.u4Pred_eq_cmp_of_margin hx1 hx hβ hgood hm]
    by_cases h : (x + β) % s.w.env.N * 2 ^ regSize s.w.env.work.active <
        s.w.env.N * RegEncoding.toNat s.w.env.work.active b <;> simp [ASize, h]
  · rw [ht, U4.u4Pred_zero]
    simp

/-- Direct interface for both VE2 window statements, without a pad assumption. -/
theorem signedU4_goodK {ε : ℝ} (hε : Sharp.WinOK ε s.w.env.data.active s.w.env.work.active)
    (hu : U4.SignedU4Spec qs s.sU4 s.w.env.N (regSize s.w.env.work.active) s.g
      (s.w.env.data.grow 1) s.w.env.work s.w.flag (s.U4Clean qs))
    (hN : s.w.env.N ≤ 2 ^ 2048) (hg : 14 ≤ s.g)
    (b : qs.Basis) (hb : s.w.GoodK ε b) (hc : s.U4Clean qs b) :
    qs.eval s.sU4 (qs.ket b) = qs.eval s.w.G4 (qs.ket b) :=
  s.signedU4_goodK_of_margin qs (U4.margin_uniform hN _ hg (hε.2.1.trans (by norm_num))) hu b hb hc

open U4C

/- As in the VE-witness SwapInputs check: use P13's compute/uncompute view
   on dirty kets too. SignedU4Spec alone concerns only clean kets. -/
private theorem keepsSigned (u : s.U4Inst) : s.w.KeepsBlocks qs s.sU4 := by
  let work := s.w.env.work.active.qubits
  let dc := (s.w.env.data.grow 1).active.qubits
  let ops := computeOps s.w.env.N (regSize s.w.env.work.active) s.g work dc s.acc.qubits s.pad.qubits s.car.qubits
  have ha : u.n + s.g + 3 ≤ s.acc.qubits.length := u.acc_width
  have hp : s.pad.qubits.length = s.acc.qubits.length := u.pad_width
  have hf : s.w.flag ∉ sf_qubits ops := fun h => u.flag_out
    (sf_N5d _ _ _ work dc s.acc.qubits s.pad.qubits s.car.qubits (by omega) u.car_width _ h)
  have hc : s.acc.qubits.getD (s.acc.qubits.length - 1) 0 ≠ s.w.flag := by
    intro h
    have hm : s.acc.qubits.getD (s.acc.qubits.length - 1) 0 ∈ s.acc.qubits := sf_getD_mem _ (by omega)
    rw [h] at hm
    exact u.flag_out (by simp [hm])
  intro b
  obtain ⟨b', he, hv⟩ := sf_N4 qs ops _ _ hf hc b
  have hk (r : Reg) (h : s.w.flag ∉ r.qubits) : RegEncoding.toNat r b' = RegEncoding.toNat r b := by
    rw [sf_N8c, sf_N8c, hv, sf_N8e _ _ h]
  refine ⟨b', by rw [u.sU4_eq]; exact he, hk _ (fun h => s.w.A_not_own h (Or.inr (Or.inr (Or.inr rfl)))),
    hk _ s.w.flag_L, hk _ s.w.flag_anc, ?_⟩
  have eq (q : ℕ) (h : s.w.FreshQ q) : RegEncoding.bit q b' = RegEncoding.bit q b := by
    have hq : q ≠ s.w.flag := fun e => (s.w.freshQ_free h).1 (Or.inr (Or.inr (Or.inr (Or.inr e))))
    change sf_view b' q = sf_view b q
    rw [hv, Function.update_of_ne hq]
  exact ⟨fun h q hq => (eq q hq).symm.trans (h q hq), fun h q hq => (eq q hq).trans (h q hq)⟩

/-- A direct application of P21 to the actual signed circuit, on the VE2 span,
    at exactly the caller's ε. No assumptions about any phase site or QFT. -/
theorem signed_swap_uniform (u : s.U4Inst) (hswap : s.w.Step4SwapClaim qs)
    (hN : s.w.env.N ≤ 2 ^ 2048) (hg : 14 ≤ s.g) :
    ∀ ε : ℝ, Sharp.WinOK ε s.w.env.data.active s.w.env.work.active →
    ∀ ψ ∈ s.ValidSpan qs,
      ‖qs.eval (s.w.WG4 s.sU4) ψ - qs.eval s.w.idealWindow ψ‖ ≤
        Sharp.winErr ε s.w.env.data.active s.w.env.work.active * ‖ψ‖ := by
  intro ε hε ψ hψ
  have hu : U4.SignedU4Spec qs s.sU4 s.w.env.N (regSize s.w.env.work.active) s.g
      (s.w.env.data.grow 1) s.w.env.work s.w.flag (s.U4Clean qs) := by
    rw [u.sU4_eq]
    exact Shor.VE2.Reference.ve_p13_main qs _ u.n _ _ s.w.env.work.active (s.w.env.data.grow 1).active
      s.acc s.pad s.car _ u.N_lt rfl u.dc_width u.acc_width u.pad_width u.car_width u.nodup u.flag_out
  have hd := u.nodup
  rw [List.append_assoc _ _ s.pad.qubits, List.append_assoc _ _ s.car.qubits] at hd
  let R : Reg := ⟨s.acc.qubits ++ s.pad.qubits ++ s.car.qubits, (List.nodup_append.mp hd).2.1⟩
  have clean (b : qs.Basis) : RegEncoding.toNat R b = 0 ↔ s.U4Clean qs b := by
    have iff0 (r : Reg) : RegEncoding.toNat r b = 0 ↔ ∀ q ∈ r.qubits, RegEncoding.bit q b = false := by
      refine ⟨W1.Setup.bits_zero_of_toNat_zero r, fun h => ?_⟩
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      by_cases hi : i < r.width
      · rw [← Lookup.bit_qAt r b hi]; exact h _ (Lookup.qAt_mem _ hi)
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (RegEncoding.toNat_lt_ASize r b)
          (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)))
    simp only [Setup.U4Clean, iff0, R, List.mem_append]
    grind
  refine hswap ε hε R ?_ s.sU4 ?_ (s.keepsSigned qs u) ψ (Submodule.span_mono ?_ hψ)
  · intro q h
    obtain ⟨ho, ha, hc, _, _, hl⟩ := u.ws_out q h
    exact ⟨ho, ha, hl, hc⟩
  · intro b hb hr
    exact s.signedU4_goodK qs hε hu hN hg b hb ((clean b).mp hr)
  · rintro φ ⟨b, hb, he⟩
    exact ⟨b, ⟨hb.1, (clean b).mpr hb.2.2.2⟩, he⟩

end Shor.VE2.Setup

#print axioms Shor.VE2.U4.u4Pred_eq_cmp_of_margin
#print axioms Shor.VE2.U4.margin_uniform
#print axioms Shor.VE2.Setup.signedU4_goodK_of_margin
#print axioms Shor.VE2.Setup.signedU4_goodK
#print axioms Shor.VE2.Setup.signed_swap_uniform
