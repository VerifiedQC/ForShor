import ForShor.ShorVerification.ElemGate.DesignParameters.Proofs.Uncompute
import ForShor.ShorVerification.ElemGate.DesignParameters.Proofs.Negate

/-!
# Gidney's adder adds

`gidneyRipple_implements`: on the basis states whose carry qubits are clean, Gidney's ripple acts as the Cuccaro
ripple, whose action `ripple_spec` gives; so it adds. Each position computes its carry with a Toffoli, passes it to
the rest of the ripple, then clears it with `uncomputeAnd`, whose precondition holds because the carry is the AND of
the two operand bits once the carry in is folded back out. `gidneySub_implements`: the subtractor complements the
target around the adder.
-/

namespace Shor

open RegEncoding ElemGate

/-- Subtraction through complements: `a - b = ~(~a + b)` modulo `N`. -/
theorem sub_eq_compl_add_compl {A B N : ℕ} (hA : A < N) (hB : B < N) :
    (A + (N - B)) % N = N - ((N - (A + 1) + B) % N + 1) := by
  by_cases h : B ≤ A
  · have h1 : (N - (A + 1) + B) % N = N - (A + 1) + B := Nat.mod_eq_of_lt (by omega)
    have h2 : (A + (N - B)) % N = A - B := by
      rw [show A + (N - B) = (A - B) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    omega
  · have h1 : (N - (A + 1) + B) % N = B - A - 1 := by
      rw [show N - (A + 1) + B = (B - A - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (A + (N - B)) % N = A + (N - B) := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    omega

section Bits

variable {Basis : Type*} [RegEncoding Basis]

/-- A basis state is determined by the value of a list of qubits and the bits outside it. -/
theorem eq_of_listVal (ts : List ℕ) {x y : Basis} (hout : ∀ q, q ∉ ts → bit q x = bit q y)
    (hv : listVal ts x = listVal ts y) : x = y := by
  apply basis_ext
  intro q
  by_cases hq : q ∈ ts
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have h := (testBit_listVal ts x i).symm.trans ((congrArg (·.testBit i) hv).trans (testBit_listVal ts y i))
    simpa [hi, List.getD_eq_getElem _ _ hi] using h
  · exact hout q hq

/-- The bits after the forward step. -/
theorem bit_gidneyFwd (c t s k : ℕ) (hct : c ≠ t) (hcs : c ≠ s) (hck : c ≠ k) (hts : t ≠ s) (htk : t ≠ k)
    (hsk : s ≠ k) (b : Basis) (q : ℕ) :
    bit q (basisMap (gidneyFwd c t s k) b) =
      if q = k then xor (xor (bit k b) (xor (bit t b) (bit c b) && xor (bit s b) (bit c b))) (bit c b)
      else if q = t then xor (bit t b) (bit c b)
      else if q = s then xor (bit s b) (bit c b)
      else bit q b := by
  show bit q (cnotBasis c k (toffoliBasis t s k (cnotBasis c s (cnotBasis c t b)))) = _
  simp only [bit_cnotBasis c k _ _ hck, bit_toffoliBasis t s k hts htk hsk, bit_cnotBasis c s _ _ hcs,
    bit_cnotBasis c t _ _ hct]
  split_ifs <;> simp_all

theorem classical_gidneyFwd (c t s k : ℕ) : (gidneyFwd c t s k).Classical := ⟨trivial, trivial, trivial, trivial⟩

end Bits

variable {qs : QSemantics} [RegEncoding qs.Basis] [ElemGateClass qs] [MeasureClass qs]

/-- Gidney's ripple acts as the Cuccaro ripple on the basis states whose carry qubits are clean. -/
theorem gidneyRipple_implements : ∀ (ts ss ks : List ℕ) (c : ℕ), ts.length = ss.length →
    ks.length + 1 = ts.length → ts.Nodup → ss.Nodup → ks.Nodup → (∀ q ∈ ts, q ∉ ss) → (∀ q ∈ ts, q ∉ ks) →
    (∀ q ∈ ss, q ∉ ks) → c ∉ ts → c ∉ ss → c ∉ ks →
    (gidneyRipple c ts ss ks).Implements qs (fun β => ∀ k ∈ ks, bit k β = false) (basisMap (ripple c ts ss))
  | [], _, ks, _, _, hk, _, _, _, _, _, _, _, _, _ => absurd hk (by simp)
  | [_], [], _, _, hl, _, _, _, _, _, _, _, _, _, _ => absurd hl (by simp)
  | [_], _ :: _ :: _, _, _, hl, _, _, _, _, _, _, _, _, _, _ => absurd hl (by simp)
  | _ :: _ :: _, [], _, _, hl, _, _, _, _, _, _, _, _, _, _ => absurd hl (by simp)
  | _ :: _ :: _, [_], _, _, hl, _, _, _, _, _, _, _, _, _, _ => absurd hl (by simp)
  | _ :: _ :: _, _ :: _ :: _, [], _, _, hk, _, _, _, _, _, _, _, _, _ => absurd hk (by simp)
  | [t], [s], ks, c, _, _, _, _, _, hdj, _, _, hct, hcs, _ => by
    have hts : t ≠ s := fun h => hdj t (by simp) (by simp [h])
    have hct' : c ≠ t := fun h => hct (by simp [h])
    have hcs' : c ≠ s := fun h => hcs (by simp [h])
    refine (implements_classical (E := .seq (.CNOT c t) (.CNOT s t)) ⟨trivial, trivial⟩ _).congr fun β _ => ?_
    obtain ⟨h₁, h₂⟩ := ripple_spec [t] [s] c rfl (List.nodup_singleton t) (List.nodup_singleton s) hdj hct hcs β
    have hmap : (ElemGate.seq (.CNOT c t) (.CNOT s t)).basisMap β = cnotBasis s t (cnotBasis c t β) := rfl
    refine eq_of_listVal [t] (fun q hq => ?_) ?_
    · have hqt : q ≠ t := by simpa using hq
      rw [h₁ q hq, hmap, bit_cnotBasis s t _ _ hts.symm, ite_eq_right hqt, bit_cnotBasis c t _ _ hct',
        ite_eq_right hqt]
    · rw [h₂, hmap]
      simp only [listVal, bit_cnotBasis s t _ _ hts.symm, bit_cnotBasis c t _ _ hct', ite_true,
        ite_eq_right (Ne.symm hts), List.length_singleton, pow_one]
      cases bit t β <;> cases bit s β <;> cases bit c β <;> rfl
  | t :: t' :: T, s :: s' :: S, k :: K, c, hlen, hk, hT, hS, hK, hTS, hTK, hSK, hcT, hcS, hcK => by
    -- distinctness
    have ht_T : t ∉ t' :: T := (List.nodup_cons.1 hT).1
    have hs_S : s ∉ s' :: S := (List.nodup_cons.1 hS).1
    have hk_K : k ∉ K := (List.nodup_cons.1 hK).1
    have hts : t ≠ s := fun h => hTS t (by simp) (by simp [h])
    have htk : t ≠ k := fun h => hTK t (by simp) (by simp [h])
    have hsk : s ≠ k := fun h => hSK s (by simp) (by simp [h])
    have hct : c ≠ t := fun h => hcT (by simp [h])
    have hcs : c ≠ s := fun h => hcS (by simp [h])
    have hck : c ≠ k := fun h => hcK (by simp [h])
    have ht_S : t ∉ s' :: S := fun h => hTS t (by simp) (by simp [h])
    have hs_T : s ∉ t' :: T := fun h => hTS s (by simp [h]) (by simp)
    have hk_T : k ∉ t' :: T := fun h => hTK k (by simp [h]) (by simp)
    have hk_S : k ∉ s' :: S := fun h => hSK k (by simp [h]) (by simp)
    have hc_T : c ∉ t' :: T := fun h => hcT (by simp [h])
    have hc_S : c ∉ s' :: S := fun h => hcS (by simp [h])
    have hTS' : ∀ q ∈ t' :: T, q ∉ s' :: S := fun q hq h => hTS q (by simp [hq]) (by simp [h])
    have hlen' : (t' :: T).length = (s' :: S).length := by simpa using hlen
    have hK_out : ∀ q ∈ K, q ≠ c ∧ q ≠ t ∧ q ≠ s ∧ q ≠ k := fun q hq =>
      ⟨fun h => hcK (by simp [← h, hq]), fun h => hTK t (by simp) (by simp [← h, hq]),
        fun h => hSK s (by simp) (by simp [← h, hq]), fun h => hk_K (h ▸ hq)⟩
    -- the pieces
    have hF := implements_classical (qs := qs) (classical_gidneyFwd c t s k)
      (fun β => ∀ q ∈ k :: K, bit q β = false)
    have hR := (gidneyRipple_implements (t' :: T) (s' :: S) K k hlen' (by simpa using hk) hT.of_cons hS.of_cons
      hK.of_cons hTS' (fun q hq h => hTK q (by simp [hq]) (by simp [h]))
      (fun q hq h => hSK q (by simp [hq]) (by simp [h])) hk_T hk_S hk_K).mono
      (S' := fun γ => (∀ q ∈ K, bit q γ = false) ∧ bit k γ = xor (bit t γ && bit s γ) (bit c γ)) fun _ h => h.1
    have h2 := implements_classical (qs := qs) (E := .CNOT c k) trivial
      (fun γ => bit k (cnotBasis c k γ) = (bit t (cnotBasis c k γ) && bit s (cnotBasis c k γ)))
    have h3 := uncomputeAnd_implements (qs := qs) (c := k) hts htk hsk
    have h4 := implements_classical (qs := qs) (E := .seq (.CNOT c s) (.CNOT s t)) ⟨trivial, trivial⟩
      (fun _ => True)
    have hfwd : ∀ (b : qs.Basis) (q : ℕ), _ := bit_gidneyFwd (Basis := qs.Basis) c t s k hct hcs hck hts htk hsk
    have hrip := fun γ : qs.Basis => ripple_spec (t' :: T) (s' :: S) k hlen' hT.of_cons hS.of_cons hTS' hk_T hk_S γ
    refine (hF.seq (hR.seq (h2.seq (h3.seq h4 fun _ _ => trivial) fun _ h => h) ?_) ?_).congr ?_
    · -- the carry, once the carry in is folded out, is the AND of the two operand bits
      intro γ hγ
      have hδ := (hrip γ).1
      show bit k (cnotBasis c k _) = (bit t (cnotBasis c k _) && bit s (cnotBasis c k _))
      rw [bit_cnotBasis c k _ _ hck, bit_cnotBasis c k _ _ hck, bit_cnotBasis c k _ _ hck, ite_eq_left rfl,
        ite_eq_right htk, ite_eq_right hsk, hδ k hk_T, hδ c hc_T, hδ t ht_T, hδ s hs_T, hγ.2]
      cases bit t γ && bit s γ <;> cases bit c γ <;> rfl
    · -- the forward step leaves the carries clean and the carry out in `k`
      intro β hβ
      refine ⟨fun q hq => ?_, ?_⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hK_out q hq
        show bit q (basisMap (gidneyFwd c t s k) β) = false
        rw [hfwd _ q, ite_eq_right h4, ite_eq_right h2, ite_eq_right h3]
        exact hβ q (by simp [hq])
      · show bit k (basisMap (gidneyFwd c t s k) β) = xor (bit t (basisMap (gidneyFwd c t s k) β) &&
          bit s (basisMap (gidneyFwd c t s k) β)) (bit c (basisMap (gidneyFwd c t s k) β))
        rw [hfwd _ k, hfwd _ t, hfwd _ s, hfwd _ c, ite_eq_left rfl, ite_eq_right htk, ite_eq_left rfl, ite_eq_right hsk, ite_eq_right hts.symm, ite_eq_left rfl,
          ite_eq_right hck, ite_eq_right hct, ite_eq_right hcs, hβ k (by simp)]
        simp
    · -- the composite is the Cuccaro ripple
      intro β hβ
      have hk0 : bit k β = false := hβ k (by simp)
      obtain ⟨o₁, o₂⟩ := ripple_spec (t :: t' :: T) (s :: s' :: S) c hlen hT hS hTS hcT hcS β
      set γ := basisMap (gidneyFwd c t s k) β with hγ
      set δ := basisMap (ripple k (t' :: T) (s' :: S)) γ with hδ
      obtain ⟨i₁, i₂⟩ := hrip γ
      -- bits of the intermediate states
      have hγq : ∀ q, q ≠ k → q ≠ t → q ≠ s → bit q γ = bit q β := fun q h1 h2 h3 => by
        rw [hγ, hfwd _ q, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
      have hγc : bit c γ = bit c β := hγq c hck hct hcs
      have hγt : bit t γ = xor (bit t β) (bit c β) := by rw [hγ, hfwd _ t, ite_eq_right htk, ite_eq_left rfl]
      have hγs : bit s γ = xor (bit s β) (bit c β) := by rw [hγ, hfwd _ s, ite_eq_right hsk, ite_eq_right hts.symm, ite_eq_left rfl]
      have hγk : bit k γ = xor (xor false (xor (bit t β) (bit c β) && xor (bit s β) (bit c β))) (bit c β) := by
        rw [hγ, hfwd _ k, ite_eq_left rfl, hk0]
      have hfinal : ∀ q, q ≠ t → bit q (cnotBasis s t (cnotBasis c s (writeNat (qubitReg k) 0 (cnotBasis c k δ)))) =
          if q = s then xor (bit s δ) (bit c δ) else if q = k then false else bit q δ := by
        intro q hqt
        rw [bit_cnotBasis s t _ _ hts.symm, ite_eq_right hqt, bit_cnotBasis c s _ _ hcs]
        by_cases hqs : q = s
        · subst hqs
          rw [ite_eq_left rfl, ite_eq_left rfl, bit_writeNat_qubitReg_of_ne hsk, bit_writeNat_qubitReg_of_ne hck.symm.symm,
            bit_cnotBasis c k _ _ hck, bit_cnotBasis c k _ _ hck, ite_eq_right hsk, ite_eq_right hck]
        · rw [ite_eq_right hqs, ite_eq_right hqs]
          by_cases hqk : q = k
          · subst hqk
            rw [ite_eq_left rfl, LowerGateClass.bit_writeNat_qubitReg_zero]
          · rw [ite_eq_right hqk, bit_writeNat_qubitReg_of_ne hqk, bit_cnotBasis c k _ _ hck, ite_eq_right hqk]
      show cnotBasis s t (cnotBasis c s (writeNat (qubitReg k) 0 (cnotBasis c k δ))) = _
      refine eq_of_listVal (t :: t' :: T) (fun q hq => ?_) ?_
      · have hqt : q ≠ t := fun h => hq (by simp [h])
        have hqT : q ∉ t' :: T := fun h => hq (by simp [h])
        rw [o₁ q hq, hfinal q hqt]
        by_cases hqs : q = s
        · subst hqs
          rw [ite_eq_left rfl, i₁ q hs_T, i₁ c hc_T, hγs, hγc]
          cases bit q β <;> cases bit c β <;> rfl
        · rw [ite_eq_right hqs]
          by_cases hqk : q = k
          · rw [ite_eq_left hqk, hqk, hk0]
          · rw [ite_eq_right hqk, i₁ q hqT]
            by_cases hqc : q = c
            · rw [hqc, hγc]
            · exact hγq q hqk hqt hqs
      · have hrest : listVal (t' :: T) (cnotBasis s t (cnotBasis c s (writeNat (qubitReg k) 0 (cnotBasis c k δ)))) =
            listVal (t' :: T) δ := listVal_congr _ fun q hq => by
          have hqt : q ≠ t := fun h => ht_T (h ▸ hq)
          have hqs : q ≠ s := fun h => hs_T (h ▸ hq)
          have hqk : q ≠ k := fun h => hk_T (h ▸ hq)
          rw [hfinal q hqt, ite_eq_right hqs, ite_eq_right hqk]
        have hbit_t : bit t (cnotBasis s t (cnotBasis c s (writeNat (qubitReg k) 0 (cnotBasis c k δ)))) =
            xor (xor (bit t β) (bit s β)) (bit c β) := by
          simp only [bit_cnotBasis s t _ _ hts.symm, bit_cnotBasis c s _ _ hcs, bit_cnotBasis c k _ _ hck,
            bit_writeNat_qubitReg_of_ne htk, bit_writeNat_qubitReg_of_ne hsk, bit_writeNat_qubitReg_of_ne hck,
            ↓reduceIte, ite_eq_right hts, ite_eq_right htk, ite_eq_right hsk, ite_eq_right hck]
          rw [i₁ t ht_T, i₁ s hs_T, i₁ c hc_T, hγt, hγs, hγc]
          cases bit t β <;> cases bit s β <;> cases bit c β <;> rfl
        have hT_eq : listVal (t' :: T) γ = listVal (t' :: T) β := listVal_congr _ fun q hq =>
          hγq q (fun h => hk_T (h ▸ hq)) (fun h => ht_T (h ▸ hq)) (fun h => hs_T (h ▸ hq))
        have hS_eq : listVal (s' :: S) γ = listVal (s' :: S) β := listVal_congr _ fun q hq =>
          hγq q (fun h => hk_S (h ▸ hq)) (fun h => ht_S (h ▸ hq)) (fun h => hs_S (h ▸ hq))
        have hsum : (bit t β).toNat + (bit s β).toNat + (bit c β).toNat =
            (xor (xor (bit t β) (bit s β)) (bit c β)).toNat +
              2 * (xor (xor false (xor (bit t β) (bit c β) && xor (bit s β) (bit c β))) (bit c β)).toNat := by
          cases bit t β <;> cases bit s β <;> cases bit c β <;> rfl
        have hx : (xor (xor (bit t β) (bit s β)) (bit c β)).toNat < 2 := Bool.toNat_lt _
        rw [o₂, listVal, hrest, i₂, hT_eq, hS_eq, hγk, hbit_t]
        show _ = ((bit t β).toNat + 2 * listVal (t' :: T) β + ((bit s β).toNat + 2 * listVal (s' :: S) β) +
          (bit c β).toNat) % 2 ^ ((t' :: T).length + 1)
        rw [pow_succ, Nat.mul_comm (2 ^ (t' :: T).length) 2, ← add_two_mul_mod hx (Nat.two_pow_pos _)]
        congr 1
        omega

/-- Gidney's adder adds, on clean scratch. -/
theorem gidneyAdd_implements (a b anc : Reg) (hab : Disjoint a b) (haa : Disjoint a anc) (hba : Disjoint b anc)
    (hw : regSize b = regSize a) (hanc : regSize anc = regSize a) :
    (gidneyAdd a b anc).Implements qs (fun β => toNat anc β = 0)
      (fun β => writeNat a ((toNat a β + toNat b β) % 2 ^ regSize a) β) := by
  unfold gidneyAdd
  split
  · rename_i c ks hq
    have hnd : (c :: ks).Nodup := hq ▸ anc.nodup
    have hc : c ∈ anc.qubits := by simp [hq]
    have hks : ∀ q ∈ ks, q ∈ anc.qubits := fun q h => by simp [hq, h]
    have hlen : ks.length + 1 = a.qubits.length := by
      have : anc.qubits.length = a.qubits.length := hanc
      rw [hq] at this; simpa using this
    let anc1 : Reg := ⟨[c], List.nodup_singleton c⟩
    have hsub1 : ∀ q ∈ anc1.qubits, q = c := fun q h => by simpa [anc1] using h
    refine ((gidneyRipple_implements a.qubits b.qubits ks c hw.symm hlen a.nodup b.nodup hnd.of_cons
      (fun q hq h => List.disjoint_left.1 hab hq h) (fun q hq h => List.disjoint_left.1 haa hq (hks q h))
      (fun q hq h => List.disjoint_left.1 hba hq (hks q h)) (fun h => List.disjoint_left.1 haa h hc)
      (fun h => List.disjoint_left.1 hba h hc) (List.nodup_cons.1 hnd).1).mono
      fun β h0 q hq => bit_of_toNat_zero_of_mem anc β h0 (hks q hq)).congr fun β h0 => ?_
    exact basisMap_cuccaroAdd a b anc1 β hab
      (List.disjoint_left.2 fun q hq h => List.disjoint_left.1 haa hq (hsub1 q h ▸ hc))
      (List.disjoint_left.2 fun q hq h => List.disjoint_left.1 hba hq (hsub1 q h ▸ hc)) hw rfl
      (toNat_eq_zero_of_bits anc1 β fun q h => hsub1 q h ▸ bit_of_toNat_zero_of_mem anc β h0 hc)
  · rename_i hq
    have ha0 : regSize a = 0 := by
      have : anc.qubits.length = a.qubits.length := hanc
      rw [hq] at this; exact this.symm
    refine (Prog.Implements.skip _).congr fun β _ => ?_
    exact eq_writeNat_of_bits a _ β β (by rw [ASize, ha0]; exact Nat.mod_lt _ (by norm_num))
      (fun i => absurd i.2 (by omega)) fun _ _ => rfl

/-- The subtractor subtracts, on clean scratch. -/
theorem gidneySub_implements (a b anc : Reg) (hab : Disjoint a b) (haa : Disjoint a anc) (hba : Disjoint b anc)
    (hw : regSize b = regSize a) (hanc : regSize anc = regSize a) :
    (gidneySub a b anc).Implements qs (fun β => toNat anc β = 0)
      (fun β => writeNat a ((toNat a β + (2 ^ regSize a - toNat b β)) % 2 ^ regSize a) β) := by
  have hX := fun S => implements_classical (qs := qs) (classical_xAll a.qubits) S
  have hXout : ∀ (β : qs.Basis) (q : ℕ), q ∉ a.qubits → bit q (basisMap (xAll a.qubits) β) = bit q β :=
    fun β q hq => by rw [bit_xAll a.qubits a.nodup, ite_eq_right hq]
  refine ((hX fun β => toNat anc β = 0).seq ((gidneyAdd_implements a b anc hab haa hba hw hanc).seq
    (hX fun _ => True) fun _ _ => trivial) fun β h0 => ?_).congr fun β _ => ?_
  · rw [PTP.toNat_congr anc fun q hq => hXout β q fun h => List.disjoint_left.1 haa h hq]
    exact h0
  · show basisMap (xAll a.qubits) (writeNat a ((toNat a (basisMap (xAll a.qubits) β) +
      toNat b (basisMap (xAll a.qubits) β)) % 2 ^ regSize a) (basisMap (xAll a.qubits) β)) = _
    have hA : toNat a β < 2 ^ regSize a := toNat_lt_ASize a β
    have hB : toNat b β < 2 ^ regSize a := by have := toNat_lt_ASize b β; rwa [ASize, hw] at this
    have hBX : toNat b (basisMap (xAll a.qubits) β) = toNat b β :=
      PTP.toNat_congr b fun q hq => hXout β q fun h => List.disjoint_left.1 hab h hq
    rw [toNat_xAll, hBX]
    obtain ⟨v, hv⟩ : ∃ v, v = (2 ^ a.width - (toNat a β + 1) + toNat b β) % 2 ^ regSize a := ⟨_, rfl⟩
    rw [← hv]
    have hv_lt : v < 2 ^ regSize a := by rw [hv]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hR : (toNat a β + (2 ^ regSize a - toNat b β)) % 2 ^ regSize a = 2 ^ regSize a - (v + 1) := by
      rw [hv]; exact sub_eq_compl_add_compl hA hB
    rw [hR]
    refine (eq_writeNat_of_bits a _ β _ (Nat.sub_lt (Nat.two_pow_pos _) (Nat.succ_pos _)) (fun i => ?_)
      fun q hq => ?_)
    · have hmem : a.get i ∈ a.qubits := List.get_mem a.qubits ⟨i.1, i.2⟩
      rw [bit_xAll a.qubits a.nodup, ite_eq_left hmem, bit_writeNat_of_lt a v _ hv_lt i,
        Nat.testBit_two_pow_sub_succ hv_lt]
      simp [i.2]
    · rw [hXout _ q hq, bit_writeNat_out _ _ _ _ hq, hXout β q hq]

end Shor
