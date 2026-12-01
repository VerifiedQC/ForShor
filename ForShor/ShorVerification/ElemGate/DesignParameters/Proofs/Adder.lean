import ForShor.ShorVerification.ElemGate.DesignParameters.Statement
import ForShor.ShorVerification.ElemGate.Compiler.Main

/-!
# The Cuccaro adder adds

`basisMap_cuccaroAdd`: on a basis state whose carry qubit is clear, the adder writes `(a + b) % 2 ^ width` to
`a` and changes nothing else. The proof is an induction along the ripple, on the value `listVal` of a list of
qubits read low bit first.
-/

namespace Shor

open RegEncoding ElemGate

variable {Basis : Type*} [RegEncoding Basis]

/-- The number a list of qubits holds, low bit first. -/
def listVal : List ℕ → Basis → ℕ
  | [], _ => 0
  | q :: l, b => (bit q b).toNat + 2 * listVal l b

theorem listVal_congr : ∀ (l : List ℕ) {b b' : Basis}, (∀ q ∈ l, bit q b = bit q b') → listVal l b = listVal l b'
  | [], _, _, _ => rfl
  | q :: l, b, b', h => by
    rw [listVal, listVal, h q (by simp), listVal_congr l fun p hp => h p (by simp [hp])]

theorem listVal_eq_zero : ∀ (l : List ℕ) (b : Basis), (∀ q ∈ l, bit q b = false) → listVal l b = 0
  | [], _, _ => rfl
  | q :: l, b, h => by
    rw [listVal, h q (by simp), listVal_eq_zero l b fun p hp => h p (by simp [hp])]; rfl

theorem testBit_listVal : ∀ (l : List ℕ) (b : Basis) (i : ℕ),
    (listVal l b).testBit i = if i < l.length then bit (l.getD i 0) b else false
  | [], _, i => by simp [listVal]
  | q :: l, b, 0 => by
    rw [listVal, Nat.testBit_zero]
    cases h : bit q b <;> simp [h, Nat.add_mul_mod_self_left]
  | q :: l, b, i + 1 => by
    have hdiv : ((bit q b).toNat + 2 * listVal l b) / 2 = listVal l b := by
      cases bit q b <;> simp; omega
    rw [listVal, Nat.testBit_add_one, hdiv, testBit_listVal l b i]
    simp

theorem listVal_lt (l : List ℕ) (b : Basis) : listVal l b < 2 ^ l.length := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_listVal, ite_eq_right (by omega)]

/-- A register reads the value of its qubits. -/
theorem toNat_eq_listVal (r : Reg) (b : Basis) : toNat r b = listVal r.qubits b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_listVal]
  by_cases hi : i < r.width
  · rw [ite_eq_left (show i < r.qubits.length from hi), bit_getD r b i hi]
  · rw [ite_eq_right (show ¬ i < r.qubits.length from hi)]
    exact Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le (toNat_lt_ASize r b) (Nat.pow_le_pow_right (by norm_num) (by simpa [regSize] using hi)))

theorem bit_toffoliBasis (c₁ c₂ t : ℕ) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (b : Basis) (r : ℕ) :
    bit r (toffoliBasis c₁ c₂ t b) = if r = t then xor (bit t b) (bit c₁ b && bit c₂ b) else bit r b := by
  by_cases hr : r = t
  · subst hr
    rw [LowerGateClass.bit_toffoliBasis_target_of_distinct c₁ c₂ r b h12 h1t h2t, ite_eq_left rfl]
    cases bit c₁ b <;> cases bit c₂ b <;> cases bit r b <;> rfl
  · rw [LowerGateClass.bit_toffoliBasis_of_ne_target c₁ c₂ t r b hr, ite_eq_right hr]

/-- The bits after a majority gate. -/
theorem bit_maj (c t s : ℕ) (hct : c ≠ t) (hcs : c ≠ s) (hts : t ≠ s) (b : Basis) (q : ℕ) :
    bit q (basisMap (maj c t s) b) =
      if q = s then xor (bit s b) (xor (bit c b) (bit s b) && xor (bit t b) (bit s b))
      else if q = c then xor (bit c b) (bit s b)
      else if q = t then xor (bit t b) (bit s b)
      else bit q b := by
  show bit q (toffoliBasis c t s (cnotBasis s c (cnotBasis s t b))) = _
  simp only [bit_toffoliBasis c t s hct hcs hts, bit_cnotBasis s c _ _ hcs.symm, bit_cnotBasis s t _ _ hts.symm]
  split_ifs <;> simp_all

/-- The bits after an unmajority-and-add gate. -/
theorem bit_uma (c t s : ℕ) (hct : c ≠ t) (hcs : c ≠ s) (hts : t ≠ s) (b : Basis) (q : ℕ) :
    bit q (basisMap (uma c t s) b) =
      if q = t then xor (bit t b) (xor (bit c b) (xor (bit s b) (bit c b && bit t b)))
      else if q = c then xor (bit c b) (xor (bit s b) (bit c b && bit t b))
      else if q = s then xor (bit s b) (bit c b && bit t b)
      else bit q b := by
  show bit q (cnotBasis c t (cnotBasis s c (toffoliBasis c t s b))) = _
  simp only [bit_toffoliBasis c t s hct hcs hts, bit_cnotBasis s c _ _ hcs.symm, bit_cnotBasis c t _ _ hct]
  split_ifs <;> simp_all

theorem add_two_mul_mod {x y m : ℕ} (hx : x < 2) (hm : 0 < m) : (x + 2 * y) % (2 * m) = x + 2 * (y % m) := by
  have hy := Nat.mod_lt y hm
  have h := Nat.div_add_mod y m
  rw [show x + 2 * y = (x + 2 * (y % m)) + (2 * m) * (y / m) by
    conv_lhs => rw [← h]
    ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- The ripple adds the source and the carry in to the target, and changes nothing else. -/
theorem ripple_spec : ∀ (ts ss : List ℕ) (c : ℕ), ts.length = ss.length → ts.Nodup → ss.Nodup →
    (∀ q ∈ ts, q ∉ ss) → c ∉ ts → c ∉ ss → ∀ b : Basis,
    (∀ q, q ∉ ts → bit q (basisMap (ripple c ts ss) b) = bit q b) ∧
    listVal ts (basisMap (ripple c ts ss) b) = (listVal ts b + listVal ss b + (bit c b).toNat) % 2 ^ ts.length
  | [], [], c, _, _, _, _, _, _, b => ⟨fun _ _ => rfl, by simp [listVal, Nat.mod_one]⟩
  | [], _ :: _, _, h, _, _, _, _, _, _ => absurd h (by simp)
  | _ :: _, [], _, h, _, _, _, _, _, _ => absurd h (by simp)
  | t :: ts, s :: ss, c, hlen, hts, hss, hdj, hct, hcs, b => by
    have ht_ts : t ∉ ts := (List.nodup_cons.1 hts).1
    have hs_ss : s ∉ ss := (List.nodup_cons.1 hss).1
    have hts' : t ≠ s := fun h => hdj t (by simp) (by simp [h])
    have ht_ss : t ∉ ss := fun h => hdj t (by simp) (by simp [h])
    have hs_ts : s ∉ ts := fun h => hdj s (by simp [h]) (by simp)
    have hct' : c ≠ t := fun h => hct (by simp [h])
    have hcs' : c ≠ s := fun h => hcs (by simp [h])
    have hc_ts : c ∉ ts := fun h => hct (by simp [h])
    have hc_ss : c ∉ ss := fun h => hcs (by simp [h])
    obtain ⟨ih₁, ih₂⟩ := ripple_spec ts ss s (by simpa using hlen) hts.of_cons hss.of_cons
      (fun q hq h => hdj q (by simp [hq]) (by simp [h])) hs_ts hs_ss (basisMap (maj c t s) b)
    have hmap : basisMap (ripple c (t :: ts) (s :: ss)) b =
        basisMap (uma c t s) (basisMap (ripple s ts ss) (basisMap (maj c t s) b)) := rfl
    have hmaj := bit_maj c t s hct' hcs' hts' b
    have huma := bit_uma c t s hct' hcs' hts' (basisMap (ripple s ts ss) (basisMap (maj c t s) b))
    have h2c := (ih₁ c hc_ts).trans (hmaj c)
    have h2t := (ih₁ t ht_ts).trans (hmaj t)
    have h2s := (ih₁ s hs_ts).trans (hmaj s)
    rw [ite_eq_right hcs', ite_eq_left rfl] at h2c
    rw [ite_eq_right hts', ite_eq_right hct'.symm, ite_eq_left rfl] at h2t
    rw [ite_eq_left rfl] at h2s
    refine ⟨fun q hq => ?_, ?_⟩
    · have hqt : q ≠ t := fun h => hq (by simp [h])
      have hq_ts : q ∉ ts := fun h => hq (by simp [h])
      rw [hmap, huma q, ite_eq_right hqt, h2c, h2t, h2s]
      by_cases hqc : q = c
      · rw [ite_eq_left hqc, hqc]
        cases bit c b <;> cases bit t b <;> cases bit s b <;> rfl
      · rw [ite_eq_right hqc]
        by_cases hqs : q = s
        · rw [ite_eq_left hqs, hqs]
          cases bit c b <;> cases bit t b <;> cases bit s b <;> rfl
        · rw [ite_eq_right hqs, ih₁ q hq_ts, hmaj q, ite_eq_right hqs, ite_eq_right hqc, ite_eq_right hqt]
    · have hne : ∀ q ∈ ts, q ≠ t ∧ q ≠ c ∧ q ≠ s := fun q hq =>
        ⟨fun h => ht_ts (h ▸ hq), fun h => hc_ts (h ▸ hq), fun h => hs_ts (h ▸ hq)⟩
      have hne' : ∀ q ∈ ss, q ≠ t ∧ q ≠ c ∧ q ≠ s := fun q hq =>
        ⟨fun h => ht_ss (h ▸ hq), fun h => hc_ss (h ▸ hq), fun h => hs_ss (h ▸ hq)⟩
      have hval_ts : listVal ts (basisMap (ripple c (t :: ts) (s :: ss)) b) =
          (listVal ts b + listVal ss b + (bit s (basisMap (maj c t s) b)).toNat) % 2 ^ ts.length := by
        rw [hmap, listVal_congr ts (b' := basisMap (ripple s ts ss) (basisMap (maj c t s) b)) fun q hq => by
            rw [huma q, ite_eq_right (hne q hq).1, ite_eq_right (hne q hq).2.1, ite_eq_right (hne q hq).2.2],
          ih₂,
          listVal_congr ts (b := basisMap (maj c t s) b) (b' := b) fun q hq => by
            rw [hmaj q, ite_eq_right (hne q hq).2.2, ite_eq_right (hne q hq).2.1, ite_eq_right (hne q hq).1],
          listVal_congr ss (b := basisMap (maj c t s) b) (b' := b) fun q hq => by
            rw [hmaj q, ite_eq_right (hne' q hq).2.2, ite_eq_right (hne' q hq).2.1, ite_eq_right (hne' q hq).1]]
      have hbit_t : bit t (basisMap (ripple c (t :: ts) (s :: ss)) b) =
          xor (xor (bit t b) (bit s b)) (bit c b) := by
        rw [hmap, huma t, ite_eq_left rfl, h2c, h2t, h2s]
        cases bit c b <;> cases bit t b <;> cases bit s b <;> rfl
      have hsum : (bit t b).toNat + (bit s b).toNat + (bit c b).toNat =
          (xor (xor (bit t b) (bit s b)) (bit c b)).toNat +
            2 * (xor (bit s b) (xor (bit c b) (bit s b) && xor (bit t b) (bit s b))).toNat := by
        cases bit c b <;> cases bit t b <;> cases bit s b <;> rfl
      have hx : (xor (xor (bit t b) (bit s b)) (bit c b)).toNat < 2 := Bool.toNat_lt _
      rw [listVal, hval_ts, hbit_t, hmaj s, ite_eq_left rfl]
      show _ = ((bit t b).toNat + 2 * listVal ts b + ((bit s b).toNat + 2 * listVal ss b) + (bit c b).toNat) %
        2 ^ (ts.length + 1)
      rw [pow_succ, Nat.mul_comm (2 ^ ts.length) 2, ← add_two_mul_mod hx (Nat.two_pow_pos _)]
      congr 1
      omega

theorem classical_ripple : ∀ (c : ℕ) (ts ss : List ℕ), (ripple c ts ss).Classical
  | _, [], _ => trivial
  | _, _ :: _, [] => trivial
  | _, _ :: ts, s :: ss => ⟨⟨trivial, trivial, trivial⟩, classical_ripple s ts ss, trivial, trivial, trivial⟩

theorem classical_cuccaroAdd (a b anc : Reg) : (cuccaroAdd a b anc).Classical := by
  unfold cuccaroAdd
  split
  · exact classical_ripple _ _ _
  · trivial

/-- The Cuccaro adder, on a basis state whose carry qubit is clear. -/
theorem basisMap_cuccaroAdd (a b anc : Reg) (β : Basis) (hab : Disjoint a b) (haa : Disjoint a anc)
    (hba : Disjoint b anc) (hw : regSize b = regSize a) (hanc : regSize anc = 1) (h0 : toNat anc β = 0) :
    basisMap (cuccaroAdd a b anc) β = writeNat a ((toNat a β + toNat b β) % 2 ^ regSize a) β := by
  obtain ⟨c, hc⟩ : ∃ c, anc.qubits = [c] := List.length_eq_one_iff.1 hanc
  have hcm : c ∈ anc.qubits := by simp [hc]
  have hmap : cuccaroAdd a b anc = ripple c a.qubits b.qubits := by simp only [cuccaroAdd, hc]
  obtain ⟨h₁, h₂⟩ := ripple_spec a.qubits b.qubits c hw.symm a.nodup b.nodup
    (fun q hq h => List.disjoint_left.1 hab hq h) (fun h => List.disjoint_left.1 haa h hcm)
    (fun h => List.disjoint_left.1 hba h hcm) β
  rw [bit_of_toNat_zero_of_mem anc β h0 hcm] at h₂
  rw [hmap]
  refine eq_writeNat_of_bits a _ β _ (Nat.mod_lt _ (Nat.two_pow_pos _)) (fun i => ?_) h₁
  rw [bit_eq_testBit_toNat, toNat_eq_listVal, h₂, toNat_eq_listVal a β, toNat_eq_listVal b β]
  rfl

end Shor
