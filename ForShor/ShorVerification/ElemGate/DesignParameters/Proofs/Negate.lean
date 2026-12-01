import ForShor.ShorVerification.ElemGate.DesignParameters.Proofs.Ladder

/-!
# The borrowing negation negates

`addBit_spec`: `addBit E c ts ss` adds to `ts` the bit by which `E` flips the clean qubit `c`, and changes nothing
else, whatever the state of `ss`. `increment_spec`: `increment` adds one with a single clean qubit, the low half
taking one and the high half the carry out of the low half. `basisMap_borrowNegate`: on a basis state whose scratch
is clear, the negation writes `(2 ^ w - r) % 2 ^ w` to `r` and changes nothing else.
-/

namespace Shor

open RegEncoding ElemGate

variable {Basis : Type*} [RegEncoding Basis]

theorem classical_xAll (l : List ℕ) : (xAll l).Classical :=
  classical_seqList _ fun E hE => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hE
    trivial

/-- `xAll l` flips the qubits of `l` and no others. -/
theorem bit_xAll : ∀ (l : List ℕ), l.Nodup → ∀ (b : Basis) (q : ℕ),
    bit q (basisMap (xAll l) b) = if q ∈ l then !bit q b else bit q b
  | [], _, b, q => by simp [xAll, seqList, basisMap]
  | p :: l, hl, b, q => by
    have hp : p ∉ l := (List.nodup_cons.1 hl).1
    have hmap : basisMap (xAll (p :: l)) b = basisMap (xAll l) (basisMap (.X p) b) := rfl
    rw [hmap, bit_xAll l hl.of_cons, bit_basisMap_X]
    by_cases hqp : q = p
    · subst hqp; simp [hp]
    · by_cases hq : q ∈ l <;> simp [hqp, hq]

/-- A complemented register reads `2 ^ w - 1 - u`. -/
theorem toNat_xAll (r : Reg) (b : Basis) :
    toNat r (basisMap (xAll r.qubits) b) = 2 ^ r.width - (toNat r b + 1) := by
  have hu : toNat r b < 2 ^ r.width := toNat_lt_ASize r b
  have hv : toNat r (basisMap (xAll r.qubits) b) < 2 ^ r.width := toNat_lt_ASize r _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_succ hu]
  by_cases hi : i < r.width
  · rw [← bit_getD r _ i hi, bit_xAll r.qubits r.nodup,
      ite_eq_left (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _), bit_getD r b i hi]
    simp [hi]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hi]

/-- A complemented list of qubits reads `2 ^ n - 1 - u`. -/
theorem listVal_xAll (l : List ℕ) (hl : l.Nodup) (b : Basis) :
    listVal l (basisMap (xAll l) b) = 2 ^ l.length - (listVal l b + 1) := by
  have h := toNat_xAll ⟨l, hl⟩ b
  rwa [toNat_eq_listVal, toNat_eq_listVal] at h

theorem listVal_append : ∀ (l₁ l₂ : List ℕ) (b : Basis),
    listVal (l₁ ++ l₂) b = listVal l₁ b + 2 ^ l₁.length * listVal l₂ b
  | [], l₂, b => by simp [listVal]
  | q :: l₁, l₂, b => by
    rw [List.cons_append, listVal, listVal, listVal_append l₁ l₂ b, List.length_cons, pow_succ]
    ring

/-- The qubits of `l` are all set exactly when `l` reads `2 ^ n - 1`. -/
theorem andBits_iff : ∀ (l : List ℕ) (b : Basis), andBits l b = true ↔ listVal l b + 1 = 2 ^ l.length
  | [], b => by simp [andBits_nil, listVal]
  | q :: l, b => by
    have ih := andBits_iff l b
    have hlt := listVal_lt l b
    rw [andBits_cons, Bool.and_eq_true, ih, listVal, List.length_cons, pow_succ]
    generalize 2 ^ l.length = M at *
    cases bit q b <;> simp <;> omega

/-- Subtracting by complementing, adding and complementing: `~(~T + S) = T - S`. -/
theorem complement_add_complement {M T S : ℕ} (hT : T < M) (hS : S < M) :
    M - ((M - (T + 1) + S) % M + 1) = (T + (M - S)) % M := by
  by_cases h : S ≤ T
  · rw [Nat.mod_eq_of_lt (by omega : M - (T + 1) + S < M),
      show T + (M - S) = (T - S) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : T - S < M)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : M - (T + 1) + S ≥ M),
      Nat.mod_eq_of_lt (by omega : M - (T + 1) + S - M < M), Nat.mod_eq_of_lt (by omega : T + (M - S) < M)]
    omega

theorem classical_addBit (E : ElemGate) (hE : E.Classical) (c : ℕ) (ts ss : List ℕ) :
    (addBit E c ts ss).Classical :=
  ⟨classical_xAll _, classical_ripple _ _ _, classical_xAll _, hE, classical_ripple _ _ _, hE⟩

/-- `addBit E c ts ss` adds to `ts` the bit `f` by which `E` flips the clean qubit `c`, for `E` that changes no other
qubit and `f` that reads no qubit of `ts` or `c`, and changes nothing outside `ts`, whatever the state of `ss`. -/
theorem addBit_spec (E : ElemGate) (f : Basis → Bool) (c : ℕ) (ts ss : List ℕ) (hlen : ts.length = ss.length)
    (hts : ts.Nodup) (hss : ss.Nodup) (hdj : ∀ q ∈ ts, q ∉ ss) (hct : c ∉ ts) (hcs : c ∉ ss)
    (hE : ∀ (b : Basis) (q : ℕ), bit q (basisMap E b) = if q = c then xor (bit c b) (f b) else bit q b)
    (hf : ∀ b b' : Basis, (∀ q, q ∉ ts → q ≠ c → bit q b = bit q b') → f b = f b')
    (b : Basis) (hc : bit c b = false) :
    (∀ q, q ∉ ts → bit q (basisMap (addBit E c ts ss) b) = bit q b) ∧
    listVal ts (basisMap (addBit E c ts ss) b) = (listVal ts b + (f b).toNat) % 2 ^ ts.length := by
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : Basis, b₁ = basisMap (xAll ts) b := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b₂ : Basis, b₂ = basisMap (ripple c ts ss) b₁ := ⟨_, rfl⟩
  obtain ⟨b₃, hb₃⟩ : ∃ b₃ : Basis, b₃ = basisMap (xAll ts) b₂ := ⟨_, rfl⟩
  obtain ⟨b₄, hb₄⟩ : ∃ b₄ : Basis, b₄ = basisMap E b₃ := ⟨_, rfl⟩
  obtain ⟨b₅, hb₅⟩ : ∃ b₅ : Basis, b₅ = basisMap (ripple c ts ss) b₄ := ⟨_, rfl⟩
  have hmap : basisMap (addBit E c ts ss) b = basisMap E b₅ := by rw [hb₅, hb₄, hb₃, hb₂, hb₁]; rfl
  have hR₁ := ripple_spec ts ss c hlen hts hss hdj hct hcs b₁
  have hR₂ := ripple_spec ts ss c hlen hts hss hdj hct hcs b₄
  have h₁ : ∀ q, q ∉ ts → bit q b₁ = bit q b := fun q hq => by rw [hb₁, bit_xAll ts hts, ite_eq_right hq]
  have h₂ : ∀ q, q ∉ ts → bit q b₂ = bit q b₁ := fun q hq => by rw [hb₂]; exact hR₁.1 q hq
  have h₃ : ∀ q, q ∉ ts → bit q b₃ = bit q b := fun q hq => by
    rw [hb₃, bit_xAll ts hts, ite_eq_right hq, h₂ q hq, h₁ q hq]
  have h₄ : ∀ q, bit q b₄ = if q = c then xor (bit c b₃) (f b₃) else bit q b₃ := fun q => by rw [hb₄, hE]
  have h₅ : ∀ q, q ∉ ts → bit q b₅ = bit q b₄ := fun q hq => by rw [hb₅]; exact hR₂.1 q hq
  have hf₃ : f b₃ = f b := hf b₃ b fun q hq _ => h₃ q hq
  have hf₅ : f b₅ = f b₃ := hf b₅ b₃ fun q hq hqc => by rw [h₅ q hq, h₄ q, ite_eq_right hqc]
  have hc₃ : bit c b₃ = false := by rw [h₃ c hct, hc]
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [hmap, hE]
    by_cases hqc : q = c
    · rw [ite_eq_left hqc, hqc, h₅ c hct, h₄ c, ite_eq_left rfl, hc₃, hf₅, hc]
      simp
    · rw [ite_eq_right hqc, h₅ q hq, h₄ q, ite_eq_right hqc, h₃ q hq]
  · have hS : listVal ss b < 2 ^ ts.length := hlen ▸ listVal_lt ss b
    have hss₁ : listVal ss b₁ = listVal ss b := listVal_congr ss fun q hq => h₁ q fun h => hdj q h hq
    have hc₁ : bit c b₁ = false := by rw [h₁ c hct, hc]
    have hv₃ : listVal ts b₃ = (listVal ts b + (2 ^ ts.length - listVal ss b)) % 2 ^ ts.length := by
      rw [hb₃, listVal_xAll ts hts, hb₂, hR₁.2, hc₁, hb₁, listVal_xAll ts hts, ← hb₁, hss₁]
      exact complement_add_complement (listVal_lt ts b) hS
    have hv₄ : listVal ts b₄ = listVal ts b₃ :=
      listVal_congr ts fun q hq => by rw [h₄ q, ite_eq_right fun (h : q = c) => hct (h ▸ hq)]
    have hss₄ : listVal ss b₄ = listVal ss b := listVal_congr ss fun q hq => by
      rw [h₄ q, ite_eq_right fun (h : q = c) => hcs (h ▸ hq), h₃ q fun h => hdj q h hq]
    have hc₄ : bit c b₄ = f b := by rw [h₄ c, ite_eq_left rfl, hc₃, hf₃, Bool.false_xor]
    rw [hmap, listVal_congr ts (b' := b₅) fun q hq => by rw [hE, ite_eq_right fun (h : q = c) => hct (h ▸ hq)], hb₅,
      hR₂.2, hv₄, hss₄, hc₄, hv₃, Nat.add_assoc, Nat.mod_add_mod,
      show listVal ts b + (2 ^ ts.length - listVal ss b) + (listVal ss b + (f b).toNat) =
        listVal ts b + (f b).toNat + 2 ^ ts.length by omega, Nat.add_mod_right]

/-- Adding one to a number split at `2 ^ ℓ`: the low part takes one, and the high part the carry out of the low part,
which is set exactly when the low part is all ones. -/
theorem add_one_halves {ℓ h L₀ H₀ : ℕ} (a : Bool) (hL : L₀ < 2 ^ ℓ) (hH : H₀ < 2 ^ h)
    (ha : a = true ↔ L₀ + 1 = 2 ^ ℓ) :
    (L₀ + 1) % 2 ^ ℓ + 2 ^ ℓ * ((H₀ + a.toNat) % 2 ^ h) = (L₀ + 2 ^ ℓ * H₀ + 1) % 2 ^ (ℓ + h) := by
  rw [pow_add]
  cases a
  · have hne : L₀ + 1 ≠ 2 ^ ℓ := fun h' => absurd (ha.2 h') (by simp)
    have hle : 2 ^ ℓ * H₀ + 2 ^ ℓ ≤ 2 ^ ℓ * 2 ^ h := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hH
    simp only [Bool.toNat_false, add_zero]
    rw [Nat.mod_eq_of_lt hH, Nat.mod_eq_of_lt (by omega : L₀ + 1 < 2 ^ ℓ)]
    generalize 2 ^ ℓ * H₀ = X at *
    generalize 2 ^ ℓ * 2 ^ h = Y at *
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have heq : L₀ + 1 = 2 ^ ℓ := ha.1 rfl
    rw [Bool.toNat_true, heq, Nat.mod_self, Nat.zero_add,
      show L₀ + 2 ^ ℓ * H₀ + 1 = 2 ^ ℓ * (H₀ + 1) by rw [Nat.mul_add, ← heq]; ring, Nat.mul_mod_mul_left]

theorem classical_increment (ts : List ℕ) (c : ℕ) (pad : List ℕ) : (increment ts c pad).Classical := by
  unfold increment
  exact ⟨classical_addBit _ (classical_mcx _ _ _) _ _ _, classical_addBit (.X c) trivial _ _ _⟩

/-- `increment ts c pad` adds one to `ts` and changes nothing else, on a state whose `c` is clear and whatever the
state of `pad`. -/
theorem increment_spec (ts : List ℕ) (c : ℕ) (pad : List ℕ) (hts : ts.Nodup) (hct : c ∉ ts) (hpad : pad.Nodup)
    (hcp : c ∉ pad) (htp : ∀ q ∈ ts, q ∉ pad) (hlen : ts.length % 2 ≤ pad.length) (b : Basis)
    (hc : bit c b = false) :
    (∀ q, q ∉ ts → bit q (basisMap (increment ts c pad) b) = bit q b) ∧
    listVal ts (basisMap (increment ts c pad) b) = (listVal ts b + 1) % 2 ^ ts.length := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = ts.length / 2 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ts.take ℓ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ts.drop ℓ := ⟨_, rfl⟩
  have hLlen : L.length = ℓ := by rw [hL, List.length_take]; omega
  have hHlen : H.length = ts.length - ℓ := by rw [hH, List.length_drop]
  have hLH : L ++ H = ts := by rw [hL, hH, List.take_append_drop]
  have hLsub : ∀ q ∈ L, q ∈ ts := fun q h => List.mem_of_mem_take (hL ▸ h)
  have hHsub : ∀ q ∈ H, q ∈ ts := fun q h => List.mem_of_mem_drop (hH ▸ h)
  have hLnd : L.Nodup := hL ▸ hts.sublist (List.take_sublist _ _)
  have hHnd : H.Nodup := hH ▸ hts.sublist (List.drop_sublist _ _)
  have hLHd : ∀ q ∈ L, q ∉ H := fun q h h' =>
    List.disjoint_left.1 (List.disjoint_take_drop hts (le_refl ℓ)) (hL ▸ h) (hH ▸ h')
  obtain ⟨S, hS⟩ : ∃ S, S = (L ++ pad).take H.length := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = H.take L.length := ⟨_, rfl⟩
  have hSlen : H.length = S.length := by
    rw [hS, List.length_take, List.length_append]; omega
  have hGlen : L.length = G.length := by rw [hG, List.length_take]; omega
  have hSsub : ∀ q ∈ S, q ∈ L ∨ q ∈ pad := fun q h => List.mem_append.1 (List.mem_of_mem_take (hS ▸ h))
  have hGsub : ∀ q ∈ G, q ∈ H := fun q h => List.mem_of_mem_take (hG ▸ h)
  have hSnd : S.Nodup := hS ▸ (List.nodup_append.2 ⟨hLnd, hpad, fun q h p hp e =>
    htp q (hLsub q h) (e ▸ hp)⟩).sublist (List.take_sublist _ _)
  have hGnd : G.Nodup := hG ▸ hHnd.sublist (List.take_sublist _ _)
  have hHS : ∀ q ∈ H, q ∉ S := fun q h h' => by
    rcases hSsub q h' with h' | h'
    · exact hLHd q h' h
    · exact htp q (hHsub q h) h'
  have hLG : ∀ q ∈ L, q ∉ G := fun q h h' => hLHd q h (hGsub q h')
  have hcL : c ∉ L := fun h => hct (hLsub c h)
  have hcH : c ∉ H := fun h => hct (hHsub c h)
  have hcS : c ∉ S := fun h => by
    rcases hSsub c h with h | h
    · exact hcL h
    · exact hcp h
  have hcG : c ∉ G := fun h => hcH (hGsub c h)
  -- the high half takes the carry out of the low half, then the low half takes one
  have hA := addBit_spec (mcx L H c) (andBits L) c H S hSlen hHnd hSnd hHS hcH hcS
    (fun b q => bit_mcx L H c hLnd hcL hHnd hcH hLHd (by omega) b q)
    (fun b b' h => andBits_congr L fun q hq => h q (hLHd q hq) fun e => hcL (e ▸ hq)) b hc
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : Basis, b₁ = basisMap (addBit (mcx L H c) c H S) b := ⟨_, rfl⟩
  rw [← hb₁] at hA
  have hc₁ : bit c b₁ = false := by rw [hA.1 c hcH, hc]
  have hB := addBit_spec (.X c) (fun _ => true) c L G hGlen hLnd hGnd hLG hcL hcG
    (fun b q => by rw [bit_basisMap_X]; split_ifs <;> simp) (fun _ _ _ => rfl) b₁ hc₁
  have hmap : basisMap (increment ts c pad) b = basisMap (addBit (.X c) c L G) b₁ := by
    rw [hb₁, hS, hG, hL, hH, hℓ]; rfl
  rw [hmap]
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [hB.1 q fun h => hq (hLsub q h), hA.1 q fun h => hq (hHsub q h)]
  · have hHval : listVal H (basisMap (addBit (.X c) c L G) b₁) = listVal H b₁ :=
      listVal_congr H fun q hq => hB.1 q fun h => hLHd q h hq
    have hLval : listVal L b₁ = listVal L b := listVal_congr L fun q hq => hA.1 q (hLHd q hq)
    have hL₀ : listVal L b < 2 ^ ℓ := by rw [← hLlen]; exact listVal_lt L b
    have hH₀ : listVal H b < 2 ^ (ts.length - ℓ) := by rw [← hHlen]; exact listVal_lt H b
    have hiff : andBits L b = true ↔ listVal L b + 1 = 2 ^ ℓ := by rw [← hLlen]; exact andBits_iff L b
    rw [← hLH, listVal_append, listVal_append, hB.2, hHval, hA.2, hLval, List.length_append, hLlen, hHlen,
      Bool.toNat_true]
    exact add_one_halves (andBits L b) hL₀ hH₀ hiff

theorem classical_borrowNegate (r anc : Reg) : (borrowNegate r anc).Classical := by
  unfold borrowNegate
  split
  · exact ⟨classical_xAll _, classical_increment _ _ _⟩
  · trivial

/-- The borrowing negation, on a basis state whose scratch is clear. -/
theorem basisMap_borrowNegate (r anc : Reg) (β : Basis) (hd : Disjoint r anc)
    (hw : regSize anc = regSize r % 2 + 1) (h0 : toNat anc β = 0) :
    basisMap (borrowNegate r anc) β = writeNat r ((2 ^ regSize r - toNat r β) % 2 ^ regSize r) β := by
  obtain ⟨c, pad, hcp⟩ : ∃ c pad, anc.qubits = c :: pad := by
    cases h : anc.qubits with
    | nil => exact absurd (show anc.qubits.length = regSize r % 2 + 1 from hw) (by simp [h])
    | cons c pad => exact ⟨c, pad, rfl⟩
  have hpadlen : pad.length = r.qubits.length % 2 := by
    have : anc.qubits.length = regSize r % 2 + 1 := hw
    rw [hcp, List.length_cons] at this
    exact Nat.succ_injective this
  have hanc_nd : (c :: pad).Nodup := hcp ▸ anc.nodup
  have hra : ∀ q ∈ anc.qubits, q ∉ r.qubits := fun q hq h => List.disjoint_left.1 hd h hq
  have hc_anc : c ∈ anc.qubits := by rw [hcp]; simp
  have hcr : c ∉ r.qubits := hra c hc_anc
  have hpr : ∀ q ∈ r.qubits, q ∉ pad := fun q hq hp => hra q (by rw [hcp]; simp [hp]) hq
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : Basis, b₁ = basisMap (xAll r.qubits) β := ⟨_, rfl⟩
  have h₁ : ∀ q, q ∉ r.qubits → bit q b₁ = bit q β := fun q hq => by
    rw [hb₁, bit_xAll r.qubits r.nodup, ite_eq_right hq]
  have hc₁ : bit c b₁ = false := by rw [h₁ c hcr]; exact bit_of_toNat_zero_of_mem anc β h0 hc_anc
  obtain ⟨hout, hval⟩ := increment_spec r.qubits c pad r.nodup hcr (List.nodup_cons.1 hanc_nd).2
    (List.nodup_cons.1 hanc_nd).1 hpr (by omega) b₁ hc₁
  have hmap : basisMap (borrowNegate r anc) β = basisMap (increment r.qubits c pad) b₁ := by
    rw [hb₁]; unfold borrowNegate; rw [hcp]; rfl
  have hu : toNat r β < 2 ^ regSize r := toNat_lt_ASize r β
  have hv : (2 ^ regSize r - toNat r β) % 2 ^ regSize r < ASize r := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [hmap]
  refine eq_writeNat_of_bits r _ β _ hv (fun i => ?_) fun q hq => by rw [hout q hq, h₁ q hq]
  rw [bit_eq_testBit_toNat, toNat_eq_listVal, hval, hb₁, listVal_xAll r.qubits r.nodup, ← toNat_eq_listVal]
  have : r.qubits.length = regSize r := rfl
  rw [this, show 2 ^ regSize r - (toNat r β + 1) + 1 = 2 ^ regSize r - toNat r β by omega]

end Shor
