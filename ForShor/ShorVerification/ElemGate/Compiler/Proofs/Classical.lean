import ForShor.ShorVerification.ElemGate.Compiler.Proofs.Elementary
import ForShor.ShorVerification.ElemGate.Program.Main
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.GateLaws

/-!
# Circuits that permute the basis

`ElemGate.basisMap E` is the basis map of a circuit `E` of `X`, `CNOT`, `Toffoli` and `SWAP` gates
(`ElemGate.Classical E`), and `evalE_ket_of_classical` says `E` sends each ket to the ket of its image. The rest
of the file reads off single bits of that image for the rotation and fan-out circuits of the compiler.
-/

namespace Shor

open RegEncoding

section Bits

variable {Basis : Type*} [RegEncoding Basis]

theorem bit_cnotBasis (c t : ℕ) (b : Basis) (r : ℕ) (hct : c ≠ t) :
    bit r (cnotBasis c t b) = if r = t then xor (bit t b) (bit c b) else bit r b := by
  by_cases hr : r = t
  · subst hr
    rw [LowerGateClass.bit_cnotBasis_target_of_ne c r b hct, ite_eq_left rfl]
    cases bit c b <;> cases bit r b <;> rfl
  · rw [LowerGateClass.bit_cnotBasis_of_ne_target c t r b hr, ite_eq_right hr]

/-- A basis state with the bits of `v` on `r` and the bits of `b` elsewhere is `writeNat r v b`. -/
theorem eq_writeNat_of_bits (r : Reg) (v : ℕ) (b b' : Basis) (hv : v < ASize r)
    (hin : ∀ i : Fin (regSize r), bit (r.get i) b' = v.testBit i)
    (hout : ∀ q, q ∉ r.qubits → bit q b' = bit q b) : b' = writeNat r v b := by
  apply basis_ext
  intro q
  by_cases hq : q ∈ r.qubits
  · obtain ⟨j, hj⟩ := List.get_of_mem hq
    let i : Fin (regSize r) := ⟨j.1, by simp [regSize, Reg.width]⟩
    have hget : r.get i = q := hj
    rw [← hget, hin i, bit_writeNat_of_lt r v b hv i]
  · rw [hout q hq, bit_writeNat_out _ _ _ _ hq]

end Bits

namespace ElemGate

/-- The basis map of a circuit of `X`, `CNOT`, `Toffoli` and `SWAP` gates. -/
def basisMap {Basis : Type*} [RegEncoding Basis] : ElemGate → Basis → Basis
  | .seq U V, b => basisMap V (basisMap U b)
  | .X q, b => writeNat (qubitReg q) (if bit q b then 0 else 1) b
  | .CNOT c t, b => cnotBasis c t b
  | .Toffoli c₁ c₂ t, b => toffoliBasis c₁ c₂ t b
  | .SWAP p q, b => swapBasis p q b
  | _, b => b

/-- Circuits of `X`, `CNOT`, `Toffoli` and `SWAP` gates. -/
def Classical : ElemGate → Prop
  | .id | .X _ | .CNOT _ _ | .Toffoli _ _ _ | .SWAP _ _ => True
  | .seq U V => Classical U ∧ Classical V
  | _ => False

theorem evalE_ket_of_classical {qs : QSemantics} [RegEncoding qs.Basis] [ElemGateClass qs] :
    ∀ (E : ElemGate), E.Classical → ∀ b : qs.Basis, ElemGateClass.evalE E (qs.ket b) = qs.ket (E.basisMap b)
  | .id, _, b => ElemGateClass.evalE_id _
  | .seq U V, h, b => by
    rw [ElemGateClass.evalE_seq, evalE_ket_of_classical U h.1, evalE_ket_of_classical V h.2]; rfl
  | .X q, _, b => ElemGateClass.evalE_X_ket q b
  | .CNOT c t, _, b => ElemGateClass.evalE_CNOT_ket c t b
  | .Toffoli c₁ c₂ t, _, b => ElemGateClass.evalE_Toffoli_ket c₁ c₂ t b
  | .SWAP p q, _, b => ElemGateClass.evalE_SWAP_ket p q b
  | .adj _, h, _ => h.elim
  | .H _, h, _ => h.elim
  | .Phase _ _, h, _ => h.elim

/-- A circuit of `X`, `CNOT`, `Toffoli` and `SWAP` gates, as a program, implements its basis map. -/
theorem implements_classical {qs : QSemantics} [RegEncoding qs.Basis] [ElemGateClass qs] [MeasureClass qs]
    {E : ElemGate} (h : E.Classical) (S : qs.Basis → Prop) : (Prog.gate E).Implements qs S E.basisMap :=
  Prog.Implements.gate fun β _ => evalE_ket_of_classical E h β

theorem classical_seqList : ∀ (l : List ElemGate), (∀ E ∈ l, E.Classical) → (seqList l).Classical
  | [], _ => trivial
  | E :: Es, h => ⟨h E (by simp), classical_seqList Es fun E' h' => h E' (by simp [h'])⟩

theorem classical_rotateUp1 : ∀ l : List ℕ, (rotateUp1 l).Classical
  | [] => trivial
  | [_] => trivial
  | _ :: b :: l => ⟨classical_rotateUp1 (b :: l), trivial⟩

theorem classical_rotateUp (l : List ℕ) : ∀ n, (rotateUp l n).Classical
  | 0 => trivial
  | n + 1 => ⟨classical_rotateUp1 l, classical_rotateUp l n⟩

theorem classical_fanOut (c : ℕ) (ts : List ℕ) : (fanOut c ts).Classical :=
  classical_seqList _ fun E hE => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hE
    trivial

theorem classical_signFan (l ts : List ℕ) : (signFan l ts).Classical := by
  unfold signFan
  split
  · exact classical_fanOut _ _
  · trivial

section Bits

variable {Basis : Type*} [RegEncoding Basis]

/-- One step of rotation: qubits outside `l` keep their bit, each position above the bottom takes the bit
below it, and the bottom takes the top bit. -/
theorem bit_rotateUp1 : ∀ (l : List ℕ), l.Nodup → ∀ b : Basis,
    (∀ q, q ∉ l → bit q (basisMap (rotateUp1 l) b) = bit q b) ∧
    (∀ i, i + 1 < l.length → bit (l.getD (i + 1) 0) (basisMap (rotateUp1 l) b) = bit (l.getD i 0) b) ∧
    (bit (l.getD 0 0) (basisMap (rotateUp1 l) b) = bit (l.getD (l.length - 1) 0) b)
  | [], _, b => ⟨fun _ _ => rfl, fun i hi => absurd hi (by simp), rfl⟩
  | [a], _, b => ⟨fun _ _ => rfl, fun i hi => absurd hi (by simp), rfl⟩
  | a :: c :: t, hl, b => by
    have hct : (c :: t).Nodup := hl.of_cons
    have hac : a ∉ c :: t := (List.nodup_cons.1 hl).1
    obtain ⟨ih₁, ih₂, ih₃⟩ := bit_rotateUp1 (c :: t) hct b
    have hmap : basisMap (rotateUp1 (a :: c :: t)) b = swapBasis a c (basisMap (rotateUp1 (c :: t)) b) := rfl
    refine ⟨fun q hq => ?_, fun i hi => ?_, ?_⟩
    · have hqa : q ≠ a := fun h => hq (by simp [h])
      have hqc : q ≠ c := fun h => hq (by simp [h])
      rw [hmap, bit_swapBasis, ite_eq_right hqc, ite_eq_right hqa]
      exact ih₁ q fun h => hq (List.mem_cons_of_mem _ h)
    · rw [hmap, bit_swapBasis]
      cases i with
      | zero => simpa using ih₁ a hac
      | succ j =>
        have hj : j + 1 < (c :: t).length := by simpa using hi
        have hmem : (c :: t).getD (j + 1) 0 ∈ c :: t := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
        have hne_a : (c :: t).getD (j + 1) 0 ≠ a := fun h => hac (h ▸ hmem)
        have hne_c : (c :: t).getD (j + 1) 0 ≠ c := by
          rw [List.getD_eq_getElem _ _ hj]
          intro h
          have := (List.Nodup.getElem_inj_iff hct (hi := hj) (hj := by simp)).1 (h.trans (by simp : c = (c :: t)[0]))
          omega
        have e : (a :: c :: t).getD (j + 1 + 1) 0 = (c :: t).getD (j + 1) 0 := rfl
        have e' : (a :: c :: t).getD (j + 1) 0 = (c :: t).getD j 0 := rfl
        rw [e, e', ite_eq_right hne_c, ite_eq_right hne_a]
        exact ih₂ j hj
    · have hne : a ≠ c := fun h => hac (by simp [h])
      rw [hmap, bit_swapBasis]
      simp only [List.getD_cons_zero, ite_eq_right hne, ite_true]
      simpa using ih₃

/-- One step of rotation, by position. -/
theorem bit_rotateUp1_getD (l : List ℕ) (hl : l.Nodup) (b : Basis) (i : ℕ) (hi : i < l.length) :
    bit (l.getD i 0) (basisMap (rotateUp1 l) b) = bit (l.getD ((i + (l.length - 1)) % l.length) 0) b := by
  obtain ⟨_, h₂, h₃⟩ := bit_rotateUp1 l hl b
  cases i with
  | zero => rw [h₃, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  | succ j =>
    rw [h₂ j hi, show j + 1 + (l.length - 1) = j + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- Rotation by `n`: the bit at position `i` comes from position `(i + (length - 1) * n) % length`. -/
theorem bit_rotateUp (l : List ℕ) (hl : l.Nodup) : ∀ (n : ℕ) (b : Basis),
    (∀ q, q ∉ l → bit q (basisMap (rotateUp l n) b) = bit q b) ∧
    (∀ i, i < l.length → bit (l.getD i 0) (basisMap (rotateUp l n) b) =
      bit (l.getD ((i + (l.length - 1) * n) % l.length) 0) b)
  | 0, b => ⟨fun _ _ => rfl, fun i hi => by rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hi]; rfl⟩
  | n + 1, b => by
    obtain ⟨ih₁, ih₂⟩ := bit_rotateUp l hl n (basisMap (rotateUp1 l) b)
    have hmap : basisMap (rotateUp l (n + 1)) b = basisMap (rotateUp l n) (basisMap (rotateUp1 l) b) := rfl
    refine ⟨fun q hq => ?_, fun i hi => ?_⟩
    · rw [hmap, ih₁ q hq, (bit_rotateUp1 l hl b).1 q hq]
    · rw [hmap, ih₂ i hi, bit_rotateUp1_getD l hl b _ (Nat.mod_lt _ (by omega)), Nat.mod_add_mod,
        Nat.mul_succ, Nat.add_assoc]

/-- A fan-out from `c` flips each target when `c` is set and changes nothing else. -/
theorem bit_fanOut (c : ℕ) : ∀ (ts : List ℕ), ts.Nodup → c ∉ ts → ∀ (b : Basis) (q : ℕ),
    bit q (basisMap (fanOut c ts) b) = if q ∈ ts then xor (bit q b) (bit c b) else bit q b
  | [], _, _, b, q => by simp [fanOut, seqList, basisMap]
  | t :: ts, hts, hc, b, q => by
    have hct : c ≠ t := fun h => hc (by simp [h])
    have hmap : basisMap (fanOut c (t :: ts)) b = basisMap (fanOut c ts) (cnotBasis c t b) := rfl
    have ht : t ∉ ts := (List.nodup_cons.1 hts).1
    rw [hmap, bit_fanOut c ts hts.of_cons (fun h => hc (List.mem_cons_of_mem _ h)), bit_cnotBasis c t b q hct,
      bit_cnotBasis c t b c hct, ite_eq_right hct]
    by_cases hqt : q = t
    · subst hqt; simp [ht]
    · by_cases hq : q ∈ ts <;> simp [hqt, hq]

end Bits

/-- The gates of a basis-permuting circuit in reverse order: its inverse. -/
def rev : ElemGate → ElemGate
  | .seq U V => .seq (rev V) (rev U)
  | E => E

/-- The qubits a circuit acts on. -/
def qubits : ElemGate → List ℕ
  | .id => []
  | .seq U V => qubits U ++ qubits V
  | .adj U => qubits U
  | .H q | .X q | .Phase q _ => [q]
  | .CNOT c t => [c, t]
  | .Toffoli c₁ c₂ t => [c₁, c₂, t]
  | .SWAP p q => [p, q]

theorem classical_rev : ∀ E : ElemGate, E.Classical → (rev E).Classical
  | .id, h | .X _, h | .CNOT _ _, h | .Toffoli _ _ _, h | .SWAP _ _, h => h
  | .seq U V, h => ⟨classical_rev V h.2, classical_rev U h.1⟩
  | .adj _, h | .H _, h | .Phase _ _, h => h.elim

theorem mem_qubits_rev : ∀ (E : ElemGate) (p : ℕ), p ∈ (rev E).qubits → p ∈ E.qubits
  | .seq U V, p, h => by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_right _ (mem_qubits_rev V p h)
    · exact List.mem_append_left _ (mem_qubits_rev U p h)
  | .id, _, h | .X _, _, h | .CNOT _ _, _, h | .Toffoli _ _ _, _, h | .SWAP _ _, _, h
  | .adj _, _, h | .H _, _, h | .Phase _ _, _, h => h

theorem mem_qubits_seqList : ∀ (l : List ElemGate) (p : ℕ), p ∈ (seqList l).qubits → ∃ E ∈ l, p ∈ E.qubits
  | [], _, h => absurd h (by simp [seqList, qubits])
  | E :: Es, p, h => by
    rcases List.mem_append.1 h with h | h
    · exact ⟨E, by simp, h⟩
    · obtain ⟨E', hE', hp⟩ := mem_qubits_seqList Es p h
      exact ⟨E', by simp [hE'], hp⟩

theorem mem_qubits_rotateUp1 : ∀ (l : List ℕ) (p : ℕ), p ∈ (rotateUp1 l).qubits → p ∈ l
  | [], _, h | [_], _, h => absurd h (by simp [rotateUp1, qubits])
  | a :: c :: t, p, h => by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ (mem_qubits_rotateUp1 (c :: t) p h)
    · simp only [qubits, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp

theorem mem_qubits_rotateUp (l : List ℕ) : ∀ (n p : ℕ), p ∈ (rotateUp l n).qubits → p ∈ l
  | 0, _, h => absurd h (by simp [rotateUp, qubits])
  | n + 1, p, h => by
    rcases List.mem_append.1 h with h | h
    · exact mem_qubits_rotateUp1 l p h
    · exact mem_qubits_rotateUp l n p h

theorem mem_qubits_fanOut (c : ℕ) (ts : List ℕ) (p : ℕ) (h : p ∈ (fanOut c ts).qubits) : p = c ∨ p ∈ ts := by
  obtain ⟨E, hE, hp⟩ := mem_qubits_seqList _ p h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hE
  simp only [qubits, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact .inl rfl
  · exact .inr ht

theorem mem_qubits_signFan (l ts : List ℕ) (p : ℕ) (h : p ∈ (signFan l ts).qubits) : p ∈ l ∨ p ∈ ts := by
  unfold signFan at h
  split at h
  · rename_i s hs
    rcases mem_qubits_fanOut s ts p h with rfl | h
    · exact .inl (List.mem_of_getLast? hs)
    · exact .inr h
  · exact absurd h (by simp [qubits])

section Inverse

variable {Basis : Type*} [RegEncoding Basis]

theorem bit_basisMap_X (q : ℕ) (b : Basis) (p : ℕ) :
    bit p (basisMap (.X q) b) = if p = q then !bit q b else bit p b := by
  have h : basisMap (.X q) b = writeNat (qubitReg q) (if !bit q b then 1 else 0) b := by
    show writeNat _ _ _ = _
    cases bit q b <;> rfl
  rw [h, bit_writeNat_qubitReg_ite]

/-- A basis-permuting circuit keeps the bit of every qubit it does not act on. -/
theorem bit_basisMap_of_not_mem : ∀ (E : ElemGate), E.Classical → ∀ (b : Basis) (p : ℕ), p ∉ E.qubits →
    bit p (basisMap E b) = bit p b
  | .id, _, _, _, _ => rfl
  | .seq U V, h, b, p, hp => by
    show bit p (basisMap V (basisMap U b)) = _
    rw [bit_basisMap_of_not_mem V h.2 _ p fun h' => hp (List.mem_append_right _ h'),
      bit_basisMap_of_not_mem U h.1 _ p fun h' => hp (List.mem_append_left _ h')]
  | .X q, _, b, p, hp => by
    rw [bit_basisMap_X, ite_eq_right fun h => hp (by simp [qubits, h])]
  | .CNOT c t, _, b, p, hp =>
    LowerGateClass.bit_cnotBasis_of_ne_target c t p b fun h => hp (by simp [qubits, h])
  | .Toffoli c₁ c₂ t, _, b, p, hp =>
    LowerGateClass.bit_toffoliBasis_of_ne_target c₁ c₂ t p b fun h => hp (by simp [qubits, h])
  | .SWAP x y, _, b, p, hp => by
    show bit p (swapBasis x y b) = _
    rw [bit_swapBasis, ite_eq_right fun h => hp (by simp [qubits, h]),
      ite_eq_right fun h => hp (by simp [qubits, h])]
  | .adj _, h, _, _, _ | .H _, h, _, _, _ | .Phase _ _, h, _, _, _ => h.elim

/-- The reversed circuit is a right inverse. -/
theorem basisMap_rev : ∀ (E : ElemGate), E.Classical → ∀ b : Basis, basisMap E (basisMap (rev E) b) = b
  | .id, _, _ => rfl
  | .seq U V, h, b => by
    show basisMap V (basisMap U (basisMap (rev U) (basisMap (rev V) b))) = b
    rw [basisMap_rev U h.1, basisMap_rev V h.2]
  | .X q, _, b => by
    apply basis_ext
    intro p
    show bit p (basisMap (.X q) (basisMap (.X q) b)) = _
    rw [bit_basisMap_X, bit_basisMap_X, bit_basisMap_X]
    by_cases hp : p = q
    · subst hp; simp
    · simp [hp]
  | .CNOT c t, _, b => LowerGateClass.cnotBasis_involutive c t b
  | .Toffoli c₁ c₂ t, _, b => LowerGateClass.toffoliBasis_involutive c₁ c₂ t b
  | .SWAP p q, _, b => swapBasis_involutive p q b
  | .adj _, h, _ | .H _, h, _ | .Phase _ _, h, _ => h.elim

end Inverse

end ElemGate
end Shor
