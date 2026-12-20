import ForShor.Extensions.VE2.WireCore

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Wired

variable {n : ℕ}

private theorem adder_nodup {ws : List ℕ} (hd : Range 0 n ws) :
    (ws ++ [n, n+1]).Nodup := by
  have fresh : Range n (n+2) [n, n+1] := by
    simp [Range, List.forall_mem_cons] <;> omega
  exact (hd.join fresh (Nat.zero_le n) (by omega)).1

private theorem adder_clean {B : Type} [RegEncoding B] {x y : B} {m : ℕ}
    (h : Clean n x) (hn : n ≤ m)
    (frame : ∀ q, q < n ∨ m ≤ q → RegEncoding.bit q y = RegEncoding.bit q x) : Clean m y := by
  intro q hq
  exact (frame q (.inr hq)).trans (h q (hn.trans hq))

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs]
variable {x : qs.Basis}

theorem half_ok (top : Bool) (a b : ℕ) (hd : Range 0 n [a,b]) (h : Clean n x) :
    ∃ y, Good qs n (advance top n) (half top a b n) (if top then 0 else 1) x y ∧
      RegEncoding.bit n y = (RegEncoding.bit a x != RegEncoding.bit b x) ∧
      readBits y (carry top n) = (if top then [] else [RegEncoding.bit a x && RegEncoding.bit b x]) := by
  have ha := (hd.2 a (by simp)).2
  have hb := (hd.2 b (by simp)).2
  cases top with
  | false =>
    have ready : HeapHalf.Ready a b n (n+1) x :=
      ⟨adder_nodup hd, h n le_rfl, h (n+1) (by omega)⟩
    obtain ⟨hs, ht, _, _, untouched⟩ := HeapHalf.output_bits a b n (n+1) x ready
    have frame : ∀ q, q < n ∨ n+2 ≤ q →
        RegEncoding.bit q (HeapHalf.result a b n (n+1) x) = RegEncoding.bit q x := by
      intro q hq
      exact untouched q (by omega) (by omega)
    have costs := (HeapHalf.word_spec a b n (n+1)).2.2
    refine ⟨HeapHalf.result a b n (n+1) x, ?_, ?_, congrArg (fun v => [v]) ht⟩
    · change Good qs n (n+2) (HeapHalf.word a b n (n+1)) 1 x _
      refine ⟨by omega, HeapHalf.forward qs a b n (n+1) x ready, ?_,
        HeapHalf.classical_ops a b n (n+1) ready.1, ?_, frame,
        adder_clean h (by omega) frame, costs.1, costs.2, rfl, rfl⟩
      · simp [HeapHalf.word, NProg.Pure, NOp.Pure]
      · simp [Within, HeapHalf.word, List.forall_mem_cons, NOp.qubits] <;> omega
    · exact hs
  | true =>
    let p : NProg := [.cx a n, .cx b n]
    have cl : ∀ o ∈ p, sf_Cl o := by
      simp [p, List.forall_mem_cons, sf_Cl, ha.ne, hb.ne]
    have frame : ∀ q, q < n ∨ n+1 ≤ q →
        RegEncoding.bit q (sf_runB p x) = RegEncoding.bit q x := by
      intro q hq
      have hn : q ≠ n := by omega
      simp only [p, sf_bit_runB, sf_runF_cons, sf_runF_nil, sf_stepF_cx,
        Function.update_apply, if_neg hn, sf_bits_apply]
    refine ⟨sf_runB p x, ?_, ?_, rfl⟩
    · change Good qs n (n+1) p 0 x _
      refine ⟨by omega, ⟨sf_coh_ket (qs := qs) p cl x, ⟨trivial, trivial, trivial⟩,
        ⟨trivial, trivial, trivial⟩⟩, ?_, cl, ?_, frame, adder_clean h (by omega) frame,
        rfl, rfl, rfl, rfl⟩
      · simp [p, NProg.Pure, NOp.Pure]
      · simp [Within, p, List.forall_mem_cons, NOp.qubits] <;> omega
    · simp only [p, sf_bit_runB, sf_runF_cons, sf_runF_nil, sf_stepF_cx,
        Function.update_apply, if_neg hb.ne, if_pos (Eq.refl n), sf_bits_apply, h n le_rfl]
      cases RegEncoding.bit a x <;> cases RegEncoding.bit b x <;> rfl

theorem full_ok (top : Bool) (a b c : ℕ) (hd : Range 0 n [a,b,c]) (h : Clean n x) :
    ∃ y, Good qs n (advance top n) (full top a b c n) (if top then 0 else 1) x y ∧
      RegEncoding.bit n y = ((RegEncoding.bit a x != RegEncoding.bit b x) != RegEncoding.bit c x) ∧
      readBits y (carry top n) = (if top then [] else [HeapColumn.fullCarry (RegEncoding.bit a x)
        (RegEncoding.bit b x) (RegEncoding.bit c x)]) := by
  have ha := (hd.2 a (by simp)).2
  have hb := (hd.2 b (by simp)).2
  have hc := (hd.2 c (by simp)).2
  cases top with
  | false =>
    have distinct : [a,b,c,n,n+1].Nodup := adder_nodup hd
    obtain ⟨ket, adjoints, computes⟩ := HeapFullAdder.ket (qs := qs) a b c n (n+1)
      distinct x (h n le_rfl) (h (n+1) (by omega))
    have frame : ∀ q, q < n ∨ n+2 ≤ q →
        RegEncoding.bit q (HeapFullAdder.output a b c n (n+1) x) = RegEncoding.bit q x := by
      intro q hq
      have hs : q ≠ n := by omega
      have ht : q ≠ n+1 := by omega
      simp only [HeapFullAdder.output, sf_bit_wq, if_neg ht, if_neg hs]
    have costs := HeapFullAdder.costs a b c n (n+1)
    refine ⟨HeapFullAdder.output a b c n (n+1) x, ?_, ?_, ?_⟩
    · change Good qs n (n+2) (HeapFullAdder.program a b c n (n+1)) 1 x _
      refine ⟨by omega, ⟨ket, adjoints, computes⟩, ?_,
        (HeapFullAdder.classical a b c n (n+1) distinct).1, ?_, frame,
        adder_clean h (by omega) frame, costs.1, costs.2, rfl, rfl⟩
      · simp [HeapFullAdder.program, NProg.Pure, NOp.Pure]
      · simp [Within, HeapFullAdder.program, List.forall_mem_cons, NOp.qubits] <;> omega
    · have hst : n ≠ n+1 := by omega
      simp only [HeapFullAdder.output, sf_bit_wq, if_neg hst, if_pos (Eq.refl n)]
      cases RegEncoding.bit a x <;> cases RegEncoding.bit b x <;>
        cases RegEncoding.bit c x <;> rfl
    · change [RegEncoding.bit (n+1) (HeapFullAdder.output a b c n (n+1) x)] =
        [HeapColumn.fullCarry (RegEncoding.bit a x) (RegEncoding.bit b x) (RegEncoding.bit c x)]
      simp only [HeapFullAdder.output, sf_bit_wq, if_pos (Eq.refl (n+1))]
      cases RegEncoding.bit a x <;> cases RegEncoding.bit b x <;>
        cases RegEncoding.bit c x <;> rfl
  | true =>
    let p : NProg := [.cx a n, .cx b n, .cx c n]
    have cl : ∀ o ∈ p, sf_Cl o := by
      simp [p, List.forall_mem_cons, sf_Cl, ha.ne, hb.ne, hc.ne]
    have frame : ∀ q, q < n ∨ n+1 ≤ q →
        RegEncoding.bit q (sf_runB p x) = RegEncoding.bit q x := by
      intro q hq
      have hn : q ≠ n := by omega
      simp only [p, sf_bit_runB, sf_runF_cons, sf_runF_nil, sf_stepF_cx,
        Function.update_apply, if_neg hn, sf_bits_apply]
    refine ⟨sf_runB p x, ?_, ?_, rfl⟩
    · change Good qs n (n+1) p 0 x _
      refine ⟨by omega, ⟨sf_coh_ket (qs := qs) p cl x, ⟨trivial, trivial, trivial, trivial⟩,
        ⟨trivial, trivial, trivial, trivial⟩⟩, ?_, cl, ?_, frame, adder_clean h (by omega) frame,
        rfl, rfl, rfl, rfl⟩
      · simp [p, NProg.Pure, NOp.Pure]
      · simp [Within, p, List.forall_mem_cons, NOp.qubits] <;> omega
    · simp only [p, sf_bit_runB, sf_runF_cons, sf_runF_nil, sf_stepF_cx,
        Function.update_apply, if_neg hb.ne, if_neg hc.ne, if_pos (Eq.refl n), sf_bits_apply,
        h n le_rfl]
      cases RegEncoding.bit a x <;> cases RegEncoding.bit b x <;>
        cases RegEncoding.bit c x <;> rfl

end Shor.VE2.Native.Wired
