import ForShor.Extensions.VE2.HeapHalf
import ForShor.Extensions.VE2.HeapAdderKet
import ForShor.Extensions.VE2.LoweredPure
import ForShor.Extensions.VE2.ForwardCoh
import ForShor.Extensions.VE2.MeasuredHeap

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.HeapPrimitive

section Columns

variable {B : Type*} [RegEncoding B]

theorem half_column (a b s t : ℕ) (x : B) (h : HeapHalf.Ready a b s t x) :
    let y := HeapHalf.result a b s t x
    HeapColumn.compress false [RegEncoding.bit a x, RegEncoding.bit b x] =
      ⟨RegEncoding.bit s y, [RegEncoding.bit t y],
       [RegEncoding.bit a y, RegEncoding.bit b y], 0, 1⟩ := by
  obtain ⟨hs, ht, ha, hb, _⟩ := HeapHalf.output_bits a b s t x h
  dsimp only
  rw [HeapColumn.compress, hs, ht, ha, hb]
  cases RegEncoding.bit a x <;> cases RegEncoding.bit b x <;> rfl

theorem full_column (a b c s t : ℕ) (hd : [a, b, c, s, t].Nodup) (x : B)
    (hs : RegEncoding.bit s x = false) (ht : RegEncoding.bit t x = false) :
    let y := HeapFullAdder.output a b c s t x
    sf_runB (HeapFullAdder.program a b c s t) x = y ∧
    HeapColumn.compress false [RegEncoding.bit a x, RegEncoding.bit b x, RegEncoding.bit c x] =
      ⟨RegEncoding.bit s y, [RegEncoding.bit t y],
       [RegEncoding.bit a y, RegEncoding.bit b y, RegEncoding.bit c y], 1, 0⟩ := by
  refine ⟨HeapFullAdder.compute a b c s t hd x hs ht, ?_⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨_, _, has, hat⟩, ⟨_, hbs, hbt⟩, ⟨hcs, hct⟩, hst, _⟩ := hd
  simp only [HeapColumn.compress, List.nil_append, HeapFullAdder.output, sf_bit_wq,
    has, hat, hbs, hbt, hcs, hct, hst, ↓reduceIte]
  cases RegEncoding.bit a x <;> cases RegEncoding.bit b x <;>
    cases RegEncoding.bit c x <;> rfl

end Columns

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

theorem measured_runs (p : NProg) (hp : p.Pure) (x y : qs.Basis)
    (h : EncodeY.Runs qs p x y) :
    let ψ := MState.init (qs.ket x)
    Forward.OK (qs := qs) p ψ ∧
    (∀ r : Record, r.length = p.numMeas →
      p.toX.eval ψ r = ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ p.numMeas • qs.ket y) ∧
    (∀ r : Record, r.length ≠ p.numMeas → p.toX.eval ψ r = 0) := by
  obtain ⟨hok, heval⟩ := h.measured_at hp []
  refine ⟨hok, ?_, ?_⟩ <;> intro r hr
  · have branch := heval r
    simp only [List.length_nil, Nat.zero_add, List.take_zero, and_true, ite_eq_left hr] at branch
    exact branch
  · have branch := heval r
    simp only [List.length_nil, Nat.zero_add, List.take_zero, and_true, ite_eq_right hr] at branch
    exact branch

private theorem measured_pair {p : NProg} {x y : qs.Basis}
    (fwd : EncodeY.Runs qs p x y) (rev : EncodeY.Runs qs (NProg.adj p) y x)
    (hp : p.Pure) (hq : (NProg.adj p).Pure)
    (np : p.numMeas = 0) (nq : (NProg.adj p).numMeas = 1) :
    let ψ := MState.init (qs.ket x)
    let χ := MState.init (qs.ket y)
    Forward.OK (qs := qs) p ψ ∧ p.toX.eval ψ = χ ∧
    Forward.OK (qs := qs) (NProg.adj p) χ ∧
    (∀ o : Bool, (NProg.adj p).toX.eval χ [o] = ((1 / Real.sqrt 2 : ℝ) : ℂ) • qs.ket x) ∧
    (∀ r : Record, r.length ≠ 1 → (NProg.adj p).toX.eval χ r = 0) := by
  obtain ⟨okp, fp, zp⟩ := measured_runs (qs := qs) p hp x y fwd
  obtain ⟨okq, fq, zq⟩ := measured_runs (qs := qs) (NProg.adj p) hq y x rev
  rw [np] at fp zp
  rw [nq] at fq zq
  refine ⟨okp, ?_, okq, ?_, zq⟩
  · funext r
    cases r with
    | nil => simpa [MState.init] using fp [] rfl
    | cons o os => simpa [MState.init] using zp (o :: os) (by simp)
  · intro o
    simpa only [pow_one] using fq [o] rfl

theorem half_measured (a b s t : ℕ) (x : qs.Basis) (h : HeapHalf.Ready a b s t x) :
    let p := HeapHalf.word a b s t
    let y := HeapHalf.result a b s t x
    let ψ := MState.init (qs.ket x)
    let χ := MState.init (qs.ket y)
    Forward.OK (qs := qs) p ψ ∧ p.toX.eval ψ = χ ∧
    Forward.OK (qs := qs) (NProg.adj p) χ ∧
    (∀ o : Bool, (NProg.adj p).toX.eval χ [o] = ((1 / Real.sqrt 2 : ℝ) : ℂ) • qs.ket x) ∧
    (∀ r : Record, r.length ≠ 1 → (NProg.adj p).toX.eval χ r = 0) := by
  refine measured_pair (HeapHalf.forward qs a b s t x h) (HeapHalf.backward qs a b s t x h)
    ?_ ?_ rfl rfl
  · simp [(HeapHalf.word_spec a b s t).1, NProg.Pure, NOp.Pure]
  · simp [(HeapHalf.word_spec a b s t).2.1, NProg.Pure, NOp.Pure]

theorem full_measured (a b c s t : ℕ) (hd : [a, b, c, s, t].Nodup) (x : qs.Basis)
    (hs : RegEncoding.bit s x = false) (ht : RegEncoding.bit t x = false) :
    let p := HeapFullAdder.program a b c s t
    let y := HeapFullAdder.output a b c s t x
    let ψ := MState.init (qs.ket x)
    let χ := MState.init (qs.ket y)
    Forward.OK (qs := qs) p ψ ∧ p.toX.eval ψ = χ ∧
    Forward.OK (qs := qs) (NProg.adj p) χ ∧
    (∀ o : Bool, (NProg.adj p).toX.eval χ [o] = ((1 / Real.sqrt 2 : ℝ) : ℂ) • qs.ket x) ∧
    (∀ r : Record, r.length ≠ 1 → (NProg.adj p).toX.eval χ r = 0) := by
  obtain ⟨ef, af, cf⟩ := HeapFullAdder.ket (qs := qs) a b c s t hd x hs ht
  obtain ⟨er, ar, cr⟩ := HeapFullAdder.adjKet (qs := qs) a b c s t hd x hs ht
  refine measured_pair (qs := qs) (p := HeapFullAdder.program a b c s t)
    (x := x) (y := HeapFullAdder.output a b c s t x) ⟨ef, af, cf⟩ ⟨er, ar, cr⟩ ?_ ?_ rfl rfl
  · simp [HeapFullAdder.program, NProg.Pure, NOp.Pure]
  · simp [HeapFullAdder.program, NProg.adj, NOp.adjOp, NProg.Pure, NOp.Pure]

theorem half_witness :
    ∃ x : qs.Basis, HeapHalf.Ready 0 1 2 3 x ∧
      RegEncoding.bit 0 x = true ∧ RegEncoding.bit 1 x = true ∧
      RegEncoding.bit 2 (HeapHalf.result 0 1 2 3 x) = false ∧
      RegEncoding.bit 3 (HeapHalf.result 0 1 2 3 x) = true ∧
      (HeapHalf.word 0 1 2 3).toX.eval (MState.init (qs.ket x)) =
        MState.init (qs.ket (HeapHalf.result 0 1 2 3 x)) := by
  letI : Nonempty qs.Basis := ⟨RegEncoding.zero⟩
  obtain ⟨x, h, ha, hb, hs, ht, _⟩ := HeapHalf.witness qs
  exact ⟨x, h, ha, hb, hs, ht, (half_measured (qs := qs) 0 1 2 3 x h).2.1⟩

theorem full_witness :
    ∃ x : qs.Basis, ([0, 1, 2, 3, 4] : List ℕ).Nodup ∧
      RegEncoding.bit 0 x = true ∧ RegEncoding.bit 1 x = false ∧
      RegEncoding.bit 2 x = true ∧ RegEncoding.bit 3 x = false ∧
      RegEncoding.bit 4 x = false ∧ RegEncoding.bit 5 x = true ∧
      RegEncoding.bit 3 (HeapFullAdder.output 0 1 2 3 4 x) = false ∧
      RegEncoding.bit 4 (HeapFullAdder.output 0 1 2 3 4 x) = true ∧
      RegEncoding.bit 5 (HeapFullAdder.output 0 1 2 3 4 x) = true ∧
      ∀ o : Bool, (NProg.adj (HeapFullAdder.program 0 1 2 3 4)).toX.eval
        (MState.init (qs.ket (HeapFullAdder.output 0 1 2 3 4 x))) [o] =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) • qs.ket x := by
  obtain ⟨x, hd, ha, hb, hc, hs, ht, h5, sum, carry, frame, _⟩ :=
    HeapFullAdder.nonvacuity (qs := qs)
  exact ⟨x, hd, ha, hb, hc, hs, ht, h5, sum, carry, frame,
    (full_measured (qs := qs) 0 1 2 3 4 hd x hs ht).2.2.2.1⟩

/-- On 001 the final carry is false, but AND† sees two set controls and a set target. -/
theorem full_sign_witness :
    ∃ x : qs.Basis,
      let y := HeapFullAdder.output 0 1 2 3 4 x
      let q := NProg.adj (HeapFullAdder.program 0 1 2 3 4)
      let z := sf_runB (q.take 3) y
      RegEncoding.bit 0 x = false ∧ RegEncoding.bit 1 x = false ∧
      RegEncoding.bit 2 x = true ∧ RegEncoding.bit 3 x = false ∧ RegEncoding.bit 4 x = false ∧
      (RegEncoding.bit 3 y = true ∧ RegEncoding.bit 4 y = false ∧
       RegEncoding.bit 0 z = true ∧ RegEncoding.bit 1 z = true ∧ RegEncoding.bit 4 z = true) ∧
      ∀ o : Bool, q.toX.eval (MState.init (qs.ket y)) [o] =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • qs.ket x := by
  let x : qs.Basis := RegEncoding.writeNat (qubitReg 2) 1 RegEncoding.zero
  have readBit (j : ℕ) : RegEncoding.bit j x =
      if j = 2 then true else RegEncoding.bit j (RegEncoding.zero : qs.Basis) :=
    sf_bit_wq 2 j true RegEncoding.zero
  have bits : RegEncoding.bit 0 x = false ∧ RegEncoding.bit 1 x = false ∧
      RegEncoding.bit 2 x = true ∧ RegEncoding.bit 3 x = false ∧ RegEncoding.bit 4 x = false := by
    simp [readBit, RegEncoding.bit_zero]
  obtain ⟨ha, hb, hc, hs, ht⟩ := bits
  refine ⟨x, ha, hb, hc, hs, ht, ?_,
    (full_measured (qs := qs) 0 1 2 3 4 (by decide) x hs ht).2.2.2.1⟩
  have firstThree : (NProg.adj (HeapFullAdder.program 0 1 2 3 4)).take 3 =
      [.cx 2 0, .cx 2 1, .cx 2 4] := rfl
  simp only [firstThree, sf_bit_runB, sf_runF_cons, sf_runF_nil, sf_stepF_cx,
    Function.update_apply, sf_bits_apply, HeapFullAdder.output, sf_bit_wq]
  simp [ha, hb, hc]

end Shor.VE2.Native.HeapPrimitive
