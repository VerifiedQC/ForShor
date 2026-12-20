import ForShor.Extensions.VE2.WireSpan

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Wired

theorem heapFamily_sweep_counts (τ : ℚ) (wz A : ℕ) (z z' : ℕ → Bool) :
    let K := (HeapCopies.offset τ wz A).toNat
    let a := HeapSweep.sweep (HeapCopies.columns τ wz A z) [] K
    let b := HeapSweep.sweep (HeapCopies.columns τ wz A z') [] K
    a.ands = b.ands ∧ a.garbage.length = b.garbage.length := by
  intro K a b
  have census := congrArg (fun heights => Leaf.HeapProfile.census heights K)
    (HeapSemantic.columns_lengths τ wz A z z')
  have counts : (a.ands, a.garbage.length) = (b.ands, b.garbage.length) :=
    (HeapLedger.sweep_census (HeapCopies.columns τ wz A z) K).trans
      (census.trans (HeapLedger.sweep_census (HeapCopies.columns τ wz A z') K).symm)
  exact ⟨congrArg Prod.fst counts, congrArg Prod.snd counts⟩

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs]

theorem heapFamily (wire : ℕ → ℕ) (τ : ℚ) (wz A n : ℕ) (x : qs.Basis)
    (hA : 1 ≤ A) (hw : ∀ j < wz, wire j < n) (hx : Clean n x) :
    let z := fun j => RegEncoding.bit (wire j) x
    let r := compileHeap wire τ wz A n
    let ref := HeapSweep.sweep (HeapCopies.columns τ wz A z) [] (HeapCopies.offset τ wz A).toNat
    ∃ y, Good qs n r.next r.prog ref.ands x y ∧
      r.next = n + A + ref.garbage.length ∧ Within (fun q => q < r.next) r.prog ∧
      readBits y r.bits = ref.bits ∧ readBits y r.garbage = ref.garbage ∧
      r.bits.length = A ∧ r.garbage.length = ref.garbage.length ∧
      HeapSweep.value (readBits y r.bits) = Leaf.encY τ wz A z ∧
      r.prog.tcost = 4 * ref.ands ∧ (NProg.adj r.prog).tcost = 0 ∧
      r.prog.numMeas = 0 ∧ (NProg.adj r.prog).numMeas = ref.ands := by
  intro z r ref
  obtain ⟨width, value⟩ := HeapSemantic.sweep_eq_encY τ wz A z hA
  obtain ⟨y, good, frontier, bits, garbage, len, glen⟩ :=
    compile_ok (qs := qs) wire τ wz A n ref.ands A ref.garbage.length x hA hw hx
      rfl width rfl
  exact ⟨y, good, frontier, good.bound, bits, garbage, len, glen,
    (congrArg HeapSweep.value bits).trans value, good.t, good.rev, good.meas, good.erase⟩

theorem heapFamily_witness (wire : ℕ → ℕ) (τ : ℚ) (wz A n j : ℕ)
    (hA : 1 ≤ A) (hw : ∀ i < wz, wire i < n) (hj : j < wz) :
    let r := compileHeap wire τ wz A n
    ∃ x y : qs.Basis, Clean n x ∧ RegEncoding.bit (wire j) x = true ∧
      RegEncoding.bit (wire j) y = true ∧
      (let z := fun i => RegEncoding.bit (wire i) x
       let ref := HeapSweep.sweep (HeapCopies.columns τ wz A z) [] (HeapCopies.offset τ wz A).toNat
       Good qs n r.next r.prog ref.ands x y ∧
         HeapSweep.value (readBits y r.bits) = Leaf.encY τ wz A z) := by
  intro r
  let t := wire j
  have ht : t < n := hw j hj
  let x : qs.Basis := RegEncoding.writeNat (qubitReg t) 1 RegEncoding.zero
  have readBit (q : ℕ) : RegEncoding.bit q x =
      if q = t then true else RegEncoding.bit q (RegEncoding.zero : qs.Basis) :=
    sf_bit_wq t q true RegEncoding.zero
  have one : RegEncoding.bit t x = true := by rw [readBit, if_pos rfl]
  have clean : Clean n x := by
    intro q hq
    have hne : q ≠ t := (lt_of_lt_of_le ht hq).ne'
    rw [readBit, if_neg hne, RegEncoding.bit_zero]
  obtain ⟨y, good, _, _, _, _, _, _, value, _⟩ :=
    heapFamily (qs := qs) wire τ wz A n x hA hw clean
  exact ⟨x, y, clean, one, (good.frame t (.inl ht)).trans one, good, value⟩

variable [MeasureClass qs]

theorem heapFamily_span (wire : ℕ → ℕ) (τ : ℚ) (wz A n : ℕ)
    (hA : 1 ≤ A) (hw : ∀ j < wz, wire j < n) :
    let p := (compileHeap wire τ wz A n).prog
    let pair : NProg := p ++ NProg.adj p
    let s := (HeapSweep.sweep (HeapCopies.columns τ wz A (fun _ => false)) []
      (HeapCopies.offset τ wz A).toNat).ands
    pair.Pure ∧ pair.numMeas = s ∧
      ∀ φ : qs.State, CleanClosure (Clean n) φ →
        LowerGateClass.evalL pair.coh φ = φ ∧ AndOK pair φ ∧ Forward.CohOK pair φ := by
  intro p pair s
  let d := compileHeap wire τ wz A n
  refine pair_on_span (qs := qs) p n d.next s ?_
  intro x hx
  obtain ⟨y, good, _⟩ := heapFamily (qs := qs) wire τ wz A n x hA hw hx
  let z := fun j => RegEncoding.bit (wire j) x
  have count := (heapFamily_sweep_counts τ wz A z (fun _ => false)).1
  exact ⟨y, Eq.mp (congrArg (fun k => Good qs n d.next p k x y) count) good⟩

theorem heapFamily_span_measured (wire : ℕ → ℕ) (τ : ℚ) (wz A n : ℕ)
    (hA : 1 ≤ A) (hw : ∀ j < wz, wire j < n) (k : ℕ) (Ψ : MState qs)
    (hs : ∀ r : Record, r.length ≠ k → Ψ r = 0)
    (hc : ∀ r : Record, CleanClosure (Clean n) (Ψ r)) :
    let p := (compileHeap wire τ wz A n).prog
    let pair : NProg := p ++ NProg.adj p
    let s := (HeapSweep.sweep (HeapCopies.columns τ wz A (fun _ => false)) []
      (HeapCopies.offset τ wz A).toNat).ands
    pair.numMeas = s ∧ Forward.OK pair Ψ ∧
      (∀ r z : Record, r.length = k → z.length = s →
        pair.toX.eval Ψ (r ++ z) = ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ s • Ψ r) ∧
      (∀ u : Record, u.length ≠ k + s → pair.toX.eval Ψ u = 0) := by
  intro p pair s
  obtain ⟨hp, count, span⟩ := heapFamily_span (qs := qs) wire τ wz A n hA hw
  have onRecord (r : Record) := span (Ψ r) (hc r)
  have ha : ∀ r, AndOK pair (Ψ r) := fun r => (onRecord r).2.1
  have hf : ∀ r, Forward.CohOK pair (Ψ r) := fun r => (onRecord r).2.2
  have legal := Forward.of_pure pair hp (k := k) (Ψ := Ψ) hs ha hf
  obtain ⟨branch, offLength⟩ := pureAnd (qs := qs) pair hp k Ψ hs ha
  change pair.numMeas = s at count
  rw [count] at branch offLength
  refine ⟨count, legal, ?_, offLength⟩
  intro r z hr hz
  rw [branch r z hr hz, (onRecord r).1]

end Shor.VE2.Native.Wired
