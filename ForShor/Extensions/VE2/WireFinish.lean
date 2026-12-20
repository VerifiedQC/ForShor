import ForShor.Extensions.VE2.WireSweep
import ForShor.Extensions.VE2.WireCopies

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Wired

variable {qs : QSemantics.{0}} [RegEncoding qs.Basis] [LowerGateClass qs]

-- Keep the plan symbolic while cancelling its length from the allocation balance.
theorem compile_ok (wire : ℕ → ℕ) (τ : ℚ) (wz A n k width waste : ℕ)
    (x : qs.Basis) (ha : 1 ≤ A) (hw : ∀ j < wz, wire j < n) (h : Clean n x) :
    let z := fun j => RegEncoding.bit (wire j) x
    let r := compileHeap wire τ wz A n
    let ref := HeapSweep.sweep (HeapCopies.columns τ wz A z) [] (HeapCopies.offset τ wz A).toNat
    ref.ands = k → ref.bits.length = width → ref.garbage.length = waste →
    ∃ y, Good qs n r.next r.prog k x y ∧ r.next = n + width + waste ∧
      readBits y r.bits = ref.bits ∧ readBits y r.garbage = ref.garbage ∧
      r.bits.length = width ∧ r.garbage.length = waste := by
  intro z r ref hk hwid hwaste
  let es := plan wire τ wz A
  let cols := queues es n A
  let K := (HeapCopies.offset τ wz A).toNat
  let t := sweep cols [] K (n + es.length)
  obtain ⟨mid, copied, ranges, total, inputs⟩ := copies_ok (qs := qs) wire τ wz A ha hw h
  change (cols.map List.length).sum = es.length at total
  change cols.map (readBits mid) = HeapCopies.columns τ wz A z at inputs
  have empty : Range (n + es.length) (n + es.length) [] := by simp [Range]
  obtain ⟨y, swept, bits, garbage, balance⟩ :=
    sweep_ok (qs := qs) cols [] K (le_refl _) ranges empty copied.clean
  rw [inputs] at swept bits garbage
  have joined : Good qs n t.next (copies es n ++ t.prog) (0 + ref.ands) x y :=
    copied.join swept
  rw [Nat.zero_add, hk] at joined
  have bitLength : t.bits.length = width := by
    simpa only [readBits, List.length_map] using (congrArg List.length bits).trans hwid
  have garbageLength : t.garbage.length = waste := by
    simpa only [readBits, List.length_map] using (congrArg List.length garbage).trans hwaste
  refine ⟨y, joined, ?_, bits, garbage, bitLength, garbageLength⟩
  change t.next = n + width + waste
  change t.next + (cols.map List.length).sum + (if cols.isEmpty then 0 else 0) =
    n + es.length + t.bits.length + t.garbage.length at balance
  rw [total, ite_self, Nat.add_zero] at balance
  rw [bitLength, garbageLength] at balance
  omega

theorem wired60 (x : qs.Basis) (h : Clean 77 x) :
    let wire := fun j : ℕ => 76-j
    let z := fun j => RegEncoding.bit (wire j) x
    let r := compileHeap wire Leaf.rec60.τ 77 117 77
    let ref := HeapSweep.sweep (HeapCopies.columns Leaf.rec60.τ 77 117 z) []
      (HeapCopies.offset Leaf.rec60.τ 77 117).toNat
    ∃ y, Good qs 77 r.next r.prog 2908 x y ∧ r.next = 8996 ∧
      readBits y r.bits = ref.bits ∧ readBits y r.garbage = ref.garbage ∧
      r.bits.length = 117 ∧ r.garbage.length = 8802 ∧
      HeapSweep.value (readBits y r.bits) = Leaf.encY Leaf.rec60.τ 77 117 z ∧
      r.prog.tcost = 11632 ∧ (NProg.adj r.prog).tcost = 0 ∧
      (NProg.adj r.prog).numMeas = 2908 := by
  intro wire z r ref
  have hw : ∀ j < 77, wire j < 77 := by
    intro j _
    exact lt_of_le_of_lt (Nat.sub_le 76 j) (by decide : 76 < 77)
  have joint := (HeapJoint.heapJoint60 z).2
  rw [show Leaf.rec60.wz = 77 from rfl, show Leaf.rec60.A = 117 from rfl] at joint
  obtain ⟨width, value, count, waste⟩ := joint
  obtain ⟨y, good, frontier, bits, garbage, len, glen⟩ :=
    compile_ok (qs := qs) wire Leaf.rec60.τ 77 117 77 2908 117 8802 x (by decide) hw h
      count width waste
  exact ⟨y, good, frontier, bits, garbage, len, glen,
    (congrArg HeapSweep.value bits).trans value, good.t, good.rev, good.erase⟩

private theorem Good.measured [MeasureClass qs] {n m k : ℕ} {p : NProg} {x y : qs.Basis}
    (g : Good qs n m p k x y) (pre : Record) :
    let pair : NProg := p ++ NProg.adj p
    let Ψ : MState qs := fun r => if r = pre then qs.ket x else 0
    pair.numMeas = k ∧ Forward.OK pair Ψ ∧
      ∀ r : Record, pair.toX.eval Ψ r =
        if r.length = pre.length + k ∧ r.take pre.length = pre then
          ((1 / Real.sqrt 2 : ℝ) : ℂ)^k • qs.ket x else 0 := by
  have roundTrip := g.run.measured_round_trip_at g.pure g.cl pre
  have count : p.numMeas + (NProg.adj p).numMeas = k := by
    rw [g.meas, g.erase, Nat.zero_add]
  rw [count] at roundTrip
  exact roundTrip

theorem wired60_measured [MeasureClass qs] (x : qs.Basis) (h : Clean 77 x) (pre : Record) :
    let p := (compileHeap (fun j => 76-j) Leaf.rec60.τ 77 117 77).prog
    let pair : NProg := p ++ NProg.adj p
    let Ψ : MState qs := fun r => if r = pre then qs.ket x else 0
    pair.numMeas = 2908 ∧ Forward.OK pair Ψ ∧
      ∀ r : Record, pair.toX.eval Ψ r =
        if r.length = pre.length + 2908 ∧ r.take pre.length = pre then
          ((1 / Real.sqrt 2 : ℝ) : ℂ)^2908 • qs.ket x else 0 := by
  obtain ⟨_, good, _⟩ := wired60 (qs := qs) x h
  exact good.measured pre

/-- A set sign control on the zero basis survives the whole forward word. -/
theorem wired60_witness :
    let r := compileHeap (fun j => 76-j) Leaf.rec60.τ 77 117 77
    ∃ x y : qs.Basis, Clean 77 x ∧ RegEncoding.bit 0 x = true ∧
      Good qs 77 r.next r.prog 2908 x y ∧ RegEncoding.bit 0 y = true := by
  intro r
  let x : qs.Basis := RegEncoding.writeNat (qubitReg 0) 1 RegEncoding.zero
  have readBit (q : ℕ) : RegEncoding.bit q x =
      if q = 0 then true else RegEncoding.bit q (RegEncoding.zero : qs.Basis) :=
    sf_bit_wq 0 q true RegEncoding.zero
  have sign : RegEncoding.bit 0 x = true := by simp [readBit]
  have clean : Clean 77 x := by
    intro q hq
    rw [readBit, if_neg (by omega : q ≠ 0), RegEncoding.bit_zero]
  obtain ⟨y, good, _⟩ := wired60 (qs := qs) x clean
  exact ⟨x, y, clean, sign, good, (good.frame 0 (.inl (by decide))).trans sign⟩

end Shor.VE2.Native.Wired
