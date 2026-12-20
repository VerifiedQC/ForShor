import ForShor.Extensions.VE2.FamilyViews
import ForShor.Extensions.VE2.LoweredCountsQ

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open Borrowed Leaf NativeBody BasisTrace
open scoped Classical
noncomputable section

section CHeap
variable (τ : ℚ) (w wz A : ℕ) (H : Wired.Heap)

theorem direct_realized (hA : 1 ≤ A) :
    let D := direct τ wz A
    let k := directAnds τ wz A
    Realized τ wz A D ∧ D.prog.tcost = 4 * k ∧ (NProg.adj D.prog).tcost = 0 ∧
      D.prog.numMeas = 0 ∧ (NProg.adj D.prog).numMeas = k := by
  intro D k
  have hw : ∀ j < wz, zWire wz j < wz := by
    intro j hj
    unfold zWire
    omega
  obtain ⟨len, ports⟩ := Wired.compile_ports (zWire wz) τ wz A wz
  let a : Model.qs.Basis := RegEncoding.zero
  have clean : Wired.Clean wz a := by
    intro q _
    unfold a
    rw [RegEncoding.bit_zero]
  obtain ⟨_, good, _⟩ := Wired.heapFamily (qs := Model.qs) (zWire wz) τ wz A wz a hA hw clean
  have count := (Wired.heapFamily_sweep_counts τ wz A
    (fun j => RegEncoding.bit (zWire wz j) a) (fun _ => false)).1
  refine ⟨?_, good.t.trans (congrArg (fun d : ℕ => 4 * d) count), good.rev, good.meas,
    good.erase.trans count⟩
  refine ⟨good.mono, ⟨len, ports.1, fun q hq => (ports.2 q hq).2⟩,
    fun q hq => (ports.2 q hq).1, good.pure, good.cl, good.bound, ?_⟩
  intro s hs
  obtain ⟨b, g, _, _, _, _, _, _, value, _⟩ :=
    Wired.heapFamily (qs := Model.qs) (zWire wz) τ wz A wz s hA hw hs
  exact ⟨b, g.run, value⟩

theorem live_forward (hr : Realized τ wz A H) (x z : ℕ → Bool) (s : Model.qs.Basis) (L : ℕ)
    (hs : Live w wz H x z s) (hl : Low (view w A H 0) s L) :
    let u := sf_runB H.prog s
    EncodeY.Runs Model.qs H.prog s u ∧
      (∀ q, H.next ≤ q → RegEncoding.bit q u = RegEncoding.bit q s) ∧
      BodyReads w A H x (encY τ wz A z) u ∧ Low (view w A H 0) u L := by
  intro u
  let a : Model.qs.Basis := fun q => if q < wz then RegEncoding.bit q s else false
  have clean : Wired.Clean wz a := by
    intro q hq
    change (if q < wz then RegEncoding.bit q s else false) = false
    exact if_neg (Nat.not_lt.mpr hq)
  have agree : ∀ q < H.next, RegEncoding.bit q s = RegEncoding.bit q a := by
    intro q hq
    by_cases h : q < wz
    · change RegEncoding.bit q s = (if q < wz then RegEncoding.bit q s else false)
      exact (if_pos h).symm
    · have hq' := Nat.le_of_not_lt h
      exact (hs.clean q hq' hq).trans (clean q hq').symm
  obtain ⟨b, run, value⟩ := hr.encode a clean
  obtain ⟨live, inside, outside⟩ := run.transport hr.cl hr.bound agree
  have wires : Wired.readBits u H.bits = Wired.readBits b H.bits := by
    unfold Wired.readBits
    exact List.map_congr_left fun q hq => inside q (hr.ports.bound q hq)
  have encoded : HeapSweep.value (Wired.readBits u H.bits) = encY τ wz A z := by
    rw [wires, value]
    unfold encY
    apply congrArg (fun l : List ℕ => l.sum % 2 ^ A)
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    have hz : zWire wz j < wz := by unfold zWire; omega
    have bit := (agree _ (lt_of_lt_of_le hz hr.mono)).symm.trans (hs.source j hj')
    change (if RegEncoding.bit (zWire wz j) a then encC τ wz A j else 0) =
      (if z j then encC τ wz A j else 0)
    rw [bit]
  refine ⟨live, outside, ⟨?_, ?_, ?_⟩, hl.bound, ?_⟩
  · intro i hi
    exact (outside (xWire w H i) (by unfold xWire; omega)).trans (hs.control i hi)
  · intro j hj
    have idx : A - 1 - j < H.bits.length := by rw [hr.ports.length]; omega
    unfold yWire
    rw [Wired.readBits_testBit u H.bits _ idx, encoded]
  · intro d hd
    exact (outside (catStart w H + 33 + d) (by unfold catStart; omega)).trans (hs.scratch d hd)
  · intro d hd
    have le : H.next ≤ view w A H 0 (226 - d) := by
      rw [low_port w A H 0 d hd]
      unfold catStart
      omega
    exact (outside _ le).trans (hl.bits d hd)
end CHeap

section DLedger
variable (w A : ℕ) (H : Wired.Heap)

set_option maxHeartbeats 800000 in
theorem row_within (q : ℕ → ℕ) (i n : ℕ) (corr : Bool) (hi : i < 77)
    (hq : ∀ j < 258, q j < n) : Within (fun r => r < n) (Fused60.row q i corr) := by
  have inv : Within (fun r => r < n) (Fused60.invert q i corr) := by
    let wires := ((List.range 32).map fun d => q (108 + i - d)) ++ [q 227, q (109 + i)]
    let sign : NProg := if i = 76 then [] else [.x (q (76 - i))]
    have hw : ∀ r ∈ wires, r < n := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr
        exact hq _ (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> apply hq <;> omega
    have ctrl := hq (76 - i) (by omega)
    have hs : Within (fun r => r < n) sign := by
      unfold sign
      split <;> simp [Within, NOp.qubits, ctrl]
    change Within (fun r => r < n) (if corr then wires.map NOp.x
      else sign ++ wires.map (NOp.cx (q (76 - i))) ++ sign)
    split
    · apply within_map
      intro r hr
      simp [NOp.qubits, hw r hr]
    · refine within_append (within_append hs (within_map ?_)) hs
      intro r hr
      simp [NOp.qubits, ctrl, hw r hr]
  unfold Fused60.row
  refine within_append (within_append inv ?_) inv
  unfold Fused60.add
  dsimp only
  refine within_append (within_append (within_append ?_ (within_flatMap ?_)) ?_)
    (within_flatMap ?_)
  · simp [Within, NOp.qubits]
    repeat' apply And.intro
    all_goals apply hq <;> omega
  · intro j hj
    have hj' := List.mem_range.mp hj
    simp [Within, NOp.qubits]
    repeat' apply And.intro
    all_goals (try split_ifs) <;> apply hq <;> omega
  · simpa [Within, NOp.qubits] using hq 257 (by decide)
  · intro d hd
    have hd' := List.mem_range.mp (List.mem_reverse.mp hd)
    simp [Within, NOp.qubits]
    repeat' apply And.intro
    all_goals (try split_ifs) <;> apply hq <;> omega

theorem body_counts :
    (body w A H).tcost = 122 * (w + 1) ∧ (body w A H).numMeas = 30 * (w + 1) := by
  have ht := cnt_flatMap_const NOp.tcost (List.range w) (fun i => emitRow w A H i false)
    122 (fun i _ => (Fused60.row_counts (view w A H i) (slot w i) false).1)
  have hm := cnt_flatMap_const NOp.numMeas (List.range w) (fun i => emitRow w A H i false)
    30 (fun i _ => (Fused60.row_counts (view w A H i) (slot w i) false).2)
  obtain ⟨ct, cm⟩ := Fused60.row_counts (view w A H 0) (slot w 0) true
  change cnt NOp.tcost (emitRow w A H 0 true) = 122 at ct
  change cnt NOp.numMeas (emitRow w A H 0 true) = 30 at cm
  change cnt NOp.tcost (body w A H) = 122 * (w + 1) ∧ cnt NOp.numMeas (body w A H) = 30 * (w + 1)
  simp only [body, rows, parity, cnt_append, ht, hm, ct, cm, List.length_range]
  rw [Fused60.cnt_const_map NOp.tcost (List.range (w - 1))
        (fun j => .rot (yWire A H j) 1 false) (by intros; rfl),
      Fused60.cnt_const_map NOp.numMeas (List.range (w - 1))
        (fun j => .rot (yWire A H j) 1 false) (by intros; rfl)]
  constructor <;> omega

theorem program_ledger (τ : ℚ) (wz : ℕ) (hw : 77 ≤ w) (hA : w + 40 ≤ A)
    (hr : Realized τ wz A H) :
    let p := program w A H
    Within (fun q => q < catStart w H + 64) p ∧
      p.tcost = H.prog.tcost + 122 * (w + 1) + (NProg.adj H.prog).tcost ∧
      p.numMeas = H.prog.numMeas + 30 * (w + 1) + (NProg.adj H.prog).numMeas := by
  intro p
  have lift : ∀ q, q < H.next → q < catStart w H + 64 := by
    unfold catStart
    intros
    omega
  have heap := within_mono (S := fun q => q < H.next) (T := fun q => q < catStart w H + 64)
    lift hr.bound
  have row (i : ℕ) (hi : i < w) (corr : Bool) :
      Within (fun q => q < catStart w H + 64) (emitRow w A H i corr) :=
    row_within (view w A H i) (slot w i) _ corr (window w A i hw hA hi).2.2.2.1
      (view_valid w A H i hw hA hi hr.ports).2
  have main : Within (fun q => q < catStart w H + 64) (body w A H) := by
    unfold body rows parity
    refine within_append (within_append (within_flatMap ?_) (row 0 (by omega) true)) (within_map ?_)
    · intro i hi
      exact row i (List.mem_range.mp hi) false
    · intro j hj
      have hj' := List.mem_range.mp hj
      have idx : A - 1 - j < H.bits.length := by rw [hr.ports.length]; omega
      have mem : yWire A H j ∈ H.bits := by
        simp only [yWire, List.getD_eq_getElem _ _ idx]
        exact List.getElem_mem idx
      simp [NOp.qubits, lift _ (hr.ports.bound _ mem)]
  refine ⟨within_append (within_append heap main) (within_adj heap), ?_⟩
  obtain ⟨ht, hm⟩ := body_counts w A H
  simp only [p, program, NProg.tcost_append, NProg.numMeas_append, ht, hm, and_self]

set_option maxRecDepth 10000 in
theorem selected_shapes :
    let ds := Leaf.selected31Records.map dimensions
    ds.length = 155 ∧ ds.all admissible = true := by
  decide +kernel
end DLedger

end
end Shor.VE2.Native.GeneralLeaf
