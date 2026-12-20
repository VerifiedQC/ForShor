import ForShor.Extensions.VE2.WideBounds
import ForShor.Extensions.VE2.LoweredPeak
import ForShor.Extensions.VE2.ParticipantD4ShortFirst

namespace Shor.VE2.Native.RunLayout

open Leaf

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {ws : List ℕ} {i : ℕ}

/-- Wide: one native lease per selected record, with a separate z staging register. -/
theorem wide (hw : R.FixedHardware) (h : R.LinkedOn S ws) (fit : FitsWindows ws)
    (hi : i < ws.length) (r : Rec) (hr : r ∈ selected31Records) :
    let n := r.A + r.A + (r.A - 1) + r.wz + 33 + 32
    n ≤ 1828 ∧ n ≤ R.hp.width ∧ R.cat.width = r.b + 1 ∧ R.cat.width = 33 ∧
    ∃ load acc car stage src gcar : Reg,
      let y := load.qubits ++ acc.qubits ++ car.qubits
      let grad := src.qubits ++ R.cat.qubits ++ gcar.qubits
      let wires := y ++ stage.qubits ++ src.qubits ++ gcar.qubits
      load.width = r.A ∧ acc.width = r.A ∧ car.width = r.A - 1 ∧
      stage.width = r.wz ∧ src.width = 33 ∧ gcar.width = 32 ∧
      wires = R.hp.qubits.take n ∧ wires.Nodup ∧
      wires.Disjoint R.mainQubits ∧ wires.Disjoint (compactWires (S i)) ∧
      stage.qubits.Disjoint (y ++ grad) ∧ R.cat.qubits.Disjoint wires ∧
      Within (fun q => q ∈ y) (addN load.qubits acc.qubits car.qubits) ∧
      Within (fun q => q ∈ grad) (addN src.qubits R.cat.qubits gcar.qubits) ∧
      Within (fun q => q ∈ grad) (gradAddN src.qubits R.cat.qubits (gcar.qubits.take 31)) ∧
      ∀ (B : Type) [RegEncoding B] (b : B) (q : ℕ), q ∈ wires →
        read1 (S i) (W1.Frame.flipB q b) = read1 (S i) b ∧
        read2 (S i) (W1.Frame.flipB q b) = read2 (S i) b ∧
        read5 (S i) (W1.Frame.flipB q b) = read5 (S i) b := by
  intro n
  obtain ⟨_, _, _, _, _, _, hb, bound⟩ := wideSelectedBounds r hr
  have cap : n ≤ R.hp.width := bound.trans (le_trans (by decide : 1828 ≤ 16395) hw.hp)
  have cat : R.cat.width = 33 := hw.cat
  refine ⟨bound, cap, by rw [hb]; exact cat, cat, ?_⟩
  let k := r.A + r.A + (r.A - 1)
  let load := R.hp.take r.A
  let acc := (R.hp.drop r.A).take r.A
  let car := (R.hp.drop (r.A + r.A)).take (r.A - 1)
  let stage := (R.hp.drop k).take r.wz
  let src := (R.hp.drop (k + r.wz)).take 33
  let gcar := (R.hp.drop (k + r.wz + 33)).take 32
  refine ⟨load, acc, car, stage, src, gcar, ?_⟩
  intro y grad wires
  obtain ⟨hl, ha, hc, hz, hs, hg, hpfx, hnd⟩ := widePrefix R.hp r.A r.wz cap
  change wires = R.hp.qubits.take n at hpfx
  change wires.Nodup at hnd
  have hi' : i < R.sched.length := by rw [h.sched]; exact hi
  obtain ⟨hmain, hcompact, _, hreads⟩ := wideFrame hw h hi' n
  rw [← hpfx] at hmain hcompact hreads
  have hcat : R.cat.qubits.Disjoint wires := by
    intro q hq hwire
    apply hmain hwire
    simp [mem_main, hq]
  refine ⟨hl, ha, hc, hz, hs, hg, hpfx, hnd, hmain, hcompact, ?_, hcat, ?_, ?_, ?_, hreads⟩
  · -- Each cut excludes staging from a different part of the arithmetic footprint.
    have ndSrc := (List.nodup_append.mp hnd).1
    have ndStage := (List.nodup_append.mp ndSrc).1
    intro q hstage hmem
    have hys : q ∈ y ++ stage.qubits := List.mem_append_right _ hstage
    have hysu : q ∈ y ++ stage.qubits ++ src.qubits := List.mem_append_left _ hys
    rcases List.mem_append.mp hmem with hy | hgrad
    · exact List.disjoint_of_nodup_append ndStage hy hstage
    rcases List.mem_append.mp hgrad with hsc | hgc
    · rcases List.mem_append.mp hsc with hsrc | hct
      · exact List.disjoint_of_nodup_append ndSrc hys hsrc
      · exact hcat hct (List.mem_append_left _ hysu)
    · exact List.disjoint_of_nodup_append hnd hysu hgc
  · change load.qubits.length = r.A at hl
    change acc.qubits.length = r.A at ha
    change car.qubits.length = r.A - 1 at hc
    exact within_addN load.qubits acc.qubits car.qubits (by simp [ha, hl]) (by simp [ha, hc])
      (fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx))
      (fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx))
      (fun _ hx => List.mem_append_right _ hx)
  · change src.qubits.length = 33 at hs
    change R.cat.qubits.length = 33 at cat
    change gcar.qubits.length = 32 at hg
    exact within_addN src.qubits R.cat.qubits gcar.qubits (by simp [cat, hs]) (by simp [cat, hg])
      (fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx))
      (fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx))
      (fun _ hx => List.mem_append_right _ hx)
  · -- The specialized adder uses only the first 31 of the 32 reserved carries.
    change src.qubits.length = 33 at hs
    change R.cat.qubits.length = 33 at cat
    change gcar.qubits.length = 32 at hg
    exact within_gradAddN src.qubits R.cat.qubits (gcar.qubits.take 31)
      (by simp [hs]) (by simp [cat]) (by rw [List.length_take, hg, cat] <;> decide)
      (fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx))
      (fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx))
      (fun _ hx => List.mem_append_right _ (List.mem_of_mem_take hx))

theorem wideNonvacuous :
    FitsWindows LayoutNV.shortFirst ∧ 0 < LayoutNV.shortFirst.length ∧
    rec0 ∈ selected31Records ∧ rec0.A + rec0.A + (rec0.A - 1) + rec0.wz + 33 + 32 = 1828 ∧
    ∃ (ε : ℝ) (T : ℕ → Setup ε) (L : RunLayout),
      L.FixedHardware ∧ L.LinkedOn T LayoutNV.shortFirst := by
  refine ⟨LayoutNV.shortFirst_fits, ?_, ?_, rfl, ?_⟩
  · rw [LayoutNV.shortFirst_length]
    decide
  · unfold selected31Records
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.Mem.head _
  · obtain ⟨T, L, _, hw, inst, _⟩ :=
      LayoutNV.structural_on LayoutNV.shortFirst LayoutNV.shortFirst_fits
    exact ⟨_, T, L, hw, inst.linked⟩

end Shor.VE2.Native.RunLayout
