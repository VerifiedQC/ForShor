import ForShor.Extensions.VE2.BorrowedSelected
import ForShor.Extensions.VE2.ParticipantInstall
import ForShor.Extensions.VE2.ParticipantWinStatic
import ForShor.Extensions.VE2.ParticipantD4ShortFirst
import ForShor.Extensions.VE2.LoweredPeak
import ForShor.Extensions.VE2.LoweredCountsQ

namespace Shor.VE2.Native.RunLayout

open Leaf

theorem wideSelectedBounds : ∀ r ∈ selected31Records,
    1 ≤ r.wx ∧ r.wx ≤ r.A ∧ 1 ≤ r.A ∧ r.A ≤ 370 ∧
    1 ≤ r.wz ∧ r.wz ≤ 654 ∧ r.b = 32 ∧
    r.A + r.A + (r.A - 1) + r.wz + 33 + 32 ≤ 1828 := by
  have bounds : ∀ r ∈ selected31Records,
      r.wx ≤ r.A ∧ r.A ≤ 370 ∧ 1 ≤ r.wz ∧ r.wz ≤ 654 := by
    decide +kernel
  intro r hr
  obtain ⟨hxa, ha, hz, hzu⟩ := bounds r hr
  have hx := D4.selected_widths r hr
  exact ⟨hx, hxa, hx.trans hxa, ha, hz, hzu, Borrowed.selected_precision r hr, by omega⟩

theorem widePrefix (hp : Reg) (A z : ℕ)
    (cap : A + A + (A - 1) + z + 33 + 32 ≤ hp.width) :
    let k := A + A + (A - 1)
    let load := hp.take A
    let acc := (hp.drop A).take A
    let car := (hp.drop (A + A)).take (A - 1)
    let stage := (hp.drop k).take z
    let src := (hp.drop (k + z)).take 33
    let gcar := (hp.drop (k + z + 33)).take 32
    let wires := load.qubits ++ acc.qubits ++ car.qubits ++ stage.qubits ++
      src.qubits ++ gcar.qubits
    load.width = A ∧ acc.width = A ∧ car.width = A - 1 ∧ stage.width = z ∧
    src.width = 33 ∧ gcar.width = 32 ∧
    wires = hp.qubits.take (k + z + 33 + 32) ∧ wires.Nodup := by
  intro k load acc car stage src gcar wires
  have ordered : wires = hp.qubits.take (k + z + 33 + 32) := by
    simp only [wires, load, acc, car, stage, src, gcar, k, Reg.take, Reg.drop,
      ← List.take_add]
  have distinct : wires.Nodup := by
    rw [ordered]
    exact hp.nodup.take
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ordered, distinct⟩ <;>
    simp only [load, acc, car, stage, src, gcar, k, width_take, width_drop] <;>
    apply min_eq_left <;> omega

variable {η : ℝ} {R : RunLayout} {S : ℕ → Setup η} {ws : List ℕ} {i : ℕ}

theorem wideFrame (hw : R.FixedHardware) (h : R.LinkedOn S ws)
    (hi : i < R.sched.length) (n : ℕ) :
    let p := R.hp.qubits.take n
    p.Disjoint R.mainQubits ∧ p.Disjoint (compactWires (S i)) ∧
    p ⊆ R.protectedWires (S i) ∧
    ∀ (B : Type) [RegEncoding B] (b : B) (q : ℕ), q ∈ p →
      read1 (S i) (W1.Frame.flipB q b) = read1 (S i) b ∧
      read2 (S i) (W1.Frame.flipB q b) = read2 (S i) b ∧
      read5 (S i) (W1.Frame.flipB q b) = read5 (S i) b := by
  intro p
  have sub : p ⊆ R.hp.qubits := by
    intro q hq
    exact List.mem_of_mem_take hq
  have frame : p ⊆ R.protectedWires (S i) := by
    intro q hq
    simp only [protectedWires, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (sub hq))))
  refine ⟨?_, ?_, frame, ?_⟩
  · intro q hq hm
    have hn : R.allQubits.Nodup := hw.nodup
    rw [allQubits_eq] at hn
    exact List.disjoint_of_nodup_append hn hm (sub hq)
  · intro q hq hc
    exact LinkedOn.separation hw h hi (List.mem_append_right R.cat.qubits (sub hq)) hc
  · intro B inst b q hq
    exact LinkedOn.d4_reads_on hw h hi (frame hq) b

end Shor.VE2.Native.RunLayout
