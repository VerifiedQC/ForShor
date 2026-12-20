import ForShor.Extensions.VE2.FamilyViews

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.GeneralLeaf

open Borrowed Leaf NativeBody BasisTrace
open scoped Classical
noncomputable section

section BBody
variable (w A : ℕ) (H : Wired.Heap)

theorem reads_after (x : ℕ → Bool) (Y : ℕ) (s t : Model.qs.Basis) (hp : Ports A H)
    (hs : BodyReads w A H x Y s) (hf : Frame (view w A H 0) s t) :
    BodyReads w A H x Y t := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    refine (hf (xWire w H i) ?_).trans (hs.control i hi)
    intro d hd
    rw [low_port w A H 0 d hd]
    unfold xWire catStart
    omega
  · intro j hj
    have index : A - 1 - j < H.bits.length := by rw [hp.length]; omega
    have bound : yWire A H j < H.next := by
      rw [yWire, List.getD_eq_getElem _ _ index]
      exact hp.bound _ (List.getElem_mem index)
    refine (hf (yWire A H j) ?_).trans (hs.heap j hj)
    intro d hd
    rw [low_port w A H 0 d hd]
    unfold catStart
    omega
  · intro k hk
    refine (hf (catStart w H + 33 + k) ?_).trans (hs.scratch k hk)
    intro d hd
    rw [low_port w A H 0 d hd]
    omega

theorem rows_trace (Y L : ℕ) (x : ℕ → Bool) (s : Model.qs.Basis) (is : List ℕ)
    (hw : 77 ≤ w) (hA : w + 40 ≤ A) (hp : Ports A H) (hs : BodyReads w A H x Y s)
    (hl : Low (view w A H 0) s L) (hi : ∀ i ∈ is, i < w) :
    let ps := is.map (PhaseFamily.dataRow w A Y x) ++ [PhaseFamily.operand A Y 0 true]
    let out := PhaseFuse.run L ps
    let t := sf_runB (rows w A H is) s
    Trace (rows w A H is) s t out.2 ∧ Frame (view w A H 0) s t ∧
      Low (view w A H 0) t out.1 := by
  have runHead (n : ℕ) (p : ℕ × Bool) (ps : List (ℕ × Bool)) :
      PhaseFuse.run n (p :: ps) =
        let tail := PhaseFuse.run (PhaseFuse.low n p.1 p.2) ps
        (tail.1, Grad.kick 3 (PhaseFuse.eighth n p.1 p.2 : ℤ) * tail.2) := by
    obtain ⟨a, cin⟩ := p
    rw [PhaseFuse.run]
  induction is generalizing L s with
  | nil =>
    simp only [rows, List.flatMap_nil, List.map_nil, List.nil_append, runHead,
      PhaseFuse.run, mul_one]
    exact row_trace w A H 0 Y L x true s hw hA (by omega) hp hs hl
  | cons i is ih =>
    obtain ⟨head, frame, low⟩ := row_trace w A H i Y L x false s hw hA
      (hi i List.mem_cons_self) hp hs hl
    have reads := reads_after w A H x Y s _ hp hs frame
    obtain ⟨tail, rest, finalLow⟩ := ih _ _ reads low
      (fun j hj => hi j (List.mem_cons_of_mem i hj))
    simp only [rows, List.flatMap_cons, List.append_assoc, List.map_cons, List.cons_append, runHead]
    rw [sf_runB_append (emitRow w A H i false)]
    exact ⟨head.append tail, fun r hr => (rest r hr).trans (frame r hr), finalLow⟩

theorem parity_trace_list (Y : ℕ) (s : Model.qs.Basis) (js : List ℕ)
    (hy : ∀ j ∈ js, RegEncoding.bit (yWire A H j) s = Y.testBit (A - 1 - j)) :
    Trace (parity A H js) s s
      (Grad.kick 33 ((((js.map fun j => (Y.testBit (A - 1 - j)).toNat).sum : ℕ) : ℤ) * 2 ^ 32)) := by
  unfold parity
  induction js with
  | nil => simpa [PhaseFuse.kick_zero] using Trace.nil s
  | cons j js ih =>
    have head := Trace.rot s (yWire A H j) 1 false
    rw [positive_rot s _ 1 33 (2 ^ 32) (by norm_num [rotAngle, Angle.toReal] <;> ring),
      hy j List.mem_cons_self] at head
    have tail := ih (fun k hk => hy k (List.mem_cons_of_mem j hk))
    rw [List.map_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_mul, PhaseFuse.kick_add]
    exact head.append tail

theorem body_trace (Y L : ℕ) (x : ℕ → Bool) (s : Model.qs.Basis)
    (hw : 77 ≤ w) (hA : w + 40 ≤ A) (hp : Ports A H) (hs : BodyReads w A H x Y s)
    (hl : Low (view w A H 0) s L) :
    let t := sf_runB (body w A H) s
    Trace (body w A H) s t (bodyFactor w A Y L x) ∧ Frame (view w A H 0) s t ∧
      Low (view w A H 0) t (PhaseFuse.run L (PhaseFamily.inputs w A Y x)).1 := by
  intro t
  let u := sf_runB (rows w A H (List.range w)) s
  obtain ⟨data, frame, low⟩ := rows_trace w A H Y L x s (List.range w) hw hA hp hs hl
    (fun _ h => List.mem_range.mp h)
  have restored := reads_after w A H x Y s u hp hs frame
  have rotations := parity_trace_list A H Y u (List.range (w - 1)) (by
    intro j hj
    have h := List.mem_range.mp hj
    exact restored.heap j (by omega))
  rw [parity_reduce] at rotations
  have full := data.append rotations
  have endpoint : t = u := sf_runB_eq_of_bits (body w A H) s u
    (fun r => congrFun full.bits.symm r)
  rw [endpoint]
  exact ⟨full, frame, low⟩
end BBody

end
end Shor.VE2.Native.GeneralLeaf
