import ForShor.Extensions.VE2.BodyAdd
import ForShor.Extensions.VE2.BodyMask

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.NativeBody

open BasisTrace Borrowed Leaf
open scoped Classical

variable {B : Type*} [RegEncoding B]

theorem row_step (q : ℕ → ℕ) (i Y L : ℕ) (x : ℕ → Bool) (corr : Bool) (s : B)
    (hq : Distinct q) (hi : i < 77) (hs : Reads q x Y s) (hl : Low q s L) :
    let m := if corr then true else if i = 76 then x i else !(x i)
    let p := PhaseJoint.operand Y i m
    let t := sf_runB (Fused60.row q i corr) s
    Trace (Fused60.row q i corr) s t (Grad.kick 3 (PhaseFuse.eighth L p.1 p.2 : ℤ)) ∧
      Frame q s t ∧ Low q t (PhaseFuse.low L p.1 p.2) := by
  intro m p t
  let u := sf_runB (Fused60.invert q i corr) s
  let v := sf_runB (Fused60.add q i) u
  obtain ⟨first, mask⟩ := invert_mask q i corr s hq hi
  have signedMask : Masked q i m s u := by
    simpa only [hs.control i hi] using mask
  obtain ⟨lowU, clearU, guardU, wordU⟩ := decode q i Y L x m s u hq hi hs hl signedMask
  obtain ⟨add, frameUV, lowV⟩ := add_step q i L p.1 p.2 u hq hi lowU clearU guardU wordU
  obtain ⟨last, frame, bits⟩ := unmask_frame q i corr s u v hq hi mask frameUV
  have endpoint : t = sf_runB (Fused60.invert q i corr) v := by
    unfold t Fused60.row
    rw [sf_runB_append, sf_runB_append]
  rw [endpoint]
  refine ⟨?_, frame, lowV.bound, fun d hd => (bits d hd).trans (lowV.bits d hd)⟩
  simpa only [Fused60.row, one_mul, mul_one] using (first.append add).append last

theorem rows_step (q : ℕ → ℕ) (Y L : ℕ) (x : ℕ → Bool) (s : B) (indices : List ℕ)
    (hq : Distinct q) (hs : Reads q x Y s) (hl : Low q s L) (hi : ∀ i ∈ indices, i < 77) :
    let prog := indices.flatMap (fun i => Fused60.row q i false) ++ Fused60.row q 0 true
    let ps := (indices.map fun i => PhaseJoint.operand Y i (if i = 76 then x i else !(x i))) ++
      [PhaseJoint.operand Y 0 true]
    let out := PhaseFuse.run L ps
    let t := sf_runB prog s
    Trace prog s t out.2 ∧ Frame q s t ∧ Low q t out.1 := by
  have runHead (n : ℕ) (p : ℕ × Bool) (ps : List (ℕ × Bool)) :
      PhaseFuse.run n (p :: ps) =
        let tail := PhaseFuse.run (PhaseFuse.low n p.1 p.2) ps
        (tail.1, Grad.kick 3 (PhaseFuse.eighth n p.1 p.2 : ℤ) * tail.2) := by
    obtain ⟨a, cin⟩ := p
    rw [PhaseFuse.run]
  induction indices generalizing L s with
  | nil =>
    -- The correction is a real row even when there are no data rows.
    simp only [List.flatMap_nil, List.map_nil, List.nil_append, runHead, PhaseFuse.run, mul_one]
    exact row_step q 0 Y L x true s hq (by decide) hs hl
  | cons i indices ih =>
    obtain ⟨head, frame, low⟩ := row_step q i Y L x false s hq (hi i List.mem_cons_self) hs hl
    have reads := reads_frame q x Y s _ hq hs frame
    obtain ⟨tail, rest, finalLow⟩ := ih _ _ reads low (fun j hj => hi j (List.mem_cons_of_mem i hj))
    simp only [List.flatMap_cons, List.append_assoc, List.map_cons, List.cons_append, runHead]
    -- Keep the tail and its correction together, as in the induction hypothesis.
    rw [sf_runB_append (Fused60.row q i false)]
    exact ⟨head.append tail, fun r hr => (rest r hr).trans (frame r hr), finalLow⟩

theorem body_trace (q : ℕ → ℕ) (Y L : ℕ) (x : ℕ → Bool) (s : B)
    (hq : Distinct q) (hs : Reads q x Y s) (hl : Low q s L) :
    let out := PhaseFuse.run L (PhaseJoint.inputs Y x)
    let t := sf_runB (Fused60.body q) s
    Trace (Fused60.body q) s t (out.2 * Grad.kick 33 ((PhaseRows.finalParity Y : ℤ) * 2 ^ 32)) ∧
      Frame q s t ∧ Low q t out.1 := by
  intro out t
  let rows := (List.range 77).flatMap (fun i => Fused60.row q i false) ++ Fused60.row q 0 true
  let u := sf_runB rows s
  obtain ⟨data, frame, low⟩ := rows_step q Y L x s (List.range 77) hq hs hl
    (fun _ h => List.mem_range.mp h)
  have restored := reads_frame q x Y s u hq hs frame
  have parity := parity_trace q Y u (fun j hj => restored.heap j (by omega))
  have full := data.append parity
  have endpoint : t = u := sf_runB_eq_of_bits (Fused60.body q) s u
    (fun r => congrFun full.bits.symm r)
  rw [endpoint]
  exact ⟨full, frame, low⟩

theorem body_measured_at {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] (q : ℕ → ℕ) (x z : ℕ → Bool) (L : ℕ) (s : qs.Basis)
    (hq : Distinct q) (hs : Reads q x (encY rec60.τ rec60.wz rec60.A z) s)
    (hl : Low q s L) (pre : Record) (c : ℂ) :
    let ps := PhaseJoint.inputs (encY rec60.τ rec60.wz rec60.A z) x
    let out := PhaseFuse.run L ps
    let t := sf_runB (Fused60.body q) s
    let target := Borrowed.word 33 (leafTurn rec60.τ rec60.wx rec60.wz rec60.A rec60.b x z)
    let Ψ : MState qs := fun r => if r = pre then
      (c * Grad.kick 33 (-(L : ℤ))) • qs.ket s else 0
    Frame q s t ∧ Low q t out.1 ∧
      out.1 = (L + (ps.map fun p => p.1 + p.2.toNat).sum) % 2 ^ 30 ∧
      Forward.OK (Fused60.body q) Ψ ∧ ∀ r : Record, (Fused60.body q).toX.eval Ψ r =
        if r.length = pre.length + 2340 ∧ r.take pre.length = pre then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2340 •
            ((c * (Grad.kick 33 target * Grad.kick 33 (-(out.1 : ℤ)))) • qs.ket t)
        else 0 := by
  intro ps out t target Ψ
  let Y := encY rec60.τ rec60.wz rec60.A z
  let parity := Grad.kick 33 ((PhaseRows.finalParity Y : ℤ) * 2 ^ 32)
  let incoming := Grad.kick 33 (-(L : ℤ))
  obtain ⟨_, bounds, joint⟩ := PhaseJoint.all_rows x z L hl.bound
  obtain ⟨trace, frame, low⟩ := body_trace q Y L x s hq hs hl
  change Trace (Fused60.body q) s t (out.2 * parity) at trace
  obtain ⟨legal, branches⟩ := Trace.measured_at (qs := qs) trace pre (c * incoming)
  refine ⟨frame, low, (PhaseFuse.phaseFuse_list L ps hl.bound bounds).1, legal, ?_⟩
  have weighted : (c * incoming) • ((out.2 * parity) • qs.ket t) =
      (c * (Grad.kick 33 target * Grad.kick 33 (-(out.1 : ℤ)))) • qs.ket t := by
    rw [smul_smul, mul_assoc c, ← mul_assoc incoming]
    exact congrArg (fun a : ℂ => (c * a) • qs.ket t) joint
  intro r
  have branch := branches r
  rw [(Fused60.body_counts q).2, weighted] at branch
  exact branch

end Shor.VE2.Native.NativeBody
