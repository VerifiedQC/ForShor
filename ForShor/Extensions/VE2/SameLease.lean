import ForShor.Extensions.VE2.Footprint
import ForShor.Extensions.VE2.OutputPorts
import ForShor.Extensions.VE2.NativeBody

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.Fused60

open Borrowed Leaf NativeBody
open scoped Classical

-- Only the isolated witness is zero above z. Its output is never used as the live ket.
private theorem isolated_heap (s : Model.qs.Basis) (z : ℕ → Bool)
    (hz : ∀ j < 77, RegEncoding.bit (76 - j) s = z j)
    (clean : ∀ r, 77 ≤ r → r < 8996 → RegEncoding.bit r s = false) :
    let a : Model.qs.Basis := fun r => if r < 77 then RegEncoding.bit r s else false
    (∀ r < 8996, RegEncoding.bit r s = RegEncoding.bit r a) ∧
      ∃ b, Wired.Good Model.qs 77 8996 heap.prog 2908 a b ∧
        HeapSweep.value (Wired.readBits b heap.bits) = encY rec60.τ rec60.wz rec60.A z := by
  intro a
  have ha : Wired.Clean 77 a := by
    intro r hr
    change (if r < 77 then RegEncoding.bit r s else false) = false
    exact if_neg (Nat.not_lt.mpr hr)
  have agree : ∀ r < 8996, RegEncoding.bit r s = RegEncoding.bit r a := by
    intro r hr
    by_cases h : r < 77
    · change RegEncoding.bit r s = (if r < 77 then RegEncoding.bit r s else false)
      exact (if_pos h).symm
    · exact (clean r (Nat.le_of_not_lt h) hr).trans (ha r (Nat.le_of_not_lt h)).symm
  obtain ⟨b, good, frontier, _, _, _, _, value, _⟩ := Wired.wired60 (qs := Model.qs) a ha
  change Wired.Good Model.qs 77 heap.next heap.prog 2908 a b at good
  change heap.next = 8996 at frontier
  rw [frontier] at good
  refine ⟨agree, b, good, value.trans ?_⟩
  change encY rec60.τ 77 117 (fun j => RegEncoding.bit (76 - j) a) = encY rec60.τ 77 117 z
  unfold encY
  apply congrArg (fun l : List ℕ => l.sum % 2 ^ 117)
  apply List.map_congr_left
  intro j hj
  have h : j < 77 := List.mem_range.mp hj
  have bit := (agree (76 - j) (by omega)).symm.trans (hz j h)
  change (if RegEncoding.bit (76 - j) a then encC rec60.τ 77 117 j else 0) =
    (if z j then encC rec60.τ 77 117 j else 0)
  rw [bit]

private theorem low_port (ys : List ℕ) (d : ℕ) (hd : d < 30) :
    place ys (226 - d) = 9105 - d := by
  unfold place
  rw [if_neg (by omega), if_neg (by omega)]
  omega

-- Parameters are the two footprint conclusions needed on the live input and
-- the port bound. The heap value is transferred on the actual list of wires.
private theorem live_reads (s u b : Model.qs.Basis) (x : ℕ → Bool) (Y L : ℕ)
    (ports : ∀ r ∈ heap.bits, r < 8996)
    (value : HeapSweep.value (Wired.readBits b heap.bits) = Y)
    (inside : ∀ r < 8996, RegEncoding.bit r u = RegEncoding.bit r b)
    (outside : ∀ r, 8996 ≤ r → RegEncoding.bit r u = RegEncoding.bit r s)
    (hx : ∀ i < 77, RegEncoding.bit (8996 + (76 - i)) s = x i)
    (he : RegEncoding.bit 9106 s = false)
    (hc : ∀ d < 30, RegEncoding.bit (9107 + d) s = false)
    (hl : Low (place heap.bits) s L) :
    HeapSweep.value (Wired.readBits u heap.bits) = Y ∧
      (∀ i < 77, RegEncoding.bit (8996 + (76 - i)) u = x i) ∧
      RegEncoding.bit 9106 u = false ∧
      (∀ d < 30, RegEncoding.bit (9107 + d) u = false) ∧ Low (place heap.bits) u L := by
  have wires : Wired.readBits u heap.bits = Wired.readBits b heap.bits := by
    unfold Wired.readBits
    exact List.map_congr_left fun r hr => inside r (ports r hr)
  refine ⟨(congrArg HeapSweep.value wires).trans value, ?_, (outside 9106 (by omega)).trans he,
    ?_, hl.bound, ?_⟩
  · intro i hi
    exact (outside _ (Nat.le_add_right 8996 (76 - i))).trans (hx i hi)
  · intro d hd
    exact (outside (9107 + d) (by omega)).trans (hc d hd)
  · intro d hd
    exact (outside (place heap.bits (226 - d)) (by rw [low_port _ d hd]; omega)).trans
      (hl.bits d hd)

-- Undo from v, not u: the thirty low catalyst bits may now differ.
private theorem restore_heap (s u v : Model.qs.Basis) (L' : ℕ)
    (run : EncodeY.Runs Model.qs heap.prog s u)
    (cl : ∀ o ∈ heap.prog, sf_Cl o)
    (bound : Within (fun r => r < 8996) heap.prog)
    (outside : ∀ r, 8996 ≤ r → RegEncoding.bit r u = RegEncoding.bit r s)
    (frame : Frame (place heap.bits) u v) (low : Low (place heap.bits) v L') :
    let t := sf_runB (NProg.adj heap.prog) v
    EncodeY.Runs Model.qs (NProg.adj heap.prog) v t ∧
      (∀ r < 8996, RegEncoding.bit r t = RegEncoding.bit r s) ∧
      (∀ r, 8996 ≤ r → RegEncoding.bit r t = RegEncoding.bit r v) ∧
      Frame (place heap.bits) s t ∧ Low (place heap.bits) t L' := by
  have agree : ∀ r < 8996, RegEncoding.bit r v = RegEncoding.bit r u := by
    intro r hr
    apply frame r
    intro d hd
    rw [low_port _ d hd]
    omega
  have undo := EncodeY.Runs.transport_adjoint run cl bound agree
  obtain ⟨inverse, inside, above⟩ := undo
  intro t
  refine ⟨inverse, inside, above, ?_, low.bound, ?_⟩
  · intro r hr
    by_cases h : r < 8996
    · exact inside r h
    · have h' := Nat.le_of_not_lt h
      exact (above r h').trans ((frame r hr).trans (outside r h'))
  · intro d hd
    exact (above (place heap.bits (226 - d)) (by rw [low_port _ d hd]; omega)).trans
      (low.bits d hd)

-- Keep the words symbolic while composing the three coherent evaluations.
theorem compose_words (p b : NProg) (s u v t : Model.qs.Basis) (α : ℂ)
    (run : EncodeY.Runs Model.qs p s u) (pure : p.Pure)
    (trace : BasisTrace.Trace b u v α) (undo : EncodeY.Runs Model.qs (NProg.adj p) v t) :
    let all := p ++ b ++ NProg.adj p
    NProg.Pure all ∧ AndOK all (Model.qs.ket s) ∧ Forward.CohOK all (Model.qs.ket s) ∧
      LowerGateClass.evalL (qs := Model.qs) (NProg.coh all) (Model.qs.ket s) = α • Model.qs.ket t := by
  dsimp only
  obtain ⟨bodyPure, bodyKet, bodyAdj, bodyComp⟩ := BasisTrace.Trace.sound (qs := Model.qs) trace
  have beforeUndo : LowerGateClass.evalL (qs := Model.qs)
      (NProg.coh (p ++ b)) (Model.qs.ket s) = α • Model.qs.ket v := by
    rw [sf_coh_append, run.ket, bodyKet]
  refine ⟨pure_append (pure_append pure bodyPure) (pure_adj pure), ?_, ?_, ?_⟩
  · rw [sf_andOK_append, beforeUndo, sf_andOK_append, run.ket]
    exact ⟨⟨run.adjoints, bodyAdj⟩, andOK_smul (NProg.adj p) α undo.adjoints⟩
  · rw [Forward.coh_append, beforeUndo, Forward.coh_append, run.ket]
    exact ⟨⟨run.computes, bodyComp⟩, Forward.coh_smul (NProg.adj p) α undo.computes⟩
  · rw [sf_coh_append, beforeUndo, LowerGateClass.evalL_smul, undo.ket]

-- The body trace is derived here, not supplied by the caller.
private theorem coherent_leaf (s u : Model.qs.Basis) (x : ℕ → Bool) (Y L : ℕ)
    (run : EncodeY.Runs Model.qs heap.prog s u) (pure : heap.prog.Pure)
    (cl : ∀ o ∈ heap.prog, sf_Cl o)
    (bound : Within (fun r => r < 8996) heap.prog)
    (outside : ∀ r, 8996 ≤ r → RegEncoding.bit r u = RegEncoding.bit r s)
    (distinct : Distinct (place heap.bits)) (reads : Reads (place heap.bits) x Y u)
    (low : Low (place heap.bits) u L) :
    let out := PhaseFuse.run L (PhaseJoint.inputs Y x)
    let α := out.2 * Grad.kick 33 ((PhaseRows.finalParity Y : ℤ) * 2 ^ 32)
    let v := sf_runB (body (place heap.bits)) u
    let t := sf_runB (NProg.adj heap.prog) v
    EncodeY.Runs Model.qs (NProg.adj heap.prog) v t ∧
      Frame (place heap.bits) s t ∧ Low (place heap.bits) t out.1 ∧
      leaf.Pure ∧ AndOK leaf (Model.qs.ket s) ∧ Forward.CohOK leaf (Model.qs.ket s) ∧
      LowerGateClass.evalL (qs := Model.qs) leaf.coh (Model.qs.ket s) = α • Model.qs.ket t := by
  obtain ⟨trace, frame, nextLow⟩ := body_trace (place heap.bits) Y L x u distinct reads low
  have restored := restore_heap s u _ _ run cl bound outside frame nextLow
  intro out α v t
  obtain ⟨undo, _, _, finalFrame, finalLow⟩ := restored
  exact ⟨undo, finalFrame, finalLow,
    compose_words heap.prog (body (place heap.bits)) s u v t α run pure trace undo⟩

private theorem measured_ket (p : NProg) (s t : Model.qs.Basis) (α : ℂ)
    (hp : p.Pure) (ha : AndOK p (Model.qs.ket s)) (hf : Forward.CohOK p (Model.qs.ket s))
    (hk : LowerGateClass.evalL (qs := Model.qs) p.coh (Model.qs.ket s) = α • Model.qs.ket t)
    (pre : Record) (a : ℂ) :
    let Ψ : MState Model.qs := fun r => if r = pre then a • Model.qs.ket s else 0
    Forward.OK p Ψ ∧ ∀ r : Record, p.toX.eval Ψ r =
      if r.length = pre.length + p.numMeas ∧ r.take pre.length = pre then
        ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ p.numMeas • (a • (α • Model.qs.ket t))
      else 0 := by
  intro Ψ
  have occupied : Ψ pre = a • Model.qs.ket s := by simp [Ψ]
  have empty (u : Record) (hu : u ≠ pre) : Ψ u = 0 := by simp [Ψ, hu]
  have support (u : Record) (hu : u.length ≠ pre.length) : Ψ u = 0 :=
    empty u (fun e => hu (congrArg List.length e))
  have legal (u : Record) : AndOK p (Ψ u) ∧ Forward.CohOK p (Ψ u) := by
    by_cases hu : u = pre
    · rw [hu, occupied]
      exact ⟨andOK_smul p a ha, Forward.coh_smul p a hf⟩
    · rw [empty u hu]
      exact ⟨andOK_zero_of p ha, Forward.coh_zero p hf⟩
  have adj : ∀ u, AndOK p (Ψ u) := fun u => (legal u).1
  refine ⟨Forward.of_pure p hp (k := pre.length) (Ψ := Ψ) support adj (fun u => (legal u).2), ?_⟩
  obtain ⟨branch, offLength⟩ := pureAnd (qs := Model.qs) p hp pre.length Ψ support adj
  intro r
  by_cases hl : r.length = pre.length + p.numMeas
  · have he := branch (r.take pre.length) (r.drop pre.length)
      (by rw [List.length_take]; omega) (by rw [List.length_drop]; omega)
    rw [List.take_append_drop] at he
    rw [he]
    by_cases ht : r.take pre.length = pre
    · rw [if_pos (And.intro hl ht), ht, occupied, LowerGateClass.evalL_smul, hk]
    · rw [empty _ ht, MGate.lowGate_evalL_zero_state, smul_zero]
      simp [ht]
  · rw [offLength r hl]
    simp [hl]

/-- SameLease: the exact measured rec60 leaf on one live model basis label.
Only the low catalyst ports 9076..9105 are exempt from the final frame. -/
theorem sameLease (s : Model.qs.Basis) (x z : ℕ → Bool) (L : ℕ)
    (hx : ∀ i < 77, RegEncoding.bit (8996 + (76 - i)) s = x i)
    (hz : ∀ j < 77, RegEncoding.bit (76 - j) s = z j)
    (clean : ∀ r, 77 ≤ r → r < 8996 → RegEncoding.bit r s = false)
    (he : RegEncoding.bit 9106 s = false)
    (hc : ∀ d < 30, RegEncoding.bit (9107 + d) s = false)
    (hl : Low (place heap.bits) s L) (pre : Record) (c : ℂ) :
    let Y := encY rec60.τ rec60.wz rec60.A z
    let ps := PhaseJoint.inputs Y x
    let out := PhaseFuse.run L ps
    let target := Borrowed.word 33 (leafTurn rec60.τ rec60.wx rec60.wz rec60.A rec60.b x z)
    let u := sf_runB heap.prog s
    let v := sf_runB (body (place heap.bits)) u
    let t := sf_runB (NProg.adj heap.prog) v
    let Ψ : MState Model.qs := fun r => if r = pre then
      (c * Grad.kick 33 (-(L : ℤ))) • Model.qs.ket s else 0
    EncodeY.Runs Model.qs heap.prog s u ∧
      EncodeY.Runs Model.qs (NProg.adj heap.prog) v t ∧
      t = sf_runB leaf s ∧ Frame (place heap.bits) s t ∧ Low (place heap.bits) t out.1 ∧
      (∀ i < 77, RegEncoding.bit (8996 + (76 - i)) t = x i) ∧
      (∀ j < 77, RegEncoding.bit (76 - j) t = z j) ∧
      (∀ r, 77 ≤ r → r < 8996 → RegEncoding.bit r t = false) ∧
      (∀ r, 9106 ≤ r → r < 9137 → RegEncoding.bit r t = false) ∧
      (∀ r, 9137 ≤ r → RegEncoding.bit r t = RegEncoding.bit r s) ∧
      out.1 = (L + (ps.map fun p => p.1 + p.2.toNat).sum) % 2 ^ 30 ∧
      leaf.numMeas = 5248 ∧ AndOK leaf (Model.qs.ket s) ∧ Forward.CohOK leaf (Model.qs.ket s) ∧
      Forward.OK leaf Ψ ∧ ∀ r : Record, leaf.toX.eval Ψ r =
        if r.length = pre.length + 5248 ∧ r.take pre.length = pre then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 5248 •
            ((c * (Grad.kick 33 target * Grad.kick 33 (-(out.1 : ℤ)))) • Model.qs.ket t)
        else 0 := by
  -- Bind the exchanged interfaces here; restore_heap uses EncodeY.Runs.transport_adjoint.
  obtain ⟨agree, b, good, value⟩ := isolated_heap s z hz clean
  obtain ⟨run, inside, outside⟩ := EncodeY.Runs.transport good.run good.cl good.bound agree
  obtain ⟨_, ports, _, distinct⟩ := heap_ports
  obtain ⟨yu, xu, eu, cu, lu⟩ := live_reads s _ b x _ L ports value inside outside hx he hc hl
  have reads := heap_reads _ _ x yu xu eu cu
  have joined := coherent_leaf s _ x _ L run good.pure good.cl good.bound outside distinct reads lu
  intro Y ps out target u v t Ψ
  obtain ⟨undo, frame, low, hp, ha, hf, hk⟩ := joined
  have endpoint : t = sf_runB leaf s := by
    unfold leaf
    rw [sf_runB_append, sf_runB_append heap.prog (body (place heap.bits))]
  have keep (r : ℕ) (hr : r < 9076 ∨ 9106 ≤ r) : RegEncoding.bit r t = RegEncoding.bit r s := by
    apply frame r
    intro d hd
    rw [low_port _ d hd]
    omega
  let incoming := Grad.kick 33 (-(L : ℤ))
  let parity := Grad.kick 33 ((PhaseRows.finalParity Y : ℤ) * 2 ^ 32)
  obtain ⟨_, bounds, joint⟩ := PhaseJoint.all_rows x z L hl.bound
  obtain ⟨legal, branches⟩ := measured_ket leaf s t (out.2 * parity) hp ha hf hk pre (c * incoming)
  refine ⟨run, undo, endpoint, frame, low, ?_, ?_, ?_, ?_, ?_,
    (PhaseFuse.phaseFuse_list L ps hl.bound bounds).1, leaf_counts.2, ha, hf, legal, ?_⟩
  · intro i hi
    exact (keep (8996 + (76 - i)) (by omega)).trans (hx i hi)
  · intro j hj
    exact (keep (76 - j) (by omega)).trans (hz j hj)
  · intro r hr hlt
    exact (keep r (by omega)).trans (clean r hr hlt)
  · intro r hr hlt
    refine (keep r (Or.inr hr)).trans ?_
    by_cases h : r = 9106
    · rw [h, he]
    · have clear := hc (r - 9107) (by omega)
      rw [show 9107 + (r - 9107) = r by omega] at clear
      exact clear
  · intro r hr
    exact keep r (by omega)
  · have weighted : (c * incoming) • ((out.2 * parity) • Model.qs.ket t) =
        (c * (Grad.kick 33 target * Grad.kick 33 (-(out.1 : ℤ)))) • Model.qs.ket t := by
      rw [smul_smul, mul_assoc c, ← mul_assoc incoming]
      exact congrArg (fun a : ℂ => (c * a) • Model.qs.ket t) joint
    intro r
    have branch := branches r
    rw [leaf_counts.2, weighted] at branch
    exact branch

end Shor.VE2.Native.Fused60
