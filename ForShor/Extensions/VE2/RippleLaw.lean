import ForShor.Extensions.VE2.RippleCells

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.RippleLaw

open BasisTrace

variable {B : Type*} [RegEncoding B]

structure Result (c : ℕ) (ts : List Cell) (x : B) (p : NProg) (factor : ℂ) : Prop where
  trace : Trace p x (sf_runB p x) (factor * carryPhase c ts x)
  output : Output c ts x (sf_runB p x)
  measurements : p.numMeas = ts.length

private theorem word_cons (port : Cell → ℕ) (t : Cell) (ts : List Cell) (x : B) :
    word port (t :: ts) x = (RegEncoding.bit (port t) x).toNat + 2 * word port ts x := by
  rfl

private theorem word_eq (port : Cell → ℕ) (ts : List Cell) (x y : B)
    (h : ∀ t ∈ ts, RegEncoding.bit (port t) x = RegEncoding.bit (port t) y) :
    word port ts x = word port ts y := by
  unfold word
  apply congrArg HeapSweep.value
  exact List.map_congr_left h

theorem total_cons (c : ℕ) (t : Cell) (ts : List Cell) (x u : B)
    (hs : Staged c t x u)
    (ha : word Cell.a ts u = word Cell.a ts x)
    (hb : word Cell.b ts u = word Cell.b ts x) :
    total c (t :: ts) x =
      (RegEncoding.bit t.a x ^^ RegEncoding.bit t.b x ^^ RegEncoding.bit c x).toNat +
      2 * total t.d ts u := by
  have fullAdder (a b k : Bool) :
      b.toNat + a.toNat + k.toNat = (a ^^ b ^^ k).toNat +
        2 * (((a ^^ k) && (b ^^ k)) ^^ k).toNat := by
    cases a <;> cases b <;> cases k <;> rfl
  have h := fullAdder (RegEncoding.bit t.a x) (RegEncoding.bit t.b x) (RegEncoding.bit c x)
  simp only [total, word_cons, ha, hb, hs.carry, hs.left, hs.right, hs.cin]
  omega

private theorem split_sum {s n : ℕ} {p : Bool} (h : s = p.toNat + 2 * n) :
    s.testBit 0 = p ∧ s / 2 = n := by
  subst s
  have hm : (p.toNat + 2 * n) % 2 = p.toNat := by
    cases p <;> simp [Bool.toNat] <;> omega
  constructor
  · rw [Nat.testBit_zero, hm]
    cases p <;> rfl
  · cases p <;> simp [Bool.toNat] <;> omega

private theorem outside_dest {q : ℕ} {ts : List Cell} (h : q ∉ wires ts) :
    q ∉ ts.map Cell.b := by
  intro hq
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
  apply h
  rw [wires, List.mem_flatMap]
  exact ⟨s, hs, by simp⟩

theorem head_step (hu : UpLaw B) (hd : DownLaw B)
    (c : ℕ) (t : Cell) (ts : List Cell) (slot : Option High) (x : B)
    (apart : Apart c (t :: ts)) (clean : Clean (t :: ts) x) (hi : Independent t slot)
    (ih : ∀ u : B, Apart t.d ts → Clean ts u → Result t.d ts u (ripple t.d ts) 1) :
    Result c (t :: ts) x (headProg c t ts slot) (highPhase x slot) := by
  change (c :: t.a :: t.b :: t.d :: wires ts).Nodup at apart
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons] at apart
  obtain ⟨hc, ha, hb, htail⟩ := apart
  simp only [List.mem_cons, not_or] at hc ha hb
  have single : Apart c [t] := by
    change [c, t.a, t.b, t.d].Nodup
    simp [hc.1, hc.2.1, hc.2.2.1, ha.1, ha.2.1, hb.1]
  have offHead (s : Cell) (hs : s ∈ ts) (q : ℕ) (hq : q ∈ [s.a, s.b, s.d]) :
      q ∉ [t.a, t.b, t.d] := by
    have hw : q ∈ wires ts := by
      rw [wires, List.mem_flatMap]
      exact ⟨s, hs, hq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl)
    · exact ha.2.2 hw
    · exact hb.2 hw
    · exact (List.nodup_cons.mp htail).1 hw
  let u := sf_runB (upWith c t slot) x
  let v := sf_runB (ripple t.d ts) u
  let y := sf_runB (down c t) v
  have fresh := clean t (by simp)
  obtain ⟨upTrace, staged, upFrame⟩ := hu c t slot x single fresh hi
  have tailClean : Clean ts u := by
    intro s hs
    exact (upFrame s.d (offHead s hs s.d (by simp))).trans (clean s (List.mem_cons_of_mem _ hs))
  have tail := ih u htail tailClean
  have sum := total_cons c t ts x u staged
    (word_eq Cell.a ts u x fun s hs => upFrame s.a (offHead s hs s.a (by simp)))
    (word_eq Cell.b ts u x fun s hs => upFrame s.b (offHead s hs s.b (by simp)))
  obtain ⟨lsb, half⟩ := split_sum sum
  have phaseEq : carryPhase c (t :: ts) x = carryPhase t.d ts u := by
    unfold carryPhase
    rw [List.length_cons, pow_succ', ← Nat.div_div_eq_div_mul, half]

  -- The tail can change its destinations. Transfer only the live head ports.
  have vc := tail.output.frame c (outside_dest hc.2.2.2)
  have va := tail.output.frame t.a (outside_dest ha.2.2)
  have vb := tail.output.frame t.b (outside_dest hb.2)
  have live : Staged c t x v := by
    refine ⟨vc.trans staged.cin, va.trans staged.left, vb.trans staged.right, ?_⟩
    rw [tail.output.cin, va, vb, vc]
    exact staged.carry
  obtain ⟨_, downTrace, leftBit, rightBit, cleared, downFrame⟩ := hd c t x v single live
  have tailRight (s : Cell) (hs : s ∈ ts) : RegEncoding.bit s.b y = RegEncoding.bit s.b v :=
    downFrame s.b (offHead s hs s.b (by simp))
  have endpoint : sf_runB (headProg c t ts slot) x = y := by
    unfold headProg
    rw [sf_runB_append, sf_runB_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [endpoint, phaseEq]
    simpa only [headProg, one_mul, mul_one] using
      Trace.append (Trace.append upTrace tail.trace) downTrace
  · rw [endpoint]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨i, bound⟩
      cases i with
      | zero => exact rightBit.trans lsb.symm
      | succ i =>
        have hi' : i < ts.length := Nat.lt_of_succ_lt_succ bound
        let j : Fin ts.length := ⟨i, hi'⟩
        change RegEncoding.bit (ts.get j).b y = (total c (t :: ts) x).testBit (i + 1)
        rw [Nat.testBit_succ, half]
        exact (tailRight _ (List.get_mem ts j)).trans (tail.output.bits j)
    · rw [word_cons, rightBit, word_eq Cell.b ts y v tailRight, tail.output.low,
        sum, List.length_cons, HeapSweep.low_bit_mod]
    · intro q hq
      simp only [List.map_cons, List.mem_cons, not_or] at hq
      by_cases qa : q = t.a
      · subst q
        exact leftBit
      by_cases qd : q = t.d
      · subst q
        exact cleared.trans fresh.symm
      have off : q ∉ [t.a, t.b, t.d] := by simp [qa, hq.1, qd]
      exact (downFrame q off).trans ((tail.output.frame q hq.2).trans (upFrame q off))
    · exact (downFrame c (by simp [hc.1, hc.2.1, hc.2.2.1])).trans live.cin
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact leftBit
      · have off := offHead s hs s.a (by simp)
        exact (downFrame s.a off).trans ((tail.output.left s hs).trans (upFrame s.a off))
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact cleared
      · exact (downFrame s.d (offHead s hs s.d (by simp))).trans (tail.output.restored s hs)
  · have upCount : (upWith c t slot).numMeas = 0 := by cases slot <;> rfl
    have downCount : (down c t).numMeas = 1 := by rfl
    unfold headProg
    rw [NProg.numMeas_append, NProg.numMeas_append, upCount, downCount,
      tail.measurements, zero_add, List.length_cons]

private theorem empty_phase (c : ℕ) (x : B) : rotPhase x c 3 false = carryPhase c [] x := by
  have angle : Angle.toReal (rotAngle 3 false) = 2 * Real.pi * (1 : ℝ) / 2 ^ 3 := by
    norm_num [rotAngle, Angle.toReal] <;> ring
  change rotPhase x c 3 false = Grad.kick 3 (↑((0 + 0 + (RegEncoding.bit c x).toNat) / 2 ^ 0 : ℕ) : ℤ)
  cases h : RegEncoding.bit c x
  · simp [rotPhase, h, Borrowed.PhaseFuse.kick_zero]
  · simp [rotPhase, h, Grad.kick, angle]

theorem ripple_of_cells (hu : UpLaw B) (hd : DownLaw B) (c : ℕ) (ts : List Cell)
    (x : B) (apart : Apart c ts) (clean : Clean ts x) :
    Result c ts x (ripple c ts) 1 := by
  induction ts generalizing c x with
  | nil =>
    rw [ripple]
    refine ⟨?_, ?_, rfl⟩
    · rw [sf_runB_cons, sf_runB_nil, step_rot, one_mul, ← empty_phase]
      exact Trace.rot x c 3 false
    · rw [sf_runB_cons, sf_runB_nil, step_rot]
      refine ⟨fun i => Fin.elim0 i, ?_, fun _ _ => rfl, rfl, ?_, ?_⟩
      · exact (Nat.mod_one (total c [] x)).symm
      · simp
      · simp [Clean]
  | cons t ts ih =>
    rw [ripple]
    exact head_step hu hd c t ts none x apart clean trivial (ih t.d)

theorem rippleLaw (c : ℕ) (ts : List Cell) (x : B)
    (apart : Apart c ts) (clean : Clean ts x) :
    Trace (ripple c ts) x (sf_runB (ripple c ts) x) (carryPhase c ts x) ∧
    Output c ts x (sf_runB (ripple c ts) x) ∧ (ripple c ts).numMeas = ts.length := by
  have h := ripple_of_cells upLaw downLaw c ts x apart clean
  exact ⟨by simpa only [one_mul] using h.trace, h.output, h.measurements⟩

theorem rippleHigh (c : ℕ) (t : Cell) (ts : List Cell) (h : High) (x : B)
    (apart : Apart c (t :: ts)) (clean : Clean (t :: ts) x) (hi : Independent t (some h)) :
    Result c (t :: ts) x (headProg c t ts (some h)) (highPhase x (some h)) := by
  exact head_step upLaw downLaw c t ts (some h) x apart clean hi
    (ripple_of_cells upLaw downLaw t.d ts)

private theorem word_lt (port : Cell → ℕ) (ts : List Cell) (x : B) :
    word port ts x < 2 ^ ts.length := by
  induction ts with
  | nil => exact Nat.zero_lt_one
  | cons t ts ih =>
    have bound : (RegEncoding.bit (port t) x).toNat ≤ 1 := by
      cases RegEncoding.bit (port t) x <;> decide
    rw [word_cons, List.length_cons, Nat.pow_succ]
    omega

theorem width30 (c : ℕ) (ts : List Cell) (x y : B) (hlen : ts.length = 30)
    (out : Output c ts x y) :
    word Cell.b ts y = Borrowed.PhaseFuse.low (word Cell.b ts x) (word Cell.a ts x)
      (RegEncoding.bit c x) ∧
    carryPhase c ts x = Grad.kick 3 (↑(Borrowed.PhaseFuse.carry (word Cell.b ts x)
      (word Cell.a ts x) (RegEncoding.bit c x)) : ℤ) := by
  have bound := word_lt Cell.a ts x
  rw [hlen] at bound
  constructor
  · rw [out.low, total, hlen, Borrowed.PhaseFuse.low, Nat.mod_eq_of_lt bound]
  · rw [carryPhase, total, hlen, Borrowed.PhaseFuse.carry, Nat.mod_eq_of_lt bound]

theorem Result.measured_at {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] {c : ℕ} {ts : List Cell} {x : qs.Basis} {p : NProg} {factor : ℂ}
    (h : Result c ts x p factor) (pre : Record) (z : ℂ) :
    let Ψ : MState qs := fun r => if r = pre then z • qs.ket x else 0
    Forward.OK p Ψ ∧ ∀ r : Record, p.toX.eval Ψ r =
      if r.length = pre.length + ts.length ∧ r.take pre.length = pre then
        ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ ts.length •
          (z • ((factor * carryPhase c ts x) • qs.ket (sf_runB p x)))
      else 0 := by
  simpa only [h.measurements] using Trace.measured_at (qs := qs) h.trace pre z

end Shor.VE2.Native.RippleLaw
