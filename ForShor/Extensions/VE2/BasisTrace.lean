import ForShor.Extensions.VE2.PhaseCounts
import ForShor.Extensions.VE2.ForwardCoh
import ForShor.Extensions.VE2.LoweredPureOps
import ForShor.Extensions.VE2.EncodeY

/-! Basis traces for native programs with rotations and measured AND erasure. -/

open Shor Shor.W1 Shor.VE2

namespace Shor.VE2.Native.BasisTrace

variable {B : Type*} [RegEncoding B]

/-- Only bit tests at the current input. No ket or measured hypotheses. -/
def Ready (x : B) : NOp → Prop
  | .x _ => True
  | .cx c t => c ≠ t
  | .and a b t true true => Forward.Separate a b t ∧ RegEncoding.bit t x = false
  | .andAdj a b t true true => Forward.Separate a b t ∧
      RegEncoding.bit t x = (RegEncoding.bit a x && RegEncoding.bit b x)
  | _ => False

noncomputable def rotPhase (x : B) (q j : ℕ) (ng : Bool) : ℂ :=
  if RegEncoding.bit q x then
    Complex.exp (((Angle.toReal (rotAngle j ng) : ℝ) : ℂ) * Complex.I)
  else 1

/-- `sf_stepB` writes exactly the target: NOT, XOR-control, or XOR-AND
for either AND direction (`sf_bit_stepB`, `sf_stepF`). Rotations read the
current basis label and leave it intact. Append shares the actual midpoint. -/
inductive Trace : NProg → B → B → ℂ → Prop
  | nil (x : B) : Trace [] x x 1
  | bit {o : NOp} {x : B} (h : Ready x o) : Trace [o] x (sf_stepB o x) 1
  | rot (x : B) (q j : ℕ) (ng : Bool) :
      Trace [.rot q j ng] x x (rotPhase x q j ng)
  | append {p q : NProg} {x y z : B} {α β : ℂ}
      (left : Trace p x y α) (right : Trace q y z β) :
      Trace (p ++ q) x z (α * β)

theorem Trace.bits {p : NProg} {x y : B} {α : ℂ} (h : Trace p x y α) :
    sf_bits y = sf_runF p (sf_bits x) := by
  induction h with
  | nil => rfl
  | bit => exact sf_bits_stepB _ _
  | rot => rfl
  | append _ _ ih₁ ih₂ => rw [sf_runF_append, ← ih₁, ih₂]

/-! Batch entry point: check the actual list without recreating the emitter. -/

def Checks (p : NProg) (x : B) : Prop :=
  ∀ (l : NProg) (o : NOp) (r : NProg), p = l ++ (o :: r) →
    match o with
    | .rot .. => True
    | _ => Ready (sf_runB l x) o

noncomputable def phase : NProg → B → ℂ
  | [], _ => 1
  | .rot q j ng :: p, x => rotPhase x q j ng * phase p x
  | o :: p, x => phase p (sf_stepB o x)

theorem step_rot (q j : ℕ) (ng : Bool) (x : B) :
    sf_stepB (.rot q j ng) x = x := by
  apply RegEncoding.basis_ext
  intro u
  exact sf_bit_stepB (.rot q j ng) x u

theorem Trace.of_checks {p : NProg} {x : B} (h : Checks p x) :
    Trace p x (sf_runB p x) (phase p x) := by
  induction p generalizing x with
  | nil => exact Trace.nil x
  | cons o p ih =>
    have head := h [] o p rfl
    have tail : Checks p (sf_stepB o x) := by
      intro l v r e
      exact h (o :: l) v r (by rw [e]; rfl)
    have rest : Trace p (sf_stepB o x) (sf_runB p (sf_stepB o x)) (phase p (sf_stepB o x)) := by
      apply ih
      exact tail
    have prepend (ho : Ready x o) (e : phase (o :: p) x = phase p (sf_stepB o x)) :
        Trace (o :: p) x (sf_runB (o :: p) x) (phase (o :: p) x) := by
      rw [e, sf_runB_cons]
      simpa only [List.cons_append, List.nil_append, one_mul] using
        Trace.append (Trace.bit ho) rest
    cases o
    case rot q j ng =>
      rw [step_rot] at rest
      rw [sf_runB_cons, step_rot, phase]
      exact Trace.append (Trace.rot x q j ng) rest
    all_goals exact prepend head rfl

section Semantics

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- Derive all three Runs fields for each of the four classical operations. -/
theorem Ready.runs {o : NOp} {x : qs.Basis} (h : Ready x o) :
    NProg.Pure [o] ∧ EncodeY.Runs qs [o] x (sf_stepB o x) := by
  have single (u : NOp) (hc : sf_Cl u) (hp : u.Pure)
      (ha : AndOK [u] (qs.ket x)) (hf : Forward.CohOK [u] (qs.ket x)) :
      NProg.Pure [u] ∧ EncodeY.Runs qs [u] x (sf_stepB u x) := by
    refine ⟨pure_cons hp pure_nil, ⟨?_, ha, hf⟩⟩
    rw [NProg.coh, NProg.coh, LowerGateClass.evalL_seq, LowerGateClass.evalL_id,
      sf_coh_ket_op u hc x]
  cases o with
  | x q => exact single (.x q) trivial trivial ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
  | cx c t => exact single (.cx c t) h trivial ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
  | and a b t v w =>
    cases v <;> cases w <;> try exact False.elim h
    obtain ⟨⟨hab, hat, hbt⟩, clean⟩ := h
    exact single (.and a b t true true) ⟨hab, hat, hbt⟩ trivial ⟨trivial, trivial⟩
      ⟨⟨hab, hat, hbt, CleanClosure.ket x clean⟩, trivial⟩
  | andAdj a b t v w =>
    cases v <;> cases w <;> try exact False.elim h
    obtain ⟨⟨hab, hat, hbt⟩, holds⟩ := h
    have active (u : Bool) : decide (u = true) = u := by cases u <;> rfl
    have ok : AndHolds (qs := qs) a b t true true x := by
      simpa only [AndHolds, active] using holds
    exact single (.andAdj a b t true true) ⟨hab, hat, hbt⟩ trivial
      ⟨⟨hab, hat, hbt, CleanClosure.ket x ok⟩, trivial⟩ ⟨trivial, trivial⟩
  | _ => exact False.elim h

variable [MeasureClass qs]

/-- NativeTrace: the two coherent obligations refer to the original input,
including when earlier gates have already introduced a nontrivial phase. -/
theorem Trace.sound {p : NProg} {x y : qs.Basis} {α : ℂ} (h : Trace p x y α) :
    p.Pure ∧ LowerGateClass.evalL p.coh (qs.ket x) = α • qs.ket y ∧
      AndOK p (qs.ket x) ∧ Forward.CohOK p (qs.ket x) := by
  induction h with
  | nil =>
    refine ⟨pure_nil, ?_, trivial, trivial⟩
    rw [NProg.coh, LowerGateClass.evalL_id, one_smul]
  | bit ready =>
    obtain ⟨hp, run⟩ := Ready.runs (qs := qs) ready
    exact ⟨hp, by rw [one_smul, run.ket], run.adjoints, run.computes⟩
  | rot x q j ng =>
    refine ⟨pure_cons trivial pure_nil, ?_, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
    rw [NProg.coh, NProg.coh, LowerGateClass.evalL_seq, LowerGateClass.evalL_id, NOp.coh]
    exact evalL_Phase_ket' q (rotAngle j ng) x
  | append _ _ ih₁ ih₂ =>
    obtain ⟨hp, ep, ap, fp⟩ := ih₁
    obtain ⟨hq, eq, aq, fq⟩ := ih₂
    refine ⟨pure_append hp hq, ?_, ?_, ?_⟩
    · rw [sf_coh_append, ep, LowerGateClass.evalL_smul, eq, smul_smul]
    · rw [sf_andOK_append, ep]
      exact ⟨ap, andOK_smul _ _ aq⟩
    · rw [Forward.coh_append, ep]
      exact ⟨fp, Forward.coh_smul _ _ fq⟩

/-- An arbitrary occupied prefix, including a scalar from an earlier block.
The all-record equation also rules out a different prefix of the right length. -/
theorem Trace.measured_at {p : NProg} {x y : qs.Basis} {α : ℂ}
    (h : Trace p x y α) (pre : Record) (c : ℂ) :
    let Ψ : MState qs := fun r => if r = pre then c • qs.ket x else 0
    Forward.OK p Ψ ∧
      ∀ r : Record, p.toX.eval Ψ r =
        if r.length = pre.length + p.numMeas ∧ r.take pre.length = pre then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ p.numMeas • (c • (α • qs.ket y))
        else 0 := by
  intro Ψ
  obtain ⟨hp, ket, adj, comp⟩ := Trace.sound (qs := qs) h
  have occupied : Ψ pre = c • qs.ket x := by simp [Ψ]
  have empty (u : Record) (hu : u ≠ pre) : Ψ u = 0 := by simp [Ψ, hu]
  have support (u : Record) (hu : u.length ≠ pre.length) : Ψ u = 0 :=
    empty u (fun e => hu (congrArg List.length e))
  have legal (u : Record) : AndOK p (Ψ u) ∧ Forward.CohOK p (Ψ u) := by
    by_cases hu : u = pre
    · rw [hu, occupied]
      exact ⟨andOK_smul p c adj, Forward.coh_smul p c comp⟩
    · rw [empty u hu]
      exact ⟨andOK_zero_of p adj, Forward.coh_zero p comp⟩
  have ha : ∀ u, AndOK p (Ψ u) := fun u => (legal u).1
  refine ⟨Forward.of_pure p hp (k := pre.length) (Ψ := Ψ) support ha (fun u => (legal u).2), ?_⟩
  obtain ⟨branch, offLength⟩ := pureAnd (qs := qs) p hp pre.length Ψ support ha
  intro r
  by_cases hl : r.length = pre.length + p.numMeas
  · have he := branch (r.take pre.length) (r.drop pre.length)
      (by rw [List.length_take]; omega) (by rw [List.length_drop]; omega)
    rw [List.take_append_drop] at he
    rw [he]
    by_cases ht : r.take pre.length = pre
    · rw [if_pos (And.intro hl ht), ht, occupied, LowerGateClass.evalL_smul, ket]
    · rw [empty _ ht, MGate.lowGate_evalL_zero_state, smul_zero]
      simp [ht]
  · rw [offLength r hl]
    simp [hl]

/-- Actual emitted add: a caller need only discharge prefix-local bit tests.
No assumption on the output ket, phase, purity or either AND condition. -/
theorem add_measured_at (q : ℕ → ℕ) (i : ℕ) (x : qs.Basis)
    (h : Checks (Fused60.add q i) x) (pre : Record) :
    let p := Fused60.add q i
    let Ψ : MState qs := fun r => if r = pre then qs.ket x else 0
    Forward.OK p Ψ ∧
      ∀ r : Record, p.toX.eval Ψ r =
        if r.length = pre.length + 30 ∧ r.take pre.length = pre then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 30 • (phase p x • qs.ket (sf_runB p x))
        else 0 := by
  simpa only [one_smul, (Fused60.add_counts q i).2] using
    Trace.measured_at (qs := qs) (Trace.of_checks h) pre 1

end Semantics

/-- Nonvacuity target: both controls live, phase on computed target,
one measured erase, then both controls restored. -/
def live : NProg :=
  [.x 0, .cx 0 1, .and 0 1 2 true true, .rot 2 1 false,
   .andAdj 0 1 2 true true, .cx 0 1, .x 0]

set_option maxHeartbeats 800000 in
theorem live_trace :
    Trace live (RegEncoding.zero : B) RegEncoding.zero (-1) := by
  let z : B := RegEncoding.zero
  let a := sf_stepB (.x 0) z
  let b := sf_stepB (.cx 0 1) a
  let c := sf_stepB (.and 0 1 2 true true) b
  let d := sf_stepB (.andAdj 0 1 2 true true) c
  let e := sf_stepB (.cx 0 1) d
  have clean : RegEncoding.bit 2 b = false := by
    simp [b, a, z, Function.update_apply, RegEncoding.bit_zero]
  have onBits : RegEncoding.bit 0 c = true ∧ RegEncoding.bit 1 c = true ∧
      RegEncoding.bit 2 c = true := by
    simp [c, b, a, z, Function.update_apply, RegEncoding.bit_zero]
  have angle : rotAngle 1 false = 1 := by norm_num [rotAngle]
  have sign : rotPhase c 2 1 false = -1 := by
    simp [rotPhase, onBits.2.2, angle, Angle.toReal, Complex.exp_pi_mul_I]
  have restored : sf_stepB (.x 0) e = z := by
    apply RegEncoding.basis_ext
    intro u
    by_cases h₀ : u = 0
    · subst u; simp [e, d, c, b, a, z, Function.update_apply, RegEncoding.bit_zero]
    by_cases h₁ : u = 1
    · subst u; simp [e, d, c, b, a, z, Function.update_apply, RegEncoding.bit_zero]
    by_cases h₂ : u = 2
    · subst u; simp [e, d, c, b, a, z, Function.update_apply, RegEncoding.bit_zero]
    simp [e, d, c, b, a, Function.update_apply, h₀, h₁, h₂]
  have distinct : (0 : ℕ) ≠ 1 := by decide
  have separate : Forward.Separate 0 1 2 := by unfold Forward.Separate; decide
  have setX : Trace [.x 0] z a 1 := .bit trivial
  have setCX : Trace [.cx 0 1] a b 1 := .bit distinct
  have compute : Trace [.and 0 1 2 true true] b c 1 :=
    .bit ⟨separate, clean⟩
  have erase : Trace [.andAdj 0 1 2 true true] c d 1 := by
    refine .bit ⟨separate, ?_⟩
    simp [onBits.1, onBits.2.1, onBits.2.2]
  have undoCX : Trace [.cx 0 1] d e 1 := .bit distinct
  have undoX : Trace [.x 0] e z 1 := by
    rw [← restored]
    exact .bit trivial
  have run := (((((setX.append setCX).append compute).append
    (Trace.rot c 2 1 false)).append erase).append undoCX).append undoX
  simpa only [live, List.cons_append, List.nil_append, sign, one_mul, mul_one] using run

-- A syntactic invariant of every gate emitted by the adder at this placement.
private inductive ZeroOp : NOp → Prop
  | rot (q j : ℕ) (ng : Bool) : ZeroOp (.rot q j ng)
  | cx {c t : ℕ} (h : c ≠ t) : ZeroOp (.cx c t)
  | compute {a b t : ℕ} (h : Forward.Separate a b t) : ZeroOp (.and a b t true true)
  | erase {a b t : ℕ} (h : Forward.Separate a b t) : ZeroOp (.andAdj a b t true true)

private theorem ZeroOp.fixed {o : NOp} (h : ZeroOp o) :
    sf_stepB o (RegEncoding.zero : B) = RegEncoding.zero := by
  cases h
  case rot => exact step_rot _ _ _ _
  all_goals
    apply RegEncoding.basis_ext
    intro u
    simp [Function.update_apply, RegEncoding.bit_zero]

private theorem zero_prefix (l : NProg) (hl : ∀ o ∈ l, ZeroOp o) :
    sf_runB l (RegEncoding.zero : B) = RegEncoding.zero := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    rw [sf_runB_cons, (hl o List.mem_cons_self).fixed (B := B)]
    exact ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))

set_option maxHeartbeats 800000 in
private theorem add_zero_ops (o : NOp) (ho : o ∈ Fused60.add id 0) : ZeroOp o := by
  simp only [Fused60.add, List.mem_append, List.mem_flatMap, List.mem_reverse,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false, or_assoc, id_eq] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨j, hj, up⟩ | rfl | ⟨d, hd, down⟩
  · exact .cx (by decide)
  · exact .rot _ _ _
  · exact .rot _ _ _
  · exact .rot _ _ _
  · exact .cx (by decide)
  · exact .compute (by unfold Forward.Separate; decide)
  · exact .cx (by decide)
  · rcases up with rfl | rfl | rfl | rfl
    all_goals
      first
      | apply ZeroOp.cx
      | apply ZeroOp.compute
        unfold Forward.Separate
      interval_cases j <;> decide
  · exact .rot _ _ _
  · rcases down with rfl | rfl | rfl | rfl
    all_goals
      first
      | apply ZeroOp.cx
      | apply ZeroOp.erase
        unfold Forward.Separate
      interval_cases d <;> decide

/-- The emitted add's bit tests can all be met at one concrete placement. -/
theorem add_zero_checks :
    Checks (Fused60.add id 0) (RegEncoding.zero : B) := by
  intro l o r eq
  have hl : ∀ v ∈ l, ZeroOp v := by
    intro v hv
    apply add_zero_ops
    rw [eq]
    exact List.mem_append_left _ hv
  have ho : ZeroOp o := add_zero_ops o (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self)
  rw [zero_prefix l hl (B := B)]
  cases ho with
  | rot => trivial
  | cx h => exact h
  | compute h => exact ⟨h, RegEncoding.bit_zero _⟩
  | erase h => exact ⟨h, by simp [RegEncoding.bit_zero]⟩

theorem live_branches {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] :
    let Ψ : MState qs := fun r => if r = [true, false] then qs.ket RegEncoding.zero else 0
    Forward.OK live Ψ ∧ ∀ z : Bool,
      live.toX.eval Ψ [true, false, z] =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • ((-1 : ℂ) • qs.ket RegEncoding.zero) := by
  intro Ψ
  have run := Trace.measured_at (qs := qs) (live_trace (B := qs.Basis)) [true, false] 1
  simp only [one_smul] at run
  refine ⟨run.1, ?_⟩
  intro z
  have count : live.numMeas = 1 := rfl
  have valid : [true, false, z].length = [true, false].length + live.numMeas ∧
      [true, false, z].take [true, false].length = [true, false] := ⟨rfl, rfl⟩
  have eval := run.2 [true, false, z]
  rw [if_pos valid, count, pow_one] at eval
  exact eval

end Shor.VE2.Native.BasisTrace
