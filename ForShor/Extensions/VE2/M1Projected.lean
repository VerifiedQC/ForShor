import ForShor.Extensions.VE2.M1Execution
import ForShor.Extensions.VE2.GuardProjection
import ForShor.Extensions.VE2.NativeProjection
import ForShor.Extensions.VE2.M1Entrance

/-! Execute the guarded call with an invocation-local log. Virtual addresses
reserve space for a disabled call, but the call itself never runs. This is
an execution with virtual addresses, not an identification of IF raw indices. -/
namespace Shor.VE2.Native.M1
open GuardPadding W1.Lookup Words

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- Encode a local dynamic outcome at a fixed virtual offset. In particular a
disabled invocation has exactly one embedding of its empty local history. -/
noncomputable def call (p : NProg) (o : ℕ) (ψ : MState qs) : MState qs := fun r =>
  let x := r.take (o + 1)
  let z := r.drop (o + 1)
  let on := x.getD o false
  if r.length = o + 1 + p.numMeas ∧ (on = true ∨ z = List.replicate p.numMeas false) then
    dynamic p on (ψ x) (localLog on z)
  else 0

structure Ready (p : NProg) (o : ℕ) (ψ : MState qs) : Prop where
  support : ∀ x : Record, x.length ≠ o + 1 → ψ x = 0
  enabled : ∀ x : Record, x.length = o + 1 → x.getD o false = true → AndOK p (ψ x)
  disabled : ∀ x : Record, x.length = o + 1 → x.getD o false = false → ∀ t ∈ adjTargets p,
    CleanClosure (fun b => RegEncoding.bit t b = false) (ψ x)

variable (R : RunLayout)

noncomputable def flagExit (i : ℕ) (ψ : MState qs) : MState qs :=
  let w := lowWindow R i
  let u := (w.comps.take 7).foldl (fun φ c => c.toX.eval φ) (w.pre.toX.eval ψ)
  (MLowGateX.measureReset R.flag).eval ((MLowGateX.unitary (LowGate.H R.flag)).eval u)

/-- Keep the suffix of the low-first program, in particular its own parity
erase, then replay the same oldest-first feedback on the virtual addresses. -/
noncomputable def step (i : ℕ) (ψ : MState qs) : MState qs :=
  let w := lowWindow R i
  let v := call R.u4B (R.oFlag i) (flagExit R i ψ)
  let u := (w.comps.drop 8).foldl (fun φ c => c.toX.eval φ) v
  (replay w.readout).eval (w.post.toX.eval ((MLowGateX.unitary LowGate.id).eval u))

noncomputable def aligned (b : qs.Basis) : MState qs :=
  let body := (List.range R.sched.length).foldl (fun ψ i => step R i ψ) (entry R b)
  (MLowGateX.unitary (LowGate.adj (substitutePrep R.run.prep))).eval body

variable {R} [GateSemanticsFacts qs] {η : ℝ} {S : ℕ → Setup η} {b : qs.Basis}

theorem call_eq {p : NProg} {o : ℕ} {ψ : MState qs} (hp : p.Pure) (h : Ready p o ψ) :
    call p o ψ = (NProg.when (fun x => x.getD o false) p).toX.eval ψ := by
  funext r
  by_cases hr : r.length = o + 1 + p.numMeas
  · have hx : (r.take (o + 1)).length = o + 1 := by rw [List.length_take]; omega
    have hz : (r.drop (o + 1)).length = p.numMeas := by rw [List.length_drop]; omega
    have e := guard_matches p hp o (o + 1) (Nat.lt_succ_self o) ψ h.support h.enabled h.disabled
      _ hx _ hz
    simp only [List.take_append_drop] at e
    simpa only [call, hr, eq_self, true_and] using e.symm
  · have hz := (guardedAnd (fun x => x.getD o false) o (Slots.slot_fixed o) p hp (o + 1) ψ
      (Nat.lt_succ_self o) h.support h.enabled h.disabled).2 r hr
    simp only [call, hr, false_and, ite_false, hz]

theorem step_eq {i : ℕ} {ψ : MState qs} (h : Ready R.u4B (R.oFlag i) (flagExit R i ψ)) :
    step R i ψ = (lowWindow R i).pulseX.eval ψ := by
  dsimp only [step]
  rw [call_eq (p := R.u4B) (pure_u4Block _ _ _ _ _ _ _ _ _ _) h]
  rfl

/-- One invocation, with the suffix evaluated on the shortened log. The
projection removes exactly the same logical slots on each side. -/
theorem call_projected {i : ℕ} {ψ : MState qs} (h : Ready R.u4B (R.oFlag i) ψ)
    {π : List Bool} (x : Record) (hx : x.length = R.oFlag i + 1) (hp : x.length = 0 + π.length)
    (t : Record) (τ : List Bool) (y : Record) (F : Record → qs.State → qs.State) (hz : ∀ r, F r 0 = 0) :
    let on := x.getD (R.oFlag i) false
    let n := R.u4B.numMeas
    (∑ z : List.Vector Bool n,
      if proj 0 (π ++ (List.replicate n true ++ τ)) (x ++ z.1 ++ t) = y then
        ‖F (x ++ localLog on z.1) (call R.u4B (R.oFlag i) ψ (x ++ z.1))‖ ^ 2 else 0) =
    ∑ z : List.Vector Bool (GuardPadding.width on n),
      if proj 0 (π ++ (List.replicate (GuardPadding.width on n) true ++ τ)) (x ++ z.1 ++ t) = y then
        ‖F (x ++ z.1) (dynamic R.u4B on (ψ x) z.1)‖ ^ 2 else 0 := by
  have pure : R.u4B.Pure := pure_u4Block _ _ _ _ _ _ _ _ _ _
  have m := guard_matches R.u4B pure (R.oFlag i) _ (Nat.lt_succ_self _) ψ h.support h.enabled h.disabled x hx
  simp only [call_eq pure h]
  exact m.projected hp t τ y F hz

/-- The two live cuts concern the same raw incoming state. The induction
establishes that this is also the input reached by the dynamic execution. -/
theorem aligned_state_on (h : R.PulseLink S)
    (cuts : ∀ i < R.sched.length, AtErase R S qs b i)
    (guards : ∀ i < R.sched.length, Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i))) :
    aligned R b = R.nativePulses.eval (MState.init (qs.ket b)) := by
  have loop (n : ℕ) (hn : n ≤ R.sched.length) :
      (List.range n).foldl (fun ψ i => step R i ψ) (entry R b) = incoming R b n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hi : n < R.sched.length := hn
      rw [List.range_succ, List.foldl_append, ih hi.le]
      refine (step_eq (guards n hi)).trans ((window_eq_on h hi (cuts n hi)).trans ?_)
      unfold incoming
      rw [List.range_succ, List.map_append, List.foldl_append]
      rfl
  rw [Forward.Pulse.actual]
  have body := (loop R.sched.length le_rfl).trans (incoming_eq_on (qs := qs) h.fixed b _)
  exact congrArg (MLowGateX.unitary (LowGate.adj (substitutePrep R.run.prep))).eval body

theorem aligned_state (h : R.Linked S)
    (cuts : ∀ i < R.sched.length, AtErase R S qs b i)
    (guards : ∀ i < R.sched.length, Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i))) :
    aligned R b = R.nativePulses.eval (MState.init (qs.ket b)) :=
  aligned_state_on h.pulseLink cuts guards

/-- All outcomes, including records of zero mass. Any further common logical
decoder can be composed into `p`. No normalization or postselection occurs. -/
theorem aligned_projected (h : R.Linked S)
    (cuts : ∀ i < R.sched.length, AtErase R S qs b i)
    (guards : ∀ i < R.sched.length, Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i)))
    (p : Record → Record) (y : Record) :
    Cat.push p (recordProb (aligned R b)) y =
      Cat.push p (recordProb (R.nativePulses.eval (MState.init (qs.ket b)))) y := by
  rw [aligned_state h cuts guards]

end Shor.VE2.Native.M1
