import ForShor.Extensions.VE2.M1ShortState
import ForShor.Extensions.VE2.M1Projected

/-! Evaluate one branch from a short physical tape. A value at virtual clock
`j` is a single state, not a branching state. A disabled invocation is the
identity without running its body. Earlier virtual addresses are resolved by
the chronological scanner; there is no lookup into an external virtual log. -/
namespace Shor.VE2.Native.M1

variable (R : RunLayout) (y : Record)

theorem scan_take {k n : ℕ} (hk : k ≤ n) :
    (scan R y n).1.take k = (scan R y k).1 := by
  induction n, hk using Nat.le_induction with
  | base => exact List.take_of_length_le (scan_sound R y k).1.le
  | succ n le ih =>
    have len := (scan_sound R y n).1
    rw [scan]
    split <;> exact (List.take_append_of_le_length (by omega)).trans ih

private theorem off_block {i : ℕ} (hi : i < R.sched.length) {x : Record}
    (hx : ValidLog R x) (len : x.length = R.oFlag i + 1 + R.u4B.numMeas)
    (off : (x.take (R.oFlag i+1)).getD (R.oFlag i) false = false) :
    x.drop (R.oFlag i+1) = List.replicate R.u4B.numMeas false := by
  have hf : x.getD (R.oFlag i) false = false := by
    rw [← List.take_append_drop (R.oFlag i+1) x, List.getD_append _ _ _ _ (by simp; omega)]
    exact off
  apply List.ext_getElem (by simp [len])
  intro j hj hj'
  rw [List.length_replicate] at hj'
  have bit := hx (R.oFlag i + 1 + j) (by omega) (by
    apply List.any_eq_true.mpr
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    simp [hj']
    exact hf)
  rw [List.getElem_drop, List.getElem_replicate]
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show R.oFlag i + 1 + j < x.length by omega),
    Option.getD_some] using bit

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

noncomputable def tapeGate : MLowGateX → (ℕ → qs.State) → ℕ → qs.State
  | .unitary g, f, j => LowerGateClass.evalL g (f j)
  | .seq g h, f, j => tapeGate h (tapeGate g f) j
  | .ffLow g, f, j => LowerGateClass.evalL (g (scan R y j).1) (f j)
  | .ffPhase q d, f, j => LowerGateClass.evalL (.Phase q (ffAngle d (scan R y j).1)) (f j)
  | .measureReset _, _, 0 => 0
  | .measureReset q, f, j+1 =>
      let p := scan R y j
      measureResetBranchL q (if skipped R p.1 j then false else y.getD p.2 false) (f j)

private theorem tapeGate_eq (g : MLowGateX) (ψ : MState qs) :
    tapeGate R y g (fun j => ψ (scan R y j).1) = fun j => g.eval ψ (scan R y j).1 := by
  induction g generalizing ψ with
  | seq a b ia ib =>
    change tapeGate R y b (tapeGate R y a _) = _
    rw [ia]; exact ib _
  | measureReset q =>
    funext j
    cases j with
    | zero => rfl
    | succ j =>
      rw [tapeGate, scan]
      cases e : skipped R (scan R y j).1 j <;> simp [MLowGateX.eval]
  | unitary _ | ffLow _ | ffPhase _ _ => rfl

/-- Only enabled calls consume a local outcome string. In particular, `f k`
is returned unchanged when the guard is false. -/
noncomputable def tapeCall (i : ℕ) (f : ℕ → qs.State) (j : ℕ) : qs.State :=
  let k := R.oFlag i + 1
  if j = k + R.u4B.numMeas then
    if (scan R y k).1.getD (R.oFlag i) false then
      R.u4B.toX.eval (MState.init (f k)) ((scan R y j).1.drop k)
    else f k
  else 0

theorem tapeCall_eq {i : ℕ} (hi : i < R.sched.length) (ψ : MState qs) :
    tapeCall R y i (fun j => ψ (scan R y j).1) = fun j => call R.u4B (R.oFlag i) ψ (scan R y j).1 := by
  funext j
  obtain ⟨len, valid, _⟩ := scan_sound R y j
  by_cases hj : j = R.oFlag i + 1 + R.u4B.numMeas
  · subst j
    have ht := scan_take R y (Nat.le_add_right (R.oFlag i + 1) R.u4B.numMeas)
    cases e : (scan R y (R.oFlag i + 1)).1.getD (R.oFlag i) false
    · have hz := off_block R hi valid len (by rw [ht, e])
      simp only [tapeCall, call, len, ht, hz, e, GuardPadding.dynamic, GuardPadding.localLog,
        MState.init, Bool.false_eq_true, ite_false, ite_true, or_true, and_self]
    · simp only [tapeCall, call, len, ht, e, GuardPadding.dynamic, GuardPadding.localLog, ite_true, true_or, and_self]
  · simp [tapeCall, call, len, hj]

private noncomputable def tapeComps (l : List NComp) (f : ℕ → qs.State) :=
  l.foldl (fun a c => tapeGate R y c.toX a) f

private theorem tapeComps_eq (l : List NComp) (ψ : MState qs) :
    tapeComps R y l (fun j => ψ (scan R y j).1) =
      fun j => (l.foldl (fun a c => c.toX.eval a) ψ) (scan R y j).1 := by
  induction l generalizing ψ with
  | nil => rfl
  | cons c l ih =>
    rw [tapeComps, List.foldl_cons, tapeGate_eq]
    exact ih _

noncomputable def tapeStep (i : ℕ) (f : ℕ → qs.State) : ℕ → qs.State :=
  let w := lowWindow R i
  let pre := tapeComps R y (w.comps.take 7) (tapeGate R y w.pre.toX f)
  let flag := tapeGate R y (.measureReset R.flag) (tapeGate R y (.unitary (.H R.flag)) pre)
  let post := tapeComps R y (w.comps.drop 8) (tapeCall R y i flag)
  tapeGate R y (Words.replay w.readout) (tapeGate R y w.post.toX (tapeGate R y (.unitary .id) post))

theorem tapeStep_eq {i : ℕ} (hi : i < R.sched.length) (ψ : MState qs) :
    tapeStep R y i (fun j => ψ (scan R y j).1) = fun j => step R i ψ (scan R y j).1 := by
  unfold tapeStep
  dsimp only
  rw [tapeGate_eq, tapeComps_eq, tapeGate_eq, tapeGate_eq, tapeCall_eq R y hi,
    tapeComps_eq, tapeGate_eq, tapeGate_eq, tapeGate_eq]
  rfl

open Words W1.Lookup

/-- From the literal zero input, execute the substituted preparation, data X,
all low-first windows and the inverse list. Reject both premature end of input
and trailing physical outcomes. -/
noncomputable def executeAt (n : ℕ) (qs : QSemantics.{0}) [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] : qs.State :=
  let g := substitutePrep R.run.prep
  let f := fun j : ℕ => if j = 0 then qs.ket RegEncoding.zero else 0
  let start := tapeGate R y R.dataX.toX (tapeGate R y (.unitary g) f)
  let body := (List.range R.sched.length).foldl (fun v i => tapeStep R y i v) start
  if cursor R y n = y.length then tapeGate R y (.unitary (LowGate.adj g)) body n else 0

noncomputable def execute (qs : QSemantics.{0}) [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] : qs.State := executeAt R y (Slots.pattern 157).length qs

/-- Exact branch theorem, including malformed short histories. The only input
relation is flipping the reference data-one bit back to physical zero. -/
private theorem execute_at_eq (n : ℕ) : executeAt R y n qs = shortStateAt R (aligned R (R.dataOne qs)) n y := by
  have init : (fun j : ℕ => if j = 0 then qs.ket RegEncoding.zero else 0) =
      fun j => MState.init (qs.ket RegEncoding.zero) (scan R y j).1 := by
    funext j
    have e : (scan R y j).1 = [] ↔ j = 0 := by
      rw [← List.length_eq_zero_iff, (scan_sound R y j).1]
    simp only [MState.init, e]
  have go (m : ℕ) (hm : m ≤ R.sched.length) :
      (List.range m).foldl (fun f i => tapeStep R y i f)
        (fun j => entry R (R.dataOne qs) (scan R y j).1) =
      fun j => (List.range m).foldl (fun ψ i => step R i ψ)
        (entry R (R.dataOne qs)) (scan R y j).1 := by
    induction m with
    | zero => rfl
    | succ i ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append, ih (Nat.le_of_succ_le hm)]
      exact tapeStep_eq R y hm _
  have start : entry R (R.dataOne qs) = R.dataX.toX.eval
      ((MLowGateX.unitary (substitutePrep R.run.prep)).eval (MState.init (qs.ket RegEncoding.zero))) := by
    unfold entry RunLayout.dataOne
    rw [flipB_flipB]
  unfold executeAt
  dsimp only
  rw [init, tapeGate_eq, tapeGate_eq, ← start, go _ le_rfl, tapeGate_eq]
  rfl

theorem execute_eq : execute R y qs = shortState R (aligned R (R.dataOne qs)) y := by
  unfold execute shortState
  exact execute_at_eq R y (Slots.pattern 157).length

/-- Run the low-first substitution to the last virtual slot of this layout. -/
noncomputable def executeOn (qs : QSemantics.{0}) [RegEncoding qs.Basis] [LowerGateClass qs]
    [MeasureClass qs] : qs.State :=
  executeAt R y (Participant.Tape.mask R R.sched.length).length qs

theorem executeOn_eq : executeOn R y qs =
    shortStateAt R (aligned R (R.dataOne qs)) (Participant.Tape.mask R R.sched.length).length y :=
  execute_at_eq R y _

/-- The actual short-tape program inherits the grouped law, conditional on
support and normalization of the aligned run at the same executed layout. -/
theorem executeOn_transfer (hu : SupportedOn R (aligned R (R.dataOne qs)))
    (hm : HasSum (recordProb (aligned R (R.dataOne qs))) 1) :
    HasSum (recordProb (fun y => executeOn R y qs)) 1 ∧ ∀ z,
      Cat.push (shortDecoderOn R) (recordProb (fun y => executeOn R y qs)) z =
      Cat.push (proj 0 (Participant.Tape.mask R R.sched.length))
        (recordProb (aligned R (R.dataOne qs))) z := by
  have he : (fun y => executeOn R y qs) =
      shortStateAt R (aligned R (R.dataOne qs)) (Participant.Tape.mask R R.sched.length).length :=
    funext fun y => executeOn_eq R y
  rw [he]
  exact physical_transfer_on hu hm

end Shor.VE2.Native.M1
