import ForShor.Extensions.VE2.M1Projected
import ForShor.Extensions.VE2.M1ShortState
import ForShor.Extensions.VE2.M1Entrance

/-! Every nonzero branch of the *synthesized* low-first run has canonical
placeholders. The guard support proof uses the dynamic call itself, not a
gradient invariant. The terminal length is read from the common raw prefix. -/
namespace Shor.VE2.Native.M1

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]
  {R : RunLayout} {Ψ : MState qs} {i : ℕ}

private def Past (R : RunLayout) (i : ℕ) (x : Record) : Prop :=
  ∀ a < i, R.oFlag a + 1 + R.u4B.numMeas ≤ x.length ∧
    (x.getD (R.oFlag a) false = false → ∀ j, R.oFlag a + 1 ≤ j → j < R.oFlag a + 1 + R.u4B.numMeas →
      x.getD j false = false)

private theorem Past.extend {x : Record} (h : Past R i x) (z : Record) : Past R i (x ++ z) := by
  intro a ha
  obtain ⟨bound, zero⟩ := h a ha
  rw [List.length_append, List.getD_append _ _ _ _ (by omega)]
  refine ⟨by omega, fun off j lo up => ?_⟩
  rw [List.getD_append _ _ _ _ (by omega)]
  exact zero off j lo up

private def Carries (R : RunLayout) (i : ℕ) (Ψ : MState qs) := ∀ x, Ψ x ≠ 0 → Past R i x

private theorem Carries.gate (h : Carries R i Ψ) (g : MLowGateX) : Carries R i (g.eval Ψ) := by
  induction g generalizing Ψ with
  | seq a b ha hb => exact hb (ha h)
  | measureReset q =>
    intro x hx
    rcases List.eq_nil_or_concat x with rfl | ⟨r, v, rfl⟩
    · exact (hx rfl).elim
    · rw [List.concat_eq_append] at hx ⊢
      apply Past.extend
      refine h r (fun he => hx ?_)
      simp [MLowGateX.eval, he, measureResetBranchL_zero]
  | unitary g | ffPhase _ _ | ffLow _ =>
    intro x hx
    exact h x (fun he => hx (by simp [MLowGateX.eval, he]))

private theorem Carries.fold (h : Carries R i Ψ) (l : List NComp) :
    Carries R i (l.foldl (fun φ c => c.toX.eval φ) Ψ) := by
  induction l generalizing Ψ with
  | nil => exact h
  | cons c l ih => exact ih (h.gate c.toX)

private theorem Carries.guard (h : Carries R i Ψ) :
    Carries R (i+1) (call R.u4B (R.oFlag i) Ψ) := by
  intro x hx
  let k := R.oFlag i + 1
  let a := x.take k
  let z := x.drop k
  have ex : a ++ z = x := List.take_append_drop _ _
  have nz : Ψ a ≠ 0 := by
    intro e
    apply hx
    unfold call
    dsimp only
    split
    · change GuardPadding.dynamic _ _ (Ψ a) _ = 0
      rw [e, GuardPadding.dynamic]
      have init0 : MState.init (0 : qs.State) = 0 := funext fun r => by simp [MState.init]
      rw [init0]
      split
      · have zeroEval (g : MLowGateX) : g.eval (0 : MState qs) = 0 := by
          induction g with
          | seq g g' ih ih' => change g'.eval (g.eval 0) = 0; rw [ih, ih']
          | measureReset q => funext r; simp [MLowGateX.eval, measureResetBranchL_zero]
          | unitary _ | ffPhase _ _ | ffLow _ => funext r; simp [MLowGateX.eval]
        rw [zeroEval]; rfl
      · rfl
    · rfl
  have hc : x.length = k + R.u4B.numMeas ∧
      (a.getD (R.oFlag i) false = true ∨ z = List.replicate R.u4B.numMeas false) := by
    by_contra hn
    exact hx (ite_eq_right hn)
  intro b hb
  rcases Nat.lt_succ_iff_lt_or_eq.mp hb with lt | rfl
  · exact (ex ▸ (h a nz).extend z : Past R i x) b lt
  · have len : a.length = k := by unfold a; rw [List.length_take]; omega
    refine ⟨hc.1.ge, fun off j lo up => ?_⟩
    rw [← ex, List.getD_append _ _ _ _ (by unfold k at len; omega)] at off
    have hz := hc.2.resolve_left (by rw [off]; decide)
    rw [← ex, hz, List.getD_eq_getElem?_getD, List.getElem?_append_right (by unfold k at len; omega),
      List.getElem?_replicate, ite_eq_left (by unfold k at len; omega)]
    rfl

private theorem Carries.round (h : Carries R i Ψ) : Carries R (i+1) (step R i Ψ) := by
  let w := lowWindow R i
  have pre := (h.gate w.pre.toX).fold (w.comps.take 7)
  have flag := (pre.gate (.unitary (.H R.flag))).gate (.measureReset R.flag)
  have rest := flag.guard.fold (w.comps.drop 8)
  exact ((rest.gate (.unitary LowGate.id)).gate w.post.toX).gate (Words.replay w.readout)

theorem aligned_valid (R : RunLayout) (b : qs.Basis) (x : Record) (hx : aligned R b x ≠ 0) : ValidLog R x := by
  have past (n : ℕ) : Carries R n ((List.range n).foldl (fun ψ j => step R j ψ) (entry R b)) := by
    induction n with
    | zero => exact fun _ _ a ha => (Nat.not_lt_zero a ha).elim
    | succ n ih => rw [List.range_succ, List.foldl_append]; exact ih.round
  have all := ((past R.sched.length).gate (.unitary (LowGate.adj (Words.substitutePrep R.run.prep)))) x hx
  intro j _ hj
  obtain ⟨a, ha, e⟩ := List.any_eq_true.mp hj
  obtain ⟨off, bound⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨lo, up⟩ := of_decide_eq_true bound
  exact (all a (List.mem_range.mp ha)).2 (by simpa using off) j lo up

variable [GateSemanticsFacts qs] {η : ℝ} {S : ℕ → Setup η} {b : qs.Basis}

theorem aligned_supported (h : R.Linked S) (phases : ∀ i < R.sched.length, R.PhaseInputs S qs i)
    (hp : R.Prepared S qs b) (cuts : ∀ i < R.sched.length, AtErase R S qs b i)
    (guards : ∀ i < R.sched.length, Ready R.u4B (R.oFlag i) (flagExit R i (incoming R b i))) :
    Supported R (aligned R b) := by
  intro x hx
  refine ⟨?_, aligned_valid R b x hx⟩
  have len := (incoming_clean h phases hp _ le_rfl).1
  rw [incoming_eq h.shape] at len
  rw [aligned_state h cuts guards, Forward.Pulse.actual] at hx
  have full : x.length = R.rawStart R.sched.length := by
    by_contra ne
    exact hx (by simp [MLowGateX.eval, len x ne])
  have count : R.sched.length = 157 := by rw [h.shape.sched, sched31_length]
  rw [full, Slots.raw_start h.shape le_rfl, count, (Slots.pattern_size _).1]

end Shor.VE2.Native.M1
