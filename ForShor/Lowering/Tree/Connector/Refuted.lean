import ForShor.Lowering.Tree.Connector.SeqAdjRepeat

/-!
# Refuted connector statements

Four connector statements were refuted as first posed. They are kept here, with
their kernel-checked negations, so the false forms stay documented next to the
corrected ones in `SeqAdjRepeat.lean`.

**Faithfulness review.**

* `peak_adj`, `after_adj`, `conn_adj_full` (unconditional): the witness `wA`
  deallocates a qubit that is **not live** (`zeroDealloc` of bit `1` from `∅`).
  The forward walk ignores the release, the adjoint re-allocates the qubit, and
  the adjoint's peak (1) exceeds the body's (0). No real lowering does this:
  every lowering the library builds is `QubitCount.WellFormed`. So the object is
  degenerate, and the right repair is the library's own hypothesis (`wfM`, now a
  field of `Honours`), not a weaker conclusion.
* `conn_seq_list` with base `{}`: a real statement error. The empty chain is the
  identity on `L`, whose exact peak is `L.card`, not `0`. The repair keeps every
  cost exact: the base carries the identity's exact cost at the chain's exit
  (`conn_seq_list`), or the chain is non-empty (`conn_seq_list_nonempty`).
-/

namespace ForShor.Lowering.Tree.Refuted

open Shor ForShor.Lowering.Tree

/-- A one-bit register: data bit `0`, extension bit `1`. -/
def r0 : ExtReg := ⟨⟨[0], by simp⟩, ⟨[1], by simp⟩, by simp [Shor.Disjoint]⟩

/-- Deallocate bit `1` — which is not live when run from `∅`. -/
def wA : MLowGate := .unitary (.zeroDealloc r0 1)
/-- Its adjoint: allocate bit `1`. -/
def wH : MLowGate := .unitary (.adj (.zeroDealloc r0 1))

theorem allocBits_r0 : QubitCount.allocBits r0 1 = {1} := by decide

theorem wA_adj : adjM wA = some wH := rfl

theorem wA_after : MLowGate.after wA ∅ = ∅ := by
  simp [wA, MLowGate.after, QubitCount.after, QubitCount.move, allocBits_r0]

theorem wA_peak (m : NegationMethod) : MLowGate.peakQubitsFor m wA ∅ = 0 := by
  simp [wA, MLowGate.peakQubitsFor, MLowGate.peak, QubitCount.peak, QubitCount.move,
    allocBits_r0]

theorem wH_peak (m : NegationMethod) : MLowGate.peakQubitsFor m wH ∅ = 1 := by
  simp [wH, MLowGate.peakQubitsFor, MLowGate.peak, QubitCount.peak, QubitCount.move,
    allocBits_r0]

theorem wH_after : MLowGate.after wH ∅ = {1} := by
  simp [wH, MLowGate.after, QubitCount.after, QubitCount.move, allocBits_r0]

/-- The witness is exactly the case `wfM` excludes. -/
theorem wA_not_wf : ¬ wfM wA ∅ := by
  intro h
  simp [wA, wfM, QubitCount.WellFormed, QubitCount.MoveOK, allocBits_r0] at h

/-- A pricing environment in which everything is free and every ledger sound. -/
def trivEnv : CostEnv where
  negation := .oneQubit
  tOfAngle := fun _ => 0
  tOfToffoli := 0
  tOfAngle_neg := fun _ => rfl
  errSound := fun _ _ => True
  errSound_id := trivial
  errSound_exact := fun _ => trivial
  errSound_seq := fun _ _ => trivial
  errSound_adj := fun _ _ => trivial

/-- `peak_adj` without `wfM` is false. -/
theorem peak_adj_unconditional :
    ¬ ∀ (m : NegationMethod) (a h : MLowGate) (L : Finset ℕ),
      adjM a = some h → MLowGate.after a L = L →
        MLowGate.peakQubitsFor m h L = MLowGate.peakQubitsFor m a L := by
  intro H
  have := H .oneQubit wA wH ∅ wA_adj wA_after
  rw [wA_peak, wH_peak] at this
  exact absurd this (by decide)

/-- `after_adj` without `wfM` is false. -/
theorem after_adj_unconditional :
    ¬ ∀ (a h : MLowGate) (L : Finset ℕ),
      adjM a = some h → MLowGate.after a L = L → MLowGate.after h L = L := by
  intro H
  have := H wA wH ∅ wA_adj wA_after
  rw [wH_after] at this
  exact absurd this (by decide)

/-- `conn_seq_list` with the base `{}` is false: the empty chain from `{0}`. -/
theorem conn_seq_list_empty_base :
    ¬ ∀ (E : CostEnv) (L : Finset ℕ) (gs : List MLowGate) (cs : List Cost),
      gs.length = cs.length → SatChain E L gs cs →
        Sat E L (cs.foldr Cost.seq {}) (gs.foldr MLowGate.seq (.unitary .id)) := by
  intro H
  have := (H trivEnv {0} [] [] rfl trivial).peak_eq
  simp [MLowGate.peakQubitsFor, MLowGate.peak, QubitCount.peak] at this

/-- `conn_adj_full` without `wfM` is false. -/
theorem conn_adj_full_unconditional :
    ¬ ∀ (E : CostEnv) (L : Finset ℕ) (c : Cost) (a h : MLowGate),
      Sat E L c a → adjM a = some h → MLowGate.after a L = L → Sat E L c h := by
  intro H
  have hs : Sat trivEnv ∅ {} wA := by
    refine ⟨?_, rfl, ?_, trivial⟩
    · exact (wA_peak _).symm
    · show (0:ℚ) = 0 * ((0:ℕ):ℚ) + ((rotationAngles _).map (fun _ => (0:ℚ))).sum
      simp [rotationAngles]
  have := (H trivEnv ∅ {} wA wH hs wA_adj wA_after).peak_eq
  rw [wH_peak] at this
  exact absurd this (by decide)

end ForShor.Lowering.Tree.Refuted
