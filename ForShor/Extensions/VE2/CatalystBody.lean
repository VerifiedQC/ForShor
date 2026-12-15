/- VE-2 V5c, by hand. Block composition for the single-preparation body of VE-P12. -/
import ForShor.Extensions.VE2.CatalystLifetime
import ForShor.Extensions.VE2.RunX
import ForShor.Extensions.VE2.ReadoutCutoff

namespace Shor.VE2.Catalyst

open Compose Grad

/-- Index a second charge schedule from zero at the first step after the left block. -/
def splice (n : ℕ) (ε δ : ℕ → ℝ) (k : ℕ) : ℝ := if k < n then ε k else δ (k - n)

theorem sum_splice (n m : ℕ) (ε δ : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + m), splice n ε δ k =
      (∑ k ∈ Finset.range n, ε k) + ∑ k ∈ Finset.range m, δ k := by
  rw [Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun k hk => by simp [splice, Finset.mem_range.mp hk]
  · simp [splice]

variable {ι : Type*}

/-- The block labels are in execution order. Only the ideal length of each
block contributes to its offset, even if a label occurs multiple times. -/
def charges (I : ι → List MGateX) (ε : ι → ℕ → ℝ) : List ι → ℕ → ℝ
  | [] => fun _ => 0
  | x :: xs => splice (I x).length (ε x) (charges I ε xs)

theorem sum_charges (I : ι → List MGateX) (ε : ι → ℕ → ℝ) (xs : List ι) :
    ∑ k ∈ Finset.range (xs.flatMap I).length, charges I ε xs k =
      (xs.map fun x => ∑ k ∈ Finset.range (I x).length, ε x k).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, charges, sum_splice, ih, List.map_cons, List.sum_cons]

section Blocks

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsCore qs]
  [LowerGateClass qs] [MeasureClass qs]

/-- The VE-P12 step hypotheses at a possibly branched entry state. In particular,
this state need not be an `MState.init` or satisfy any new cleanliness condition. -/
structure BlockBound (ψ : MState qs) (I A : List MGateX) (ε : ℕ → ℝ) : Prop where
  length_eq : I.length = A.length
  ideal_isom : ∀ g ∈ I, g.Isom qs
  actual_isom : ∀ g ∈ A, g.Isom qs
  error : ∀ k, k < I.length →
    let φ := prefixState qs I ψ k
    mnorm qs ((A.getD k (.unitary Gate.id)).eval φ - (I.getD k (.unitary Gate.id)).eval φ) ≤ ε k

variable {ψ : MState qs} {I A J D : List MGateX} {ε δ : ℕ → ℝ} {B : Reg} {b : qs.Basis}

theorem run_append (I J : List MGateX) (ψ : MState qs) :
    runSteps qs (I ++ J) ψ = runSteps qs J (runSteps qs I ψ) := by
  induction I generalizing ψ with
  | nil => rfl
  | cons g _ ih => exact ih (g.eval ψ)

/-- The right block starts at the end of the left **ideal** block. -/
theorem BlockBound.append (left : BlockBound ψ I A ε)
    (right : BlockBound (runSteps qs I ψ) J D δ) :
    BlockBound ψ (I ++ J) (A ++ D) (splice I.length ε δ) := by
  refine ⟨by rw [List.length_append, List.length_append, left.length_eq, right.length_eq],
    List.forall_mem_append.mpr ⟨left.ideal_isom, right.ideal_isom⟩,
    List.forall_mem_append.mpr ⟨left.actual_isom, right.actual_isom⟩, ?_⟩
  intro k hk
  simp only [prefixState, splice, List.getD_eq_getElem?_getD]
  by_cases h : k < I.length
  · have ha : k < A.length := left.length_eq ▸ h
    simp only [List.getElem?_append_left ha, List.getElem?_append_left h,
      List.take_append_of_le_length h.le, h, ↓reduceIte]
    exact left.error k h
  · have hi := Nat.le_of_not_lt h
    have ha : A.length ≤ k := left.length_eq ▸ hi
    rw [List.getElem?_append_right ha, List.getElem?_append_right hi, ← left.length_eq,
      List.take_append, List.take_of_length_le hi, run_append]
    simp only [h, ↓reduceIte]
    rw [List.length_append] at hk
    exact right.error (k - I.length) (by omega)

theorem BlockBound.toBodyBound (h : BlockBound (MState.init (gradState (qs := qs) B b)) I A ε) :
    BodyBound qs B b I A ε := ⟨h.length_eq, h.ideal_isom, h.actual_isom, h.error⟩

theorem BodyBound.append (left : BodyBound qs B b I A ε)
    (right : BlockBound (runSteps qs I (MState.init (gradState B b))) J D δ) :
    BodyBound qs B b (I ++ J) (A ++ D) (splice I.length ε δ) := by
  have h : BlockBound (MState.init (gradState (qs := qs) B b)) I A ε :=
    ⟨left.length_eq, left.ideal_isom, left.actual_isom, left.error⟩
  exact (h.append right).toBodyBound

/-- Split by occurrence, not membership: equal labels can have different entry states.
The local prefix at `k` runs after every step of `before.flatMap I`. -/
theorem BlockBound.flatten (I A : ι → List MGateX) (ε : ι → ℕ → ℝ) (xs : List ι)
    (blocks : ∀ before x after, xs = before ++ x :: after →
      BlockBound (runSteps qs (before.flatMap I) ψ) (I x) (A x) (ε x)) :
    BlockBound ψ (xs.flatMap I) (xs.flatMap A) (charges I ε xs) := by
  induction xs generalizing ψ with
  | nil => constructor <;> simp
  | cons x xs ih =>
    have head : BlockBound ψ (I x) (A x) (ε x) := blocks [] x xs rfl
    apply head.append
    apply ih
    intro before y after eq
    have tail := blocks (x :: before) y after (by rw [eq, List.cons_append])
    rwa [List.flatMap_cons, run_append] at tail

/-- One exact initial gradient for the entire list; `sum_charges` is the matching
accounting identity. Only corresponding ideal/actual blocks must align. -/
theorem BodyBound.flatten (I A : ι → List MGateX) (ε : ι → ℕ → ℝ) (xs : List ι)
    (blocks : ∀ before x after, xs = before ++ x :: after →
      BlockBound (runSteps qs (before.flatMap I) (MState.init (gradState B b))) (I x) (A x) (ε x)) :
    BodyBound qs B b (xs.flatMap I) (xs.flatMap A) (charges I ε xs) :=
  (BlockBound.flatten I A ε xs blocks).toBodyBound

end Blocks

section Run

variable {η : ℝ} {S : ℕ → Setup η} {M : ℕ}
  {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs] [MeasureClass qs]

/-- Pack variable-size blocks back into VE-run's one `round` per window. The two
evaluation identities are needed only at the same global ideal entry. -/
theorem BodyBound.of_round_blocks [GateSemanticsCore qs] {B : Reg} {b : qs.Basis}
    (I A : ℕ → List MGateX) (ε : ℕ → ℕ → ℝ)
    (iso : ∀ (t : Bool) i, i < M → (if t then (S i).idealX else (S i).winX).Isom qs)
    (blocks : ∀ i < M,
      let ψ := prefixState qs (Run.idealBody S M) (MState.init (gradState B b)) i
      BlockBound ψ (I i) (A i) (ε i) ∧
      (Run.round S M true i).eval ψ = runSteps qs (I i) ψ ∧
      (Run.round S M false i).eval ψ = runSteps qs (A i) ψ) :
    BodyBound qs B b (Run.idealBody S M) (Run.actualBody S M)
      (fun i => ∑ k ∈ Finset.range (I i).length, ε i k) := by
  have hiso (t : Bool) := Run.body_isom S t (iso t)
  refine ⟨by simp [Run.idealBody, Run.actualBody], hiso true, hiso false, ?_⟩
  intro i hi
  rw [Run.idealBody, Run.length_body] at hi
  obtain ⟨h, hI, hA⟩ := blocks i hi
  have hp := sf_hasSum_runSteps qs ((Run.idealBody S M).take i)
    (fun g hg => hiso true g (List.mem_of_mem_take hg))
    (MGate.hasSum_recordProb_init (qs := qs) (gradState B b))
  dsimp only
  rw [Run.actualBody, Run.idealBody, Run.body_get S false hi, Run.body_get S true hi, hA, hI]
  exact Reference.ve_p12_telescope qs (I i) (A i) (ε i) _ h.length_eq hp.summable
    h.ideal_isom h.actual_isom h.error

/-- A singleton block for the actual slot-aware final step of `Run.round`.
Append it to a preceding block using mass at the end of that ideal block. -/
theorem BlockBound.readout [GateSemanticsFacts qs] (S : ℕ → Setup η) (M i : ℕ)
    {ψ : MState qs} (hψ : HasSum (recordProb ψ) 1) :
    BlockBound ψ [Readout.readout (Run.addr S) (Run.bank S) M id i]
      [Readout.readout (Run.addr S) (Run.bank S) M (fun _ => 25) i]
      (fun _ => ∑ t ∈ Finset.range (Run.addr S i).width,
        Real.pi * (Cutoff.dropW 25 (Run.offset S i + t) : ℝ)) := by
  have iso (look : ℕ → ℕ) :
      ∀ g ∈ [Readout.readout (Run.addr S) (Run.bank S) M look i], g.Isom qs := by
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact Readout.isom_windowBitsAt _ _ _ _ _
  refine ⟨rfl, iso id, iso _, ?_⟩
  intro k hk
  have hk0 : k = 0 := by simpa using hk
  subst k
  dsimp only
  rw [sf_prefixState_zero]
  exact Readout.readout_le (Run.addr S) (Run.bank S) M i hψ

/-- With a final `BlockBound.readout` in each window, all of those singleton
charges contribute exactly the one `Eom` used by the selected31 ledger. -/
theorem sum_with_readout (S : ℕ → Setup η) (M : ℕ) (h : Run.offset S M = 4096)
    (n : ℕ → ℕ) (ε : ℕ → ℕ → ℝ) :
    (∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (n i + 1),
      splice (n i) (ε i) (fun _ => ∑ t ∈ Finset.range (Run.addr S i).width,
        Real.pi * (Cutoff.dropW 25 (Run.offset S i + t) : ℝ)) k) =
      (∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (n i), ε i k) + Budget.eomReal := by
  simp only [sum_splice, Finset.sum_range_one, Finset.sum_add_distrib]
  exact congrArg ((∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (n i), ε i k) + ·)
    (Readout.sum_window_charge_e (Run.addr S) M h)

end Run

end Shor.VE2.Catalyst
