/- VE-2 §9, by hand. W1.windowRound with Setup.winX / idealX and the VE-readout
slot and angle maps. This is the compact MGateX record, before native lowering. -/
import ForShor.Extensions.VE2.Setup
import ForShor.Extensions.VE2.CatalystLifetime
import ForShor.Extensions.VE2.ReadoutCutoff

namespace Shor.VE2.Run

variable {η : ℝ} (S : ℕ → Setup η)

abbrev addr (i : ℕ) := (S i).w.A
abbrev bank (i : ℕ) := (S i).bank
abbrev offset := W1.windowOffset (addr S)
abbrev flag := Readout.flagSlot (addr S) (bank S)
def erase (i : ℕ) := flag S i + 1
abbrev pos := Readout.slots (addr S) (bank S)

/-- Address Hadamards precede the work Hadamards inside `winX`. -/
def pre (ideal : Bool) (i : ℕ) : MGateX :=
  .seq (.unitary (H_reg (addr S i))) (if ideal then (S i).idealX else (S i).winX)

def look (ideal : Bool) : ℕ → ℕ := if ideal then id else fun _ => 25

/-- The comparison keeps all auxiliary measurements and the full logical history. -/
def round (M : ℕ) (ideal : Bool) (i : ℕ) : MGateX :=
  .seq (pre S ideal i) (Readout.readout (addr S) (bank S) M (look ideal) i)

def body (M : ℕ) (ideal : Bool) := (List.range M).map (round S M ideal)
abbrev actualBody (M : ℕ) := body S M false
abbrev idealBody (M : ℕ) := body S M true

theorem body_eq_interleave (M : ℕ) (ideal : Bool) :
    body S M ideal = Readout.interleave (addr S) (bank S) M (pre S ideal) (look ideal) := rfl

def chain (l : List MGateX) := l.foldr MGateX.seq (.unitary Gate.id)

/-- One shared catalyst preparation and terminal inverse. -/
def frame (L : LowGate) (l : List MGateX) : MGateX :=
  .seq (lowX L) (.seq (chain l) (lowX (LowGate.adj L)))

def runX (M : ℕ) (L : LowGate) := frame L (actualBody S M)
def idealRunX (M : ℕ) (B : Reg) := frame (Grad.prepGrad B) (idealBody S M)

section Eval

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsCore qs]
  [LowerGateClass qs] [MeasureClass qs]

theorem eval_chain (l : List MGateX) (ψ : MState qs) :
    (chain l).eval ψ = Compose.runSteps qs l ψ := by
  induction l generalizing ψ with
  | nil => exact funext fun r => GateSemanticsCore.eval_id (ψ r)
  | cons a l ih => exact ih (a.eval ψ)

theorem eval_frame (L : LowGate) (l : List MGateX) (ψ : qs.State) :
    (frame L l).eval (MState.init ψ) = Catalyst.lifetime L l ψ := by
  rw [frame, eval_seq, eval_seq, eval_chain]
  rfl

theorem eval_runX (M : ℕ) (L : LowGate) (ψ : qs.State) :
    (runX S M L).eval (MState.init ψ) = Catalyst.lifetime L (actualBody S M) ψ :=
  eval_frame _ _ _

theorem eval_idealRunX (M : ℕ) (B : Reg) (ψ : qs.State) :
    (idealRunX S M B).eval (MState.init ψ) =
      Catalyst.lifetime (Grad.prepGrad B) (idealBody S M) ψ := eval_frame _ _ _

end Eval

variable {M i t : ℕ}

@[simp] theorem length_body (M : ℕ) (ideal : Bool) : (body S M ideal).length = M := by
  simp [body]

theorem body_get (ideal : Bool) (hi : i < M) :
    (body S M ideal).getD i (.unitary Gate.id) = round S M ideal i := by
  simp [body, List.getD_eq_getElem?_getD, hi]

theorem offset_succ (i : ℕ) : offset S (i + 1) = offset S i + (addr S i).width :=
  Finset.sum_range_succ _ _

theorem flag_succ (i : ℕ) :
    flag S (i + 1) = erase S i + (bank S i).width + (addr S i).width := by
  unfold erase flag Readout.flagSlot
  rw [← offset, offset_succ, Finset.sum_range_succ]
  omega

theorem pos_at (hi : i < M) (ht : t < (addr S i).width) :
    pos S M (offset S i + t) = erase S i + (bank S i).width + t := by
  rw [erase, Nat.add_assoc (flag S i) 1]
  exact Readout.slots_at (addr S) (bank S) hi ht

theorem pos_strict (M : ℕ) : StrictMono (pos S M) := by
  induction M with
  | zero => exact strictMono_id
  | succ M ih =>
    intro a b hab
    have h := ih hab
    simp only [pos, Readout.slots, Function.comp_apply, Readout.shift] at h ⊢
    split_ifs <;> omega

/-- Logical coverage, including empty windows and an arbitrary last width. -/
theorem locate (ht : t < offset S M) :
    ∃ i < M, ∃ j < (addr S i).width, t = offset S i + j := by
  induction M with
  | zero => simp [offset, W1.windowOffset] at ht
  | succ M ih =>
    rw [offset_succ] at ht
    by_cases h : t < offset S M
    · obtain ⟨i, hi, hj⟩ := ih h
      exact ⟨i, by omega, hj⟩
    · exact ⟨M, by omega, t - offset S M, by omega, by omega⟩

theorem flag_mono : Monotone (flag S) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [flag_succ, erase]
  omega

/-- Every logical bit is in the output and outside *every* auxiliary block. -/
theorem pos_bounds (ht : t < offset S M) :
    pos S M t < flag S M ∧ ∀ i, pos S M t < flag S i ∨ erase S i + (bank S i).width ≤ pos S M t := by
  obtain ⟨j, hj, k, hk, rfl⟩ := locate S ht
  rw [pos_at S hj hk]
  have h := flag_mono S (show j + 1 ≤ M from hj)
  rw [flag_succ] at h
  refine ⟨by omega, fun i => ?_⟩
  by_cases hij : j < i
  · have e := flag_mono S (show j + 1 ≤ i from hij)
    rw [flag_succ] at e
    exact Or.inl (by omega)
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hij) with rfl | hlt
    · exact Or.inr (by omega)
    · have e := flag_mono S (show i + 1 ≤ j from hlt)
      rw [flag_succ] at e
      unfold erase at *
      exact Or.inr (by omega)

/-- Both cut and full angles only consult already-written slots. -/
theorem prior_slot (hi : i < M) (ht : t < (addr S i).width) {c u : ℕ}
    (hu : u ∈ Finset.Ico (offset S i + t - c) (offset S i + t)) :
    pos S M u < erase S i + (bank S i).width + t := by
  rw [← pos_at S hi ht]
  exact pos_strict S M (Finset.mem_Ico.mp hu).2

/-! ### Check slots against the actual measurement constructors. -/

/-- In order, the qubit measured at each record position. -/
def writes : MGateX → List ℕ
  | .seq a b => writes a ++ writes b
  | .measureReset q => [q]
  | _ => []

theorem length_writes (g : MGateX) : (writes g).length = g.numMeas := by
  induction g <;> simp_all [writes, MGateX.numMeas]

theorem writes_bank (l : List ℕ) : writes (measureList l) = l := by
  induction l <;> simp_all [measureList, writes]

theorem writes_aux (ideal : Bool) (i : ℕ) :
    writes (if ideal then (S i).idealX else (S i).winX) = (S i).w.flag :: (bank S i).qubits := by
  cases ideal <;> simp [Setup.winX, Setup.idealX, auxFlag, auxBank, lowX, u4X, eraseX,
    writes, writes_bank, bank]

def wire (i t : ℕ) := W1.Lookup.qAt (addr S i) ((addr S i).width - 1 - t)

theorem writes_bits (M i n : ℕ) (look : ℕ → ℕ) :
    writes (Readout.windowBitsAt (pos S M) look (addr S i) (offset S i) n) =
      (List.range n).map (wire S i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Readout.windowBitsAt, writes, ih, List.range_succ, List.map_append]
    rfl

theorem writes_round (M : ℕ) (ideal : Bool) (i : ℕ) :
    writes (round S M ideal i) =
      (S i).w.flag :: ((bank S i).qubits ++ (List.range (addr S i).width).map (wire S i)) := by
  rw [round, pre, writes, writes, writes_aux, Readout.readout]
  rw [writes_bits S M i (addr S i).width (look ideal)]
  rfl

theorem writes_chain (l : List MGateX) : writes (chain l) = l.flatMap writes := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change writes a ++ writes (chain l) = _
    rw [ih, List.flatMap_cons]

/-- Length on entry to each window, for either list, even if later widths differ. -/
theorem prefix_count (ideal : Bool) (hi : i ≤ M) :
    (chain ((body S M ideal).take i)).numMeas = flag S i := by
  rw [← length_writes, writes_chain, body, ← List.map_take, List.take_range, min_eq_left hi]
  clear hi
  induction i with
  | zero => simp [flag, Readout.flagSlot, W1.windowOffset]
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append, ih, flag_succ]
    simp [writes_round, erase, Reg.width, Nat.add_assoc]
    omega

theorem count_frame (L : LowGate) (M : ℕ) (ideal : Bool) :
    (frame L (body S M ideal)).numMeas = flag S M := by
  have h := prefix_count S ideal (le_refl M)
  rw [List.take_of_length_le (length_body S M ideal).le] at h
  simp [frame, lowX, MGateX.numMeas, h]

/-- Drop the actual prefix of the assembled circuit. The next slots are the
flag, bank in register order, and readout in descending address order. -/
theorem writes_from_flag (L : LowGate) (ideal : Bool) (hi : i < M) :
    ∃ tail, (writes (frame L (body S M ideal))).drop (flag S i) =
      (S i).w.flag :: ((bank S i).qubits ++ ((List.range (addr S i).width).map (wire S i) ++ tail)) := by
  have hp := prefix_count S ideal hi.le
  rw [← length_writes, writes_chain] at hp
  have hl : i < (body S M ideal).length := by simpa using hi
  have he : (body S M ideal)[i] = round S M ideal i := by simp [body]
  refine ⟨((body S M ideal).drop (i + 1)).flatMap writes, ?_⟩
  simp only [frame, lowX, writes, List.nil_append, List.append_nil, writes_chain]
  conv_lhs => rw [← List.take_append_drop (i + 1) (body S M ideal),
    List.take_succ_eq_append_getElem hl, he, List.append_assoc, List.flatMap_append, ← hp]
  simp [writes_round]

theorem writes_at_pos (L : LowGate) (ideal : Bool) (hi : i < M) (ht : t < (addr S i).width) :
    (writes (frame L (body S M ideal)))[pos S M (offset S i + t)]? = some (wire S i t) := by
  obtain ⟨tail, h⟩ := writes_from_flag S L ideal hi
  rw [pos_at S hi ht, erase, Nat.add_assoc, Nat.add_assoc, ← List.getElem?_drop, h]
  rw [Nat.add_comm 1, List.getElem?_cons_succ, List.getElem?_append_right, List.getElem?_append_left]
  · unfold Reg.width at ht
    simp [Reg.width, ht]
  · simpa [Reg.width] using ht
  · exact Nat.le_add_right _ _

theorem aux_bounds (hi : i < M) :
    flag S i < flag S M ∧ erase S i + (bank S i).width ≤ flag S M := by
  have h := flag_mono S (show i + 1 ≤ M from hi)
  rw [flag_succ, erase] at h
  unfold erase
  omega

theorem flag_read {r : Record} (hr : r.length = erase S i) :
    r.getLastD false = r.getD (flag S i) false := by
  rw [List.getD_eq_getElem?_getD, ← show r.length - 1 = flag S i by rw [hr, erase]; omega,
    ← List.getLast?_eq_getElem?]
  cases r <;> rfl

theorem erase_read {r : Record} (hr : r.length = erase S i + (bank S i).width) :
    lastBits (bank S i).width r = r.drop (erase S i) := by
  simp [lastBits, hr]

section Body

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- Reduce the body isometry obligation to just the window gates. -/
theorem body_isom (ideal : Bool)
    (hw : ∀ i < M, (if ideal then (S i).idealX else (S i).winX).Isom qs) :
    ∀ g ∈ body S M ideal, g.Isom qs := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  exact ⟨⟨trivial, hw i (List.mem_range.mp hi)⟩, Readout.isom_windowBitsAt _ _ _ _ _⟩

variable [GateSemanticsCore qs] [MeasureClass qs]

theorem prefix_support (ideal : Bool) (hi : i ≤ M) (ψ : qs.State) (r : Record)
    (hr : r.length ≠ flag S i) :
    Compose.prefixState qs (body S M ideal) (MState.init ψ) i r = 0 := by
  rw [Compose.prefixState, ← eval_chain]
  exact eval_init_support _ _ _ (by rwa [prefix_count S ideal hi])

/-- The live record immediately before the phase of bit `t` ends at `pos`,
so `prior_slot` rules out a default or future read on every supported branch. -/
theorem bit_support (ideal : Bool) (hi : i < M) (ht : t < (addr S i).width) (ψ : qs.State)
    (r : Record) (hr : r.length ≠ pos S M (offset S i + t)) :
    (Readout.windowBitsAt (pos S M) (look ideal) (addr S i) (offset S i) t).eval
      ((pre S ideal i).eval (Compose.prefixState qs (body S M ideal) (MState.init ψ) i)) r = 0 := by
  have hp : (pre S ideal i).numMeas = 1 + (bank S i).width := by
    rw [← length_writes, pre, writes, writes_aux]
    simp [writes, Reg.width, Nat.add_comm]
  apply eval_support _ (eval_support _ (prefix_support S ideal hi.le ψ))
  rw [hp, Readout.numMeas_windowBitsAt]
  rw [pos_at S hi ht, erase] at hr
  omega

end Body

end Shor.VE2.Run
