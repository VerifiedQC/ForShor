import ForShor.Shared.PhaseProduct.Physical.Circuit

namespace PhaseProduct.Physical

variable {Q : Type}

def bitVal (b : Bool) : ℚ := if b then 1 else 0
def enableBit (k : Option Q) (s : Bits Q) : ℚ := k.elim 1 (fun q => bitVal (s q))

/-- ab = (a+b-(a xor b))/2. Only the second wire is modified. -/
def controlledPhase (a b : Q) (t : ℚ) : Circuit Q :=
  [.phase a (t/2), .phase b (t/2), .cx a b, .phase b (-t/2), .cx a b]

/-- abc = (ab+c-((ab) xor c))/2. The first wire is read-only. -/
def triplePhase (a b c : Q) (t : ℚ) : Circuit Q :=
  controlledPhase a b (t/2) ++ [.phase c (t/2), .ccx a b c, .phase c (-t/2), .ccx a b c]

variable [DecidableEq Q]

theorem run_controlledPhase {a b : Q} (h : a ≠ b) (t : ℚ) (s : Bits Q) :
    run (controlledPhase a b t) s = (s, t * bitVal (s a) * bitVal (s b)) := by
  apply Prod.ext
  · funext q
    by_cases eq : q = b <;> simp [controlledPhase, run, Gate.step, eq, h]
  · cases ha : s a <;> cases hb : s b <;>
      simp [controlledPhase, run, Gate.angle, Gate.step, h, ha, hb, bitVal] <;> ring

theorem run_triplePhase {a b c : Q} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (t : ℚ) (s : Bits Q) :
    run (triplePhase a b c t) s = (s, t * bitVal (s a) * bitVal (s b) * bitVal (s c)) := by
  rw [triplePhase, run_append, run_controlledPhase hab]
  apply Prod.ext
  · funext q
    by_cases eq : q = c <;> simp [run, Gate.step, eq, hac, hbc]
  · cases ha : s a <;> cases hb : s b <;> cases hc : s c <;>
      simp [run, Gate.angle, Gate.step, hac, hbc, ha, hb, hc, bitVal] <;> ring

def sequence : {n : ℕ} → (Fin n → Circuit Q) → Circuit Q
  | 0, _ => []
  | _+1, f => f 0 ++ sequence (fun i => f i.succ)

theorem run_sequence {n : ℕ} (f : Fin n → Circuit Q) (a : Fin n → Bits Q → ℚ)
    (h : ∀ i s, run (f i) s = (s, a i s)) (s : Bits Q) :
    run (sequence f) s = (s, ∑ i, a i s) := by
  induction n with
  | zero => simp [sequence]
  | succ n ih =>
    rw [sequence, run_append, h, ih (fun i => f i.succ) (fun i => a i.succ) (fun i => h i.succ)]
    simp [Fin.sum_univ_succ]

def cell (k : Option Q) (a b : Q) (t : ℚ) : Circuit Q :=
  match k with
  | none => controlledPhase a b t
  | some c => triplePhase c a b t

def phaseGrid {n m : ℕ} (k : Option Q) (x : Fin n → Q) (z : Fin m → Q)
    (w : Fin n → Fin m → ℚ) : Circuit Q :=
  sequence (fun i => sequence (fun j => cell k (x i) (z j) (w i j)))

def GridApart {n m : ℕ} (k : Option Q) (x : Fin n → Q) (z : Fin m → Q) : Prop :=
  (∀ i j, x i ≠ z j) ∧ (∀ c ∈ k, (∀ i, c ≠ x i) ∧ (∀ j, c ≠ z j))

theorem run_phaseGrid {n m : ℕ} {k : Option Q} {x : Fin n → Q} {z : Fin m → Q}
    (h : GridApart k x z) (w : Fin n → Fin m → ℚ) (s : Bits Q) :
    run (phaseGrid k x z w) s =
      (s,∑ i, ∑ j, w i j * enableBit k s * bitVal (s (x i)) * bitVal (s (z j))) := by
  apply run_sequence
  intro i v
  apply run_sequence
  intro j u
  cases k with
  | none => simpa [cell, enableBit] using run_controlledPhase (h.1 i j) (w i j) u
  | some c =>
    obtain ⟨hx,hz⟩ := h.2 c rfl
    exact run_triplePhase (hx i) (hz j) (h.1 i j) _ _

omit [DecidableEq Q] in
theorem sequence_all {n : ℕ} {P : Gate Q → Prop} (f : Fin n → Circuit Q)
    (h : ∀ i g, g ∈ f i → P g) : ∀ g ∈ sequence f, P g := by
  induction n with
  | zero => simp [sequence]
  | succ n ih =>
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact h 0 _ hg
    · exact ih (fun i => f i.succ) (fun i => h i.succ) g hg

omit [DecidableEq Q] in
theorem phaseGrid_valid {n m : ℕ} {k : Option Q} {x : Fin n → Q} {z : Fin m → Q}
    (h : GridApart k x z) (w : Fin n → Fin m → ℚ) : Valid (phaseGrid k x z w) := by
  apply sequence_all
  intro i
  apply sequence_all
  intro j g hg
  have hxz := h.1 i j
  cases k with
  | none =>
    simp [cell, controlledPhase] at hg
    rcases hg with h|h|h|h|h <;> subst g <;> simp_all [Gate.Valid]
  | some c =>
    obtain ⟨hx,hz⟩ := h.2 c rfl
    simp [cell, triplePhase, controlledPhase] at hg
    aesop (add simp Gate.Valid)

omit [DecidableEq Q] in
theorem phaseGrid_supported {n m : ℕ} (k : Option Q) (x : Fin n → Q) (z : Fin m → Q)
    (w : Fin n → Fin m → ℚ) (A : Set Q) (hk : ∀ c ∈ k, c ∈ A)
    (hx : ∀ i, x i ∈ A) (hz : ∀ j, z j ∈ A) : Supported (phaseGrid k x z w) A := by
  apply sequence_all
  intro i
  apply sequence_all
  intro j g hg
  cases k with
  | none =>
    simp only [cell, controlledPhase, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl <;> simp [Gate.address, Set.insert_subset_iff, hx, hz]
  | some c =>
    have hc := hk c rfl
    simp only [cell, triplePhase, controlledPhase, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Gate.address, Set.insert_subset_iff, hc, hx, hz]

/-- Bridge to the existing signed or unsigned logical slot, at any widths. -/
theorem grid_slot (slot : Slot) (k : Option Q) (x : Fin slot.left.width → Q)
    (z : Fin slot.right.width → Q) (h : GridApart k x z) (hc : k.isSome = slot.controlled)
    (s : Bits Q) :
    run (phaseGrid k x z (fun i j =>
      slot.scale * (weight slot.left i : ℚ) * (weight slot.right j : ℚ))) s =
      (s, spec slot ⟨s ∘ x, s ∘ z, k.elim true s⟩) := by
  rw [run_phaseGrid h, ← grid_correct]
  congr 1
  unfold grid
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : enableBit k s = enabled slot ⟨s ∘ x, s ∘ z, k.elim true s⟩ := by
    cases k with
    | none => simp [enableBit, enabled, ← hc]
    | some c => cases hs : s c <;> simp [enableBit, bitVal, enabled, ← hc, hs]
  simp only [he, Function.comp_apply, Int.cast_mul]
  have hd (b : Bool) : (digit b : ℚ) = bitVal b := by cases b <;> simp [digit,bitVal]
  simp only [hd]
  ring

end PhaseProduct.Physical
