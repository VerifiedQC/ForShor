import PhaseProduct.Physical.Grid
import PhaseProduct.Physical.Scoped

namespace PhaseProduct.Physical

variable {Q : Type} [DecidableEq Q]

/-- Ordered injective bit-position maps. Both registers are data and the optional
control is a distinct physical identity throughout the call. -/
structure GridView (e : Authority Q) (sl : Slot) where
  left : Fin sl.left.width ↪ Q
  right : Fin sl.right.width ↪ Q
  control : Option Q
  apart : GridApart control left right
  controlShape : control.isSome = sl.controlled
  leftData : ∀ i, e.role (left i) = .data
  rightData : ∀ j, e.role (right j) = .data
  semantic : ∀ q ∈ control, e.role q = .control
  dataCovered : ∀ q, e.role q = .data → (∃ i, left i = q) ∨ (∃ j, right j = q)
  controlCovered : ∀ q, e.role q = .control → q ∈ control
  leftMutable : ∀ i, left i ∉ e.controls
  rightMutable : ∀ j, right j ∉ e.controls

variable {e : Authority Q} {sl : Slot}

def GridView.input (v : GridView e sl) (s : Logical e.role) : Input sl where
  x i := s ⟨v.left i, Or.inl (v.leftData i)⟩
  z j := s ⟨v.right j, Or.inl (v.rightData j)⟩
  control := v.control.elim true (fun c =>
    if h : e.role c = .control then s ⟨c,Or.inr h⟩ else false)

def GridView.program (v : GridView e sl) : Circuit Q := phaseGrid v.control v.left v.right
  (fun i j => sl.scale * (weight sl.left i : ℚ) * (weight sl.right j : ℚ))

theorem GridView.exact (v : GridView e sl) :
    Exact v.program e.role (fun u => spec sl (v.input u)) := by
  intro s _
  have h := grid_slot sl v.control v.left v.right v.apart v.controlShape s
  convert h using 1
  congr 2
  cases hc : v.control with
  | none => simp [GridView.input, toLogical, hc, Function.comp_def]
  | some c => simp [GridView.input, toLogical, hc, v.semantic c hc, Function.comp_def]

omit [DecidableEq Q] in
theorem cell_writes {k : Option Q} {a b : Q} {t : ℚ} {g : Gate Q}
    (hg : g ∈ cell k a b t) {q : Q} (hq : q ∈ g.writes) : q = a ∨ q = b := by
  cases k with
  | none =>
    simp only [cell, controlledPhase, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl <;> simp_all [Gate.writes]
  | some c =>
    simp only [cell, triplePhase, controlledPhase, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Gate.writes]

omit [DecidableEq Q] in
theorem GridView.permitted (v : GridView e sl) : ∀ g ∈ v.program, Permitted e g := by
  let w := fun i j => sl.scale * (weight sl.left i : ℚ) * (weight sl.right j : ℚ)
  have hv := phaseGrid_valid v.apart w
  have ha := phaseGrid_supported v.control v.left v.right w e.access
    (fun c hc => by simp [Authority.access, v.semantic c hc])
    (fun i => by simp [Authority.access, v.leftData i])
    (fun j => by simp [Authority.access, v.rightData j])
  have hw : ∀ g ∈ v.program, ∀ q ∈ g.writes, q ∉ e.controls := by
    apply sequence_all
    intro i
    apply sequence_all
    intro j g hg q hq
    rcases cell_writes hg hq with rfl | rfl
    · exact v.leftMutable i
    · exact v.rightMutable j
  exact fun g hg => ⟨hv g hg,ha g hg,hw g hg⟩

def GridView.realization (v : GridView e sl) : Realization e (fun u => spec sl (v.input u)) where
  program := v.program
  checked s _ := Checked.of_gates v.permitted s
  exact := v.exact

def GridView.certified (v : GridView e sl) : Certified e (fun u => spec sl (v.input u)) where
  trace := .gates v.program
  authorized := v.permitted
  ready _ _ := trivial
  correct := v.exact.physical

def GridView.logicalWires (v : GridView e sl) : Set Q :=
  (Set.range v.left ∪ Set.range v.right) ∪ {q | q ∈ v.control}

omit [DecidableEq Q] in
theorem GridView.access_covered (v : GridView e sl) : e.access ⊆ v.logicalWires ∪ e.workspace := by
  intro q hq
  cases hr : e.role q with
  | data => exact Or.inl (Or.inl (v.dataCovered q hr))
  | control => exact Or.inl (Or.inr (v.controlCovered q hr))
  | clean => exact Or.inr (Or.inl hr)
  | dirty => exact Or.inr (Or.inr hr)
  | frame => exact False.elim (hq hr)

theorem GridView.strict_support (v : GridView e sl) {f : Logical e.role → ℚ}
    (a : Certified e f) (h : e.workspace = ∅) : Supported a.trace.program v.logicalWires := by
  intro g hg q hq
  have hc := v.access_covered (a.supported g hg hq)
  simpa [h] using hc

/-- Slot-specific substitution links exact replacement to the two physical operand
maps, the semantic control, and the caller's explicitly offered workspace. -/
theorem GridView.bound_swap {parent : Authority Q} {grant : Grant Q} {l : Layout Q}
    (v : GridView (childAuthority parent grant l) sl)
    (b : Binding parent grant l) (id : String)
    (old new : Certified (childAuthority parent grant l) (fun u => spec sl (v.input u))) :
    (Trace.call id grant l (fun u => spec sl (v.input u)) new.trace).Authorized parent ∧
    Supported new.trace.program (v.logicalWires ∪ (grant.clean ∪ grant.dirty)) ∧
    (∀ s, Clean l s → (Trace.call id grant l (fun u => spec sl (v.input u)) new.trace).Ready s) ∧
    (∀ (R : Type) (ψ : Payload l × R → ℂ),
      evolve old.trace.program old.valid (embed l ψ) = evolve new.trace.program new.valid (embed l ψ)) := by
  obtain ⟨ha,hr,he⟩ := bound_replacement id b old new
  refine ⟨ha,?_,hr,he⟩
  intro g hg q hq
  rcases v.access_covered (new.supported g hg hq) with hv | hc | hd
  · exact Or.inl hv
  · exact Or.inr (Or.inl (b.cleanGrant q hc).1)
  · exact Or.inr (b.dirtyGrant q hd).1

/-- A third data wire outside two single-wire operands cannot be relabeled as a
slot operand to authorize a temporary X followed by its inverse. -/
theorem spare_data_rejected {e : Authority (Fin 3)} (h : e.role 2 = .data) (sl : Slot) :
    ¬∃ v : GridView e sl, (∀ i, v.left i = 0) ∧ (∀ j, v.right j = 1) := by
  rintro ⟨v,hx,hz⟩
  rcases v.dataCovered 2 h with ⟨i,hi⟩ | ⟨j,hj⟩
  · rw [hx] at hi
    exact (by decide : (0 : Fin 3) ≠ 2) hi
  · rw [hz] at hj
    exact (by decide : (1 : Fin 3) ≠ 2) hj

end PhaseProduct.Physical
