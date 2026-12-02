import Hybrid.Admission
import Hybrid.ChosenSteps
import Hybrid.CTProvider

namespace Hybrid
open Shor ArithmeticAQFT

/-- Six independent actual root-authority provider selections, shared only
with the corresponding matched adjoints. -/
structure ResolverChoices where
  accumulator : CTResolver
  scaledLow : CTResolver
  ordinaryLow : CTResolver
  first : CTResolver
  second : CTResolver
  high : CTResolver

namespace ResolverChoices

def transfer (p : ResolverChoices) : TransferChoices :=
  ⟨p.accumulator.middle, p.scaledLow.middle, p.ordinaryLow.middle,
    p.first.middle, p.second.middle, p.high.middle⟩

theorem exact_transfer (p : ResolverChoices) : p.transfer.Exact :=
  ⟨p.accumulator.middle_exact, p.scaledLow.middle_exact, p.ordinaryLow.middle_exact,
    p.first.middle_exact, p.second.middle_exact, p.high.middle_exact⟩

theorem transfer_support (p : ResolverChoices) (a : ℤ) (x hi z : Reg) :
    (p.transfer.circuit a x hi z).usedQubits ⊆ x.qubits.toFinset ∪ hi.qubits.toFinset ∪ z.qubits.toFinset := by
  let allowed := x.qubits.toFinset ∪ hi.qubits.toFinset ∪ z.qubits.toFinset
  have hx : x.qubits.toFinset ⊆ allowed := by intro q h; simp [allowed,h]
  have hh : hi.qubits.toFinset ⊆ allowed := by intro q h; simp [allowed,h]
  have hz : z.qubits.toFinset ⊆ allowed := by intro q h; simp [allowed,h]
  have hf := (scaledCT_support _ p.accumulator.middle_footprint 1 z).trans hz
  have hs := (scaledCT_support _ p.scaledLow.middle_footprint a x).trans hx
  have ho := (scaledCT_support _ p.ordinaryLow.middle_footprint 1 x).trans hx
  have h₁ (θ : Angle) := (p.first.middle_footprint x z θ).trans (Finset.union_subset hx hz)
  have h₂ (θ : Angle) := (p.second.middle_footprint x z θ).trans (Finset.union_subset hx hz)
  have hH (θ : Angle) := (p.high.middle_footprint hi z θ).trans (Finset.union_subset hh hz)
  unfold transfer TransferChoices.circuit
  dsimp only
  split <;> simp only [splitActions, LowGate.usedQubits, Finset.union_subset_iff]
  · exact ⟨hf,h₁ _,⟨hs,ho⟩,h₂ _,hf⟩
  · exact ⟨hf,⟨hH _,h₁ _⟩,⟨hs,ho⟩,h₂ _,hf⟩

end ResolverChoices


/-- Ordered input views plus the physical top, flag, helper and optional
isolated caller control. Numerical and alias errors are checked before emission. -/
structure RawComparator where
  data : List Nat
  work : List Nat
  top : Nat
  helper : Nat
  flag : Nat
  rootControl : Option Nat
  modulus : Nat

namespace RawComparator

def slots (r : RawComparator) : List Nat :=
  r.flag :: r.top :: r.helper :: (r.work ++ r.data)

def Admitted (r : RawComparator) : Prop :=
  2 ≤ r.data.length ∧ r.data.length ≤ r.work.length ∧
    1 < r.modulus ∧ r.modulus < 2^r.data.length ∧
    (r.rootControl.toList ++ r.slots).Nodup

instance (r : RawComparator) : Decidable r.Admitted := by
  unfold Admitted
  infer_instance

theorem slots_distinct (r : RawComparator) (h : r.Admitted) : r.slots.Nodup :=
  (List.nodup_append.mp h.2.2.2.2).2.1

theorem root_control_outside (r : RawComparator) (h : r.Admitted)
    (q : Nat) (hq : q ∈ r.rootControl) : q ∉ r.slots := by
  intro hs
  have hc : q ∈ r.rootControl.toList := by simpa using hq
  exact (List.nodup_append.mp h.2.2.2.2).2.2 q hc q hs rfl

private theorem word_distinct (r : RawComparator) (h : r.Admitted) :
    (r.work ++ r.data).Nodup := by
  have hh := r.slots_distinct h
  exact (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hh).2).2).2

def valuation (r : RawComparator) : Nat := valuationFuel r.data.length r.modulus
def oddPart (r : RawComparator) : Nat := r.modulus / 2^r.valuation
def split (r : RawComparator) : Nat := r.work.length - r.valuation

def layout (r : RawComparator) (h : r.Admitted) : Layout :=
  let w : Reg := ⟨r.work, (List.nodup_append.mp (r.word_distinct h)).1⟩
  { data := ⟨r.data, (List.nodup_append.mp (r.word_distinct h)).2.1⟩
    lowWork := w.take r.split
    highWork := w.drop r.split
    top := r.top
    helper := r.helper
    flag := r.flag
    distinct := by
      change (r.flag :: r.top :: r.helper :: ((r.work.take r.split ++ r.work.drop r.split) ++ r.data)).Nodup
      rw [List.take_append_drop]
      exact r.slots_distinct h }

theorem layout_fullData (r : RawComparator) (h : r.Admitted) :
    (r.layout h).fullData.qubits = r.data ++ [r.top] := rfl

theorem layout_work (r : RawComparator) (h : r.Admitted) :
    (r.layout h).work.qubits = r.work :=
  List.take_append_drop _ _

theorem layout_admission (r : RawComparator) (h : r.Admitted) :
    StreamAdmission (r.layout h) r.modulus r.oddPart := by
  obtain ⟨hm, ho, hi, hv⟩ := valuation_quotient r.data.length r.modulus (by have := h.2.2.1; omega) h.2.2.2.1
  change r.valuation < r.data.length at hv
  have hwd := h.2.1
  have hw : (r.layout h).highWork.width = r.valuation := by
    change (r.work.drop (r.work.length - r.valuation)).length = _
    rw [List.length_drop]
    omega
  refine ⟨hm,ho,?_,h.2.2.2.1⟩
  change r.modulus = r.oddPart * 2^(r.layout h).highWork.width
  rw [hw, Nat.mul_comm]
  exact hi

/-- Check the raw geometry, then emit the provider-parametric literal circuit. -/
def compile (r : RawComparator) (R : CTResolver) : Option LowGate :=
  if h : r.Admitted then some (streamedComparator R.middle (r.layout h) r.oddPart) else none

/-- The independently chosen occurrences are carried through unchanged. -/
def compileChosen (r : RawComparator) (p : ResolverChoices) : Option LowGate :=
  if h : r.Admitted then some (chosenComparator p.transfer (r.layout h) r.oddPart) else none

theorem compile_of_admitted (r : RawComparator) (R : CTResolver) (h : r.Admitted) :
    r.compile R = some (streamedComparator R.middle (r.layout h) r.oddPart) := by
  simp [compile,h]

theorem compile_reject (r : RawComparator) (R : CTResolver) :
    r.compile R = none ↔ ¬r.Admitted := by
  by_cases h : r.Admitted <;> simp [compile,h]

theorem compile_chosen_reject (r : RawComparator) (p : ResolverChoices) :
    r.compileChosen p = none ↔ ¬r.Admitted := by
  by_cases h : r.Admitted <;> simp [compileChosen,h]

theorem compile_basis (r : RawComparator) (R : CTResolver) {g : LowGate}
    (hg : r.compile R = some g) :
    ∃ h : r.Admitted, ∀ b : Model.ModelBasis,
      LowerGateClass.evalL (qs := Model.qs) g (Model.qs.ket b) =
        Model.qs.ket (streamedComparatorBasis (r.layout h) r.modulus b) := by
  have h : r.Admitted := by
    by_contra hn
    rw [(r.compile_reject R).mpr hn] at hg
    contradiction
  rw [r.compile_of_admitted R h] at hg
  cases hg
  refine ⟨h,?_⟩
  intro b
  exact streamedComparator_basis R.middle (fun _ => True) R.middle_exact (r.layout h)
    (r.layout_admission h) (by unfold WriteStable; intros; trivial)
    (by unfold WriteStable; intros; trivial) (by intros; trivial) b trivial

theorem compile_chosen_matches (r : RawComparator) (p : ResolverChoices)
    (R : CTResolver) {g : LowGate} (hg : r.compileChosen p = some g) :
    ∃ g', r.compile R = some g' ∧ Same g g' := by
  have h : r.Admitted := by
    by_contra hn
    rw [(r.compile_chosen_reject p).mpr hn] at hg
    contradiction
  have he : chosenComparator p.transfer (r.layout h) r.oddPart = g := by
    have hsome : some (chosenComparator p.transfer (r.layout h) r.oddPart) = some g := by
      simpa [compileChosen,h] using hg
    exact Option.some.inj hsome
  refine ⟨_, r.compile_of_admitted R h, ?_⟩
  rw [← he]
  exact chosenComparator_same p.transfer p.exact_transfer (r.layout h) r.oddPart (r.layout_admission h).odd R.middle R.middle_exact

private theorem body_slots (r : RawComparator) (h : r.Admitted) :
    (r.layout h).lowWork.qubits.toFinset ∪ (r.layout h).highWork.qubits.toFinset ∪
      (r.layout h).accum.qubits.toFinset ⊆ r.slots.toFinset := by
  intro q hq
  simp only [Finset.mem_union, List.mem_toFinset] at hq ⊢
  rcases hq with (hl | hh) | ha
  · have hw : q ∈ (r.layout h).work.qubits := List.mem_append_left _ hl
    rw [r.layout_work h] at hw
    simp [slots,hw]
  · have hw : q ∈ (r.layout h).work.qubits := List.mem_append_right _ hh
    rw [r.layout_work h] at hw
    simp [slots,hw]
  · change q ∈ r.data ++ [r.helper] at ha
    rcases List.mem_append.mp ha with hd | hm
    · simp [slots,hd]
    · rcases List.mem_singleton.mp hm with rfl
      simp [slots]

private theorem wrap_support (r : RawComparator) (h : r.Admitted) (body : LowGate)
    (hb : body.usedQubits ⊆ r.slots.toFinset) :
    (maskedCopy (r.layout h) ;; computeCopyUncompute body (maskedCopy (r.layout h))).usedQubits ⊆
      r.slots.toFinset := by
  have hc : (maskedCopy (r.layout h)).usedQubits ⊆ r.slots.toFinset := by
    simp [maskedCopy, LowGate.usedQubits, Finset.insert_subset_iff, slots, layout]
  simp only [computeCopyUncompute, LowGate.usedQubits, Finset.union_subset_iff]
  exact ⟨hc,hb,hc,hb⟩

theorem compile_support (r : RawComparator) (R : CTResolver) {g : LowGate}
    (hg : r.compile R = some g) : g.usedQubits ⊆ r.slots.toFinset := by
  obtain ⟨h,_⟩ := r.compile_basis R hg
  rw [r.compile_of_admitted R h] at hg
  cases hg
  exact r.wrap_support h _ ((splitTransferWithHigh_support _ R.middle_footprint _ _ _ _).trans (r.body_slots h))

theorem compile_chosen_support (r : RawComparator) (p : ResolverChoices) {g : LowGate}
    (hg : r.compileChosen p = some g) : g.usedQubits ⊆ r.slots.toFinset := by
  have h : r.Admitted := by
    by_contra hn
    rw [(r.compile_chosen_reject p).mpr hn] at hg
    contradiction
  have he : chosenComparator p.transfer (r.layout h) r.oddPart = g := by
    have hsome : some (chosenComparator p.transfer (r.layout h) r.oddPart) = some g := by
      simpa [compileChosen,h] using hg
    exact Option.some.inj hsome
  rw [← he]
  exact r.wrap_support h _ ((p.transfer_support _ _ _ _).trans (r.body_slots h))

theorem compile_control_protected (r : RawComparator) (R : CTResolver) {g : LowGate}
    (hg : r.compile R = some g) (q : Nat) (hq : q ∈ r.rootControl) : q ∉ g.usedQubits := by
  obtain ⟨h,_⟩ := r.compile_basis R hg
  exact fun hc => r.root_control_outside h q hq (List.mem_toFinset.mp (r.compile_support R hg hc))



theorem compile_chosen_control_protected (r : RawComparator) (p : ResolverChoices) {g : LowGate}
    (hg : r.compileChosen p = some g) (q : Nat) (hq : q ∈ r.rootControl) : q ∉ g.usedQubits := by
  have h : r.Admitted := by
    by_contra hn
    rw [(r.compile_chosen_reject p).mpr hn] at hg
    contradiction
  exact fun hc => r.root_control_outside h q hq (List.mem_toFinset.mp (r.compile_chosen_support p hg hc))

private def validEven : RawComparator :=
  ⟨[0,1], [2,3,4], 5, 6, 7, some 8, 2⟩
private def validOdd : RawComparator := { validEven with modulus := 3 }

theorem accepts_even : (validEven.compile (largestSquareResolver "raw-even")).isSome = true := by
  have h : validEven.Admitted := by decide +kernel
  rw [validEven.compile_of_admitted _ h]
  rfl

theorem accepts_odd : (validOdd.compile (largestSquareResolver "raw-odd")).isSome = true := by
  have h : validOdd.Admitted := by decide +kernel
  rw [validOdd.compile_of_admitted _ h]
  rfl

theorem rejects_alias : ({ validEven with helper := 4 }.compile (largestSquareResolver "raw")).isNone = true := by
  have h : ¬ ({ validEven with helper := 4 } : RawComparator).Admitted := by decide +kernel
  rw [(compile_reject _ _).mpr h]
  rfl

theorem rejects_control_alias :
    ({ validEven with rootControl := some 4 }.compile (largestSquareResolver "raw")).isNone = true := by
  have h : ¬ ({ validEven with rootControl := some 4 } : RawComparator).Admitted := by decide +kernel
  rw [(compile_reject _ _).mpr h]
  rfl

theorem rejects_width :
    ({ validEven with work := [2] }.compile (largestSquareResolver "raw")).isNone = true := by
  have h : ¬ ({ validEven with work := [2] } : RawComparator).Admitted := by decide +kernel
  rw [(compile_reject _ _).mpr h]
  rfl

theorem rejects_modulus :
    ({ validEven with modulus := 4 }.compile (largestSquareResolver "raw")).isNone = true := by
  have h : ¬ ({ validEven with modulus := 4 } : RawComparator).Admitted := by decide +kernel
  rw [(compile_reject _ _).mpr h]
  rfl

#print axioms ResolverChoices.transfer_support
#print axioms compile_support
#print axioms compile_chosen_support
#print axioms compile_control_protected
#print axioms compile_chosen_control_protected
#print axioms root_control_outside
#print axioms layout_fullData
#print axioms layout_work
#print axioms layout_admission
#print axioms compile_basis
#print axioms compile_chosen_matches
#print axioms accepts_even
#print axioms accepts_odd
#print axioms rejects_alias
#print axioms rejects_control_alias
#print axioms rejects_width
#print axioms rejects_modulus

end RawComparator
end Hybrid
