import Hybrid.RectFamily
import Hybrid.FourierFootprint

namespace Hybrid
open Shor ArithmeticAQFT PhaseProduct PhaseProduct.Physical PhaseProduct.Physical.KMY

/-- Context-specific occurrence IDs and a separately supplied certified provider
for every disjoint operand pair and exact pi-unit coefficient. -/
structure CTResolver where
  tag : Reg → Reg → Angle → String
  choose : ∀ (x z : Reg) (θ : Angle), Shor.Disjoint x z →
    PhaseProvider ⟨tag x z θ, x.qubits, z.qubits, none, θ⟩
  root : ∀ x z θ (h : Shor.Disjoint x z),
    (choose x z θ h).authority = (⟨tag x z θ, x.qubits, z.qubits, none, θ⟩ : PhaseSite).rootAuthority

private instance listDisjointDecidable (a b : List Nat) : Decidable (a.Disjoint b) :=
  decidable_of_iff (_root_.Disjoint a.toFinset b.toFinset) List.disjoint_toFinset_iff_disjoint

private def regDisjointDecidable (x z : Reg) : Decidable (Shor.Disjoint x z) :=
  listDisjointDecidable x.qubits z.qubits

/-- A resolver emits the selected actual provider circuit; overlapping operands
are explicitly mapped to id and are not used by the disjoint-site theorem. -/
def CTResolver.middle (R : CTResolver) : Middle := fun x z θ =>
  @dite LowGate (Shor.Disjoint x z) (regDisjointDecidable x z)
    (fun h => (R.choose x z θ h).circuit) (fun _ => .id)

theorem CTResolver.middle_of_disjoint (R : CTResolver) (x z : Reg) (θ : Angle)
    (h : Shor.Disjoint x z) : R.middle x z θ = (R.choose x z θ h).circuit := by
  unfold CTResolver.middle
  exact dite_eq_left h

theorem CTResolver.middle_of_overlap (R : CTResolver) (x z : Reg) (θ : Angle)
    (h : ¬Shor.Disjoint x z) : R.middle x z θ = .id := by
  unfold CTResolver.middle
  exact dite_eq_right h

theorem CTResolver.middle_exact (R : CTResolver) :
    MiddleExact Model.qs (fun _ => True) R.middle := by
  intro x z hdis θ b _
  rw [R.middle_of_disjoint x z θ hdis]
  let p := R.choose x z θ hdis
  have hc : p.NoClean := by
    intro q
    rw [R.root]
    exact PhaseSite.root_noClean _ q
  have he := p.eval_ket_of_noClean hc b
  rw [evalLowCLM_apply] at he
  change LowerGateClass.evalL (qs := Model.qs) p.circuit (Model.ket b) = _
  rw [he]
  congr 1
  change PhaseProduct.phase 1 (θ * enableBit none (physicalBits b) *
    value x.qubits (physicalBits b) * value z.qubits (physicalBits b)) = _
  rw [value_register, value_register]
  simp only [enableBit, Option.elim_none, mul_one]
  unfold PhaseProduct.phase turnPhase
  congr 1
  push_cast
  ring

theorem CTResolver.middle_footprint (R : CTResolver) : MiddleFootprint R.middle := by
  intro x z θ
  classical
  by_cases h : Shor.Disjoint x z
  · rw [R.middle_of_disjoint x z θ h]
    intro q hq
    have hp := (R.choose x z θ h).support q hq
    rw [R.root] at hp
    have hdata : q ∈ x.qubits ++ z.qubits := by
      by_contra hn
      have hn1 : q ∉ x.qubits := fun hq => hn (List.mem_append_left _ hq)
      have hn2 : q ∉ z.qubits := fun hq => hn (List.mem_append_right _ hq)
      simp [Authority.access, PhaseSite.rootAuthority, hn1, hn2] at hp
    simpa [List.mem_append] using hdata
  · rw [R.middle_of_overlap x z θ h]
    simp [LowGate.usedQubits]

/-- Physical operand disjointness supplies the full PhaseSite apart proof. -/
theorem ctSiteApart (id : String) (x z : Reg) (θ : Angle) (h : Shor.Disjoint x z) :
    (⟨id, x.qubits, z.qubits, none, θ⟩ : PhaseSite).Apart := by
  refine ⟨x.nodup, z.nodup, ?_, ?_⟩
  · intro a ha b hb hab
    subst b
    exact (List.disjoint_left.mp h) ha hb
  · simp

/-- Explicit all-width supplied policy: eligible rectangles execute the KMY
child and remaining grid strips; smaller sites use the exact grid fallback. -/
def largestSquareResolver (id : String) : CTResolver where
  tag := fun _ _ _ => id
  choose := fun x z θ h => largestSquarePolicy _ (ctSiteApart id x z θ h)
  root := fun _ _ _ _ => largestSquarePolicy_root _ _


#print axioms CTResolver.middle_exact
#print axioms CTResolver.middle_footprint
end Hybrid
