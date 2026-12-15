import ForShor.Extensions.VE2.D4Realization
import ForShor.Extensions.VE2.D4Oracle

/-! Pure arithmetic inputs suffice to *choose* abstract LowGate references.
Matching the gates already in a particular setup remains a separate question. -/
namespace Shor.VE2.Native.D4
open Leaf

structure Row (α : Type) where
  r : Rec
  pos : 1 ≤ r.wx
  x : α → ℕ → Bool
  z : α → ℕ → Bool

structure Arithmetic {B α : Type} (read : B → α) (target : B → ℚ) (role : ℕ) where
  rows : List (Row α)
  ledger : (rows.map Row.r).Perm (occurrences (selected31Records.filter fun r => r.role = role))
  identity : ∀ b, ∃ k : ℤ, (rows.map fun c =>
    idealTurn c.r.τ c.r.wx c.r.wz (c.x (read b)) (c.z (read b))).sum = target b + k

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
  {α : Type} {read : qs.Basis → α} {target : qs.Basis → ℚ} {role : ℕ} {W : Finset ℕ}

private theorem row_gate (hw : W.Nonempty) (hd : Depends W read) (c : Row α) :
    HasPhase qs W (fun b => leafTurn c.r.τ c.r.wx c.r.wz c.r.A c.r.b (c.x (read b)) (c.z (read b))) := by
  apply oracle hw
  intro b b' hb
  simp only [hd b b' hb]

noncomputable def referenceCell (hw : W.Nonempty) (hd : Depends W read) (c : Row α) :
    Cell qs read where
  r := c.r
  pos := c.pos
  x := c.x
  z := c.z
  gate := (row_gate hw hd c).choose
  ket := (row_gate hw hd c).choose_spec.2

noncomputable def Arithmetic.plan (a : Arithmetic read target role)
    (hw : W.Nonempty) (hd : Depends W read) : Plan qs read target role where
  cells := a.rows.map (referenceCell hw hd)
  ledger := by rw [List.map_map]; exact a.ledger
  identity b := by rw [List.map_map]; exact a.identity b

theorem Arithmetic.foot (a : Arithmetic read target role) (hw : W.Nonempty) (hd : Depends W read) :
    (circuit (a.plan hw hd).cells).ownedFoot ⊆ W := by
  change (circuit (a.rows.map (referenceCell hw hd))).ownedFoot ⊆ W
  generalize a.rows = rows
  induction rows with
  | nil => exact Finset.empty_subset _
  | cons c rows ih => exact Finset.union_subset (row_gate hw hd c).choose_spec.1 ih

end Shor.VE2.Native.D4

namespace Shor.VE2.Native.RunLayout
open D4 Leaf

variable {η : ℝ} {s : Setup η} {B : Type} [RegEncoding B]

structure SiteArithmetic (s : Setup η) (qs : QSemantics) [RegEncoding qs.Basis] where
  u1 : Arithmetic (read1 (B := qs.Basis) s) (ptpTurn s.w.L1 s.w.env.data.active s.workR (1 / s.w.env.N)) 1
  u2 : Arithmetic (read2 (B := qs.Basis) s) (ppTurn s.w.env.work.active s.dcR
    (s.w.env.N / 2 ^ (regSize s.w.env.work.active + regSize s.w.env.data.active + 1))) 2
  u5 : Arithmetic (read5 (B := qs.Basis) s) (ptpTurn (s.w.env.data.grow 1).active s.w.L5 s.workR
    (-1 / s.w.env.N)) 5

def wires1 (s : Setup η) := (s.w.env.data.active.qubits ++ s.w.L1.qubits ++ s.w.env.work.active.qubits).toFinset
def wires2 (s : Setup η) := (s.w.env.work.active.qubits ++ (s.w.env.data.grow 1).active.qubits).toFinset
def wires5 (s : Setup η) := ((s.w.env.data.grow 1).active.qubits ++ s.w.L5.qubits ++ s.w.env.work.active.qubits).toFinset

private theorem reads1 : Depends (wires1 s) (read1 (B := B) s) := by
  intro b b' h
  unfold read1
  refine Prod.ext (W1.Frame.toNat_congr _ ?_) (Prod.ext (W1.Frame.toNat_congr _ ?_) (W1.Frame.toNat_congr _ ?_))
  all_goals intro q hq; apply h; simp [wires1, Setup.workR, GradQFT.revReg] at hq ⊢; tauto

private theorem reads2 : Depends (wires2 s) (read2 (B := B) s) := by
  intro b b' h
  unfold read2
  refine Prod.ext (W1.Frame.toNat_congr _ ?_) (W1.Frame.toNat_congr _ ?_)
  all_goals intro q hq; apply h; simp [wires2, Setup.dcR, GradQFT.revReg] at hq ⊢; tauto

private theorem reads5 : Depends (wires5 s) (read5 (B := B) s) := by
  intro b b' h
  unfold read5
  refine Prod.ext (W1.Frame.toNat_congr _ ?_) (Prod.ext (W1.Frame.toNat_congr _ ?_) (W1.Frame.toNat_congr _ ?_))
  all_goals intro q hq; apply h; simp [wires5, Setup.workR, GradQFT.revReg] at hq ⊢; tauto

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- The reference is constructed from the supplied classical decompositions,
including the actual unrounded-to-rounded N2 leaf function in each cell. -/
noncomputable def SiteArithmetic.plans (a : SiteArithmetic s qs)
    (hw : 0 < s.w.env.work.active.width) : SitePlans s qs := by
  let q := W1.Lookup.qAt s.w.env.work.active 0
  have hm : q ∈ s.w.env.work.active.qubits := W1.Lookup.qAt_mem _ hw
  exact ⟨a.u1.plan ⟨q, by simp [wires1, hm]⟩ reads1,
    a.u2.plan ⟨q, by simp [wires2, hm]⟩ reads2, a.u5.plan ⟨q, by simp [wires5, hm]⟩ reads5⟩

theorem SiteArithmetic.foot (a : SiteArithmetic s qs) (hw : 0 < s.w.env.work.active.width) :
    let p := a.plans (qs := qs) hw
    (circuit p.u1.cells).ownedFoot ⊆ wires1 s ∧ (circuit p.u2.cells).ownedFoot ⊆ wires2 s ∧
      (circuit p.u5.cells).ownedFoot ⊆ wires5 s := by
  let q := W1.Lookup.qAt s.w.env.work.active 0
  have hm : q ∈ s.w.env.work.active.qubits := W1.Lookup.qAt_mem _ hw
  exact ⟨a.u1.foot ⟨q, by simp [wires1, hm]⟩ reads1,
    a.u2.foot ⟨q, by simp [wires2, hm]⟩ reads2, a.u5.foot ⟨q, by simp [wires5, hm]⟩ reads5⟩

/-- Arithmetic-only route for a setup populated with the reference gates. The
three equations are syntax checks; no action of a site or leaf is postulated. -/
theorem Linked.referenceInputs [GateSemanticsFacts qs] [MeasureClass qs]
    {R : RunLayout} {S : ℕ → Setup η} {i : ℕ} (h : R.Linked S) (hi : i < R.sched.length)
    (a : SiteArithmetic (S i) qs) :
    let p := a.plans (by rw [← (h.window i hi).work, h.shape.work]; decide)
    (S i).site1 = circuit p.u1.cells → (S i).site2 = circuit p.u2.cells →
    (S i).site5 = circuit p.u5.cells → R.PhaseInputs S qs i := by
  intro p
  exact h.phaseInputs hi p

end Shor.VE2.Native.RunLayout
