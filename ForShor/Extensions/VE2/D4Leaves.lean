import ForShor.Extensions.VE2.Proofs.Leaf
import ForShor.Extensions.VE2.Compose
import ForShor.Extensions.W1.Proofs.Success
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowLocality
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.EvalL

/-! Abstract D4: each occurrence sees only the decoded operands. Its gate is a
reference phase, not the borrowing implementation of that phase by kickback. -/
namespace Shor.VE2.Native.D4
open Leaf

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
  {α : Type} {read : qs.Basis → α}

/-- One occurrence, including its signed-word encoders and local N2 ket law.
No operator allowance, whole-site ket law or locality proposition is an input. -/
structure Cell (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    {α : Type} (read : qs.Basis → α) where
  r : Rec
  pos : 1 ≤ r.wx
  x : α → ℕ → Bool
  z : α → ℕ → Bool
  gate : LowGate
  ket : ∀ b, LowerGateClass.evalL gate (qs.ket b) =
    Complex.exp (2 * Real.pi * Complex.I *
      ((leafTurn r.τ r.wx r.wz r.A r.b (x (read b)) (z (read b)) : ℝ) : ℂ)) • qs.ket b

def Cell.owed (c : Cell qs read) (v : α) : ℚ :=
  idealTurn c.r.τ c.r.wx c.r.wz (c.x v) (c.z v)

def eta (r : Rec) := allowance r.τ r.wx r.wz r.A r.b

noncomputable def Cell.leaf (c : Cell qs read) : LeafGate qs where
  gate := {
    op := LowerGateClass.evalL c.gate
    op_add := LowerGateClass.evalL_add _
    op_smul := LowerGateClass.evalL_smul _
    turn := fun b => leafTurn c.r.τ c.r.wx c.r.wz c.r.A c.r.b (c.x (read b)) (c.z (read b))
    op_ket := c.ket }
  ideal b := c.owed (read b)
  eta := eta c.r
  within b := Reference.ve_p9_leaf _ _ _ _ _ c.pos (c.x (read b)) (c.z (read b))

def circuit (cs : List (Cell qs read)) : LowGate :=
  cs.foldr (fun c tail => c.gate ;; tail) LowGate.id

/-- Permutation allows execution order to differ from ledger order. Replication
is by record multiplicity, not by the number of distinct parameter tuples. -/
def occurrences (rs : List Rec) := rs.flatMap (fun r => List.replicate r.mult r)

theorem selected_widths : ∀ r ∈ selected31Records, 1 ≤ r.wx := by decide +kernel

theorem selected_counts :
    ([1, 2, 5].map fun j => (occurrences (selected31Records.filter fun r => r.role = j)).length) =
      [55, 45, 55] := by decide +kernel

structure Plan (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs]
    {α : Type} (read : qs.Basis → α) (target : qs.Basis → ℚ) (role : ℕ) where
  cells : List (Cell qs read)
  ledger : (cells.map Cell.r).Perm
    (occurrences (selected31Records.filter fun r => r.role = role))
  /-- Exact Toom/Karatsuba arithmetic identity modulo whole turns (VE-P9 C3). -/
  identity : ∀ b, ∃ k : ℤ, (cells.map fun c => c.owed (read b)).sum = target b + k

private theorem sum_occurrences (rs : List Rec) :
    ((occurrences rs).map eta).sum = (rs.map fun r => (r.mult : ℚ) * eta r).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change ((List.replicate r.mult r ++ occurrences rs).map eta).sum = _
    rw [List.map_append, List.sum_append, ih, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    rfl

variable {target : qs.Basis → ℚ} {role : ℕ}

theorem Plan.charge (p : Plan qs read target role) :
    ((p.cells.map Cell.leaf).map LeafGate.eta).sum = siteAllowance selected31Records role := by
  have he := (p.ledger.map eta).sum_eq
  rw [sum_occurrences] at he
  rw [List.map_map] at he ⊢
  exact he

private theorem circuit_eq (cs : List (Cell qs read)) (ψ : qs.State) :
    LowerGateClass.evalL (circuit cs) ψ = opsComp ((cs.map Cell.leaf).map LeafGate.gate) ψ := by
  induction cs generalizing ψ with
  | nil => exact LowerGateClass.evalL_id ψ
  | cons c cs ih =>
    change LowerGateClass.evalL (c.gate ;; circuit cs) ψ = _
    rw [LowerGateClass.evalL_seq, ih]
    rfl

noncomputable def diagonal (cs : List (Cell qs read)) : DiagPhase qs where
  op := LowerGateClass.evalL (circuit cs)
  op_add := LowerGateClass.evalL_add _
  op_smul := LowerGateClass.evalL_smul _
  turn b := (((cs.map Cell.leaf).map LeafGate.gate).map fun d => d.turn b).sum
  op_ket b := (circuit_eq cs _).trans (sf_opsComp_ket _ b)

theorem Plan.within (p : Plan qs read target role) :
    PhaseSiteWithin (diagonal p.cells) target (siteAllowance selected31Records role) := by
  rw [← p.charge]
  refine Reference.ve_p9_site qs _ (p.cells.map Cell.leaf) target (circuit_eq _) ?_
  intro b
  rw [List.map_map]
  exact p.identity b

private theorem turn_congr (cs : List (Cell qs read)) {b b' : qs.Basis} (e : read b' = read b) :
    (diagonal cs).turn b' = (diagonal cs).turn b := by
  simp only [diagonal, List.map_map, Function.comp_def, Cell.leaf, e]

/-- Projectors commute by diagonality; X uses the actual operand reads; H is
the W1 linear combination of X and the two projectors. -/
theorem circuit_off [GateSemanticsFacts qs] [MeasureClass qs] (cs : List (Cell qs read))
    (F : List ℕ) (fr : ∀ q ∈ F, ∀ b, read (W1.Frame.flipB q b) = read b) :
    Compose.SiteOff qs (circuit cs) F := by
  intro q hq ψ
  let D := diagonal cs
  let a (b : qs.Basis) := Complex.exp (2 * Real.pi * Complex.I * ((D.turn b : ℝ) : ℂ))
  have hk : ∀ b, LowerGateClass.evalL (circuit cs) (qs.ket b) = a b • qs.ket b := D.op_ket
  have hp (o : ℕ) := (Readout.commPL_of_diag (q := q) (o := o) a hk ψ).symm
  have hx := (Readout.commXL_of_diag (q := q) a hk (fun b => by
    dsimp only [a, D]
    rw [turn_congr cs (b' := Readout.flipBit q b) (fr q hq b)]) ψ).symm
  rw [LowerGateClass.evalL_X, LowerGateClass.evalL_X] at hx
  refine ⟨hp, hx, ?_⟩
  have sub (x y : qs.State) : LowerGateClass.evalL (circuit cs) (x - y) =
      LowerGateClass.evalL (circuit cs) x - LowerGateClass.evalL (circuit cs) y :=
    map_sub (Readout.lowL (qs := qs) (circuit cs)) x y
  rw [W1.sf_H_identity qs q, W1.sf_H_identity qs q ψ, LowerGateClass.evalL_smul,
    sub, LowerGateClass.evalL_add, hx, hp, hp]

end Shor.VE2.Native.D4
