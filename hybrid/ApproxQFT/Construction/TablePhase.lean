import ApproxQFT.Construction.PhaseProviders
import ApproxQFT.Proofs.Workspace
import ApproxQFT.Proofs.Resources
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.GateCount.Policy
import ForShor.ShorVerification.Implementation.QFT.Proofs.Lowering.Readiness
import ForShor.ShorVerification.Implementation.Lowerer.QFT

namespace ArithmeticAQFT
open Shor

/-- A suffix of the little-endian operand retains its high-order bits. -/
def highReg (r : Reg) (t : ℕ) : Reg := r.drop (r.width - t)

@[simp] theorem highReg_width (r : Reg) (t : ℕ) :
    (highReg r t).width = min r.width t := by
  simp [highReg, Reg.drop, Reg.width]
  omega

theorem highReg_read {B : Type*} [RegEncoding B] (r : Reg) (t : ℕ) (b : B) :
    RegEncoding.toNat (highReg r t) b = RegEncoding.toNat r b / 2^(r.width-t) := by
  let m := r.width-t
  have hm : m ≤ regSize r := Nat.sub_le ..
  have hlo := RegEncoding.toNat_lt_ASize (r.take m) b
  have hwidth : (r.take m).width = m := by
    change (r.qubits.take m).length = m
    rw [List.length_take]
    exact Nat.min_eq_left hm
  change RegEncoding.toNat (r.take m) b < 2^(r.take m).width at hlo
  rw [hwidth] at hlo
  change RegEncoding.toNat (r.drop m) b = RegEncoding.toNat r b / 2^m
  rw [toNat_take_drop r m hm b, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]

theorem retainedTurns_highReg {B : Type*} [RegEncoding B] (x z : Reg) (t : ℕ) (b : B) :
    retainedTurns x.width z.width t t (RegEncoding.toNat x b) (RegEncoding.toNat z b) =
      productTurns (highReg x t).width (highReg z t).width
        (RegEncoding.toNat (highReg x t) b) (RegEncoding.toNat (highReg z t) b) := by
  simp only [highReg_read, highReg_width, retainedTurns, productTurns, highPart, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have h : x.width + z.width = (x.width-t) + (z.width-t) + (min x.width t + min z.width t) := by omega
  rw [h, pow_add, pow_add (2:ℚ) (x.width-t)]
  field_simp

/-- The upstream node receives both operand widths after consuming its sign bits. -/
def retainedSignedNeed (L : PhaseProductLowerer) (t wx wz : ℕ) :=
  L.need (min (wx-1) t + 1) (min (wz-1) t + 1)

abbrev tableWorkspaceNeed (L : PhaseProductLowerer) (t : ℕ) :=
  qftWorkspaceNeedOf (retainedSignedNeed L t)

abbrev TableReserveOK (L : PhaseProductLowerer) (t : ℕ) (e : ExtReg) :=
  QFTReserveOKOf (tableWorkspaceNeed L t) e

abbrev TableWorkspaceOK (L : PhaseProductLowerer) (t : ℕ) (r X Z : Reg) :=
  QFTWorkspaceOKOf (tableWorkspaceNeed L t) r X Z

def tableReserve (L : PhaseProductLowerer) (t : ℕ) (e : ExtReg) :=
  (qftXWorkOf (tableWorkspaceNeed L t) e).qubits ++ (qftZWorkOf (tableWorkspaceNeed L t) e).qubits

theorem tableReserve_subset (L : PhaseProductLowerer) (t : ℕ) (e : ExtReg) :
    tableReserve L t e ⊆ e.reserve.qubits := by
  intro q hq
  rcases List.mem_append.mp hq with hx | hz
  · exact List.mem_of_mem_take hx
  · exact List.mem_of_mem_drop (List.mem_of_mem_take hz)

theorem tableReserve_disjoint (L : PhaseProductLowerer) (t : ℕ) (e : ExtReg) :
    e.active.qubits.Disjoint (tableReserve L t e) :=
  List.disjoint_of_subset_right (tableReserve_subset L t e) e.active_reserve_disjoint

variable {L : PhaseProductLowerer} {t : ℕ} {r X Z : Reg}

def tableWorkspace (h : TableWorkspaceOK L t r X Z) (hn : 2 ≤ regSize r) :
    Gate.PhaseProdWorkspace (highReg (leftReg r) t) (highReg (rightReg r) t) := by
  let w := h.phaseWorkspace hn
  have sub (s : Reg) : (highReg s t).qubits ⊆ s.qubits := fun _ hq => List.mem_of_mem_drop hq
  exact {
    xReserve := X
    zReserve := Z
    x_can_grow := w.x_can_grow
    z_can_grow := w.z_can_grow
    xz_disjoint := List.disjoint_of_subset_left (sub _) (List.disjoint_of_subset_right (sub _) w.xz_disjoint)
    x_reserve_disjoint := List.disjoint_of_subset_left (sub _) w.x_reserve_disjoint
    z_reserve_disjoint := List.disjoint_of_subset_left (sub _) w.z_reserve_disjoint
    xReserve_not_z := List.disjoint_of_subset_right (sub _) w.xReserve_not_z
    zReserve_not_x := List.disjoint_of_subset_right (sub _) w.zReserve_not_x
    reserve_disjoint := h.work_disjoint }

theorem tableWorkspace_static (h : TableWorkspaceOK L t r X Z) (hn : 2 ≤ regSize r) :
    let ws := tableWorkspace h hn
    L.WorkspaceOK (ws.xExt.grow 1) (ws.zExt.grow 1) := by
  let ws := tableWorkspace h hn
  have hx : 1 + (L.need (min (leftReg r).width t + 1)
      (min (rightReg r).width t + 1)).1 ≤ regSize X := by
    apply le_trans _ h.x_large_enough
    change 1 + (L.need (min (regSize (leftReg r)) t + 1)
      (min (regSize (rightReg r)) t + 1)).1 ≤ _
    rw [regSize_leftReg, regSize_rightReg]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
    simp [hm, tableWorkspaceNeed, qftWorkspaceNeedOf, retainedSignedNeed]
  have hz : 1 + (L.need (min (leftReg r).width t + 1)
      (min (rightReg r).width t + 1)).2 ≤ regSize Z := by
    apply le_trans _ h.z_large_enough
    change 1 + (L.need (min (regSize (leftReg r)) t + 1)
      (min (regSize (rightReg r)) t + 1)).2 ≤ _
    rw [regSize_leftReg, regSize_rightReg]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
    simp [hm, tableWorkspaceNeed, qftWorkspaceNeedOf, retainedSignedNeed]
  change L.WorkspaceOK (ws.xExt.grow 1) (ws.zExt.grow 1)
  refine ⟨ws.ownedDisjoint_grow, ?_, ?_⟩
  all_goals
    simp only [ExtReg.width_grow _ _ ws.xExt_canGrow, ExtReg.width_grow _ _ ws.zExt_canGrow,
      ExtReg.capacity_grow _ _ ws.xExt_canGrow, ExtReg.capacity_grow _ _ ws.zExt_canGrow]
  · change (L.need ((highReg _ t).width + 1) ((highReg _ t).width + 1)).1 ≤ regSize X - 1
    simp only [highReg_width]; omega
  · change (L.need ((highReg _ t).width + 1) ((highReg _ t).width + 1)).2 ≤ regSize Z - 1
    simp only [highReg_width]; omega

def tableAngle (r : Reg) (t : ℕ) : Angle :=
  2 / 2^((highReg (leftReg r) t).width + (highReg (rightReg r) t).width)

def tableMiddle (h : TableWorkspaceOK L t r X Z) (hn : 2 ≤ regSize r) : LowGate :=
  lowerGateRec (L.phaseProdUsingPlan (tableAngle r t) (tableWorkspace h hn))

theorem eval_tableMiddle_ket (hP : L.policy.Admissible) (h : TableWorkspaceOK L t r X Z)
    (hn : 2 ≤ regSize r) (b : Model.qs.Basis)
    (hb : ∀ q ∈ X.qubits ++ Z.qubits, RegEncoding.bit q b = false) :
    evalLowCLM (tableMiddle h hn) (Model.ket b) =
      turnPhase (retainedTurns (leftReg r).width (rightReg r).width t t
        (RegEncoding.toNat (leftReg r) b) (RegEncoding.toNat (rightReg r) b)) • Model.ket b := by
  let ws := tableWorkspace h hn
  have hx : FreshZero X b := (read_zero_iff X.qubits b).mpr fun q hq => hb q (List.mem_append_left _ hq)
  have hz : FreshZero Z b := (read_zero_iff Z.qubits b).mpr fun q hq => hb q (List.mem_append_right _ hq)
  have hc : ws.Clean b := ⟨freshFor_of_freshZero_reserve _ _ _ hx, freshFor_of_freshZero_reserve _ _ _ hz⟩
  have hready := (PhaseProductLowerer.phaseProdUsingPlan_ready_and_clean Model.qs L hP (tableAngle r t) ws
    (xWork := X) (zWork := Z) rfl rfl (Model.ket b) (tableWorkspace_static h hn)
    (QFTWorkspaceCleanState.ket b hx hz)).1
  rw [evalLowCLM_apply]
  unfold tableMiddle
  rw [evalL_lowerGateRec_correct_offers (qs := Model.qs) hP _ _ hready]
  change Model.qs.eval (Gate.PhaseProdUsing (tableAngle r t) _ _ ws) (Model.qs.ket b) = _
  rw [GateSemanticsFacts.eval_PhaseProdUsing_ket Model.qs _ _ _ ws b hc, retainedTurns_highReg]
  congr 2
  simp only [Angle.toReal, tableAngle, productTurns]
  push_cast
  ring

/-- On the shared clean reserve code the emitted arithmetic and direct middles agree. -/
theorem tableMiddle_agrees (hP : L.policy.Admissible) (h : TableWorkspaceOK L t r X Z)
    (hn : 2 ≤ regSize r) {ψ : Model.State} (hψ : ψ ∈ cleanReserveCode Model.qs (X.qubits ++ Z.qubits)) :
    evalLowCLM (tableMiddle h hn) ψ = evalLowCLM (phaseProgram (leadingPairs r t)) ψ := by
  induction hψ using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨b, hb, rfl⟩ := hv
    exact (eval_tableMiddle_ket hP h hn b hb).trans (eval_leadingMiddle_ket r t b).symm
  | zero => simp only [map_zero]
  | add _ _ _ _ ha hb => simp only [map_add, ha, hb]
  | smul _ _ _ ha => simp only [map_smul, ha]

theorem tableMiddle_preserves (hP : L.policy.Admissible) (h : TableWorkspaceOK L t r X Z)
    (hn : 2 ≤ regSize r) {ψ : Model.State} (hψ : ψ ∈ cleanReserveCode Model.qs (X.qubits ++ Z.qubits)) :
    evalLowCLM (tableMiddle h hn) ψ ∈ cleanReserveCode Model.qs (X.qubits ++ Z.qubits) :=
  (workspaceClean_iff X Z _).mp (PhaseProductLowerer.phaseProdUsingPlan_ready_and_clean Model.qs L hP
    (tableAngle r t) (tableWorkspace h hn) rfl rfl ψ (tableWorkspace_static h hn)
    ((workspaceClean_iff X Z ψ).mpr hψ)).2

theorem tableReserve_length {e : ExtReg} (h : TableReserveOK L t e) :
    (tableReserve L t e).length = (tableWorkspaceNeed L t e.width).1 + (tableWorkspaceNeed L t e.width).2 := by
  have hcap := h.reserve_large_enough
  change _ ≤ e.reserve.qubits.length at hcap
  simp only [tableReserve, qftXWorkOf, qftZWorkOf, Reg.take, Reg.drop, List.length_append,
    List.length_take, List.length_drop]
  omega

/-- The only additional leaves of the unsigned wrapper are its two free extensions and releases.
The signed lowering still includes every policy-dependent recursive operation. -/
theorem tableMiddle_resources (h : TableWorkspaceOK L t r X Z) (hn : 2 ≤ regSize r) :
    let ws := tableWorkspace h hn
    LowGate.resources L.policy.resourceModel (tableMiddle h hn) =
      LowGate.resources L.policy.resourceModel (L.lowerSignedPhaseProd (tableAngle r t)
        (ws.xExt.grow 1) (ws.zExt.grow 1)) := by
  let ws := tableWorkspace h hn
  let g := L.lowerSignedPhaseProd (tableAngle r t) (ws.xExt.grow 1) (ws.zExt.grow 1)
  change ({} : GateResources).seq (({} : GateResources).seq
    ((LowGate.resources L.policy.resourceModel g).seq (({} : GateResources).seq {}))) = _
  simp [GateResources.seq, g, ws]

theorem tableMiddle_histogram (h : TableWorkspaceOK L t r X Z) (hn : 2 ≤ regSize r) (inv : Bool) :
    let ws := tableWorkspace h hn
    phaseHistogram (tableMiddle h hn) inv =
      phaseHistogram (L.lowerSignedPhaseProd (tableAngle r t) (ws.xExt.grow 1) (ws.zExt.grow 1)) inv := by
  let ws := tableWorkspace h hn
  let g := L.lowerSignedPhaseProd (tableAngle r t) (ws.xExt.grow 1) (ws.zExt.grow 1)
  change 0 + (0 + (phaseHistogram g inv + (0 + 0))) = phaseHistogram g inv
  simp

/-- Stopping is tested on the grown signed operands. Recursive branches retain the full
resource fold above. Band-only: the stopping rule is the band dispatcher's. -/
theorem tableMiddle_total_of_stops {P : ShorLoweringPolicy}
    (h : TableWorkspaceOK (PhaseProductLowerer.ofPolicy P) t r X Z) (hn : 2 ≤ regSize r)
    (hstop : let ws := tableWorkspace h hn
      let x := ws.xExt.grow 1
      let z := ws.zExt.grow 1
      P.Stops (phaseInputSize x z) (fun T => nextSignedWidthBy P.widthRule x z T.ops)) :
    (LowGate.resources P.resourceModel (tableMiddle h hn)).totalGates =
      5 * (min (leftReg r).width t + 1) * (min (rightReg r).width t + 1) := by
  let ws := tableWorkspace h hn
  refine (congrArg GateResources.totalGates (tableMiddle_resources h hn)).trans ?_
  rw [resources_total_eq_gateCount]
  have price := Policy.signedPhaseProductGateCountFor_of_stops P.negation P (tableAngle r t)
    (ws.xExt.grow 1) (ws.zExt.grow 1) (workspaceOKOf_policy_iff.mp (tableWorkspace_static h hn)) hstop
  refine price.trans ?_
  rw [ExtReg.width_grow _ _ ws.xExt_canGrow, ExtReg.width_grow _ _ ws.zExt_canGrow]
  change 5 * ((highReg _ t).width + 1) * ((highReg _ t).width + 1) = _
  simp only [highReg_width]

end ArithmeticAQFT
