import ForShor.ShorVerification.Implementation.PhaseTripleProduct.AF.KickCert
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBridge
import ForShor.ShorVerification.Implementation.AF.Proofs.KickDiag
import ForShor.ShorVerification.Submission.Policies.AfPtp2048
import ForShor.ShorVerification.Submission.Policies.AfPp2048
import ForShor.ShorVerification.Implementation.AF.Proofs.KickPeakParts

/-!
# P-AF18: the kick-form AF PhaseTripleProduct, proved (sf_runs/P-AF18/run1, 4/5; the peak by hand, lane B)

Run declarations kept (`Shor.PTP.AF.PTPKick.P18.*`, `sf18_nv`; P-AF18 run 1 `lean/Final.lean`, kernel-checked on
`wb-frozen-DL14`, judged faithful), without the run's open peak nodes (N13).

* `thm:run`, `thm:ket`, `thm:diag` (run 1): `ptpKick_run`, `ptpKick_ket`, `ptpKick_diag`.
* `thm:peak`: `PTPKickPeakStmt` as first stated (no `B2uWidths3OK`) is false (run 1, `sketch/REFUTE.md`); the
  statement now takes it, and `ptpKick_peak` proves it by hand (`P18Peak` below). The stream names only the operands
  and the transient (run 1's `p18_ptp_support`), so the gadget fold of lane K (`SF17.sf_opsLow_gadget_fwd`) walks it
  from the operands, the catalyst and the transient at `+ |car|`; starting without the transient is no higher
  (`walk_mono`). Under AF-B2u no register kick occurs (`B2uWidths3OK`).
* `lem:nv`: `ptpKick_nonvacuous`.
-/

/-! ## N1 `lem:nv` (proved, `lean/nodes/nv.lean`) -/

theorem sf18_nv :
    PolicySubmission.Policies.AfPtp2048.policy.check = true ∧
    PolicySubmission.Policies.AfPp2048.policy.policy.Admissible :=
  ⟨PolicySubmission.Policies.AfPtp2048.check, PolicySubmission.Policies.AfPp2048.admissible⟩

namespace Shor
namespace PTP
namespace AF
namespace PTPKick
namespace P18

open Shor.AF Shor.AF.KickForm Shor.AF.KickLower

/-! ## N0 helper definitions (on existing objects only) -/

/-- Flatten one kick-form step; `chK` is the stream of a child triple product. -/
def flatK (chK : Angle → Reg → Reg → Reg → Bool → Bool → Bool → List KOp) : StepK → List KOp
  | .ops o => o
  | .child3 θ X Y Z fx fy fz => chK θ X Y Z fx fy fz

/-- The kick-form steps `ks` simulate the AF steps `as`: same run, and the transient stays clean. -/
def Sim (cfg : Cfg) (chK : Angle → Reg → Reg → Reg → Bool → Bool → Bool → List KOp)
    (ks : List StepK) (as : List Step) : Prop :=
  ∀ s : ℕ → Bool, s cfg.t = false →
    KickForm.run (ks.flatMap (flatK chK)) s = runSteps as s ∧ (runSteps as s).1 cfg.t = false

/-- The induction hypothesis for the children (`flags` equal, `PTPHyps` operands, clean transient). -/
def ChSpec (cfg : Cfg) (chK : Angle → Reg → Reg → Reg → Bool → Bool → Bool → List KOp) : Prop :=
  ∀ θ X Y Z fx fy fz, fx = fy → fy = fz → PTPHyps cfg X Y Z → ∀ s : ℕ → Bool, s cfg.t = false →
    KickForm.run (chK θ X Y Z fx fy fz) s =
      (s, θ * (Vz fx X s : ℚ) * (Vz fy Y s : ℚ) * (Vz fz Z s : ℚ))

/-- Support of the PTP stream on the three operand qubit lists (N10). -/
def KSup3 (X Y Z : List ℕ) (cfg : Cfg) (o : KOp) : Prop :=
  o.isChild = false ∧ (∀ q ∈ o.qubits, q ∈ X ∨ q ∈ Y ∨ q ∈ Z ∨ q = cfg.t) ∧
    ∀ (Q : List ℕ) (sg : Bool) (c : ℚ), o = KOp.kreg Q sg c →
      cfg.mstar ≤ Q.length ∧ Q.Nodup ∧ Q ≠ [] ∧ ((∀ q ∈ Q, q ∈ X) ∨ (∀ q ∈ Q, q ∈ Y) ∨ (∀ q ∈ Q, q ∈ Z))

/-- N13a: a gate built from primitives and windows that stay inside the finite set `S`. -/
inductive PkOK (S : Finset ℕ) : LowGate → Prop
  | id : PkOK S .id
  | seq {U V : LowGate} : PkOK S U → PkOK S V → PkOK S (.seq U V)
  | H (q : ℕ) : LowGate.usedQubits (.H q) ⊆ S → PkOK S (.H q)
  | X (q : ℕ) : LowGate.usedQubits (.X q) ⊆ S → PkOK S (.X q)
  | Phase (q : ℕ) (a : Angle) : LowGate.usedQubits (.Phase q a) ⊆ S → PkOK S (.Phase q a)
  | CNOT (c t : ℕ) : LowGate.usedQubits (.CNOT c t) ⊆ S → PkOK S (.CNOT c t)
  | Toffoli (a b t : ℕ) : LowGate.usedQubits (.Toffoli a b t) ⊆ S → PkOK S (.Toffoli a b t)
  | win (r : Reg) (g : LowGate) : regQubitSet r ⊆ S → PkOK S g → PkOK S (inWindow r g)

/-- N13c: the union of the operands, catalyst, carries and transient, as a finite set. -/
def S0 (X Y Z : Reg) (lay : KLayout) : Finset ℕ :=
  (X.qubits ++ Y.qubits ++ Z.qubits ++ lay.cat.qubits ++ lay.car.qubits ++ [lay.t]).toFinset

/-! ## N0b, N0c algebra -/

theorem p18_run_flatMap_const {β : Type} (ls : List β) (g : β → List KOp) (ph : β → ℚ) (s : ℕ → Bool)
    (h : ∀ l ∈ ls, KickForm.run (g l) s = (s, ph l)) :
    KickForm.run (ls.flatMap g) s = (s, (ls.map ph).sum) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      rw [List.flatMap_cons, Shor.AF11.SFB.sf_run_append, h l List.mem_cons_self,
        ih (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))]
      simp

theorem p18_Sim_append (cfg : Cfg) (chK : Angle → Reg → Reg → Reg → Bool → Bool → Bool → List KOp)
    (k₁ k₂ : List StepK) (a₁ a₂ : List Step) (h₁ : Sim cfg chK k₁ a₁) (h₂ : Sim cfg chK k₂ a₂) :
    Sim cfg chK (k₁ ++ k₂) (a₁ ++ a₂) := by
  intro s hs
  obtain ⟨e1, c1⟩ := h₁ s hs
  obtain ⟨e2, c2⟩ := h₂ _ c1
  rw [List.flatMap_append, Shor.AF11.SFB.sf_run_append, e1, e2, runSteps_append]
  exact ⟨rfl, c2⟩

theorem p18_Vz_true (R : Reg) (s : ℕ → Bool) : (Vz true R s : ℚ) = (sval (ExtReg.ofReg R) s : ℚ) := by
  simp only [Vz, (Shor.AF.lin_facts).2.1]

theorem p18_Vz_false (R : Reg) (s : ℕ → Bool) : (Vz false R s : ℚ) = (uval R s : ℚ) := by
  simp only [Vz, (Shor.AF.lin_facts).1]

/-! ## N2 helpers -/

theorem p18_Vz_valOn (fg : Bool) (R : Reg) (s : ℕ → Bool) : (Vz fg R s : ℚ) = valOn R fg s := by
  cases fg
  · exact (Shor.AF16ra.sf_valOn_false R s).symm
  · rw [p18_Vz_true, (Shor.AF.AF15.sf_operand_values).1]

theorem p18_sum_range (n : ℕ) (f : ℕ → ℚ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem p18_valOn_sum (R : Reg) (sg : Bool) (s : ℕ → Bool) :
    valOn R sg s = ∑ i ∈ Finset.range R.width,
      ((wts R.width sg).getD i 0 : ℚ) * (if s (qAt R.qubits i) then 1 else 0) := by
  unfold valOn
  rw [p18_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem p18_valOn_congr (R : Reg) (sg : Bool) (s s' : ℕ → Bool) (h : ∀ q ∈ R.qubits, s' q = s q) :
    valOn R sg s' = valOn R sg s := by
  unfold valOn
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have : qAt R.qubits i ∈ R.qubits := by
    unfold qAt; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  rw [h _ this]

theorem p18_run_cnot (c q : ℕ) (s : ℕ → Bool) : KickForm.run [KOp.cnot c q] s = (Shor.AF.AF15.sf_cx c q s, 0) := by
  refine Prod.ext (Shor.AF.AF15.sf_run_cnot_bits c q s) ?_
  rw [Shor.AF11.SFB.sf_run_single]
  simp [Shor.AF11.SFB.sf_stp, stepOn]

theorem p18_leaf_chunk (cfg : Cfg) (xi yj : ℕ) (Z : Reg) (c : ℚ) (fz : Bool) (hxy : xi ≠ yj)
    (hyZ : yj ∉ Z.qubits) (hty : cfg.t ≠ yj) (htZ : cfg.t ∉ Z.qubits) (s : ℕ → Bool) (hs : s cfg.t = false) :
    KickForm.run ([KOp.cnot xi yj] ++ realise cfg none (leafK c (bitReg yj).active Z false fz) ++
        [KOp.cnot xi yj]) s =
      (s, c * (if (s yj != s xi) = true then 1 else 0) * valOn Z fz s) := by
  have hs1 : Shor.AF.AF15.sf_cx xi yj s cfg.t = false := by
    unfold Shor.AF.AF15.sf_cx
    rw [ite_eq_right (fun h => hty h.2.2), hs]
  have hdisj : Disjoint (bitReg yj).active Z := by
    show List.Disjoint [yj] Z.qubits
    simpa using hyZ
  have hleaf := leafKick_run cfg none c (bitReg yj).active Z false fz hdisj (by simp)
    (by show cfg.t ∉ [yj]; simpa using hty) htZ (Shor.AF.AF15.sf_cx xi yj s) hs1
  rw [Shor.AF11.SFB.sf_run_append, Shor.AF11.SFB.sf_run_append, p18_run_cnot]
  simp only [hleaf, p18_run_cnot, Shor.AF.AF15.sf_cx_invol, Option.all_none, ite_true]
  simp
  have hZ : valOn Z fz (Shor.AF.AF15.sf_cx xi yj s) = valOn Z fz s :=
    p18_valOn_congr _ _ _ _ (fun q hq => by
      unfold Shor.AF.AF15.sf_cx; rw [ite_eq_right_iff.mpr]; rintro ⟨_, _, rfl⟩; exact absurd hq hyZ)
  have hb : valOn (bitReg yj).active false (Shor.AF.AF15.sf_cx xi yj s) = if s yj = s xi then 0 else 1 := by
    simp only [valOn, bitReg, ExtReg.ofReg, Reg.singleton, Reg.width, wts, qAt, Shor.AF.AF15.sf_cx]
    by_cases h1 : s yj = true <;> by_cases h2 : s xi = true <;> simp [hxy, h1, h2]
  rw [hZ, hb]
  split_ifs <;> simp

theorem p18_qAt_mem (l : List ℕ) (i : ℕ) (h : i < l.length) : qAt l i ∈ l := by
  unfold qAt; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem p18_list_sum (l : List ℤ) :
    ((l.sum : ℤ) : ℚ) = ∑ i ∈ Finset.range l.length, (l.getD i 0 : ℚ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.sum_cons, Int.cast_add, ih, List.length_cons, Finset.sum_range_succ']
      simp [add_comm]

theorem p18_wts_sum (n : ℕ) (sg : Bool) :
    (((wts n sg).sum : ℤ) : ℚ) = ∑ i ∈ Finset.range n, ((wts n sg).getD i 0 : ℚ) := by
  rw [p18_list_sum]; simp [wts]

theorem p18_leafA (cfg : Cfg) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool)
    (hXY : Disjoint X Y) (_hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (htY : cfg.t ∉ Y.qubits) (htZ : cfg.t ∉ Z.qubits) (s : ℕ → Bool) (hs : s cfg.t = false) :
    KickForm.run ((List.range X.width).flatMap fun i => (List.range Y.width).flatMap fun j =>
      [KOp.cnot (qAt X.qubits i) (qAt Y.qubits j)] ++
        realise cfg none (leafK (-(a * ((wts X.width fx).getD i 0 : ℚ) * ((wts Y.width fy).getD j 0 : ℚ)) / 2)
          (bitReg (qAt Y.qubits j)).active Z false fz) ++
        [KOp.cnot (qAt X.qubits i) (qAt Y.qubits j)]) s =
      (s, ∑ i ∈ Finset.range X.width, ∑ j ∈ Finset.range Y.width,
        (-(a * ((wts X.width fx).getD i 0 : ℚ) * ((wts Y.width fy).getD j 0 : ℚ)) / 2) *
          (if (s (qAt Y.qubits j) != s (qAt X.qubits i)) = true then 1 else 0) * valOn Z fz s) := by
  have := p18_run_flatMap_const (List.range X.width) (fun i => (List.range Y.width).flatMap fun j =>
      [KOp.cnot (qAt X.qubits i) (qAt Y.qubits j)] ++
        realise cfg none (leafK (-(a * ((wts X.width fx).getD i 0 : ℚ) * ((wts Y.width fy).getD j 0 : ℚ)) / 2)
          (bitReg (qAt Y.qubits j)).active Z false fz) ++
        [KOp.cnot (qAt X.qubits i) (qAt Y.qubits j)])
    (fun i => ∑ j ∈ Finset.range Y.width,
        (-(a * ((wts X.width fx).getD i 0 : ℚ) * ((wts Y.width fy).getD j 0 : ℚ)) / 2) *
          (if (s (qAt Y.qubits j) != s (qAt X.qubits i)) = true then 1 else 0) * valOn Z fz s) s ?_
  · rw [this, p18_sum_range]
  · intro i hi
    rw [List.mem_range] at hi
    have h2 := p18_run_flatMap_const (List.range Y.width) (fun j =>
      [KOp.cnot (qAt X.qubits i) (qAt Y.qubits j)] ++
        realise cfg none (leafK (-(a * ((wts X.width fx).getD i 0 : ℚ) * ((wts Y.width fy).getD j 0 : ℚ)) / 2)
          (bitReg (qAt Y.qubits j)).active Z false fz) ++
        [KOp.cnot (qAt X.qubits i) (qAt Y.qubits j)])
      (fun j => (-(a * ((wts X.width fx).getD i 0 : ℚ) * ((wts Y.width fy).getD j 0 : ℚ)) / 2) *
          (if (s (qAt Y.qubits j) != s (qAt X.qubits i)) = true then 1 else 0) * valOn Z fz s) s ?_
    · rw [h2, p18_sum_range]
    · intro j hj
      rw [List.mem_range] at hj
      have hxi := p18_qAt_mem X.qubits i hi
      have hyj := p18_qAt_mem Y.qubits j hj
      exact p18_leaf_chunk cfg _ _ Z _ fz (fun h => hXY hxi (by rw [h]; exact hyj)) (fun h => hYZ hyj h)
        (fun h => htY (by rw [h]; exact hyj)) htZ s hs

/-! ## N2 -/

theorem p18_leaf_run (cfg : Cfg) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool) (h : PTPHyps cfg X Y Z)
    (s : ℕ → Bool) (hs : s cfg.t = false) :
    KickForm.run (leafK3 cfg a X Y Z fx fy fz) s =
      (s, a * (Vz fx X s : ℚ) * (Vz fy Y s : ℚ) * (Vz fz Z s : ℚ)) := by
  obtain ⟨⟨hXY, hXZ, hYZ⟩, htX, htY, htZ⟩ := h
  rw [p18_Vz_valOn, p18_Vz_valOn, p18_Vz_valOn]
  have hA := p18_leafA cfg a X Y Z fx fy fz hXY hXZ hYZ htY htZ s hs
  have hB := leafKick_run cfg none (a * (((wts Y.width fy).sum : ℤ) : ℚ) / 2) X Z fx fz hXZ
    (by simp) htX htZ s hs
  have hC := leafKick_run cfg none (a * (((wts X.width fx).sum : ℤ) : ℚ) / 2) Y Z fy fz hYZ
    (by simp) htY htZ s hs
  simp only [Option.all_none, ite_true] at hB hC
  simp only [leafK3]
  rw [Shor.AF11.SFB.sf_run_append, Shor.AF11.SFB.sf_run_append, hA, hB, hC]
  refine Prod.ext rfl ?_
  show _ + _ + _ = _
  have hbit : ∀ q : ℕ, (if s q then (1 : ℚ) else 0) = 0 ∨ (if s q then (1 : ℚ) else 0) = 1 := by
    intro q; split_ifs <;> simp
  have key := leaf_alg a X.width Y.width Z.width (fun i => (((wts X.width fx).getD i 0 : ℤ) : ℚ))
    (fun i => (((wts Y.width fy).getD i 0 : ℤ) : ℚ)) (fun i => (((wts Z.width fz).getD i 0 : ℤ) : ℚ))
    (fun i => if s (qAt X.qubits i) then 1 else 0) (fun i => if s (qAt Y.qubits i) then 1 else 0)
    (fun i => if s (qAt Z.qubits i) then 1 else 0) (fun i => hbit _) (fun i => hbit _) (fun i => hbit _)
  have vX := p18_valOn_sum X fx s
  have vY := p18_valOn_sum Y fy s
  have vZ := p18_valOn_sum Z fz s
  rw [p18_wts_sum, p18_wts_sum]
  have e1 : (∑ i ∈ Finset.range X.width, ∑ j ∈ Finset.range Y.width,
        (-(a * ((wts X.width fx).getD i 0 : ℚ) * ((wts Y.width fy).getD j 0 : ℚ)) / 2) *
          (if (s (qAt Y.qubits j) != s (qAt X.qubits i)) = true then 1 else 0) * valOn Z fz s) =
      ∑ i ∈ Finset.range X.width, ∑ j ∈ Finset.range Y.width, ∑ d ∈ Finset.range Z.width,
        (-(a * (((wts X.width fx).getD i 0 : ℤ) : ℚ) * (((wts Y.width fy).getD j 0 : ℤ) : ℚ) *
          (((wts Z.width fz).getD d 0 : ℤ) : ℚ) / 2)) *
        ((if s (qAt X.qubits i) then (1 : ℚ) else 0) + (if s (qAt Y.qubits j) then (1 : ℚ) else 0) -
          2 * (if s (qAt X.qubits i) then (1 : ℚ) else 0) * (if s (qAt Y.qubits j) then (1 : ℚ) else 0)) *
        (if s (qAt Z.qubits d) then (1 : ℚ) else 0) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [vZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    generalize (((wts X.width fx).getD i 0 : ℤ) : ℚ) = u
    generalize (((wts Y.width fy).getD j 0 : ℤ) : ℚ) = v
    generalize (((wts Z.width fz).getD d 0 : ℤ) : ℚ) = w
    by_cases h1 : s (qAt Y.qubits j) = true <;> by_cases h2 : s (qAt X.qubits i) = true <;>
      by_cases h3 : s (qAt Z.qubits d) = true <;> simp [h1, h2, h3] <;> first | (right; norm_num) | ring
  have e2 : a * (∑ i ∈ Finset.range Y.width, (((wts Y.width fy).getD i 0 : ℤ) : ℚ)) / 2 * valOn X fx s *
        valOn Z fz s =
      ∑ i ∈ Finset.range X.width, ∑ d ∈ Finset.range Z.width,
        a * (((wts X.width fx).getD i 0 : ℤ) : ℚ) * (((wts Z.width fz).getD d 0 : ℤ) : ℚ) *
          (∑ j ∈ Finset.range Y.width, (((wts Y.width fy).getD j 0 : ℤ) : ℚ)) / 2 *
          (if s (qAt X.qubits i) then (1 : ℚ) else 0) * (if s (qAt Z.qubits d) then (1 : ℚ) else 0) := by
    rw [vX, vZ, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have e3 : a * (∑ i ∈ Finset.range X.width, (((wts X.width fx).getD i 0 : ℤ) : ℚ)) / 2 * valOn Y fy s *
        valOn Z fz s =
      ∑ j ∈ Finset.range Y.width, ∑ d ∈ Finset.range Z.width,
        a * (((wts Y.width fy).getD j 0 : ℤ) : ℚ) * (((wts Z.width fz).getD d 0 : ℤ) : ℚ) *
          (∑ i ∈ Finset.range X.width, (((wts X.width fx).getD i 0 : ℤ) : ℚ)) / 2 *
          (if s (qAt Y.qubits j) then (1 : ℚ) else 0) * (if s (qAt Z.qubits d) then (1 : ℚ) else 0) := by
    rw [vY, vZ, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [e1, e2, e3, vX, vY, vZ]
  simpa only [Int.cast_sum] using key


/-! ## N3a, N3b -/

theorem p18_evalPPK_row_sim (cfg : Cfg) (k W : ℕ) (hk : 2 ≤ k) (hW : 1 ≤ W) (x z : Reg)
    (hx : k * W ≤ x.width) (hz : k * W ≤ z.width) (hd : x.qubits.Disjoint z.qubits)
    (pt : Operations.Point) (f : List Bool) (hf : (planRow (row k pt) f).isSome = true)
    (ctrl : Option ℕ) (hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits)
    (l : ℕ) (α : Angle) (s : ℕ → Bool)
    (hs : ctrl.isSome = true → cfg.ctlAnd = true → s cfg.t = false)
    (ht : ctrl.isSome = true → cfg.ctlAnd = true →
      cfg.t ∉ x.qubits ∧ cfg.t ∉ z.qubits ∧ ∀ c, ctrl = some c → c ≠ cfg.t) :
    KickForm.run (realise cfg ctrl (evalPPK l ctrl α (.row (row k pt) (Shor.AF.limbs x k W) f)
        (.row (row k pt) (Shor.AF.limbs z k W) f))) s =
      Shor.AF.run (opsGate (evalPP l ctrl α (.row (row k pt) (Shor.AF.limbs x k W) f)
        (.row (row k pt) (Shor.AF.limbs z k W) f))) s := by
  obtain ⟨rp, hp⟩ := Option.isSome_iff_exists.1 hf
  obtain ⟨hx1, hx2, hx3, hx4, -⟩ := Shor.AF.limbs_struct x k W (by omega) (by omega) hx
  obtain ⟨hz1, hz2, hz3, hz4, -⟩ := Shor.AF.limbs_struct z k W (by omega) (by omega) hz
  have hrl : (row k pt).length = k := by simp [row]
  have hdisj : List.Disjoint ((Shor.AF.limbs x k W).flatMap Reg.qubits) ((Shor.AF.limbs z k W).flatMap Reg.qubits) := by
    rw [hx2, hz2]; exact hd
  have hc' : ∀ c, ctrl = some c → c ∉ (Shor.AF.limbs x k W).flatMap Reg.qubits ∧
      c ∉ (Shor.AF.limbs z k W).flatMap Reg.qubits := by rw [hx2, hz2]; exact hc
  have htx' : ctrl.isSome → cfg.ctlAnd = true → cfg.t ∉ (Shor.AF.limbs x k W).flatMap Reg.qubits ∧
      cfg.t ∉ (Shor.AF.limbs z k W).flatMap Reg.qubits ∧ ∀ c, ctrl = some c → c ≠ cfg.t := by
    rw [hx2, hz2]; exact ht
  have hrow := fun a => Shor.AF11.SFB.sf_point_row cfg l ctrl a (row k pt) f (Shor.AF.limbs x k W) (Shor.AF.limbs z k W)
    rp hp (by rw [hx1, hrl]) (by rw [hz1, hrl]) hx3 hz3 hx4 hz4 hdisj hc' htx' s hs
  unfold evalPPK evalPP
  rcases hsu : support (row k pt) with _ | ⟨j, _ | ⟨j2, rest⟩⟩
  · simp only [AF.norm, hsu, hp]
    exact hrow _
  · by_cases hj : ((row k pt).getD j 0).natAbs = 1
    · simp only [AF.norm, hsu, hj, ite_true, evalPPzK, evalPPz]
      refine Shor.AF11.SFB.sf_callChild_run cfg l ctrl _ _ _ _ _ ?_ ?_ s hs ?_
      · intro q hq hq'
        exact hdisj (Shor.AF11.SFB.sf_getD_sub _ _ _ hq) (Shor.AF11.SFB.sf_getD_sub _ _ _ hq')
      · intro c hcc
        exact ⟨fun h => (hc' c hcc).1 (Shor.AF11.SFB.sf_getD_sub _ _ _ h), fun h => (hc' c hcc).2 (Shor.AF11.SFB.sf_getD_sub _ _ _ h)⟩
      · intro hs' ha
        obtain ⟨t1, t2, t3⟩ := htx' hs' ha
        exact ⟨fun h => t1 (Shor.AF11.SFB.sf_getD_sub _ _ _ h), fun h => t2 (Shor.AF11.SFB.sf_getD_sub _ _ _ h), t3⟩
    · simp only [AF.norm, hsu, hj, ite_false, hp]
      exact hrow _
  · simp only [AF.norm, hsu, hp]
    exact hrow _

theorem p18_evalPPK_reg_row_sim (cfg : Cfg) (k W : ℕ) (hk : 2 ≤ k) (hW : 1 ≤ W) (R z : Reg)
    (hz : k * W ≤ z.width) (hd : R.qubits.Disjoint z.qubits)
    (pt : Operations.Point) (f : List Bool) (hf : (planRow (row k pt) f).isSome = true)
    (ctrl : Option ℕ) (hc : ∀ c, ctrl = some c → c ∉ R.qubits ∧ c ∉ z.qubits)
    (l : ℕ) (α : Angle) (s : ℕ → Bool)
    (hs : ctrl.isSome = true → cfg.ctlAnd = true → s cfg.t = false)
    (ht : ctrl.isSome = true → cfg.ctlAnd = true →
      cfg.t ∉ R.qubits ∧ cfg.t ∉ z.qubits ∧ ∀ c, ctrl = some c → c ≠ cfg.t) :
    KickForm.run (realise cfg ctrl (evalPPK l ctrl α (.reg R false) (.row (row k pt) (Shor.AF.limbs z k W) f))) s =
      Shor.AF.run (opsGate (evalPP l ctrl α (.reg R false) (.row (row k pt) (Shor.AF.limbs z k W) f))) s := by
  obtain ⟨rp, hp⟩ := Option.isSome_iff_exists.1 hf
  obtain ⟨hz1, hz2, hz3, hz4, -⟩ := Shor.AF.limbs_struct z k W (by omega) (by omega) hz
  have hrl : (row k pt).length = k := by simp [row]
  have hdj : ∀ q ∈ R.qubits, q ∉ (Shor.AF.limbs z k W).flatMap Reg.qubits := by
    rw [hz2]; exact fun q hq hq' => hd hq hq'
  have hc' : ∀ c, ctrl = some c → c ∉ R.qubits ∧ c ∉ (Shor.AF.limbs z k W).flatMap Reg.qubits := by
    rw [hz2]; exact hc
  have htx' : ctrl.isSome → cfg.ctlAnd = true → cfg.t ∉ R.qubits ∧
      cfg.t ∉ (Shor.AF.limbs z k W).flatMap Reg.qubits ∧ ∀ c, ctrl = some c → c ≠ cfg.t := by
    rw [hz2]; exact ht
  have hpz := fun a => Shor.AF11.SFB.sf_pointZ cfg l ctrl a R (row k pt) (Shor.AF.limbs z k W) f rp hp
    (by rw [hz1, hrl]) hz3 hz4 hdj hc' htx' s hs
  unfold evalPPK evalPP
  rcases hsu : support (row k pt) with _ | ⟨j, _ | ⟨j2, rest⟩⟩
  · simp only [AF.norm, hsu]
    exact hpz _
  · by_cases hj : ((row k pt).getD j 0).natAbs = 1
    · simp only [AF.norm, hsu, hj, ite_true, evalPPzK, evalPPz]
      refine Shor.AF11.SFB.sf_callChild_run cfg l ctrl _ _ _ _ _ ?_ ?_ s hs ?_
      · intro q hq hq'
        exact hd hq (hz2 ▸ Shor.AF11.SFB.sf_getD_sub _ _ _ hq')
      · intro c hcc
        exact ⟨(hc c hcc).1, fun h => (hc c hcc).2 (hz2 ▸ Shor.AF11.SFB.sf_getD_sub _ _ _ h)⟩
      · intro hs' ha
        obtain ⟨t1, t2, t3⟩ := ht hs' ha
        exact ⟨t1, fun h => t2 (hz2 ▸ Shor.AF11.SFB.sf_getD_sub _ _ _ h), t3⟩
    · simp only [AF.norm, hsu, hj, ite_false]
      exact hpz _
  · simp only [AF.norm, hsu]
    exact hpz _

/-! ## N4 -/

theorem p18_slice_run (Pp : ShorLoweringPolicy) (hP : Pp.Admissible) (cfg : Cfg)
    (b : ℕ) (evs : List Ev) (ops : List Shor.AF.Op)
    (hsim : ∀ s' : ℕ → Bool, s' cfg.t = false →
      KickForm.run (realise cfg (some b) evs) s' = Shor.AF.run (opsGate ops) s')
    (hopT : ∀ o, Ev.op o ∈ evs → Shor.AF.AF15.sf_opT cfg.t o)
    (hnochild : ∀ l θ X Z, Ev.op (.child l θ X Z) ∉ evs)
    (hchild : ∀ l c θ X Z, Ev.op (.cchild l c θ X Z) ∈ evs →
      ProdHyps cfg (some c) (ExtReg.ofReg X) (ExtReg.ofReg Z))
    (s : ℕ → Bool) (hs : s cfg.t = false) :
    KickForm.run (slice Pp cfg b evs) s = Shor.AF.run (opsGate ops) s ∧
      (KickForm.run (slice Pp cfg b evs) s).1 cfg.t = false := by
  have hsafe := Shor.AF.AF15.sf_realise_childSafe cfg (some b) evs hopT s hs
  have hexp : KickForm.run (slice Pp cfg b evs) s = KickForm.run (realise cfg (some b) evs) s := by
    unfold slice
    refine Shor.AF.AF15.sf_run_expandAux cfg _ ?_ _ ?_ 0 s hsafe
    · intro i c θ X Z hp s' hs'
      exact Shor.AF.prodOps_run Pp .bands cfg c θ _ _ hP hp s' hs'
    · intro o ho
      have hsrc := Shor.AF.AF15.sf_realise_child_src cfg (some b) evs o ho
      refine ⟨fun θ X Z h => ?_, fun c θ X Z h => ?_⟩
      · obtain ⟨l, hl⟩ := hsrc.1 θ X Z h
        exact absurd hl (hnochild l θ X Z)
      · obtain ⟨l, hl⟩ := hsrc.2 c θ X Z h
        exact hchild l c θ X Z hl
  rw [hexp, hsim s hs]
  refine ⟨rfl, ?_⟩
  rw [← hsim s hs, Shor.AF11.SFB.sf_realise_eq]
  exact (Shor.AF.AF15.sf_Good_realiseFrom cfg (some b) evs hopT ([], {})
    (Shor.AF.AF15.sf_Good_nil cfg) s hs).2


/-! ## N10a, N10 (support) -/

theorem p18_departWith_arg {α : Type} (lift : Shor.AF.Op → α) (sp : SidePlan) (g : ℕ → ℤ → List α) (e : α)
    (he : e ∈ departWith lift sp g) :
    (∃ ad ∈ sp.adders, ∃ o, e = lift o ∧ (o ∈ majHalf ad.A ad.B sp.cin ∨ o ∈ umaHalf ad.A ad.B sp.cin)) ∨
      ∃ b γ, e ∈ g b γ ∧ ((∃ x ∈ sp.static, x.1 = b) ∨ ∃ ad ∈ sp.adders, b = qAt ad.A (ad.A.length - 1)) := by
  unfold departWith at he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
    exact Or.inr ⟨_, _, he, Or.inl ⟨x, hx, rfl⟩⟩
  · obtain ⟨ad, had, he⟩ := List.mem_flatMap.1 he
    split_ifs at he
    · rcases List.mem_append.1 he with he | he
      · rcases List.mem_append.1 he with he | he
        · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 he
          exact Or.inl ⟨ad, had, o, rfl, Or.inl ho⟩
        · exact Or.inr ⟨_, _, he, Or.inr ⟨ad, had, rfl⟩⟩
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 he
        exact Or.inl ⟨ad, had, o, rfl, Or.inr ho⟩
    · rcases List.mem_append.1 he with he | he
      · rcases List.mem_append.1 he with he | he
        · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 he
          exact Or.inl ⟨ad, had, o, rfl, Or.inr (List.mem_reverse.1 ho)⟩
        · exact Or.inr ⟨_, _, he, Or.inr ⟨ad, had, rfl⟩⟩
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 he
        exact Or.inl ⟨ad, had, o, rfl, Or.inl (List.mem_reverse.1 ho)⟩

def sf18_NC (o : Shor.AF.Op) : Prop := ∀ l θ X Z, o ≠ Shor.AF.Op.child l θ X Z

theorem sf18_callChild_nc (l b : ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    ∀ o ∈ callChild l (some b) a X Z sx sz, sf18_NC o := by
  intro o ho l' θ X' Z' h
  subst h
  unfold callChild at ho
  split_ifs at ho
  · simp at ho
  · rw [List.mem_append] at ho
    rcases ho with ho | ho
    · unfold compOps tapBlock at ho
      split_ifs at ho <;> simp at ho
    · simp at ho

theorem sf18_depart_nc (b : ℕ) (sp : SidePlan) (P : List (ℕ × ℤ)) (a : Angle) :
    ∀ o ∈ departWith id sp (tapsAgainst (some b) a P), sf18_NC o := by
  intro o ho l' θ X' Z' h
  subst h
  rcases p18_departWith_arg id sp _ _ ho with ⟨ad, -, o, rfl, ho⟩ | ⟨b', γ, he, -⟩
  · rcases ho with ho | ho <;>
    · simp only [majHalf, umaHalf, List.mem_flatMap, List.mem_reverse, List.mem_range] at ho
      obtain ⟨i, -, ho⟩ := ho
      simp at ho
  · unfold tapsAgainst tapBlock at he
    simp at he

theorem sf18_retOps_nc (sp : SidePlan) : ∀ o ∈ retOps sp, sf18_NC o := by
  intro o ho l' θ X' Z' h
  subst h
  unfold retOps at ho
  simp only [List.mem_flatMap, List.mem_reverse] at ho
  obtain ⟨ad, -, ho⟩ := ho
  have key : ∀ g : List Shor.AF.Op, (∀ o ∈ g, sf18_NC o) → ∀ o ∈ (if 0 < ad.s then g.reverse else g), sf18_NC o := by
    intro g hg o ho
    split_ifs at ho
    · exact hg o (List.mem_reverse.1 ho)
    · exact hg o ho
  have hmaj : ∀ (A B : List ℕ) (c : ℕ) o, o ∈ majHalf A B c → sf18_NC o := by
    intro A B c o ho l' θ X' Z' h; subst h
    simp only [majHalf, List.mem_flatMap, List.mem_range] at ho
    obtain ⟨i, -, ho⟩ := ho; simp at ho
  have huma : ∀ (A B : List ℕ) (c : ℕ) o, o ∈ umaHalf A B c → sf18_NC o := by
    intro A B c o ho l' θ X' Z' h; subst h
    simp only [umaHalf, List.mem_flatMap, List.mem_reverse, List.mem_range] at ho
    obtain ⟨i, -, ho⟩ := ho; simp at ho
  refine key _ ?_ _ ho l' θ X' Z' rfl
  intro o ho
  unfold addNoCarry at ho
  simp only [List.mem_append] at ho
  rcases ho with (ho | ho) | ho
  · exact hmaj _ _ _ o ho
  · simp at ho; rcases ho with rfl | rfl <;> intro l θ X Z h <;> cases h
  · exact huma _ _ _ o ho

theorem sf18_evalPPz_nc (l b : ℕ) (a : Angle) (xs zs : Spec) :
    ∀ o ∈ evalPPz l (some b) a xs zs, sf18_NC o := by
  intro o ho
  unfold evalPPz at ho
  split at ho
  · split at ho
    · simp at ho
    · simp only [List.mem_append] at ho
      rcases ho with (ho | ho) | ho
      · exact sf18_depart_nc _ _ _ _ o ho
      · exact sf18_callChild_nc _ _ _ _ _ _ _ o ho
      · exact sf18_retOps_nc _ o ho
  · exact sf18_callChild_nc _ _ _ _ _ _ _ o ho
  · simp at ho

theorem sf18_evalPP_nc (l b : ℕ) (a : Angle) (xs zs : Spec) :
    ∀ o ∈ evalPP l (some b) a xs zs, sf18_NC o := by
  intro o ho
  unfold evalPP at ho
  dsimp only at ho
  split at ho
  · split at ho
    · simp at ho
    · simp only [List.mem_append] at ho
      rcases ho with (ho | ho) | ho
      · exact sf18_depart_nc _ _ _ _ o ho
      · exact sf18_evalPPz_nc _ _ _ _ _ o ho
      · exact sf18_retOps_nc _ o ho
  · exact sf18_evalPPz_nc _ _ _ _ _ o ho


/-! ## N5a, N5b -/

/-- A lifted op: a CNOT/Toffoli not writing the transient `t`. -/
def sf18_OpT (t : ℕ) (o : Shor.AF.Op) : Prop :=
  (∃ c q, o = Shor.AF.Op.cnot c q ∧ q ≠ t) ∨ ∃ a b q, o = Shor.AF.Op.tof a b q ∧ q ≠ t

theorem sf18_Sim_nil (cfg : Cfg) (chK : Angle → Reg → Reg → Reg → Bool → Bool → Bool → List KOp) :
    Sim cfg chK [] [] := by
  intro s hs
  exact ⟨rfl, hs⟩

theorem sf18_Sim_flatMap {β : Type} (cfg : Cfg)
    (chK : Angle → Reg → Reg → Reg → Bool → Bool → Bool → List KOp)
    (xs : List β) (f : β → List StepK) (g : β → List Step) (h : ∀ x ∈ xs, Sim cfg chK (f x) (g x)) :
    Sim cfg chK (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact sf18_Sim_nil cfg chK
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact p18_Sim_append cfg chK _ _ _ _ (h x (by simp))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sf18_run_gate_t (t : ℕ) (o : Shor.AF.Op) (ho : sf18_OpT t o) (s : ℕ → Bool) :
    (Shor.AF.run o.gate s).1 t = s t := by
  rcases ho with ⟨c, q, rfl, hq⟩ | ⟨a, b, q, rfl, hq⟩
  · by_cases h : c = q
    · simp [Shor.AF.Op.gate, Shor.AF.run, h]
    · by_cases hs : s c
      · simp [Shor.AF.Op.gate, Shor.AF.run, h, hs, Shor.AF.flip, Function.update_of_ne (Ne.symm hq)]
      · simp [Shor.AF.Op.gate, Shor.AF.run, h, hs]
  · by_cases h : a = b ∨ a = q ∨ b = q
    · simp [Shor.AF.Op.gate, Shor.AF.run, h]
    · by_cases hs : s a && s b
      · simp [Shor.AF.Op.gate, Shor.AF.run, h, hs, Shor.AF.flip, Function.update_of_ne (Ne.symm hq)]
      · simp [Shor.AF.Op.gate, Shor.AF.run, h, hs]

theorem sf18_Sim_lift_op (cfg : Cfg) (chK : Angle → Reg → Reg → Reg → Bool → Bool → Bool → List KOp)
    (o : Shor.AF.Op) (ho : sf18_OpT cfg.t o) :
    Sim cfg chK [StepK.ops (realise cfg none [Ev.op o])] [Step.op o] := by
  intro s hs
  have h0 : match o with | .tap _ _ _ => False | .ctap _ _ _ _ => False | _ => True := by
    rcases ho with ⟨c, q, rfl, _⟩ | ⟨a, b, q, rfl, _⟩ <;> trivial
  have h1 : KickForm.run (realise cfg none [Ev.op o]) s = Shor.AF.run o.gate s := by
    have := Shor.AF11.SFB.sf_realise_ops cfg none [o] (by
      intro o' ho'
      rw [List.mem_singleton] at ho'
      subst ho'
      rcases ho with ⟨c, q, rfl, _⟩ | ⟨a, b, q, rfl, _⟩
      · exact Or.inl ⟨c, q, rfl⟩
      · exact Or.inr ⟨a, b, q, rfl⟩) s
    simpa [Shor.AF.opsGate, Shor.AF.run] using this
  have h2 : runSteps [Step.op o] s = Shor.AF.run o.gate s := by
    simp [runSteps, runStep]
  have h3 := sf18_run_gate_t cfg.t o ho s
  refine ⟨?_, ?_⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, flatK, h1, h2]
  · rw [h2, h3]; exact hs

theorem sf18_Sim_lift_list (cfg : Cfg) (chK : Angle → Reg → Reg → Reg → Bool → Bool → Bool → List KOp)
    (ls : List Shor.AF.Op) (h : ∀ o ∈ ls, sf18_OpT cfg.t o) :
    Sim cfg chK (ls.map fun o => StepK.ops (realise cfg none [Ev.op o])) (ls.map Step.op) := by
  induction ls with
  | nil => exact sf18_Sim_nil cfg chK
  | cons o os ih =>
    rw [List.map_cons, List.map_cons, ← List.singleton_append (x := StepK.ops (realise cfg none [Ev.op o])), ← List.singleton_append (x := Step.op o)]
    exact p18_Sim_append cfg chK _ _ _ _ (sf18_Sim_lift_op cfg chK o (h o (by simp)))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))


theorem p18_departWith_sim (cfg : Cfg) (chK : Angle → Reg → Reg → Reg → Bool → Bool → Bool → List KOp)
    (sp : SidePlan) (gK : ℕ → ℤ → List StepK) (g : ℕ → ℤ → List Step)
    (hg : ∀ b γ, ((∃ x ∈ sp.static, x.1 = b) ∨ ∃ ad ∈ sp.adders, b = qAt ad.A (ad.A.length - 1)) →
      Sim cfg chK (gK b γ) (g b γ))
    (hadd : ∀ ad ∈ sp.adders, ∀ o ∈ majHalf ad.A ad.B sp.cin ++ umaHalf ad.A ad.B sp.cin,
      (∃ c q, o = Shor.AF.Op.cnot c q ∧ q ≠ cfg.t) ∨ ∃ a b q, o = Shor.AF.Op.tof a b q ∧ q ≠ cfg.t) :
    Sim cfg chK (departWith (fun o => StepK.ops (realise cfg none [Ev.op o])) sp gK)
      (departWith Step.op sp g) := by
  unfold departWith
  refine p18_Sim_append cfg chK _ _ _ _ ?_ ?_
  · refine sf18_Sim_flatMap cfg chK _ _ _ (fun e he => hg _ _ (Or.inl ⟨e, he, rfl⟩))
  · refine sf18_Sim_flatMap cfg chK _ _ _ (fun ad had => ?_)
    have hm : ∀ o ∈ majHalf ad.A ad.B sp.cin, sf18_OpT cfg.t o :=
      fun o ho => hadd ad had o (List.mem_append_left _ ho)
    have hu : ∀ o ∈ umaHalf ad.A ad.B sp.cin, sf18_OpT cfg.t o :=
      fun o ho => hadd ad had o (List.mem_append_right _ ho)
    have hb := hg (qAt ad.A (ad.A.length - 1)) ad.kappa (Or.inr ⟨ad, had, rfl⟩)
    split_ifs
    · exact p18_Sim_append cfg chK _ _ _ _
        (p18_Sim_append cfg chK _ _ _ _ (sf18_Sim_lift_list cfg chK _ hm) hb)
        (sf18_Sim_lift_list cfg chK _ hu)
    · exact p18_Sim_append cfg chK _ _ _ _
        (p18_Sim_append cfg chK _ _ _ _
          (sf18_Sim_lift_list cfg chK _ (fun o ho => hu o (List.mem_reverse.1 ho))) hb)
        (sf18_Sim_lift_list cfg chK _ (fun o ho => hm o (List.mem_reverse.1 ho)))

/-! helpers for N5b -/

theorem sf18_hadd (t : ℕ) (U : Reg) (sp : SidePlan) (hsp : Shor.AFP3.SideOK U.qubits sp)
    (ht : t ∉ U.qubits) :
    ∀ ad ∈ sp.adders, ∀ o ∈ majHalf ad.A ad.B sp.cin ++ umaHalf ad.A ad.B sp.cin, sf18_OpT t o := by
  intro ad had o ho
  have hsp' : Shor.AFP3.SideOK (U.qubits ++ Reg.empty.qubits) sp := by simpa [Reg.empty] using hsp
  obtain ⟨hl, _, hA, hB⟩ := hsp'.adders ad had
  have key : ∀ (hok : Shor.AFP3.OpOK U Reg.empty none o)
      (h0 : (∃ c q, o = Shor.AF.Op.cnot c q) ∨ (∃ a b q, o = Shor.AF.Op.tof a b q)), sf18_OpT t o := by
    intro hok h0
    rcases h0 with ⟨c, q, rfl⟩ | ⟨a, b, q, rfl⟩
    · refine Or.inl ⟨c, q, rfl, fun h => ht ?_⟩
      have := hok.2; simp [Reg.empty] at this; rw [← h]; exact this
    · refine Or.inr ⟨a, b, q, rfl, fun h => ht ?_⟩
      have := hok.2.2; simp [Reg.empty] at this; rw [← h]; exact this
  rcases List.mem_append.1 ho with hm | hm
  · exact key (Shor.AFP3.majHalf_ok U Reg.empty none _ _ _ hl hA hB hsp'.cin o hm)
      (Shor.AF.alg_majHalf_ops0 _ _ _ o hm)
  · exact key (Shor.AFP3.umaHalf_ok U Reg.empty none _ _ _ hl hA hB hsp'.cin o hm)
      (Shor.AF.alg_umaHalf_ops0 _ _ _ o hm)

theorem sf18_hret (t : ℕ) (U : Reg) (sp : SidePlan) (hsp : Shor.AFP3.SideOK U.qubits sp)
    (ht : t ∉ U.qubits) : ∀ o ∈ retOps sp, sf18_OpT t o := by
  intro o ho
  have hsp' : Shor.AFP3.SideOK (U.qubits ++ Reg.empty.qubits) sp := by simpa [Reg.empty] using hsp
  have hok := Shor.AFP3.retOps_ok U Reg.empty none sp hsp' o ho
  have h0 := Shor.AF11.SFB.sf_retOps_ops0 sp o ho
  rcases h0 with ⟨c, q, rfl⟩ | ⟨a, b, q, rfl⟩
  · refine Or.inl ⟨c, q, rfl, fun h => ht ?_⟩
    have := hok.2; simp [Reg.empty] at this; rw [← h]; exact this
  · refine Or.inr ⟨a, b, q, rfl, fun h => ht ?_⟩
    have := hok.2.2; simp [Reg.empty] at this; rw [← h]; exact this

theorem sf18_reach (U : List ℕ) (sp : SidePlan) (hsp : Shor.AFP3.SideOK U sp) (b : ℕ)
    (h : (∃ x ∈ sp.static, x.1 = b) ∨ ∃ ad ∈ sp.adders, b = qAt ad.A (ad.A.length - 1)) : b ∈ U := by
  rcases h with ⟨x, hx, rfl⟩ | ⟨ad, had, rfl⟩
  · exact hsp.static x hx
  · obtain ⟨hl, hpos, hA, _⟩ := hsp.adders ad had
    exact hA _ (Shor.AFP3.qAt_mem _ _ (by omega))

theorem sf18_child_Sim (cfg : Cfg) (chK : Angle → Reg → Reg → Reg → Bool → Bool → Bool → List KOp)
    (hch : ChSpec cfg chK) (θ : Angle) (X Y Z : Reg) (f : Bool) (h : PTPHyps cfg X Y Z) :
    Sim cfg chK [StepK.child3 θ X Y Z f f f] [Step.child3 θ X Y Z f f f] := by
  intro s hs
  have := hch θ X Y Z f f f rfl rfl h s hs
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, flatK, this, runSteps, runStep]
  simp [hs]

theorem sf18_prodHyps (cfg : Cfg) (b : ℕ) (xs zs X Z : Reg) (hd : Disjoint xs zs)
    (hbx : b ∉ xs.qubits) (hbz : b ∉ zs.qubits) (hbt : b ≠ cfg.t) (htx : cfg.t ∉ xs.qubits)
    (htz : cfg.t ∉ zs.qubits) (hX : ∀ q ∈ X.qubits, q ∈ xs.qubits) (hZ : ∀ q ∈ Z.qubits, q ∈ zs.qubits) :
    ProdHyps cfg (some b) (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ExtReg.OwnedDisjoint, Shor.AF.AF15.sf_ofReg_owned, Shor.AF.AF15.sf_ofReg_owned]
    intro q hq hq'
    exact hd (hX q hq) (hZ q hq')
  · intro c hc
    cases hc
    rw [Shor.AF.AF15.sf_ofReg_owned, Shor.AF.AF15.sf_ofReg_owned]
    exact ⟨fun h => hbx (hX _ h), fun h => hbz (hZ _ h), hbt⟩
  · rw [Shor.AF.AF15.sf_ofReg_owned]; exact fun h => htx (hX _ h)
  · rw [Shor.AF.AF15.sf_ofReg_owned]; exact fun h => htz (hZ _ h)

theorem sf18_stage_Sim (Pp : ShorLoweringPolicy) (hP : Pp.Admissible) (cfg : Cfg)
    (chK : Angle → Reg → Reg → Reg → Bool → Bool → Bool → List KOp)
    (b : ℕ) (xs zs : Reg) (evs : List Ev) (ops : List Shor.AF.Op)
    (hd : Disjoint xs zs) (hbx : b ∉ xs.qubits) (hbz : b ∉ zs.qubits) (hbt : b ≠ cfg.t)
    (htx : cfg.t ∉ xs.qubits) (htz : cfg.t ∉ zs.qubits)
    (hmem : ∀ o, Ev.op o ∈ evs → o ∈ ops) (hops : ∀ o ∈ ops, Shor.AFP3.OpOK xs zs (some b) o)
    (hnc : ∀ o ∈ ops, sf18_NC o)
    (hopT : ∀ o, Ev.op o ∈ evs → Shor.AF.AF15.sf_opT cfg.t o)
    (hsim : ∀ s' : ℕ → Bool, s' cfg.t = false →
      KickForm.run (realise cfg (some b) evs) s' = Shor.AF.run (opsGate ops) s') :
    Sim cfg chK [StepK.ops (slice Pp cfg b evs)] (ops.map Step.op) := by
  intro s hs
  have hnochild : ∀ l θ X Z, Ev.op (.child l θ X Z) ∉ evs := fun l θ X Z hev =>
    hnc _ (hmem _ hev) l θ X Z rfl
  have hchild : ∀ l c θ X Z, Ev.op (.cchild l c θ X Z) ∈ evs →
      ProdHyps cfg (some c) (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
    intro l c θ X Z hev
    have hok := hops _ (hmem _ hev)
    obtain ⟨hc, hX, hZ, -⟩ := hok
    have hcb : b = c := Option.some.inj hc
    subst hcb
    exact sf18_prodHyps cfg b xs zs X Z hd hbx hbz hbt htx htz hX hZ
  have h := p18_slice_run Pp hP cfg b evs ops hsim hopT hnochild hchild s hs
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, flatK, runSteps_ops]
  exact ⟨h.1, by rw [← h.1]; exact h.2⟩

theorem p18_pointStepsK_sim (Pp : ShorLoweringPolicy) (hP : Pp.Admissible) (cfg : Cfg)
    (chK : Angle → Reg → Reg → Reg → Bool → Bool → Bool → List KOp) (hch : ChSpec cfg chK)
    (a : Angle) (k W : ℕ) (hk : 2 ≤ k) (hW : 1 ≤ W) (pt : Operations.Point) (X Y Z : Reg) (fx fy fz : Bool)
    (hO : PTPHyps cfg X Y Z) (hX : k * W ≤ X.width) (hY : k * W ≤ Y.width) (hZ : k * W ≤ Z.width)
    (hxy : fx = fy) (hyz : fy = fz) :
    Sim cfg chK
      (pointStepsK Pp cfg a (row k pt) (Shor.AF.limbs X k W) (Shor.AF.limbs Y k W) (Shor.AF.limbs Z k W)
        (limbFlags k fx) (limbFlags k fy) (limbFlags k fz))
      (pointSteps a (row k pt) (Shor.AF.limbs X k W) (Shor.AF.limbs Y k W) (Shor.AF.limbs Z k W)
        (limbFlags k fx) (limbFlags k fy) (limbFlags k fz)) := by
  subst hxy
  subst hyz
  obtain ⟨hO1, hOtx, hOty, hOtz⟩ := hO
  obtain ⟨hXY, hXZ, hYZ⟩ := hO1
  obtain ⟨hx1, hx2, hx3, hx4, -⟩ := Shor.AF.limbs_struct X k W (by omega) (by omega) hX
  obtain ⟨hy1, hy2, hy3, hy4, -⟩ := Shor.AF.limbs_struct Y k W (by omega) (by omega) hY
  obtain ⟨hz1, hz2, hz3, hz4, -⟩ := Shor.AF.limbs_struct Z k W (by omega) (by omega) hZ
  have hrl : (row k pt).length = k := by simp [row]
  have hSX := Shor.PTP.AF.specOK_limbs k W hk hW X hX (row k pt) hrl (limbFlags k fx)
  have hSY := Shor.PTP.AF.specOK_limbs k W hk hW Y hY (row k pt) hrl (limbFlags k fx)
  have hSZ := Shor.PTP.AF.specOK_limbs k W hk hW Z hZ (row k pt) hrl (limbFlags k fx)
  have hgood := Shor.PTP.AF.pointSteps_good a (row k pt) X Y Z (Shor.AF.limbs X k W) (Shor.AF.limbs Y k W)
    (Shor.AF.limbs Z k W) (limbFlags k fx) (limbFlags k fx) (limbFlags k fx)
    (fun q hq => by rw [hx2] at hq; exact hq) (fun q hq => by rw [hy2] at hq; exact hq)
    (fun q hq => by rw [hz2] at hq; exact hq) (fun _ => ⟨hSX, hSY, hSZ⟩)
  -- child steps are PTPHyps
  have hchild : ∀ θ X' Y' Z' f, Step.child3 θ X' Y' Z' f f f ∈
      pointSteps a (row k pt) (Shor.AF.limbs X k W) (Shor.AF.limbs Y k W) (Shor.AF.limbs Z k W)
        (limbFlags k fx) (limbFlags k fx) (limbFlags k fx) → PTPHyps cfg X' Y' Z' := by
    intro θ X' Y' Z' f hmem
    obtain ⟨h1, h2, h3, h4⟩ := hgood _ hmem
    exact ⟨h1 ⟨hXY, hXZ, hYZ⟩, fun h => hOtx (h2 _ h), fun h => hOty (h3 _ h), fun h => hOtz (h4 _ h)⟩
  by_cases hj : ∃ j, support (row k pt) = [j]
  · obtain ⟨j, hj⟩ := hj
    have hmem : Step.child3 (a * (((row k pt).getD j 0 : ℤ) : ℚ) ^ 3) ((Shor.AF.limbs X k W).getD j Reg.empty)
        ((Shor.AF.limbs Y k W).getD j Reg.empty) ((Shor.AF.limbs Z k W).getD j Reg.empty)
        ((limbFlags k fx).getD j false) ((limbFlags k fx).getD j false) ((limbFlags k fx).getD j false) ∈
        pointSteps a (row k pt) (Shor.AF.limbs X k W) (Shor.AF.limbs Y k W) (Shor.AF.limbs Z k W)
          (limbFlags k fx) (limbFlags k fx) (limbFlags k fx) := by
      simp [pointSteps, hj]
    simp only [pointStepsK, pointSteps, hj]
    exact sf18_child_Sim cfg chK hch _ _ _ _ _ (hchild _ _ _ _ _ hmem)
  · push Not at hj
    obtain ⟨px, hpx⟩ := Option.isSome_iff_exists.mp
      (Shor.PTP.AF.planRow_isSome k (by omega) pt (limbFlags k fx))
    have hspx : Shor.AFP3.SideOK X.qubits (sidePlan (Shor.AF.limbs X k W) (limbFlags k fx) px) :=
      Shor.AFP3.sidePlan_ok X.qubits _ _ (row k pt) px hpx hSX.1 hSX.2.1
        (fun R hR => (hSX.2.2.1 R hR).1) hSX.2.2.2
    have hspy : Shor.AFP3.SideOK Y.qubits (sidePlan (Shor.AF.limbs Y k W) (limbFlags k fx) px) :=
      Shor.AFP3.sidePlan_ok Y.qubits _ _ (row k pt) px hpx hSY.1 hSY.2.1
        (fun R hR => (hSY.2.2.1 R hR).1) hSY.2.2.2
    have hspz : Shor.AFP3.SideOK Z.qubits (sidePlan (Shor.AF.limbs Z k W) (limbFlags k fx) px) :=
      Shor.AFP3.sidePlan_ok Z.qubits _ _ (row k pt) px hpx hSZ.1 hSZ.2.1
        (fun R hR => (hSZ.2.2.1 R hR).1) hSZ.2.2.2
    have hwx := Shor.AFP3.sidePlan_R_width X (Shor.AF.limbs X k W) (limbFlags k fx) (row k pt) px hpx hSX.1
      (fun R hR => (hSX.2.2.1 R hR).2)
    have hwy := Shor.AFP3.sidePlan_R_width Y (Shor.AF.limbs Y k W) (limbFlags k fx) (row k pt) px hpx hSY.1
      (fun R hR => (hSY.2.2.1 R hR).2)
    have hRx : Shor.AFP3.SpecOK X
        (.reg (sidePlan (Shor.AF.limbs X k W) (limbFlags k fx) px).R false) := ⟨hspx.R, hwx⟩
    have hplan : (planRow (row k pt) (limbFlags k fx)).isSome = true := by rw [hpx]; rfl
    rcases hsup : support (row k pt) with _ | ⟨j, _ | ⟨j2, rest⟩⟩
    case cons.nil => exact absurd hsup (hj j)
    all_goals
      simp only [pointStepsK, pointSteps, hsup, hpx]
      refine p18_Sim_append cfg chK _ _ _ _ (p18_Sim_append cfg chK _ _ _ _
        (p18_Sim_append cfg chK _ _ _ _ (p18_Sim_append cfg chK _ _ _ _ ?_ ?_) ?_) ?_) ?_
      · -- stage x
        refine p18_departWith_sim cfg chK _ _ _ ?_ (sf18_hadd _ X _ hspx hOtx)
        intro b γ hb
        have hbX := sf18_reach _ _ hspx b hb
        have hbt : b ≠ cfg.t := fun h => hOtx (h ▸ hbX)
        refine sf18_stage_Sim Pp hP cfg chK b Y Z _ _ hYZ (fun h => hXY hbX h) (fun h => hXZ hbX h) hbt
          hOty hOtz (fun o ho => Shor.AF.AF15.sf_evalPPK_mem _ _ _ _ _ _ ho)
          (Shor.AFP3.evalPP_ok Y Z (some b) 0 _ _ _ hSY hSZ)
          (sf18_evalPP_nc 0 b _ _ _)
          (Shor.AF.AF15.sf_evalPPK_opT cfg.t Y Z (some b) 0 _ _ _ (by simp [hOty, hOtz]) hSY hSZ) ?_
        intro s' hs'
        exact p18_evalPPK_row_sim cfg k W hk hW Y Z hY hZ hYZ pt _ hplan (some b)
          (fun c hc => by cases hc; exact ⟨fun h => hXY hbX h, fun h => hXZ hbX h⟩) 0 _ s'
          (fun _ _ => hs') (fun _ _ => ⟨hOty, hOtz, fun c hc => by cases hc; exact hbt⟩)
      · -- stage y
        refine p18_departWith_sim cfg chK _ _ _ ?_ (sf18_hadd _ Y _ hspy hOty)
        intro b γ hb
        have hbY := sf18_reach _ _ hspy b hb
        have hbt : b ≠ cfg.t := fun h => hOty (h ▸ hbY)
        have hRX : ∀ q ∈ (sidePlan (Shor.AF.limbs X k W) (limbFlags k fx) px).R.qubits, q ∈ X.qubits :=
          hspx.R
        refine sf18_stage_Sim Pp hP cfg chK b X Z _ _ hXZ (fun h => hXY h hbY) (fun h => hYZ hbY h) hbt
          hOtx hOtz (fun o ho => Shor.AF.AF15.sf_evalPPK_mem _ _ _ _ _ _ ho)
          (Shor.AFP3.evalPP_ok X Z (some b) 0 _ _ _ hRx hSZ)
          (sf18_evalPP_nc 0 b _ _ _)
          (Shor.AF.AF15.sf_evalPPK_opT cfg.t X Z (some b) 0 _ _ _ (by simp [hOtx, hOtz]) hRx hSZ) ?_
        intro s' hs'
        exact p18_evalPPK_reg_row_sim cfg k W hk hW _ Z hZ (fun q hq hq' => hXZ (hRX q hq) hq') pt _ hplan
          (some b) (fun c hc => by cases hc; exact ⟨fun h => hXY (hRX _ h) hbY, fun h => hYZ hbY h⟩) 0 _ s'
          (fun _ _ => hs') (fun _ _ => ⟨fun h => hOtx (hRX _ h), hOtz, fun c hc => by cases hc; exact hbt⟩)
      · -- stage z
        refine p18_departWith_sim cfg chK _ _ _ ?_ (sf18_hadd _ Z _ hspz hOtz)
        intro b γ hb
        have hbZ := sf18_reach _ _ hspz b hb
        have hbt : b ≠ cfg.t := fun h => hOtz (h ▸ hbZ)
        have hRX := hspx.R
        have hRY := hspy.R
        refine sf18_stage_Sim Pp hP cfg chK b X Y _ _ hXY (fun h => hXZ h hbZ) (fun h => hYZ h hbZ) hbt
          hOtx hOty (fun o ho => Shor.AF.AF15.sf_callChildK_mem _ _ _ _ _ _ _ _ ho)
          (Shor.AFP3.callChild_ok X Y (some b) 0 _ _ _ false false hRX hRY hwx hwy)
          (sf18_callChild_nc 0 b _ _ _ _ _)
          (fun o ho => Shor.AF.AF15.sf_callChildK_opT cfg.t _ _ _ _ _ _ _ o ho) ?_
        intro s' hs'
        exact Shor.AF11.SFB.sf_callChild_run cfg 0 (some b) _ _ _ false false
          (fun q hq hq' => hXY (hRX q hq) (hRY q hq'))
          (fun c hc => by
            cases hc
            exact ⟨fun h => hXZ (hRX _ h) hbZ, fun h => hYZ (hRY _ h) hbZ⟩) s'
          (fun _ _ => hs')
          (fun _ _ => ⟨fun h => hOtx (hRX _ h), fun h => hOty (hRY _ h), fun c hc => by cases hc; exact hbt⟩)
      · -- child
        refine sf18_child_Sim cfg chK hch _ _ _ _ false ?_
        exact hchild (a * (px.sigma : ℚ) * (px.sigma : ℚ) * (px.sigma : ℚ)) _ _ _ false (by simp [pointSteps, hsup, hpx])
      · -- return
        refine sf18_Sim_lift_list cfg chK _ ?_
        intro o ho
        simp only [List.mem_append] at ho
        rcases ho with (ho | ho) | ho
        · exact sf18_hret _ Z _ hspz hOtz o ho
        · exact sf18_hret _ Y _ hspy hOty o ho
        · exact sf18_hret _ X _ hspx hOtx o ho

/-! ## N6, N7, N8, N9 (`thm:run`) -/

theorem p18_nodeStepsKW_run (Pp : ShorLoweringPolicy) (hP : Pp.Admissible) (cfg : Cfg)
    (chK : Angle → Reg → Reg → Reg → Bool → Bool → Bool → List KOp) (hch : ChSpec cfg chK)
    (T : PTPTable) (hT : T.contract = true) (W : ℕ) (hW : 1 ≤ W) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool)
    (hO : PTPHyps cfg X Y Z) (hX : T.k * W ≤ X.width) (hY : T.k * W ≤ Y.width) (hZ : T.k * W ≤ Z.width)
    (hxy : fx = fy) (hyz : fy = fz) (s : ℕ → Bool) (hs : s cfg.t = false) :
    KickForm.run ((nodeStepsKW (weight T W) Pp cfg T W a X Y Z fx fy fz).flatMap (flatK chK)) s =
      (s, a * (Vz fx X s : ℚ) * (Vz fy Y s : ℚ) * (Vz fz Z s : ℚ)) := by
  obtain ⟨hk, -⟩ := (PTPTable.contract_iff T).mp hT
  have hsim : Sim cfg chK (nodeStepsKW (weight T W) Pp cfg T W a X Y Z fx fy fz)
      (nodeSteps T W a X Y Z fx fy fz) := by
    unfold nodeStepsKW nodeSteps
    refine sf18_Sim_flatMap cfg chK _ _ _ (fun l _ => ?_)
    exact p18_pointStepsK_sim Pp hP cfg chK hch _ T.k W hk hW _ X Y Z fx fy fz hO hX hY hZ hxy hyz
  rw [(hsim s hs).1, Shor.PTP.AF.node_run T hT W hW a X Y Z fx fy fz hO.1 hX hY hZ s]

theorem p18_flatten (wt : PTPTable → ℕ → ℕ → ℚ) (Pt : PTPPolicy) (Pp : ShorLoweringPolicy) (cfg : Cfg)
    (fuel : ℕ) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool) (T : PTPTable)
    (hT : Pt.choose (max X.width (max Y.width Z.width)) = some T)
    (hW : 1 ≤ limbWidth3 ![X.width, Y.width, Z.width] T.k) :
    lowerFuelKW wt Pt Pp cfg (fuel + 1) a X Y Z fx fy fz =
      (nodeStepsKW (wt T (limbWidth3 ![X.width, Y.width, Z.width] T.k)) Pp cfg T
          (limbWidth3 ![X.width, Y.width, Z.width] T.k) a X Y Z fx fy fz).flatMap
        (flatK (lowerFuelKW wt Pt Pp cfg fuel)) := by
  simp only [lowerFuelKW, hT]
  rw [ite_eq_right (by omega)]
  rfl

theorem p18_run_fuel (Pt : PTPPolicy) (Pp : ShorLoweringPolicy) (cfg : Cfg)
    (hPt : Pt.check = true) (hP : Pp.Admissible) (fuel : ℕ) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool)
    (hxy : fx = fy) (hyz : fy = fz) (hO : PTPHyps cfg X Y Z) (s : ℕ → Bool) (hs : s cfg.t = false) :
    KickForm.run (lowerFuelKW (fun T W l => weight T W l) Pt Pp cfg fuel a X Y Z fx fy fz) s =
      (s, a * (Vz fx X s : ℚ) * (Vz fy Y s : ℚ) * (Vz fz Z s : ℚ)) := by
  induction fuel generalizing a X Y Z fx fy fz s with
  | zero =>
    simp only [lowerFuelKW]
    exact p18_leaf_run cfg a X Y Z fx fy fz hO s hs
  | succ fuel ih =>
    rcases hch : Pt.choose (max X.width (max Y.width Z.width)) with _ | T
    · simp only [lowerFuelKW, hch]
      exact p18_leaf_run cfg a X Y Z fx fy fz hO s hs
    · by_cases hW : limbWidth3 ![X.width, Y.width, Z.width] T.k < 1
      · simp only [lowerFuelKW, hch, ite_eq_left hW]
        exact p18_leaf_run cfg a X Y Z fx fy fz hO s hs
      · rw [p18_flatten (fun T W l => weight T W l) Pt Pp cfg fuel a X Y Z fx fy fz T hch (by omega)]
        obtain ⟨bd, hbd, hbT⟩ := PTPPolicy.choose_mem hch
        have hcon : T.contract = true := hbT ▸ PTPPolicy.check_tables hPt bd hbd
        obtain ⟨hk2, -⟩ := (PTPTable.contract_iff T).mp hcon
        generalize hWdef : limbWidth3 ![X.width, Y.width, Z.width] T.k = W at hW ⊢
        have hW1 : 1 ≤ W := by omega
        have hXw : T.k * W ≤ X.width := by
          have : W ≤ X.width / T.k := hWdef ▸ min_le_left _ _
          exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le _ _)
        have hYw : T.k * W ≤ Y.width := by
          have : W ≤ Y.width / T.k := hWdef ▸ le_trans (min_le_right _ _) (min_le_left _ _)
          exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le _ _)
        have hZw : T.k * W ≤ Z.width := by
          have : W ≤ Z.width / T.k := hWdef ▸ le_trans (min_le_right _ _) (min_le_right _ _)
          exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le _ _)
        exact p18_nodeStepsKW_run Pp hP cfg (lowerFuelKW (fun T W l => weight T W l) Pt Pp cfg fuel)
          (fun θ X' Y' Z' gx gy gz hgxy hgyz hO' s' hs' => ih θ X' Y' Z' gx gy gz hgxy hgyz hO' s' hs')
          T hcon W hW1 a X Y Z fx fy fz hO hXw hYw hZw hxy hyz s hs

/-- **thm:run.** -/
theorem ptpKick_run : PTPKickRunStmt := by
  intro Pt Pp cfg φ X Y Z hPt hP hO s hs
  unfold lowerK lowerKW phase3
  rw [p18_run_fuel Pt Pp cfg hPt hP _ φ X Y Z true true true rfl rfl hO s hs,
    p18_Vz_true, p18_Vz_true, p18_Vz_true]

/-! ## N10 helpers -/

theorem sf18_KSup3_mono {X Y Z X' Y' Z' : List ℕ} {cfg : Cfg} {o : KOp}
    (h : KSup3 X Y Z cfg o) (hX : ∀ q ∈ X, q ∈ X') (hY : ∀ q ∈ Y, q ∈ Y') (hZ : ∀ q ∈ Z, q ∈ Z') :
    KSup3 X' Y' Z' cfg o := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun q hq => ?_, fun Q sg c ho => ?_⟩
  · rcases h2 q hq with h | h | h | h
    · exact Or.inl (hX q h)
    · exact Or.inr (Or.inl (hY q h))
    · exact Or.inr (Or.inr (Or.inl (hZ q h)))
    · exact Or.inr (Or.inr (Or.inr h))
  · obtain ⟨m, nd, ne, hs⟩ := h3 Q sg c ho
    refine ⟨m, nd, ne, ?_⟩
    rcases hs with hs | hs | hs
    · exact Or.inl fun q hq => hX q (hs q hq)
    · exact Or.inr (Or.inl fun q hq => hY q (hs q hq))
    · exact Or.inr (Or.inr fun q hq => hZ q (hs q hq))

theorem sf18_KSup_to3 {A B X Y Z : List ℕ} {ctrl : Option ℕ} {cfg : Cfg} {o : KOp}
    (h : Shor.AF16ra.KSup A B ctrl cfg o)
    (hA : (∀ q ∈ A, q ∈ X) ∨ (∀ q ∈ A, q ∈ Y) ∨ (∀ q ∈ A, q ∈ Z))
    (hB : (∀ q ∈ B, q ∈ X) ∨ (∀ q ∈ B, q ∈ Y) ∨ (∀ q ∈ B, q ∈ Z))
    (hc : ∀ c, ctrl = some c → c ∈ X ∨ c ∈ Y ∨ c ∈ Z) : KSup3 X Y Z cfg o := by
  obtain ⟨h1, h2, h3⟩ := h
  have hm : ∀ q, q ∈ A → q ∈ X ∨ q ∈ Y ∨ q ∈ Z := fun q hq => by
    rcases hA with h | h | h
    · exact Or.inl (h q hq)
    · exact Or.inr (Or.inl (h q hq))
    · exact Or.inr (Or.inr (h q hq))
  have hm' : ∀ q, q ∈ B → q ∈ X ∨ q ∈ Y ∨ q ∈ Z := fun q hq => by
    rcases hB with h | h | h
    · exact Or.inl (h q hq)
    · exact Or.inr (Or.inl (h q hq))
    · exact Or.inr (Or.inr (h q hq))
  refine ⟨h1, fun q hq => ?_, fun Q sg c ho => ?_⟩
  · rcases h2 q hq with h | h | h | h
    · rcases hm q h with a | a | a
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
    · rcases hm' q h with a | a | a
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
    · rcases hc q h with a | a | a
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr h))
  · obtain ⟨m, nd, ne, hs⟩ := h3 Q sg c ho
    refine ⟨m, nd, ne, ?_⟩
    rcases hs with hs | hs
    · rcases hA with h | h | h
      · exact Or.inl fun q hq => h q (hs q hq)
      · exact Or.inr (Or.inl fun q hq => h q (hs q hq))
      · exact Or.inr (Or.inr fun q hq => h q (hs q hq))
    · rcases hB with h | h | h
      · exact Or.inl fun q hq => h q (hs q hq)
      · exact Or.inr (Or.inl fun q hq => h q (hs q hq))
      · exact Or.inr (Or.inr fun q hq => h q (hs q hq))

theorem sf18_realiseOpEv_sup (cfg : Cfg) (S : Reg) (o : Shor.AF.Op)
    (hsh : (∃ c t, o = Shor.AF.Op.cnot c t) ∨ (∃ a b t, o = Shor.AF.Op.tof a b t))
    (hO : Shor.AFP3.OpOK S Reg.empty none o) :
    ∀ x ∈ realise cfg none [Ev.op o], Shor.AF16ra.KSup S.qubits [] none cfg x := by
  have hev : ∀ e ∈ [Ev.op o], Shor.AF16ra.EvSup S.qubits [] none e := by
    intro e he
    simp only [List.mem_singleton] at he; subst he
    exact Shor.AF16ra.sf_opok_sup S Reg.empty none o hO
  intro x hx
  obtain ⟨h1, h2⟩ := Shor.AF16ra.sf_realiseSup cfg none S.qubits [] [Ev.op o] hev x hx
  refine ⟨?_, h1, h2⟩
  have := (Shor.AF.AF15.sf_realise_child_src cfg none [Ev.op o] x hx)
  cases x with
  | child θ X Z =>
    obtain ⟨l, hl⟩ := this.1 θ X Z rfl
    simp only [List.mem_singleton, Ev.op.injEq] at hl
    subst hl; rcases hsh with ⟨c, t, h⟩ | ⟨a, b, t, h⟩ <;> cases h
  | cchild c θ X Z =>
    obtain ⟨l, hl⟩ := this.2 c θ X Z rfl
    simp only [List.mem_singleton, Ev.op.injEq] at hl
    subst hl; rcases hsh with ⟨c, t, h⟩ | ⟨a, b, t, h⟩ <;> cases h
  | _ => rfl

theorem sf18_leafK_sup (cfg : Cfg) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    ∀ o ∈ realise cfg none (leafK a X Z sx sz), Shor.AF16ra.KSup X.qubits Z.qubits none cfg o := by
  intro o ho
  obtain ⟨h1, h2⟩ := Shor.AF16ra.sf_realiseSup cfg none X.qubits Z.qubits _
    (Shor.AF16ra.sf_evSup_leaf none a X Z sx sz) o ho
  refine ⟨?_, h1, h2⟩
  refine Shor.AF.AF15.sf_realise_noop_cf cfg none _ ?_ o ho
  intro e he
  unfold leafK at he
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with ⟨_, _, rfl⟩ | rfl <;> trivial

theorem sf18_leaf_sup (cfg : Cfg) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool) :
    ∀ o ∈ leafK3 cfg a X Y Z fx fy fz, KSup3 X.qubits Y.qubits Z.qubits cfg o := by
  intro o ho
  unfold leafK3 at ho
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at ho
  have hcn : ∀ i j, i < X.width → j < Y.width →
      KSup3 X.qubits Y.qubits Z.qubits cfg (KOp.cnot (qAt X.qubits i) (qAt Y.qubits j)) := by
    intro i j hi hj
    refine ⟨rfl, fun q hq => ?_, fun Q sg c h => by cases h⟩
    simp only [KOp.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inl (Shor.AFP3.qAt_mem _ _ hi)
    · exact Or.inr (Or.inl (Shor.AFP3.qAt_mem _ _ hj))
  rcases ho with (⟨i, hi, j, hj, (rfl | ho) | rfl⟩ | ho) | ho
  · exact hcn i j hi hj
  · have h := sf18_leafK_sup cfg _ (bitReg (qAt Y.qubits j)).active Z false fz o ho
    refine sf18_KSup_to3 h (Or.inr (Or.inl ?_)) (Or.inr (Or.inr (fun q hq => hq))) (by simp)
    intro q hq
    simp [bitReg, ExtReg.ofReg, Reg.singleton] at hq
    subst hq; exact Shor.AFP3.qAt_mem _ _ hj
  · exact hcn i j hi hj
  · exact sf18_KSup_to3 (sf18_leafK_sup cfg _ X Z _ _ o ho) (Or.inl fun q hq => hq)
      (Or.inr (Or.inr fun q hq => hq)) (by simp)
  · exact sf18_KSup_to3 (sf18_leafK_sup cfg _ Y Z _ _ o ho) (Or.inr (Or.inl fun q hq => hq))
      (Or.inr (Or.inr fun q hq => hq)) (by simp)

/-- A kick-form step supported on the triple. -/
def sf18_StepSup (X Y Z : List ℕ) (cfg : Cfg) : StepK → Prop
  | .ops o => ∀ x ∈ o, KSup3 X Y Z cfg x
  | .child3 _ X' Y' Z' _ _ _ =>
      (∀ q ∈ X'.qubits, q ∈ X) ∧ (∀ q ∈ Y'.qubits, q ∈ Y) ∧ ∀ q ∈ Z'.qubits, q ∈ Z

theorem sf18_halfOps_shape (A B : List ℕ) (cin : ℕ) (o : Shor.AF.Op)
    (h : o ∈ majHalf A B cin ∨ o ∈ umaHalf A B cin) :
    (∃ c t, o = Shor.AF.Op.cnot c t) ∨ (∃ a b t, o = Shor.AF.Op.tof a b t) := by
  rcases h with h | h
  · simp only [majHalf, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨i, _, h⟩ := h
    rcases h with rfl | rfl | rfl
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inr ⟨_, _, _, rfl⟩
  · simp only [umaHalf, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at h
    obtain ⟨i, _, h⟩ := h
    rcases h with rfl | rfl | rfl
    · exact Or.inr ⟨_, _, _, rfl⟩
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inl ⟨_, _, rfl⟩

theorem sf18_depart_stepSup (cfg : Cfg) (S : Reg) (sp : SidePlan) (hsp : Shor.AFP3.SideOK S.qubits sp)
    (X Y Z : List ℕ)
    (hS : (∀ q ∈ S.qubits, q ∈ X) ∨ (∀ q ∈ S.qubits, q ∈ Y) ∨ (∀ q ∈ S.qubits, q ∈ Z))
    (gK : ℕ → ℤ → List StepK)
    (hg : ∀ b γ, b ∈ S.qubits → ∀ st ∈ gK b γ, sf18_StepSup X Y Z cfg st) :
    ∀ st ∈ departWith (fun o => StepK.ops (realise cfg none [Ev.op o])) sp gK,
      sf18_StepSup X Y Z cfg st := by
  intro st hst
  have hSq : ∀ q, q ∈ S.qubits → q ∈ S.qubits ++ Reg.empty.qubits := fun q hq => by simpa [Reg.empty] using hq
  have hbS : ∀ b, ((∃ x ∈ sp.static, x.1 = b) ∨ ∃ ad ∈ sp.adders, b = qAt ad.A (ad.A.length - 1)) →
      b ∈ S.qubits := by
    rintro b (⟨x, hx, rfl⟩ | ⟨ad, had, rfl⟩)
    · exact hsp.static x hx
    · obtain ⟨hl, hpos, hA, hB⟩ := hsp.adders ad had
      exact hA _ (Shor.AFP3.qAt_mem _ _ (by omega))
  rcases p18_departWith_arg _ sp gK st hst with ⟨ad, had, o, rfl, ho⟩ | ⟨b, γ, he, hb⟩
  · obtain ⟨hl, hpos, hA, hB⟩ := hsp.adders ad had
    have hOK : Shor.AFP3.OpOK S Reg.empty none o := by
      rcases ho with ho | ho
      · exact Shor.AFP3.majHalf_ok S Reg.empty none _ _ _ hl (fun q hq => hSq q (hA q hq))
          (fun q hq => hSq q (hB q hq)) (hSq _ hsp.cin) o ho
      · exact Shor.AFP3.umaHalf_ok S Reg.empty none _ _ _ hl (fun q hq => hSq q (hA q hq))
          (fun q hq => hSq q (hB q hq)) (hSq _ hsp.cin) o ho
    intro x hx
    exact sf18_KSup_to3 (sf18_realiseOpEv_sup cfg S o (sf18_halfOps_shape _ _ _ o ho) hOK x hx) hS
      (Or.inl (by simp)) (by simp)
  · exact hg b γ (hbS b hb) st he
theorem sf18_slice_sup (Pp : ShorLoweringPolicy) (hP : Pp.Admissible) (cfg : Cfg) (b : ℕ) (evs : List Ev)
    (xs zs : Reg) (X Y Z : List ℕ) (hev : ∀ e ∈ evs, Shor.AF16ra.EvSup xs.qubits zs.qubits (some b) e)
    (hA : (∀ q ∈ xs.qubits, q ∈ X) ∨ (∀ q ∈ xs.qubits, q ∈ Y) ∨ (∀ q ∈ xs.qubits, q ∈ Z))
    (hB : (∀ q ∈ zs.qubits, q ∈ X) ∨ (∀ q ∈ zs.qubits, q ∈ Y) ∨ (∀ q ∈ zs.qubits, q ∈ Z))
    (hb : b ∈ X ∨ b ∈ Y ∨ b ∈ Z) :
    ∀ x ∈ slice Pp cfg b evs, KSup3 X Y Z cfg x := by
  intro x hx
  have := Shor.AF16ra.sf_expandProdSup Pp hP .bands cfg (some b) xs zs evs hev x hx
  exact sf18_KSup_to3 this hA hB (by intro c hc; cases hc; exact hb)


theorem sf18_ret_stepSup (cfg : Cfg) (S : Reg) (sp : SidePlan) (hsp : Shor.AFP3.SideOK S.qubits sp)
    (X Y Z : List ℕ)
    (hS : (∀ q ∈ S.qubits, q ∈ X) ∨ (∀ q ∈ S.qubits, q ∈ Y) ∨ (∀ q ∈ S.qubits, q ∈ Z))
    (o : Shor.AF.Op) (ho : o ∈ retOps sp) :
    sf18_StepSup X Y Z cfg (StepK.ops (realise cfg none [Ev.op o])) := by
  have hOK : Shor.AFP3.OpOK S Reg.empty none o :=
    Shor.AFP3.retOps_ok S Reg.empty none _ (by simpa [Reg.empty] using hsp) o ho
  intro x hx
  exact sf18_KSup_to3 (sf18_realiseOpEv_sup cfg S o (Shor.AF11.SFB.sf_retOps_ops0 sp o ho) hOK x hx) hS
    (Or.inl (by simp)) (by simp)

theorem sf18_pointStepsK_sup (Pp : ShorLoweringPolicy) (hP : Pp.Admissible) (cfg : Cfg) (a : Angle)
    (r : List ℤ) (X Y Z : Reg) (Xl Yl Zl : List Reg) (gx gy gz : List Bool)
    (hXc : ∀ q ∈ Xl.flatMap Reg.qubits, q ∈ X.qubits)
    (hYc : ∀ q ∈ Yl.flatMap Reg.qubits, q ∈ Y.qubits)
    (hZc : ∀ q ∈ Zl.flatMap Reg.qubits, q ∈ Z.qubits)
    (hS : 2 ≤ r.length → Shor.AFP3.SpecOK X (.row r Xl gx) ∧ Shor.AFP3.SpecOK Y (.row r Yl gy) ∧
      Shor.AFP3.SpecOK Z (.row r Zl gz)) :
    ∀ st ∈ pointStepsK Pp cfg a r Xl Yl Zl gx gy gz, sf18_StepSup X.qubits Y.qubits Z.qubits cfg st := by
  intro st hst
  unfold pointStepsK at hst
  split at hst
  · rename_i j hj
    simp only [List.mem_singleton] at hst
    subst hst
    exact ⟨fun q hq => hXc q (getD_limb_sub Xl j q hq), fun q hq => hYc q (getD_limb_sub Yl j q hq),
      fun q hq => hZc q (getD_limb_sub Zl j q hq)⟩
  · rename_i hns
    have hns' : ∀ j, support r ≠ [j] := fun j hj => hns j hj
    have hlen : 2 ≤ r.length := by
      by_contra hlt
      have h0 := support_nil_of r (by omega) hns'
      simp [planRow_none_of r gx h0] at hst
    obtain ⟨hXs, hYs, hZs⟩ := hS hlen
    rcases hpx : planRow r gx with _ | px
    · simp [hpx] at hst
    rcases hpy : planRow r gy with _ | py
    · simp [hpx, hpy] at hst
    rcases hpz : planRow r gz with _ | pz
    · simp [hpx, hpy, hpz] at hst
    simp only [hpx, hpy, hpz] at hst
    have hspx : Shor.AFP3.SideOK X.qubits (sidePlan Xl gx px) :=
      Shor.AFP3.sidePlan_ok X.qubits Xl gx r px hpx hXs.1 hXs.2.1
        (fun R hR => (hXs.2.2.1 R hR).1) hXs.2.2.2
    have hspy : Shor.AFP3.SideOK Y.qubits (sidePlan Yl gy py) :=
      Shor.AFP3.sidePlan_ok Y.qubits Yl gy r py hpy hYs.1 hYs.2.1
        (fun R hR => (hYs.2.2.1 R hR).1) hYs.2.2.2
    have hspz : Shor.AFP3.SideOK Z.qubits (sidePlan Zl gz pz) :=
      Shor.AFP3.sidePlan_ok Z.qubits Zl gz r pz hpz hZs.1 hZs.2.1
        (fun R hR => (hZs.2.2.1 R hR).1) hZs.2.2.2
    have hwx := Shor.AFP3.sidePlan_R_width X Xl gx r px hpx hXs.1 (fun R hR => (hXs.2.2.1 R hR).2)
    have hwy := Shor.AFP3.sidePlan_R_width Y Yl gy r py hpy hYs.1 (fun R hR => (hYs.2.2.1 R hR).2)
    have hRx : Shor.AFP3.SpecOK X (.reg (sidePlan Xl gx px).R false) := ⟨hspx.R, hwx⟩
    have hXX : ∀ q ∈ X.qubits, q ∈ X.qubits := fun q hq => hq
    have hYY : ∀ q ∈ Y.qubits, q ∈ Y.qubits := fun q hq => hq
    have hZZ : ∀ q ∈ Z.qubits, q ∈ Z.qubits := fun q hq => hq
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hst
    rcases hst with (((hst | hst) | hst) | rfl) | ⟨o, ho, rfl⟩
    · -- stage x
      refine sf18_depart_stepSup cfg X _ hspx X.qubits Y.qubits Z.qubits (Or.inl hXX) _ ?_ st hst
      intro b γ hb st' hst'
      simp only [List.mem_singleton] at hst'; subst hst'
      intro x hx
      exact sf18_slice_sup Pp hP cfg b _ Y Z X.qubits Y.qubits Z.qubits (Shor.AF16ra.sf_evalPPK_sup Y Z (some b) 0 _ _ _ hYs hZs)
        (Or.inr (Or.inl fun q hq => hq)) (Or.inr (Or.inr fun q hq => hq)) (by simpa using Or.inl hb) x hx
    · -- stage y
      refine sf18_depart_stepSup cfg Y _ hspy X.qubits Y.qubits Z.qubits (Or.inr (Or.inl hYY)) _ ?_ st hst
      intro b γ hb st' hst'
      simp only [List.mem_singleton] at hst'; subst hst'
      intro x hx
      exact sf18_slice_sup Pp hP cfg b _ X Z X.qubits Y.qubits Z.qubits (Shor.AF16ra.sf_evalPPK_sup X Z (some b) 0 _ _ _ hRx hZs)
        (Or.inl fun q hq => hq) (Or.inr (Or.inr fun q hq => hq)) (by simpa using Or.inr (Or.inl hb)) x hx
    · -- stage z
      refine sf18_depart_stepSup cfg Z _ hspz X.qubits Y.qubits Z.qubits (Or.inr (Or.inr hZZ)) _ ?_ st hst
      intro b γ hb st' hst'
      simp only [List.mem_singleton] at hst'; subst hst'
      intro x hx
      exact sf18_slice_sup Pp hP cfg b _ X Y X.qubits Y.qubits Z.qubits (Shor.AF16ra.sf_callChild_sup X Y _ _ (some b) 0 _ false false hspx.R hspy.R)
        (Or.inl fun q hq => hq) (Or.inr (Or.inl fun q hq => hq)) (by simpa using Or.inr (Or.inr hb)) x hx
    · exact ⟨hspx.R, hspy.R, hspz.R⟩
    · rcases ho with (ho | ho) | ho
      · exact sf18_ret_stepSup cfg Z _ hspz _ _ _ (Or.inr (Or.inr hZZ)) o ho
      · exact sf18_ret_stepSup cfg Y _ hspy _ _ _ (Or.inr (Or.inl hYY)) o ho
      · exact sf18_ret_stepSup cfg X _ hspx _ _ _ (Or.inl hXX) o ho

theorem sf18_nodeStepsKW_sup (w : ℕ → ℚ) (Pp : ShorLoweringPolicy) (hP : Pp.Admissible) (cfg : Cfg)
    (T : PTPTable) (W : ℕ) (hW : 1 ≤ W) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool)
    (hX : T.k * W ≤ X.width) (hY : T.k * W ≤ Y.width) (hZ : T.k * W ≤ Z.width) :
    ∀ st ∈ nodeStepsKW w Pp cfg T W a X Y Z fx fy fz, sf18_StepSup X.qubits Y.qubits Z.qubits cfg st := by
  intro st hst
  unfold nodeStepsKW at hst
  simp only [List.mem_flatMap, List.mem_range] at hst
  obtain ⟨l, _, hst⟩ := hst
  have hrow : (Shor.AF.row T.k (T.pts.getD l (.int 0))).length = T.k := by simp [Shor.AF.row]
  refine sf18_pointStepsK_sup Pp hP cfg _ _ X Y Z _ _ _ _ _ _ (limbs_sub T.k W hW X hX)
    (limbs_sub T.k W hW Y hY) (limbs_sub T.k W hW Z hZ) (fun h2 => ?_) st hst
  rw [hrow] at h2
  exact ⟨specOK_limbs T.k W h2 hW X hX _ hrow _, specOK_limbs T.k W h2 hW Y hY _ hrow _,
    specOK_limbs T.k W h2 hW Z hZ _ hrow _⟩

theorem p18_ptp_support (Pt : PTPPolicy) (Pp : ShorLoweringPolicy) (cfg : Cfg)
    (_hPt : Pt.check = true) (hP : Pp.Admissible) (fuel : ℕ) (a : Angle) (X Y Z : Reg) (fx fy fz : Bool) :
    ∀ o ∈ lowerFuelKW (fun T W l => weight T W l) Pt Pp cfg fuel a X Y Z fx fy fz,
      KSup3 X.qubits Y.qubits Z.qubits cfg o := by
  induction fuel generalizing a X Y Z fx fy fz with
  | zero =>
    intro o ho
    exact sf18_leaf_sup cfg a X Y Z fx fy fz o (by simpa [lowerFuelKW] using ho)
  | succ fuel ih =>
    intro o ho
    simp only [lowerFuelKW] at ho
    split at ho
    · exact sf18_leaf_sup cfg a X Y Z fx fy fz o ho
    · rename_i T hT
      split_ifs at ho with hW
      · exact sf18_leaf_sup cfg a X Y Z fx fy fz o ho
      · obtain ⟨st, hst, ho⟩ := List.mem_flatMap.1 ho
        generalize hWdef : limbWidth3 ![X.width, Y.width, Z.width] T.k = W at hst hW
        have hW1 : 1 ≤ W := by omega
        have hXw : T.k * W ≤ X.width := by
          have : W ≤ X.width / T.k := hWdef ▸ min_le_left _ _
          exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le _ _)
        have hYw : T.k * W ≤ Y.width := by
          have : W ≤ Y.width / T.k := hWdef ▸ le_trans (min_le_right _ _) (min_le_left _ _)
          exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le _ _)
        have hZw : T.k * W ≤ Z.width := by
          have : W ≤ Z.width / T.k := hWdef ▸ le_trans (min_le_right _ _) (min_le_right _ _)
          exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le _ _)
        have hs := sf18_nodeStepsKW_sup _ Pp hP cfg T W hW1 a X Y Z fx fy fz hXw hYw hZw st hst
        cases st with
        | ops o' => exact hs o ho
        | child3 θ X' Y' Z' gx gy gz =>
          obtain ⟨h1, h2, h3⟩ := hs
          exact sf18_KSup3_mono (ih θ X' Y' Z' gx gy gz o ho) h1 h2 h3

theorem p18_ptp_support_lowerK (Pt : PTPPolicy) (Pp : ShorLoweringPolicy) (cfg : Cfg)
    (hPt : Pt.check = true) (hP : Pp.Admissible) (φ : Angle) (X Y Z : Reg) :
    ∀ o ∈ lowerK Pt Pp cfg φ X Y Z, KSup3 X.qubits Y.qubits Z.qubits cfg o :=
  p18_ptp_support Pt Pp cfg hPt hP _ φ X Y Z true true true
/-! ## N11 (`thm:ket`) -/

/-- **thm:ket.** -/
theorem ptpKick_ket (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    PTPKickExactKetStmt qs := by
  intro Pt Pp cfg φ X Y Z b hPt hP hO ht
  have hrun := ptpKick_run Pt Pp cfg φ X Y Z hPt hP hO (fun q => RegEncoding.bit q b)
    (by simpa using ht)
  have hsup := p18_ptp_support_lowerK Pt Pp cfg hPt hP φ X Y Z
  obtain ⟨b', hb', he⟩ := Shor.AF.AF15.sf_ops_exact_ket qs (lowerK Pt Pp cfg φ X Y Z)
    (fun o ho => (hsup o ho).1) b
  rw [hrun] at hb' he
  have hbb : b' = b := RegEncoding.basis_ext b' b (fun q => by rw [hb' q])
  subst hbb
  show LowerGateClass.evalL (qs := qs) (opsLow .exact (lowerK Pt Pp cfg φ X Y Z)) (qs.ket b') = _
  rw [he]
  have := Shor.AF11.SFS.sf_exp_aux (phase3 φ X Y Z (RegEncoding.bit · b')) 1
  rw [mul_one, mul_one] at this
  rw [this]

/-! ## N12 (`thm:diag`) -/

/-- Three-list copy of `Shor.AF16ra.sf_hyps_core`. -/
theorem p18_hyps_core3 (qs : QSemantics) [RegEncoding qs.Basis] (f : Form) (lay : KLayout) (p : KParams)
    (tc : ℕ) (ops : List KOp) (b : qs.Basis) (S X Y Z : List ℕ)
    (hfit : LayoutFits f p lay)
    (hw : f = .b2u → X.length < bigMstar ∧ Y.length < bigMstar ∧ Z.length < bigMstar)
    (hapart : ∀ q, (q ∈ S ∨ q = tc) → q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits)
    (hcar : ∀ q ∈ lay.car.qubits, RegEncoding.bit q b = false)
    (hrestore : (KickForm.run ops fun x => RegEncoding.bit x b).1 = fun x => RegEncoding.bit x b)
    (hops : ∀ o ∈ ops, o.isChild = false ∧ (∀ q ∈ o.qubits, q ∈ S ∨ q = tc) ∧
      ∀ (Q : List ℕ) (sg : Bool) (c : ℚ), o = KOp.kreg Q sg c →
        (f = .b2u → bigMstar ≤ Q.length) ∧ Q.Nodup ∧ Q ≠ [] ∧
          ((∀ q ∈ Q, q ∈ X) ∨ (∀ q ∈ Q, q ∈ Y) ∨ (∀ q ∈ Q, q ∈ Z))) :
    GadgetHyps qs lay ops b ∧
      (f = .b2u → ∀ o ∈ ops, match o with | KOp.kreg _ _ _ => False | _ => True) := by
  have hsup : ∀ o ∈ ops, o.isChild = false ∧ ∀ q ∈ o.qubits, q ∈ S ∨ q = tc := fun o ho =>
    ⟨(hops o ho).1, (hops o ho).2.1⟩
  refine ⟨⟨hfit.2.1, fun o ho => ⟨(hops o ho).1, fun q hq => hapart q ((hops o ho).2.1 q hq)⟩, ?_, hcar,
    hrestore⟩, ?_⟩
  · intro o ho Q sg c h
    obtain ⟨-, hnd, hne, -⟩ := (hops o ho).2.2 Q sg c h
    exact ⟨hnd, fun _ => List.length_pos_of_ne_nil hne⟩
  · intro hf o ho
    cases o with
    | kreg Q sg c =>
      obtain ⟨hm, hnd, hne, hsub⟩ := (hops _ ho).2.2 Q sg c rfl
      obtain ⟨hx, hy, hz⟩ := hw hf
      have := hm hf
      rcases hsub with h | h | h
      · have := (hnd.subperm h).length_le; omega
      · have := (hnd.subperm h).length_le; omega
      · have := (hnd.subperm h).length_le; omega
    | _ => trivial

/-- **thm:diag.** -/
theorem ptpKick_diag (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] :
    PTPKickDiagStmt qs := by
  intro Pt Pp f p lay tc φ X Y Z b hPt hP hfit hw hO ha ht hcar ops
  have hrun := ptpKick_run Pt Pp (f.config p tc) φ X Y Z hPt hP hO (fun q => RegEncoding.bit q b)
    (by show RegEncoding.bit tc b = false; exact ht)
  have hsup := p18_ptp_support_lowerK Pt Pp (f.config p tc) hPt hP φ X Y Z
  have hw' : f = .b2u → X.qubits.length < bigMstar ∧ Y.qubits.length < bigMstar ∧
      Z.qubits.length < bigMstar := fun hf => hw hf
  have hops : ∀ o ∈ ops, o.isChild = false ∧
      (∀ q ∈ o.qubits, q ∈ X.qubits ++ Y.qubits ++ Z.qubits ∨ q = tc) ∧
      ∀ (Q : List ℕ) (sg : Bool) (c : ℚ), o = KOp.kreg Q sg c →
        (f = .b2u → bigMstar ≤ Q.length) ∧ Q.Nodup ∧ Q ≠ [] ∧
          ((∀ q ∈ Q, q ∈ X.qubits) ∨ (∀ q ∈ Q, q ∈ Y.qubits) ∨ (∀ q ∈ Q, q ∈ Z.qubits)) := by
    intro o ho
    obtain ⟨h1, h2, h3⟩ := hsup o ho
    refine ⟨h1, fun q hq => ?_, fun Q sg c hc => ?_⟩
    · have := h2 q hq
      simp only [List.mem_append]
      rcases this with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · obtain ⟨hm, hr⟩ := h3 Q sg c hc
      exact ⟨fun hf => by subst hf; exact hm, hr⟩
  have hapart : ∀ q, (q ∈ X.qubits ++ Y.qubits ++ Z.qubits ∨ q = tc) →
      q ∉ lay.cat.qubits ∧ q ∉ lay.car.qubits := by
    intro q hq
    apply ha
    simpa [or_assoc] using hq
  obtain ⟨hg, hnk⟩ := p18_hyps_core3 qs f lay p tc ops b (X.qubits ++ Y.qubits ++ Z.qubits)
    X.qubits Y.qubits Z.qubits hfit hw' hapart hcar (by rw [hrun]) hops
  obtain ⟨α, hα, hd⟩ := Shor.AF16ra.sf_diagGeneric qs f p lay ops b hfit hg hnk
  refine ⟨α, hα, ?_⟩
  rw [hrun] at hd
  exact hd

/-! ## N13 (`thm:peak`), by hand (lane B) -/

end P18

namespace P18Peak

open Shor.AF Shor.AF.KickForm Shor.AF.KickLower Shor.QubitCount Shor.SF17 Shor.PTP.AF.PTPKick.P18

theorem move_mono (a : Bool) (B : Finset ℕ) {L L' : Finset ℕ} (h : L ⊆ L') : move a B L ⊆ move a B L' := by
  cases a
  · exact Finset.sdiff_subset_sdiff h le_rfl
  · exact Finset.union_subset_union h le_rfl

/-- **The walk is monotone in its live set**: a larger start ends larger and peaks no lower. -/
theorem walk_mono (anc : LowGate → ℕ) (g : LowGate) :
    ∀ (d : Bool) (L L' : Finset ℕ), L ⊆ L' → after g d L ⊆ after g d L' ∧ peak anc g d L ≤ peak anc g d L' := by
  induction g with
  | id => intro d L L' h; exact ⟨h, Finset.card_le_card h⟩
  | seq U V ihU ihV =>
    intro d L L' h
    cases d
    · obtain ⟨a1, p1⟩ := ihV false L L' h
      obtain ⟨a2, p2⟩ := ihU false _ _ a1
      exact ⟨a2, max_le_max p1 p2⟩
    · obtain ⟨a1, p1⟩ := ihU true L L' h
      obtain ⟨a2, p2⟩ := ihV true _ _ a1
      exact ⟨a2, max_le_max p1 p2⟩
  | adj U ih => intro d L L' h; exact ih (!d) L L' h
  | zeroExtend r n =>
    intro d L L' h
    exact ⟨move_mono d _ h, max_le_max (Finset.card_le_card h) (Finset.card_le_card (move_mono d _ h))⟩
  | signExtend r n =>
    intro d L L' h
    exact ⟨move_mono d _ h, max_le_max (Finset.card_le_card h) (Finset.card_le_card (move_mono d _ h))⟩
  | zeroDealloc r n =>
    intro d L L' h
    exact ⟨move_mono (!d) _ h, max_le_max (Finset.card_le_card h) (Finset.card_le_card (move_mono (!d) _ h))⟩
  | signDealloc r n =>
    intro d L L' h
    exact ⟨move_mono (!d) _ h, max_le_max (Finset.card_le_card h) (Finset.card_le_card (move_mono (!d) _ h))⟩
  | _ =>
    intro d L L' h
    exact ⟨Finset.union_subset_union h le_rfl,
      Nat.add_le_add_right (Finset.card_le_card (Finset.union_subset_union h le_rfl)) _⟩

/-- **thm:peak** (with `B2uWidths3OK`). The hypothesis `PPKickPeakStmt` is not needed. -/
theorem ptpKick_peak_hand : PTPKickPeakStmt := by
  intro _hPP Pt Pp f p lay φ X Y Z hPt hP hf hfit hB _hH hA
  have hr : f.realisation p lay = .gadget p lay := by
    cases f <;> first | rfl | exact absurd rfl hf
  rw [hr]
  have ht : (f.config p lay.t).t = lay.t := sf_cfg_t f p lay.t
  let L0 := regQubitSet X ∪ regQubitSet Y ∪ regQubitSet Z ∪ regQubitSet lay.cat
  let L1 := L0 ∪ {lay.t}
  have hw : 0 < lay.car.width := by
    obtain ⟨h4, _, h3⟩ := hfit
    cases f with
    | b2u => simp only at h3; omega
    | b3 => exact absurd rfl hf
    | b2r ms => simp only at h3; omega
  have hd : _root_.Disjoint (regQubitSet lay.car) L1 := by
    rw [Finset.disjoint_left]
    intro q hq hqL
    rw [mem_regQubitSet] at hq
    simp only [L1, L0, Finset.mem_union, mem_regQubitSet, Finset.mem_singleton] at hqL
    rcases hqL with (((h | h) | h) | h) | h
    · exact (hA q (Or.inl h)).2 hq
    · exact (hA q (Or.inr (Or.inl h))).2 hq
    · exact (hA q (Or.inr (Or.inr (Or.inl h)))).2 hq
    · exact (List.disjoint_left.mp hfit.2.1 h) hq
    · exact (hA q (Or.inr (Or.inr (Or.inr h)))).2 hq
  have hsup := p18_ptp_support_lowerK Pt Pp (f.config p lay.t) hPt hP φ X Y Z
  obtain ⟨hW, hdisj, hlay⟩ := hfit
  have hsite : 4 ≤ p.W ∧ p.W - 3 ≤ lay.cat.width ∧ p.W - 3 ≤ lay.car.width := by
    cases f with
    | b3 => exact absurd rfl hf
    | b2u =>
      have hs' : lay.cat.width = p.W - 3 ∧ p.W - 3 ≤ lay.car.width := hlay
      exact ⟨hW, by omega, hs'.2⟩
    | b2r k =>
      have hs' : lay.cat.width = p.W ∧ p.W - 2 ≤ lay.car.width := hlay
      exact ⟨hW, by omega, by omega⟩
  have hs : sf_OpsSupp p lay L1 (lowerK Pt Pp (f.config p lay.t) φ X Y Z) := by
    intro o ho
    obtain ⟨_hc, hq, hk⟩ := hsup o ho
    have hL : ∀ q ∈ o.qubits, q ∈ L1 := by
      intro q hq'
      have := hq q hq'
      rw [ht] at this
      simp only [L1, L0, Finset.mem_union, mem_regQubitSet, Finset.mem_singleton]
      tauto
    cases o with
    | cnot c t' => exact ⟨hL c (by simp [KOp.qubits]), hL t' (by simp [KOp.qubits])⟩
    | tof a b t' => exact ⟨hL a (by simp [KOp.qubits]), hL b (by simp [KOp.qubits]), hL t' (by simp [KOp.qubits])⟩
    | kick q θ =>
      have hq1 := hL q (by simp [KOp.qubits])
      have := sf_N2b_site p lay q θ hsite.1 hsite.2.1 hsite.2.2
      rw [sf_lowKick_gadget] at this
      show (sf_kickBody p lay q θ).usedQubits ⊆ _
      intro y hy
      have hy' := this (sf_inner_sub _ _ hy)
      simp only [L1, L0, Finset.mem_union, Finset.mem_singleton] at hq1 hy' ⊢
      rcases hy' with ((h | h) | h)
      · subst h; exact Or.inl hq1
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
    | kreg Q s c =>
      obtain ⟨hm, hnd, hne, hside⟩ := hk Q s c rfl
      have hQ : 0 < Q.length := List.length_pos_of_ne_nil hne
      cases f with
      | b3 => exact absurd rfl hf
      | b2u =>
        exfalso
        obtain ⟨hx, hy, hz⟩ := hB rfl
        have hm' : bigMstar ≤ Q.length := hm
        rcases hside with h | h | h
        · have := (hnd.subperm h).length_le; have : X.qubits.length < bigMstar := hx; omega
        · have := (hnd.subperm h).length_le; have : Y.qubits.length < bigMstar := hy; omega
        · have := (hnd.subperm h).length_le; have : Z.qubits.length < bigMstar := hz; omega
      | b2r k =>
        have hs' : lay.cat.width = p.W ∧ p.W - 2 ≤ lay.car.width := hlay
        have := sf_N2b_reg p lay Q s c hW hs'.1.ge hs'.2 hQ
        rw [sf_lowKreg_gadget] at this
        show (sf_kregBody p lay Q s c).usedQubits ⊆ _
        intro y hy
        have hy' := this (sf_inner_sub _ _ hy)
        simp only [L1, L0, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, mem_regQubitSet] at hy' ⊢
        rcases hy' with (h | h) | h
        · rcases hside with hU | hU | hU
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hU y h)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hU y h)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr (hU y h))))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr h
    | child θ X' Z' => trivial
    | cchild c θ X' Z' => trivial
  have h1 := (sf_opsLow_gadget_fwd Pp.negation p lay L1 _ hw hd hs).2.1
  have hmono := (walk_mono (scratchFor Pp.negation) (opsLow (.gadget p lay) (lowerK Pt Pp (f.config p lay.t) φ X Y Z))
    true L0 L1 Finset.subset_union_left).2
  have hc1 : L1.card ≤ L0.card + 1 := (Finset.card_union_le _ _).trans (by simp)
  have hc0 : L0.card ≤ X.width + Y.width + Z.width + lay.cat.width := by
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _).trans ?_
    simp only [card_regQubitSet]
    exact le_refl _
  show peak (scratchFor Pp.negation) (opsLow (.gadget p lay) (lowerK Pt Pp (f.config p lay.t) φ X Y Z)) true L0 ≤ _
  omega

end P18Peak


/-! ## Final exports (exact types) -/
-- `ptpKick_run`, `ptpKick_ket`, `ptpKick_diag` above are in `Shor.PTP.AF.PTPKick.P18`; re-exported at the
-- required namespace `Shor.PTP.AF.PTPKick`.
theorem ptpKick_run : PTPKickRunStmt := P18.ptpKick_run
theorem ptpKick_ket (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : PTPKickExactKetStmt qs :=
  P18.ptpKick_ket qs
theorem ptpKick_diag (qs : QSemantics) [RegEncoding qs.Basis] [LowerGateClass qs] : PTPKickDiagStmt qs :=
  P18.ptpKick_diag qs
/-- `thm:peak` (with `B2uWidths3OK`; by hand). -/
theorem ptpKick_peak : PTPKickPeakStmt := P18Peak.ptpKick_peak_hand
/-- `lem:nv`. -/
theorem ptpKick_nonvacuous :
    PolicySubmission.Policies.AfPtp2048.policy.check = true ∧
      PolicySubmission.Policies.AfPp2048.policy.policy.Admissible := sf18_nv

/-! ## The published instance meets `B2uWidths3OK` (n = 2048) -/

/-- The PTP board's operands at n = 2048 (`layout 2048`: `[0, n)`, `[n, 2n)`, `[2n, 3n)`) are below `bigMstar`. -/
theorem board2048_b2uWidths (f : AF.KickForm.Form) :
    B2uWidths3OK f (Reg.interval 0 2048) (Reg.interval 2048 2048) (Reg.interval 4096 2048) := fun _ => by
  simp only [Shor.SF17.sf_width_interval, AF.KickLower.bigMstar]; norm_num

end PTPKick
end AF
end PTP
end Shor
