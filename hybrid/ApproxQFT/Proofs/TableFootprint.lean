import ApproxQFT.Construction.TablePhase
import ForShor.ShorVerification.Implementation.Lowerer.Facts

namespace ArithmeticAQFT

open Shor Operations

private abbrev own (e : ExtReg) := e.ownedQubits.toFinset

private lemma active_owned (e : ExtReg) : e.active.qubits.toFinset ⊆ own e :=
  fun _ h => List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp h))

private lemma grow_owned (e : ExtReg) (n : ℕ) : (e.grow n).active.qubits.toFinset ⊆ own e := by
  simpa only [own, Gate.ExtReg.ownedQubits_grow] using active_owned (e.grow n)

/-- Signed children may subsequently activate their reserves. Ordinary primitives must
lie in the enclosing set according to the resource model's actual wire fold. -/
private def Scoped (S : Finset ℕ) : Gate → Prop
  | .id => True
  | .seq u v => Scoped S u ∧ Scoped S v
  | .SignedPhaseProd _ x z => own x ⊆ S ∧ own z ⊆ S
  | .ShiftL e _ | .ShiftR e _ | .Negate e | .signDealloc e _ => e.active.qubits.toFinset ⊆ S
  | .AddScaled a b _ _ => a.active.qubits.toFinset ∪ b.active.qubits.toFinset ⊆ S
  | .zeroExtend e n | .signExtend e n => (e.grow n).active.qubits.toFinset ⊆ S
  | .zeroDealloc .. => True
  | _ => False

private abbrev Slots {k : ℕ} (S : Finset ℕ) (st : LayoutState k) :=
  ∀ i, own (st.xslot i) ⊆ S ∧ own (st.zslot i) ⊆ S

private theorem chunks_scoped {S : Finset ℕ} {k : ℕ} (i : Fin k) (src dst : ExtReg)
    (h : own src ⊆ S) :
    Scoped S (allocChunkGate i src dst) ∧ Scoped S (deallocChunkGate i src dst) := by
  by_cases hzero : extraDelta src dst = 0
  · simp [allocChunkGate, deallocChunkGate, hzero, Scoped]
  by_cases htop : isTopChunk i
  · exact (by simpa [allocChunkGate, deallocChunkGate, hzero, htop, Scoped] using
      And.intro ((grow_owned src (extraDelta src dst)).trans h) ((active_owned src).trans h))
  · simpa [allocChunkGate, deallocChunkGate, hzero, htop, Scoped] using (grow_owned src (extraDelta src dst)).trans h

private theorem prefixes_scoped {S : Finset ℕ} {k : ℕ} (src dst : LayoutState k)
    (hs : Slots S src) (j : ℕ) (hj : j ≤ k) :
    Scoped S (compileSignedAllocationsAux src dst j hj) ∧
      Scoped S (compileSignedDeallocationsAux src dst j hj) := by
  induction j with
  | zero => exact ⟨True.intro, True.intro⟩
  | succ j ih =>
    let i : Fin k := ⟨j, hj⟩
    have prev := ih (Nat.le_of_succ_le hj)
    have hx := chunks_scoped i (src.xslot i) (dst.xslot i) (hs i).1
    have hz := chunks_scoped i (src.zslot i) (dst.zslot i) (hs i).2
    simp only [compileSignedAllocationsAux, compileSignedDeallocationsAux, Scoped]
    exact ⟨⟨prev.1, hx.1, hz.1⟩, hz.2, hx.2, prev.2⟩

private theorem ops_scoped {S : Finset ℕ} {k : ℕ} (hk : 1 < k) (phi : Angle)
    (coeff : Fin (q k) → ℚ) (st : LayoutState k) (hs : Slots S st) (ops : List (AnnotatedOp k)) :
    Scoped S (compileAnnotatedOpsToSignedGateAux k hk phi coeff st ops) := by
  have ax (i : Fin k) := (active_owned (st.xslot i)).trans (hs i).1
  have az (i : Fin k) := (active_owned (st.zslot i)).trans (hs i).2
  induction ops with
  | nil => trivial
  | cons op ops ih =>
    obtain ⟨op, term⟩ := op
    cases op with
    | shiftL i _ | shiftR i _ | negate i => exact ⟨ax i, az i, ih⟩
    | addScaled dst src _ _ =>
      exact ⟨Finset.union_subset (ax dst) (ax src), Finset.union_subset (az dst) (az src), ih⟩
    | phaseProduct i => cases term with
                        | none => exact ih
                        | some l => exact ⟨hs i, ih⟩

private theorem level_scoped {S : Finset ℕ} {x z : ExtReg} {k : ℕ}
    (R : WidthRule) (hk : 1 < k) (phi : Angle) (layout : Gate.PhaseProductLayout x z k)
    (hv : layout.Valid) (hx : own x ⊆ S) (hz : own z ⊆ S)
    (coeff : Fin (q k) → ℚ) (ops : List (valid_ops k)) :
    Scoped S (compileOpsToSignedGateBy R k hk phi x z layout coeff ops) := by
  let src := initSignedLayoutState layout
  let dst := targetSignedLayoutState src (neededWidthsBy R x z ops)
  have hs : Slots S src := by
    intro i
    exact ⟨fun _ h => hx (List.mem_toFinset.mpr (PhaseSplitLayout.child_owned_subset_parent
      hv.xSplit i (List.mem_toFinset.mp h))), fun _ h => hz (List.mem_toFinset.mpr
      (PhaseSplitLayout.child_owned_subset_parent hv.zSplit i (List.mem_toFinset.mp h)))⟩
  have hd : Slots S dst := by
    intro i
    simpa only [dst, targetSignedLayoutState, growExtRegTo, own, Gate.ExtReg.ownedQubits_grow]
      using hs i
  have hp := prefixes_scoped src dst hs k le_rfl
  exact ⟨hp.1, ops_scoped hk phi coeff dst hd _, hp.2⟩

private lemma sequence_owned (S : Finset ℕ) (gs : List LowGate)
    (h : ∀ g ∈ gs, g.usedQubits ⊆ S) : (LowGate.sequence gs).usedQubits ⊆ S := by
  induction gs with
  | nil => exact Finset.empty_subset _
  | cons g gs ih =>
    exact Finset.union_subset (h g (List.mem_cons_self ..))
      (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

private theorem naive_owned {S : Finset ℕ} (phi : Angle) (x z : ExtReg)
    (hx : own x ⊆ S) (hz : own z ⊆ S) : (LowGate.Naive_SignedPhaseProd phi x z).usedQubits ⊆ S := by
  apply sequence_owned
  intro g hg
  simp only [LowGate.naiveSignedPhaseGates, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨xt, hxt, zt, hzt, rfl⟩ := hg
  have ax := hx (active_owned x (List.mem_toFinset.mpr (LowerGateClass.signedTerms_fst_mem hxt)))
  have az := hz (active_owned z (List.mem_toFinset.mpr (LowerGateClass.signedTerms_fst_mem hzt)))
  unfold LowGate.CPhase
  split <;> simp [LowGate.usedQubits, Finset.insert_subset_iff, ax, az]

-- The last alternative of the fallthrough closes plan constructors whose `Valid` is `False` (the ancilla-free `CNOT`, `Toffoli`, `signedBy`, `cSignedBy`; it keeps
-- the proof independent of the constructor list), so the unused- and unreachable-tactic lints are off for this
-- proof only.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem plan_scoped {P : ShorLoweringPolicy} {n : ℕ} {g : Gate}
    (p : PhaseLoweringPlan P n g) (hv : p.Valid) (S : Finset ℕ) (h : Scoped S g) :
    (lowerGateRec p).usedQubits ⊆ S := by
  induction p with
  | id => exact Finset.empty_subset _
  | seq u v iu iv => exact Finset.union_subset (iu hv.1 h.1) (iv hv.2 h.2)
  | signedBase phi x z =>
    exact naive_owned phi x z h.1 h.2
  | signedStep phi x z T layout child ih =>
    exact ih hv.2 (level_scoped _ _ _ layout hv.1.2.2.1 h.1 h.2 _ _)
  | cSignedBase | cSignedStep => exact False.elim h
  | zeroDealloc => exact Finset.empty_subset _
  | _ => first | exact h | exact False.elim h | exact False.elim hv

/-- The complete lowerer recursion, including signed arithmetic and all extension gates,
stays within its two owned registers. -/
theorem lowerSignedPhaseProd_owned (L : PhaseProductLowerer) (F : PhaseProductLowerer.Facts L)
    (phi : Angle) (x z : ExtReg) (h : L.WorkspaceOK x z) :
    (L.lowerSignedPhaseProd phi x z).usedQubits ⊆ x.ownedQubits.toFinset ∪ z.ownedQubits.toFinset := by
  intro p hp
  rcases F.footprint.used phi x z h p hp with h | h <;> simp [h]

variable {L : PhaseProductLowerer} {t : ℕ} {r X Z : Reg}

/-- The retained macro omits discarded operand wires, even inside recursive signed calls. -/
theorem tableMiddle_used (F : PhaseProductLowerer.Facts L) (h : TableWorkspaceOK L t r X Z) (hn : 2 ≤ regSize r) :
    (tableMiddle h hn).usedQubits ⊆
      ((highReg (leftReg r) t).qubits ++ X.qubits).toFinset ∪
      ((highReg (rightReg r) t).qubits ++ Z.qubits).toFinset := by
  let ws := tableWorkspace h hn
  have signed := lowerSignedPhaseProd_owned L F (tableAngle r t) _ _ (tableWorkspace_static h hn)
  simp only [Gate.ExtReg.ownedQubits_grow] at signed
  exact Finset.union_subset ((grow_owned ws.xExt 1).trans Finset.subset_union_left)
    (Finset.union_subset ((grow_owned ws.zExt 1).trans Finset.subset_union_right)
      (Finset.union_subset signed (Finset.union_subset (Finset.empty_subset _) (Finset.empty_subset _))))

theorem tableMiddle_owned (F : PhaseProductLowerer.Facts L) (h : TableWorkspaceOK L t r X Z) (hn : 2 ≤ regSize r) :
    (tableMiddle h hn).usedQubits ⊆ r.qubits.toFinset ∪ (X.qubits ++ Z.qubits).toFinset := by
  intro q hq
  have hm := tableMiddle_used F h hn hq
  simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset] at hm ⊢
  rcases hm with (ha | hx) | (ha | hz)
  · exact Or.inl (List.mem_of_mem_take (List.mem_of_mem_drop ha))
  · exact Or.inr (Or.inl hx)
  · exact Or.inl (List.mem_of_mem_drop (List.mem_of_mem_drop ha))
  · exact Or.inr (Or.inr hz)

def tablePhaseProvider (hP : L.policy.Admissible) (F : PhaseProductLowerer.Facts L) (h : TableWorkspaceOK L t r X Z) (hn : 2 ≤ regSize r) :
    RetainedPhaseProvider r t (X.qubits ++ Z.qubits) where
  circuit := tableMiddle h hn
  owned := tableMiddle_owned F h hn
  exact_on_clean := eval_tableMiddle_ket hP h hn

end ArithmeticAQFT
