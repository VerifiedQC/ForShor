import ForShor.ShorVerification.Implementation.AF.MixedTree
import ForShor.ShorVerification.Implementation.AF.Proofs.Tree
import ForShor.ShorVerification.Implementation.AF.Proofs.Lowerer
import ForShor.ShorVerification.Implementation.AF.Proofs.Node
import ForShor.ShorVerification.Implementation.Lowerer.AFTreeClosed
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreeCPeak
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowFootprintTree
import ForShor.ShorVerification.Implementation.AF.Proofs.Census

/-!
# Mixed grow/shave trees: proofs (package P-AF10, M7)

Promoted 2026-12-10 from `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF10/run1` (`lean/Final.lean`; check-final 7/7,
sf-judge 7/7 faithful, reference judges (sonnet + opus) 7/7 faithful). Run declarations verbatim; the run's root-level
declarations (`sf_*`) are wrapped in `namespace AFP10` (opened after each block), its `Shor`, `Shor.AF`, `Shor.Tree`
blocks are unchanged (all `sf_*` names, none colliding). The last section adds the reference names of
`build_scope/packages/P-AF10/_judge/Reference.lean` in `Shor.AF`.
-/


namespace AFP10
open Shor


/-! ## node file B_n3_n4 -/



/-! ## N4. Zero-width operands need nothing -/

theorem sf_n4_aux (R : WidthRule) {k : ℕ} (hk : 1 ≤ k) (ops : Prog k) (x z : ExtReg)
    (h0 : phaseLimbWidth x z k = 0) :
    x.width + 1 ≤ nextSignedWidthBy R x z ops ∧ z.width + 1 ≤ nextSignedWidthBy R x z ops := by
  let i : Fin k := ⟨k - 1, by omega⟩
  have hi : isTopChunk i := by show k - 1 + 1 = k; omega
  obtain ⟨hx, hz⟩ := neededWidthsBy_ge_init R x z ops i
  obtain ⟨hcx, hcz⟩ := commonNeededWidth_gt (neededWidthsBy R x z ops) i
  simp only [initWidthState, h0, phaseSplitLogicalWidth, ite_eq_left hi, Nat.mul_zero, Nat.sub_zero] at hx hz
  unfold nextSignedWidthBy
  omega

theorem sf_n4_nextWidth_zero (R : WidthRule) {k : ℕ} (hk : 1 ≤ k) (ops : Prog k) (w : ℕ) :
    w + 1 ≤ RecursivePhaseWorkspace.nextWidthBy R ops 0 w ∧ w + 1 ≤ RecursivePhaseWorkspace.nextWidthBy R ops w 0 := by
  have hw : ∀ a b : ℕ, (ExtReg.ofReg (Reg.interval a b)).width = b := by
    intro a b
    simp [ExtReg.width, ExtReg.ofReg, Reg.interval, regSize, Reg.width]
  constructor
  · have h := sf_n4_aux R hk ops (ExtReg.ofReg (Reg.interval 0 0)) (ExtReg.ofReg (Reg.interval 0 w))
      (by simp [phaseLimbWidth, hw])
    rw [hw, hw] at h
    exact h.2
  · have h := sf_n4_aux R hk ops (ExtReg.ofReg (Reg.interval 0 w)) (ExtReg.ofReg (Reg.interval w 0))
      (by simp [phaseLimbWidth, hw])
    rw [hw, hw] at h
    exact h.1

theorem sf_n4_peak_zero (P : ShorLoweringPolicy) (t : AF.MixedTree) (w : ℕ) :
    AF.mixedPeakNeed P t 0 w = 0 ∧ AF.mixedPeakNeed P t w 0 = 0 := by
  have hsh : ∀ T : ToomCookTable, AF.shaveable T 0 w = false ∧ AF.shaveable T w 0 = false := by
    intro T
    constructor <;> simp [AF.shaveable]
  cases t with
  | leaf => exact ⟨rfl, rfl⟩
  | bands m =>
    cases m with
    | shave => exact ⟨rfl, rfl⟩
    | grow =>
      have key : ∀ a b : ℕ, (a = 0 ∧ b = w ∨ a = w ∧ b = 0) → QubitCount.Rec.peakReserve P a b = 0 := by
        intro a b hab
        have hm : max a b = w := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        unfold QubitCount.Rec.peakReserve
        rw [hm]
        rcases hc : P.choose w with _ | T
        · rfl
        · simp only
          rw [dite_eq_right]
          have := sf_n4_nextWidth_zero P.widthRule (k := T.k) (by have := T.hk; omega) T.ops w
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · omega
      exact ⟨key 0 w (Or.inl ⟨rfl, rfl⟩), key w 0 (Or.inr ⟨rfl, rfl⟩)⟩
  | node m band arity ch =>
    cases m with
    | grow =>
      have key : ∀ a b : ℕ, (a = 0 ∧ b = w ∨ a = w ∧ b = 0) →
          AF.mixedPeakNeed P (.node .grow band arity ch) a b = 0 := by
        intro a b hab
        have hm : max a b = w := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        unfold AF.mixedPeakNeed
        rcases hc : P.tableAt band with _ | T
        · rfl
        · simp only
          rw [dite_eq_right]
          have := sf_n4_nextWidth_zero P.widthRule (k := T.k) (by have := T.hk; omega) T.ops w
          rintro ⟨_, h⟩
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · omega
      exact ⟨key 0 w (Or.inl ⟨rfl, rfl⟩), key w 0 (Or.inr ⟨rfl, rfl⟩)⟩
    | shave =>
      constructor <;>
      · unfold AF.mixedPeakNeed
        rcases hc : P.tableAt band with _ | T
        · rfl
        · simp only
          rw [ite_eq_right]
          simp [(hsh T).1, (hsh T).2]

/-! ## N3. Child widths of a shaved node -/

end AFP10
open AFP10
namespace Shor.AF

/-- Primitive ops: everything except the child calls. -/
def sf_Prim : Op → Prop
  | .child .. => False
  | .cchild .. => False
  | _ => True

/-- The call op of a child call. -/
def sf_callOp (ctrl : Option ℕ) (l : ℕ) (a : Angle) (X Z : Reg) : Op :=
  match ctrl with
  | none => .child l a X Z
  | some c => .cchild l c a X Z

theorem sf_majHalf_prim (A B : List ℕ) (cin : ℕ) : ∀ o ∈ majHalf A B cin, sf_Prim o := by
  intro o ho
  simp only [majHalf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ho
  obtain ⟨i, _, h | h | h⟩ := ho <;> subst h <;> trivial

theorem sf_umaHalf_prim (A B : List ℕ) (cin : ℕ) : ∀ o ∈ umaHalf A B cin, sf_Prim o := by
  intro o ho
  simp only [umaHalf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ho
  obtain ⟨i, _, h | h | h⟩ := ho <;> subst h <;> trivial

theorem sf_addNoCarry_prim (A B : List ℕ) (cin : ℕ) : ∀ o ∈ addNoCarry A B cin, sf_Prim o := by
  intro o ho
  simp only [addNoCarry, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with (h | h | h) | h
  · exact sf_majHalf_prim _ _ _ o h
  · subst h; trivial
  · subst h; trivial
  · exact sf_umaHalf_prim _ _ _ o h

theorem sf_tapBlock_prim (ctrl : Option ℕ) (b : ℕ) (lst : List (ℕ × Angle)) :
    ∀ o ∈ tapBlock ctrl b lst, sf_Prim o := by
  intro o ho
  cases ctrl <;> simp only [tapBlock, List.mem_map] at ho <;> obtain ⟨_, _, rfl⟩ := ho <;> trivial

theorem sf_tapsAgainst_prim (ctrl : Option ℕ) (a : Angle) (P : List (ℕ × ℤ)) (b : ℕ) (γ : ℤ) :
    ∀ o ∈ tapsAgainst ctrl a P b γ, sf_Prim o :=
  sf_tapBlock_prim _ _ _

theorem sf_compOps_prim (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    ∀ o ∈ compOps ctrl a X Z sx sz, sf_Prim o := by
  intro o ho
  unfold compOps at ho
  split_ifs at ho
  · rcases List.mem_append.1 ho with h | h <;> exact sf_tapBlock_prim _ _ _ o h
  · exact sf_tapBlock_prim _ _ _ o ho
  · exact sf_tapBlock_prim _ _ _ o ho
  · simp at ho

theorem sf_retOps_prim (sp : SidePlan) : ∀ o ∈ retOps sp, sf_Prim o := by
  intro o ho
  simp only [retOps, List.mem_flatMap] at ho
  obtain ⟨ad, _, h⟩ := ho
  split_ifs at h
  · exact sf_addNoCarry_prim _ _ _ o (List.mem_reverse.1 h)
  · exact sf_addNoCarry_prim _ _ _ o h

theorem sf_departWith_prim (sp : SidePlan) (onBit : ℕ → ℤ → List Op)
    (h : ∀ b γ, ∀ o ∈ onBit b γ, sf_Prim o) : ∀ o ∈ departWith id sp onBit, sf_Prim o := by
  intro o ho
  simp only [departWith, List.mem_append, List.mem_flatMap] at ho
  rcases ho with ⟨e, _, h1⟩ | ⟨ad, _, h1⟩
  · exact h _ _ o h1
  · split_ifs at h1 <;> simp only [List.mem_append, List.map_id, List.mem_reverse] at h1
    · rcases h1 with (h1 | h1) | h1
      · exact sf_majHalf_prim _ _ _ o h1
      · exact h _ _ o h1
      · exact sf_umaHalf_prim _ _ _ o h1
    · rcases h1 with (h1 | h1) | h1
      · exact sf_umaHalf_prim _ _ _ o h1
      · exact h _ _ o h1
      · exact sf_majHalf_prim _ _ _ o h1

theorem sf_callChild_prim (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    ∀ o ∈ callChild l ctrl a X Z sx sz, sf_Prim o ∨ (X.width ≠ 0 ∧ Z.width ≠ 0 ∧ o = sf_callOp ctrl l a X Z) := by
  intro o ho
  unfold callChild at ho
  split_ifs at ho with h
  · simp at ho
  · push Not at h
    rcases List.mem_append.1 ho with h1 | h1
    · exact Or.inl (sf_compOps_prim _ _ _ _ _ _ o h1)
    · simp only [List.mem_singleton] at h1
      exact Or.inr ⟨h.1, h.2, h1⟩

theorem sf_callChild_mem (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool)
    (hX : X.width ≠ 0) (hZ : Z.width ≠ 0) : sf_callOp ctrl l a X Z ∈ callChild l ctrl a X Z sx sz := by
  unfold callChild
  rw [ite_eq_right (by tauto)]
  apply List.mem_append_right
  cases ctrl <;> simp [sf_callOp]

end Shor.AF

namespace Shor.AF

open Shor.AF5 Rec in
theorem sf_n3_point (T : ToomCookTable) (ctrl : Option ℕ) (a : Angle) (x z : Reg) (l : ℕ)
    (hW1 : 1 ≤ min (x.width / T.k) (z.width / T.k))
    (hx : min (x.width / T.k) (z.width / T.k) * T.k ≤ x.width)
    (hz : min (x.width / T.k) (z.width / T.k) * T.k ≤ z.width) :
    ∃ (a' : Angle) (X Z : Reg),
      shaveChildWidth T x.width z.width l = (X.width, Z.width) ∧
      (X.width ≠ 0 → Z.width ≠ 0 → sf_callOp ctrl l a' X Z ∈
        evalPP l ctrl a
          (.row (row T.k (T.pts.getD l (.int 0))) (limbs x T.k (min (x.width / T.k) (z.width / T.k)))
            (limbFlags T.k true))
          (.row (row T.k (T.pts.getD l (.int 0))) (limbs z T.k (min (x.width / T.k) (z.width / T.k)))
            (limbFlags T.k true))) ∧
      (∀ o ∈ evalPP l ctrl a
          (.row (row T.k (T.pts.getD l (.int 0))) (limbs x T.k (min (x.width / T.k) (z.width / T.k)))
            (limbFlags T.k true))
          (.row (row T.k (T.pts.getD l (.int 0))) (limbs z T.k (min (x.width / T.k) (z.width / T.k)))
            (limbFlags T.k true)), sf_Prim o ∨ o = sf_callOp ctrl l a' X Z) := by
  generalize hW : min (x.width / T.k) (z.width / T.k) = W at hW1 hx hz
  generalize hr : row T.k (T.pts.getD l (.int 0)) = r
  have hrl : r.length = T.k := by rw [← hr]; exact row_length_pE _ _
  have hscw : shaveChildWidth T x.width z.width l =
      match support r with
      | [j] =>
        if (r.getD j 0).natAbs = 1 then
          ((limbWidths x.width T.k W).getD j 0, (limbWidths z.width T.k W).getD j 0)
        else match planRow r (limbFlags T.k true) with
          | some rp => ((limbWidths x.width T.k W).getD rp.d 0 - 1, (limbWidths z.width T.k W).getD rp.d 0 - 1)
          | none => (0, 0)
      | _ =>
        match planRow r (limbFlags T.k true) with
          | some rp => ((limbWidths x.width T.k W).getD rp.d 0 - 1, (limbWidths z.width T.k W).getD rp.d 0 - 1)
          | none => (0, 0) := by
    subst hW hr
    rfl
  by_cases hA : ∃ j, support r = [j] ∧ (r.getD j 0).natAbs = 1
  · obtain ⟨j, hs, h1⟩ := hA
    obtain ⟨a', ha'⟩ := evalPP_A_pE l ctrl a r (limbs x T.k W) (limbs z T.k W) (limbFlags T.k true) j hs h1
    have hj : j < T.k := by
      have := (mem_support_pE (r := r) (j := j) (by rw [hs]; simp)).1
      omega
    refine ⟨a', (limbs x T.k W).getD j Reg.empty, (limbs z T.k W).getD j Reg.empty, ?_, ?_, ?_⟩
    · rw [hscw, hs]
      simp only [ite_eq_left h1]
      rw [limb_width_pE x T.k W hx j hj, limb_width_pE z T.k W hz j hj]
    · intro hX hZ
      rw [ha']
      exact sf_callChild_mem _ _ _ _ _ _ _ hX hZ
    · intro o ho
      rw [ha'] at ho
      rcases sf_callChild_prim _ _ _ _ _ _ _ o ho with h | ⟨_, _, h⟩
      · exact Or.inl h
      · exact Or.inr h
  · have hB : ∀ j, support r = [j] → (r.getD j 0).natAbs ≠ 1 := fun j hs h1 => hA ⟨j, hs, h1⟩
    have hscw' : shaveChildWidth T x.width z.width l =
        match planRow r (limbFlags T.k true) with
        | some rp => ((limbWidths x.width T.k W).getD rp.d 0 - 1, (limbWidths z.width T.k W).getD rp.d 0 - 1)
        | none => (0, 0) := by
      rw [hscw]
      rcases hs : support r with _ | ⟨j, _ | ⟨j', js⟩⟩
      · rfl
      · have := hB j hs
        simp only [ite_eq_right this]
      · rfl
    cases hp : planRow r (limbFlags T.k true) with
    | none =>
      rw [hp] at hscw'
      refine ⟨0, Reg.empty, Reg.empty, ?_, ?_, ?_⟩
      · rw [hscw']; simp [Reg.empty, Reg.width]
      · intro hX; exact absurd (by simp [Reg.empty, Reg.width]) hX
      · intro o ho
        rw [evalPP_none_pE l ctrl a r _ _ _ hB hp] at ho
        simp at ho
    | some rp =>
      rw [hp] at hscw'
      obtain ⟨a1, a2, he⟩ := evalPP_some_pE l ctrl a r (limbs x T.k W) (limbs z T.k W)
        (limbFlags T.k true) hB rp hp
      obtain ⟨hd, ht⟩ := planRow_some_pE hp
      have hdk : rp.d < T.k := by
        have := (mem_support_pE hd).1
        omega
      have hxR := sidePlan_R x T.k W hW1 hx (limbFlags T.k true) rp hdk
      have hzR := sidePlan_R z T.k W hW1 hz (limbFlags T.k true) rp hdk
      refine ⟨a2, (sidePlan (limbs x T.k W) (limbFlags T.k true) rp).R,
        (sidePlan (limbs z T.k W) (limbFlags T.k true) rp).R, ?_, ?_, ?_⟩
      · rw [hscw', hxR.1, hzR.1]
      · intro hX hZ
        rw [he]
        have := sf_callChild_mem l ctrl a2 _ _ false false hX hZ
        simp only [List.mem_append]
        tauto
      · intro o ho
        rw [he] at ho
        simp only [List.mem_append] at ho
        rcases ho with h | (h | h | h) | h
        · exact Or.inl (sf_departWith_prim _ _ (fun _ _ => sf_tapsAgainst_prim _ _ _ _ _) o h)
        · exact Or.inl (sf_departWith_prim _ _ (fun _ _ => sf_tapsAgainst_prim _ _ _ _ _) o h)
        · rcases sf_callChild_prim _ _ _ _ _ _ _ o h with h | ⟨_, _, h⟩
          · exact Or.inl h
          · exact Or.inr h
        · exact Or.inl (sf_retOps_prim _ o h)
        · exact Or.inl (sf_retOps_prim _ o h)

end Shor.AF

namespace Shor.AF

theorem sf_nodeOps_char (T : ToomCookTable) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg)
    (hsh : Shaveable T x.width z.width) :
    (∀ o ∈ nodeOps T.k T.pts (weight T x z) ctrl phi x.active z.active (phaseLimbWidth x z T.k),
      sf_Prim o ∨ ∃ l < q T.k, ∃ (a' : Angle) (X Z : Reg), o = sf_callOp ctrl l a' X Z ∧
        shaveChildWidth T x.width z.width l = (X.width, Z.width)) ∧
    (∀ l < q T.k, ∃ (a' : Angle) (X Z : Reg),
      shaveChildWidth T x.width z.width l = (X.width, Z.width) ∧
      (X.width ≠ 0 → Z.width ≠ 0 → sf_callOp ctrl l a' X Z ∈
        nodeOps T.k T.pts (weight T x z) ctrl phi x.active z.active (phaseLimbWidth x z T.k))) := by
  obtain ⟨_, h1, h2, h3⟩ := AFP3.shaveable_hyp T x z hsh
  have hW : phaseLimbWidth x z T.k = min (x.active.width / T.k) (z.active.width / T.k) := rfl
  have hxw : x.active.width = x.width := rfl
  have hzw : z.active.width = z.width := rfl
  rw [hW] at h1 h2 h3 ⊢
  have hx : min (x.active.width / T.k) (z.active.width / T.k) * T.k ≤ x.active.width := by
    rw [Nat.mul_comm]; exact h2
  have hz : min (x.active.width / T.k) (z.active.width / T.k) * T.k ≤ z.active.width := by
    rw [Nat.mul_comm]; exact h3
  have pt := fun (a : Angle) (l : ℕ) => sf_n3_point T ctrl a x.active z.active l h1 hx hz
  rw [hxw, hzw] at pt
  constructor
  · intro o ho
    unfold nodeOps at ho
    simp only [List.mem_flatMap, List.mem_range] at ho
    obtain ⟨l, hl, ho⟩ := ho
    obtain ⟨a', X, Z, hs, -, hprim⟩ := pt (phi * weight T x z l) l
    rw [T.hpts] at hl
    rcases hprim o ho with h | h
    · exact Or.inl h
    · exact Or.inr ⟨l, hl, a', X, Z, h, hs⟩
  · intro l hl
    obtain ⟨a', X, Z, hs, hmem, -⟩ := pt (phi * weight T x z l) l
    refine ⟨a', X, Z, hs, fun hX hZ => ?_⟩
    unfold nodeOps
    simp only [List.mem_flatMap, List.mem_range]
    exact ⟨l, by rw [T.hpts]; exact hl, hmem hX hZ⟩

end Shor.AF

namespace AFP10
open Shor
theorem sf_n3i_child (T : ToomCookTable) (phi : Angle) (x z : ExtReg)
    (hsh : AF.Shaveable T x.width z.width) (l : ℕ) (θ : Angle) (X Z : Reg)
    (h : AF.Op.child l θ X Z ∈ AF.bodyOps T phi x z) :
    l < q T.k ∧ AF.shaveChildWidth T x.width z.width l = (X.width, Z.width) := by
  obtain ⟨h1, -⟩ := AF.sf_nodeOps_char T none phi x z hsh
  rcases h1 _ h with h' | ⟨l', hl', a', X', Z', he, hs⟩
  · exact absurd h' (by simp [AF.sf_Prim])
  · simp only [AF.sf_callOp, AF.Op.child.injEq] at he
    obtain ⟨rfl, -, rfl, rfl⟩ := he
    exact ⟨hl', hs⟩

theorem sf_n3i_cchild (T : ToomCookTable) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (hsh : AF.Shaveable T x.width z.width) (l c : ℕ) (θ : Angle) (X Z : Reg)
    (h : AF.Op.cchild l c θ X Z ∈ AF.cBodyOps T ctrl phi x z) :
    l < q T.k ∧ AF.shaveChildWidth T x.width z.width l = (X.width, Z.width) := by
  obtain ⟨h1, -⟩ := AF.sf_nodeOps_char T (some ctrl) phi x z hsh
  rcases h1 _ h with h' | ⟨l', hl', a', X', Z', he, hs⟩
  · exact absurd h' (by simp [AF.sf_Prim])
  · simp only [AF.sf_callOp, AF.Op.cchild.injEq] at he
    obtain ⟨rfl, -, -, rfl, rfl⟩ := he
    exact ⟨hl', hs⟩

/-- (iii) a body has no `cchild`. -/
theorem sf_n3iii_bodyOps (T : ToomCookTable) (phi : Angle) (x z : ExtReg)
    (hsh : AF.Shaveable T x.width z.width) (l c : ℕ) (θ : Angle) (X Z : Reg) :
    AF.Op.cchild l c θ X Z ∉ AF.bodyOps T phi x z := by
  intro h
  obtain ⟨h1, -⟩ := AF.sf_nodeOps_char T none phi x z hsh
  rcases h1 _ h with h' | ⟨l', hl', a', X', Z', he, hs⟩
  · exact absurd h' (by simp [AF.sf_Prim])
  · simp [AF.sf_callOp] at he

/-- (iii) a controlled body has no `child`. -/
theorem sf_n3iii_cBodyOps (T : ToomCookTable) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (hsh : AF.Shaveable T x.width z.width) (l : ℕ) (θ : Angle) (X Z : Reg) :
    AF.Op.child l θ X Z ∉ AF.cBodyOps T ctrl phi x z := by
  intro h
  obtain ⟨h1, -⟩ := AF.sf_nodeOps_char T (some ctrl) phi x z hsh
  rcases h1 _ h with h' | ⟨l', hl', a', X', Z', he, hs⟩
  · exact absurd h' (by simp [AF.sf_Prim])
  · simp [AF.sf_callOp] at he

/-- Every point is called with the `shaveChildWidth` widths or has a zero width component. -/
theorem sf_n3ii_uncalled (T : ToomCookTable) (phi : Angle) (x z : ExtReg)
    (hsh : AF.Shaveable T x.width z.width) :
    ∀ l < q T.k, (∃ θ X Z, AF.Op.child l θ X Z ∈ AF.bodyOps T phi x z) ∨
      (AF.shaveChildWidth T x.width z.width l).1 = 0 ∨ (AF.shaveChildWidth T x.width z.width l).2 = 0 := by
  intro l hl
  obtain ⟨-, h2⟩ := AF.sf_nodeOps_char T none phi x z hsh
  obtain ⟨a', X, Z, hs, hmem⟩ := h2 l hl
  by_cases hX : X.width = 0
  · right; left; rw [hs]; exact hX
  by_cases hZ : Z.width = 0
  · right; right; rw [hs]; exact hZ
  exact Or.inl ⟨a', X, Z, hmem hX hZ⟩

theorem sf_n3ii_ucalled (T : ToomCookTable) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (hsh : AF.Shaveable T x.width z.width) :
    ∀ l < q T.k, (∃ c θ X Z, AF.Op.cchild l c θ X Z ∈ AF.cBodyOps T ctrl phi x z) ∨
      (AF.shaveChildWidth T x.width z.width l).1 = 0 ∨ (AF.shaveChildWidth T x.width z.width l).2 = 0 := by
  intro l hl
  obtain ⟨-, h2⟩ := AF.sf_nodeOps_char T (some ctrl) phi x z hsh
  obtain ⟨a', X, Z, hs, hmem⟩ := h2 l hl
  by_cases hX : X.width = 0
  · right; left; rw [hs]; exact hX
  by_cases hZ : Z.width = 0
  · right; right; rw [hs]; exact hZ
  exact Or.inl ⟨ctrl, a', X, Z, hmem hX hZ⟩


/-! ## node file A_n1_n2_n5 -/


/-! Node file A: N1, N2, N5 (P-AF10 run1) -/

theorem sf_n1_grow (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (phi : Angle) (x z : ExtReg) (n : ℕ) :
    AF.mixedSignedPlanOf P (.node .grow band arity ch) phi x z n =
      Tree.nodePlan P phi x z n arity (fun l w => AF.mixedReserveNeed P (ch l) w w)
        (fun l theta x' z' n' => AF.mixedSignedPlanOf P (ch l) theta x' z' n') (P.tableAt band) := by
  rw [AF.mixedSignedPlanOf]

theorem sf_n1_cgrow (P : ShorLoweringPolicy) (ctrl band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (phi : Angle) (x z : ExtReg) (n : ℕ) :
    AF.mixedCSignedPlanOf P ctrl (.node .grow band arity ch) phi x z n =
      Tree.cNodePlan P ctrl phi x z n arity (fun l w => AF.mixedReserveNeed P (ch l) w w)
        (fun l theta x' z' n' => AF.mixedCSignedPlanOf P ctrl (ch l) theta x' z' n') (P.tableAt band) := by
  rw [AF.mixedCSignedPlanOf]

theorem sf_n1_shave_none (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (phi : Angle) (x z : ExtReg) (n : ℕ) (h : P.tableAt band = none) :
    AF.mixedSignedPlanOf P (.node .shave band arity ch) phi x z n =
      PhaseLoweringPlan.signedBase phi x z := by
  rw [AF.mixedSignedPlanOf]
  simp only [h]

theorem sf_n1_shave_nofit (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (phi : Angle) (x z : ExtReg) (n : ℕ) (T : ToomCookTable) (h : P.tableAt band = some T)
    (hn : ¬ (arity = q T.k ∧ AF.shaveable T x.width z.width = true)) :
    AF.mixedSignedPlanOf P (.node .shave band arity ch) phi x z n =
      PhaseLoweringPlan.signedBase phi x z := by
  rw [AF.mixedSignedPlanOf]
  simp only [h]
  rw [ite_eq_right hn]

theorem sf_n1_shave_fit (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (phi : Angle) (x z : ExtReg) (n : ℕ) (T : ToomCookTable) (h : P.tableAt band = some T)
    (hf : arity = q T.k ∧ AF.shaveable T x.width z.width = true) :
    AF.mixedSignedPlanOf P (.node .shave band arity ch) phi x z n =
      PhaseLoweringPlan.signedBy phi x z (AF.body T phi x z)
        (AF.opsPlan P n (phaseInputSize x z)
          (fun l θ X Z _ =>
            if hl : l < arity then
              AF.lend θ X Z x z n fun x' z' => AF.mixedSignedPlanOf P (ch ⟨l, hl⟩) θ x' z' n
            else PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (fun _l c θ X Z _ => PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (AF.bodyOps T phi x z)) := by
  rw [AF.mixedSignedPlanOf]
  simp only [h]
  rw [ite_eq_left hf]

theorem sf_n1_cshave_none (P : ShorLoweringPolicy) (ctrl band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (phi : Angle) (x z : ExtReg) (n : ℕ) (h : P.tableAt band = none) :
    AF.mixedCSignedPlanOf P ctrl (.node .shave band arity ch) phi x z n =
      PhaseLoweringPlan.cSignedBase ctrl phi x z := by
  rw [AF.mixedCSignedPlanOf]
  simp only [h]

theorem sf_n1_cshave_nofit (P : ShorLoweringPolicy) (ctrl band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (phi : Angle) (x z : ExtReg) (n : ℕ) (T : ToomCookTable) (h : P.tableAt band = some T)
    (hn : ¬ (arity = q T.k ∧ AF.shaveable T x.width z.width = true)) :
    AF.mixedCSignedPlanOf P ctrl (.node .shave band arity ch) phi x z n =
      PhaseLoweringPlan.cSignedBase ctrl phi x z := by
  rw [AF.mixedCSignedPlanOf]
  simp only [h]
  rw [ite_eq_right hn]

theorem sf_n1_cshave_fit (P : ShorLoweringPolicy) (ctrl band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (phi : Angle) (x z : ExtReg) (n : ℕ) (T : ToomCookTable) (h : P.tableAt band = some T)
    (hf : arity = q T.k ∧ AF.shaveable T x.width z.width = true) :
    AF.mixedCSignedPlanOf P ctrl (.node .shave band arity ch) phi x z n =
      PhaseLoweringPlan.cSignedBy ctrl phi x z (AF.cBody T ctrl phi x z)
        (AF.opsPlan P n (phaseInputSize x z)
          (fun _l θ X Z _ => PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (fun l c θ X Z _ =>
            if hl : l < arity then
              AF.cLend c θ X Z x z n fun x' z' => AF.mixedCSignedPlanOf P c (ch ⟨l, hl⟩) θ x' z' n
            else PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (AF.cBodyOps T ctrl phi x z)) := by
  rw [AF.mixedCSignedPlanOf]
  simp only [h]
  rw [ite_eq_left hf]

/-- Operands inside the active part are disjoint from the reserve. -/
theorem sf_n2_disjoint (X : Reg) (x : ExtReg) (hX : ∀ q ∈ X.qubits, q ∈ x.active.qubits) :
    Disjoint X x.reserve := by
  have h := x.active_reserve_disjoint
  unfold Shor.Disjoint List.Disjoint at h ⊢
  intro a ha hb
  exact h (hX a ha) hb

/-- (a) `lend` is invisible to the circuit: both branches lower to the child's circuit. -/
theorem sf_n2a_lend (P : ShorLoweringPolicy) (θ : Angle) (X Z : Reg) (x z : ExtReg) (n : ℕ)
    (k : (x' z' : ExtReg) → PhaseLoweringPlan P n (Gate.SignedPhaseProd θ x' z')) :
    ∃ x' z' : ExtReg, lowerGateRec (AF.lend θ X Z x z n k) = lowerGateRec (k x' z') := by
  unfold AF.lend
  split_ifs
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem sf_n2a_cLend (P : ShorLoweringPolicy) (c : ℕ) (θ : Angle) (X Z : Reg) (x z : ExtReg) (n : ℕ)
    (k : (x' z' : ExtReg) → PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ x' z')) :
    ∃ x' z' : ExtReg, lowerGateRec (AF.cLend c θ X Z x z n k) = lowerGateRec (k x' z') := by
  unfold AF.cLend
  split_ifs
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- (b) on operands inside the active parts, `lend` takes the `signedVia` branch. -/
theorem sf_n2b_lend (P : ShorLoweringPolicy) (θ : Angle) (X Z : Reg) (x z : ExtReg) (n : ℕ)
    (k : (x' z' : ExtReg) → PhaseLoweringPlan P n (Gate.SignedPhaseProd θ x' z'))
    (hx : Disjoint X x.reserve) (hz : Disjoint Z z.reserve) :
    AF.lend θ X Z x z n k =
      PhaseLoweringPlan.signedVia θ (ExtReg.ofReg X) (ExtReg.ofReg Z)
        (ExtReg.withReserve X x.reserve hx) (ExtReg.withReserve Z z.reserve hz) (k _ _) := by
  unfold AF.lend
  rw [dite_eq_left hx, dite_eq_left hz]

theorem sf_n2b_cLend (P : ShorLoweringPolicy) (c : ℕ) (θ : Angle) (X Z : Reg) (x z : ExtReg) (n : ℕ)
    (k : (x' z' : ExtReg) → PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ x' z'))
    (hx : Disjoint X x.reserve) (hz : Disjoint Z z.reserve) :
    AF.cLend c θ X Z x z n k =
      PhaseLoweringPlan.cSignedVia c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)
        (ExtReg.withReserve X x.reserve hx) (ExtReg.withReserve Z z.reserve hz) (k _ _) := by
  unfold AF.cLend
  rw [dite_eq_left hx, dite_eq_left hz]

/-- (c) lending the empty reserve is `ofReg`. -/
theorem sf_n2c_withReserve_empty (X : Reg) (h : Disjoint X Reg.empty) :
    ExtReg.withReserve X Reg.empty h = ExtReg.ofReg X := by
  rfl

/-- (d) the lent registers have the root's clean-reserve predicate (basis level). -/
theorem sf_n2d_cleanBasis {Basis : Type} [RegEncoding Basis] (X Z : Reg) (x z : ExtReg)
    (hx : Disjoint X x.reserve) (hz : Disjoint Z z.reserve) (b : Basis) :
    RecursiveWorkspaceCleanBasis (ExtReg.withReserve X x.reserve hx) (ExtReg.withReserve Z z.reserve hz) b ↔
      RecursiveWorkspaceCleanBasis x z b := by
  exact Iff.rfl

/-- (d) state level. -/
theorem sf_n2d_cleanState (qs : QSemantics) [RegEncoding qs.Basis] (X Z : Reg) (x z : ExtReg)
    (hx : Disjoint X x.reserve) (hz : Disjoint Z z.reserve) (ψ : qs.State) :
    RecursiveWorkspaceCleanState qs (ExtReg.withReserve X x.reserve hx) (ExtReg.withReserve Z z.reserve hz) ψ ↔
      RecursiveWorkspaceCleanState qs x z ψ := by
  exact Iff.rfl

/-- (a) grow: a child slot's `ChildOK` is the child's `WorkspaceOKOf`. -/
theorem sf_n5a_grow (P : ShorLoweringPolicy) (t : AF.MixedTree) (x z : ExtReg)
    (h : Tree.ChildOK (fun w => AF.mixedReserveNeed P t w w) x z) :
    WorkspaceOKOf (AF.mixedNeed P t) x z := by
  obtain ⟨ho, hw, h1, h2⟩ := h
  refine ⟨ho, ?_, ?_⟩
  · unfold AF.mixedNeed; rw [hw]; exact h1
  · unfold AF.mixedNeed; rw [hw]; exact h2

theorem sf_n5a_cgrow (P : ShorLoweringPolicy) (t : AF.MixedTree) (ctrl : ℕ) (x z : ExtReg)
    (h : Tree.ChildOK (fun w => AF.mixedReserveNeed P t w w) x z) (hc : ExtReg.CtrlDisjoint ctrl x z) :
    CWorkspaceOKOf (AF.mixedNeed P t) ctrl x z :=
  ⟨sf_n5a_grow P t x z h, hc⟩

/-- Lent registers: owned qubits and capacity (the lent-register analogue of `AFP3.ofReg_ownedDisjoint`). -/
theorem sf_n5b_lent_owned (x z : ExtReg) (X Z : Reg) (h1 : Disjoint X x.reserve) (h2 : Disjoint Z z.reserve)
    (hxz : ExtReg.OwnedDisjoint x z)
    (hX : ∀ q ∈ X.qubits, q ∈ x.active.qubits) (hZ : ∀ q ∈ Z.qubits, q ∈ z.active.qubits) :
    ExtReg.OwnedDisjoint (ExtReg.withReserve X x.reserve h1) (ExtReg.withReserve Z z.reserve h2) ∧
      (ExtReg.withReserve X x.reserve h1).capacity = x.capacity ∧
      (ExtReg.withReserve Z z.reserve h2).capacity = z.capacity := by
  refine ⟨?_, rfl, rfl⟩
  unfold ExtReg.OwnedDisjoint ExtReg.ownedQubits at hxz ⊢
  intro a ha hb
  apply hxz (a := a)
  · simp only [List.mem_append, ExtReg.withReserve_active, ExtReg.withReserve_reserve] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (hX a ha)
    · exact Or.inr ha
  · simp only [List.mem_append, ExtReg.withReserve_active, ExtReg.withReserve_reserve] at hb ⊢
    rcases hb with hb | hb
    · exact Or.inl (hZ a hb)
    · exact Or.inr hb

theorem sf_n5b_lent_ctrl (ctrl : ℕ) (x z : ExtReg) (X Z : Reg) (h1 : Disjoint X x.reserve)
    (h2 : Disjoint Z z.reserve) (hc : ExtReg.CtrlDisjoint ctrl x z)
    (hX : ∀ q ∈ X.qubits, q ∈ x.active.qubits) (hZ : ∀ q ∈ Z.qubits, q ∈ z.active.qubits) :
    ExtReg.CtrlDisjoint ctrl (ExtReg.withReserve X x.reserve h1) (ExtReg.withReserve Z z.reserve h2) := by
  obtain ⟨hcx, hcz⟩ := hc
  unfold ExtReg.ownedQubits at hcx hcz
  refine ⟨?_, ?_⟩
  all_goals unfold ExtReg.ownedQubits
  · intro h
    apply hcx
    simp only [List.mem_append, ExtReg.withReserve_active, ExtReg.withReserve_reserve] at h ⊢
    rcases h with h | h
    · exact Or.inl (hX _ h)
    · exact Or.inr h
  · intro h
    apply hcz
    simp only [List.mem_append, ExtReg.withReserve_active, ExtReg.withReserve_reserve] at h ⊢
    rcases h with h | h
    · exact Or.inl (hZ _ h)
    · exact Or.inr h

/-- Core of `sf_n5b_shave`, with the N3(i) width fact as a hypothesis. -/
theorem sf_n5b_shave_core (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (T : ToomCookTable) (hT : P.tableAt band = some T) (harity : arity = q T.k)
    (phi : Angle) (x z : ExtReg) (hsh : AF.Shaveable T x.width z.width)
    (hws : WorkspaceOKOf (AF.mixedNeed P (.node .shave band arity ch)) x z)
    (l : ℕ) (θ : Angle) (X Z : Reg) (hop : AF.Op.child l θ X Z ∈ AF.bodyOps T phi x z)
    (h1 : Disjoint X x.reserve) (h2 : Disjoint Z z.reserve)
    (hwidth : l < q T.k ∧ AF.shaveChildWidth T x.width z.width l = (X.width, Z.width)) :
    ∃ hl : l < arity,
      WorkspaceOKOf (AF.mixedNeed P (ch ⟨l, hl⟩))
        (ExtReg.withReserve X x.reserve h1) (ExtReg.withReserve Z z.reserve h2) := by
  obtain ⟨hlt, hw⟩ := hwidth
  have hl : l < arity := by rw [harity]; exact hlt
  refine ⟨hl, ?_⟩
  have hok := AFP3.body_opsOK T phi x z hsh _ hop
  simp only [AFP3.OpOK] at hok
  obtain ⟨hX, hZ, -, -⟩ := hok
  obtain ⟨ho, hcap1, hcap2⟩ := sf_n5b_lent_owned x z X Z h1 h2 hws.owned_disjoint hX hZ
  have hx := hws.x_reserve_sufficient
  have hz := hws.z_reserve_sufficient
  have hfit : arity = q T.k ∧ AF.shaveable T x.width z.width = true := ⟨harity, hsh⟩
  simp only [AF.mixedNeed, AF.mixedReserveNeed, hT, ite_eq_left hfit] at hx hz
  have hw1 : (AF.shaveChildWidth T x.width z.width l).1 = X.width := by rw [hw]
  have hw2 : (AF.shaveChildWidth T x.width z.width l).2 = Z.width := by rw [hw]
  have e1 := Tree.le_maxNeed_fst (arity := arity) (fun l => AF.mixedReserveNeed P (ch l)
    (AF.shaveChildWidth T x.width z.width l.val).1 (AF.shaveChildWidth T x.width z.width l.val).2) ⟨l, hl⟩
  have e2 := Tree.le_maxNeed_snd (arity := arity) (fun l => AF.mixedReserveNeed P (ch l)
    (AF.shaveChildWidth T x.width z.width l.val).1 (AF.shaveChildWidth T x.width z.width l.val).2) ⟨l, hl⟩
  simp only [hw1, hw2] at e1 e2
  refine ⟨ho, ?_, ?_⟩
  · show (AF.mixedReserveNeed P (ch ⟨l, hl⟩) X.width Z.width).1 ≤ _
    rw [hcap1]; exact le_trans e1 hx
  · show (AF.mixedReserveNeed P (ch ⟨l, hl⟩) X.width Z.width).2 ≤ _
    rw [hcap2]; exact le_trans e2 hz

theorem sf_n5b_cshave_core (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (T : ToomCookTable) (hT : P.tableAt band = some T) (harity : arity = q T.k)
    (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (hsh : AF.Shaveable T x.width z.width)
    (hws : CWorkspaceOKOf (AF.mixedNeed P (.node .shave band arity ch)) ctrl x z)
    (l c : ℕ) (θ : Angle) (X Z : Reg) (hop : AF.Op.cchild l c θ X Z ∈ AF.cBodyOps T ctrl phi x z)
    (h1 : Disjoint X x.reserve) (h2 : Disjoint Z z.reserve)
    (hwidth : l < q T.k ∧ AF.shaveChildWidth T x.width z.width l = (X.width, Z.width)) :
    ∃ hl : l < arity,
      CWorkspaceOKOf (AF.mixedNeed P (ch ⟨l, hl⟩)) c
        (ExtReg.withReserve X x.reserve h1) (ExtReg.withReserve Z z.reserve h2) := by
  obtain ⟨hlt, hw⟩ := hwidth
  have hl : l < arity := by rw [harity]; exact hlt
  refine ⟨hl, ?_⟩
  have hok := AFP3.cBody_opsOK T ctrl phi x z hsh _ hop
  simp only [AFP3.OpOK] at hok
  obtain ⟨hc, hX, hZ, -, -⟩ := hok
  have hcc : c = ctrl := (Option.some.inj hc).symm
  subst hcc
  obtain ⟨ho, hcap1, hcap2⟩ := sf_n5b_lent_owned x z X Z h1 h2 hws.owned_disjoint hX hZ
  have hx := hws.x_reserve_sufficient
  have hz := hws.z_reserve_sufficient
  have hfit : arity = q T.k ∧ AF.shaveable T x.width z.width = true := ⟨harity, hsh⟩
  simp only [AF.mixedNeed, AF.mixedReserveNeed, hT, ite_eq_left hfit] at hx hz
  have hw1 : (AF.shaveChildWidth T x.width z.width l).1 = X.width := by rw [hw]
  have hw2 : (AF.shaveChildWidth T x.width z.width l).2 = Z.width := by rw [hw]
  have e1 := Tree.le_maxNeed_fst (arity := arity) (fun l => AF.mixedReserveNeed P (ch l)
    (AF.shaveChildWidth T x.width z.width l.val).1 (AF.shaveChildWidth T x.width z.width l.val).2) ⟨l, hl⟩
  have e2 := Tree.le_maxNeed_snd (arity := arity) (fun l => AF.mixedReserveNeed P (ch l)
    (AF.shaveChildWidth T x.width z.width l.val).1 (AF.shaveChildWidth T x.width z.width l.val).2) ⟨l, hl⟩
  simp only [hw1, hw2] at e1 e2
  refine ⟨⟨ho, ?_, ?_⟩, sf_n5b_lent_ctrl c x z X Z h1 h2 hws.control_disjoint hX hZ⟩
  · show (AF.mixedReserveNeed P (ch ⟨l, hl⟩) X.width Z.width).1 ≤ _
    rw [hcap1]; exact le_trans e1 hx
  · show (AF.mixedReserveNeed P (ch ⟨l, hl⟩) X.width Z.width).2 ≤ _
    rw [hcap2]; exact le_trans e2 hz


theorem sf_n5b_shave (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (T : ToomCookTable) (hT : P.tableAt band = some T) (harity : arity = q T.k)
    (phi : Angle) (x z : ExtReg) (hsh : AF.Shaveable T x.width z.width)
    (hws : WorkspaceOKOf (AF.mixedNeed P (.node .shave band arity ch)) x z)
    (l : ℕ) (θ : Angle) (X Z : Reg) (hop : AF.Op.child l θ X Z ∈ AF.bodyOps T phi x z)
    (h1 : Disjoint X x.reserve) (h2 : Disjoint Z z.reserve) :
    ∃ hl : l < arity,
      WorkspaceOKOf (AF.mixedNeed P (ch ⟨l, hl⟩))
        (ExtReg.withReserve X x.reserve h1) (ExtReg.withReserve Z z.reserve h2) :=
  sf_n5b_shave_core P band arity ch T hT harity phi x z hsh hws l θ X Z hop h1 h2
    (sf_n3i_child T phi x z hsh l θ X Z hop)

theorem sf_n5b_cshave (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (T : ToomCookTable) (hT : P.tableAt band = some T) (harity : arity = q T.k)
    (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (hsh : AF.Shaveable T x.width z.width)
    (hws : CWorkspaceOKOf (AF.mixedNeed P (.node .shave band arity ch)) ctrl x z)
    (l c : ℕ) (θ : Angle) (X Z : Reg) (hop : AF.Op.cchild l c θ X Z ∈ AF.cBodyOps T ctrl phi x z)
    (h1 : Disjoint X x.reserve) (h2 : Disjoint Z z.reserve) :
    ∃ hl : l < arity,
      CWorkspaceOKOf (AF.mixedNeed P (ch ⟨l, hl⟩)) c
        (ExtReg.withReserve X x.reserve h1) (ExtReg.withReserve Z z.reserve h2) :=
  sf_n5b_cshave_core P band arity ch T hT harity ctrl phi x z hsh hws l c θ X Z hop h1 h2
    (sf_n3i_cchild T ctrl phi x z hsh l c θ X Z hop)


/-! ## node file C_walk -/




/-- The extra-qubit cost an op contributes: a child costs the child's `mixedPeakNeed` at its widths. -/
def sf_opCost (P : ShorLoweringPolicy) {arity : ℕ} (ch : Fin arity → AF.MixedTree) : AF.Op → ℕ
  | .child l _ X Z => if hl : l < arity then AF.mixedPeakNeed P (ch ⟨l, hl⟩) X.width Z.width else 0
  | .cchild l _ _ X Z => if hl : l < arity then AF.mixedPeakNeed P (ch ⟨l, hl⟩) X.width Z.width else 0
  | _ => 0


/-! ## N14a -/

/-- helper: the value an op contributes. -/
def sf_opv (e : ℕ → Reg → Reg → ℕ) (ec : ℕ → ℕ → Reg → Reg → ℕ) : AF.Op → ℕ
  | .child l _ X Z => e l X Z
  | .cchild l c _ X Z => ec l c X Z
  | _ => 0

theorem sf_walk_of_primshape {P : ShorLoweringPolicy} {n : ℕ} {U : Gate}
    (plan : PhaseLoweringPlan P n U) (Ls : Finset ℕ) (hs : AFP3.Shape Ls plan) :
    QubitCount.after (lowerGateRec plan) true Ls = Ls ∧
    (lowerGateRec plan).peakQubitsFor P.negation Ls = Ls.card + 0 ∧
    QubitCount.WellFormed (lowerGateRec plan) true Ls := by
  have := AFP3.walk_of_shape P.negation (lowerGateRec plan) hs.2.2.1 Ls hs.2.2.2
  simpa using this

theorem sf_n14_op (P : ShorLoweringPolicy) (n bound : ℕ)
    (rec : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (e : ℕ → Reg → Reg → ℕ) (ec : ℕ → ℕ → Reg → Reg → ℕ)
    (Ls : Finset ℕ) (o : AF.Op) (ho : AFP3.OpInS Ls o)
    (hb : ∀ l θ X Z, o = AF.Op.child l θ X Z → phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound)
    (hcb : ∀ l c θ X Z, o = AF.Op.cchild l c θ X Z → phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound)
    (hrec : ∀ l θ X Z, o = AF.Op.child l θ X Z → ∀ h,
      QubitCount.after (lowerGateRec (rec l θ X Z h)) true Ls = Ls ∧
      (lowerGateRec (rec l θ X Z h)).peakQubitsFor P.negation Ls = Ls.card + e l X Z ∧
      QubitCount.WellFormed (lowerGateRec (rec l θ X Z h)) true Ls)
    (hcrec : ∀ l c θ X Z, o = AF.Op.cchild l c θ X Z → ∀ h,
      QubitCount.after (lowerGateRec (crec l c θ X Z h)) true Ls = Ls ∧
      (lowerGateRec (crec l c θ X Z h)).peakQubitsFor P.negation Ls = Ls.card + ec l c X Z ∧
      QubitCount.WellFormed (lowerGateRec (crec l c θ X Z h)) true Ls) :
    QubitCount.after (lowerGateRec (AF.opPlan P n bound rec crec o)) true Ls = Ls ∧
    (lowerGateRec (AF.opPlan P n bound rec crec o)).peakQubitsFor P.negation Ls =
      Ls.card + sf_opv e ec o ∧
    QubitCount.WellFormed (lowerGateRec (AF.opPlan P n bound rec crec o)) true Ls := by
  cases o with
  | cnot c t =>
      exact sf_walk_of_primshape _ Ls (AFP3.shape_CNOT n Ls ho.1 ho.2)
  | tof a b t =>
      exact sf_walk_of_primshape _ Ls (AFP3.shape_Toffoli n Ls ho.1 ho.2.1 ho.2.2)
  | tap θ a b =>
      refine sf_walk_of_primshape _ Ls (AFP3.shape_signedBase Ls θ _ _ ?_ ?_)
      · rw [AFP3.regQubitSet_subset_iff]; intro q hq
        simp [AF.bitReg, ExtReg.ofReg, Reg.singleton] at hq; subst hq; exact ho.1
      · rw [AFP3.regQubitSet_subset_iff]; intro q hq
        simp [AF.bitReg, ExtReg.ofReg, Reg.singleton] at hq; subst hq; exact ho.2
  | ctap θ c a b =>
      refine sf_walk_of_primshape _ Ls (AFP3.shape_cSignedBase Ls c θ _ _ ho.1 ?_ ?_)
      · rw [AFP3.regQubitSet_subset_iff]; intro q hq
        simp [AF.bitReg, ExtReg.ofReg, Reg.singleton] at hq; subst hq; exact ho.2.1
      · rw [AFP3.regQubitSet_subset_iff]; intro q hq
        simp [AF.bitReg, ExtReg.ofReg, Reg.singleton] at hq; subst hq; exact ho.2.2
  | child l θ X Z =>
      have h := hb l θ X Z rfl
      have e1 : AF.opPlan P n bound rec crec (.child l θ X Z) = rec l θ X Z h := by
        simp only [AF.opPlan]; exact dite_eq_left_of_eq_true (eq_true h)
      rw [e1]
      exact hrec l θ X Z rfl h
  | cchild l c θ X Z =>
      have h := hcb l c θ X Z rfl
      have e1 : AF.opPlan P n bound rec crec (.cchild l c θ X Z) = crec l c θ X Z h := by
        simp only [AF.opPlan]; exact dite_eq_left_of_eq_true (eq_true h)
      rw [e1]
      exact hcrec l c θ X Z rfl h

/-- core of (a).  REPAIR vs the skeleton: the extra hypotheses `hbound`/`hcbound` (every
called child fits under `bound`) are needed; otherwise `opPlan` falls back to `signedBase`, which peaks at
`Ls.card` while the fold may be positive.  They hold for `bodyOps` by `AFP3.bodyOps_narrow`. -/
theorem sf_n14a_core (P : ShorLoweringPolicy) (n bound : ℕ)
    (rec : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (e : ℕ → Reg → Reg → ℕ) (ec : ℕ → ℕ → Reg → Reg → ℕ)
    (Ls : Finset ℕ) (ops : List AF.Op) (hops : ∀ o ∈ ops, AFP3.OpInS Ls o)
    (hbound : ∀ l θ X Z, AF.Op.child l θ X Z ∈ ops →
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound)
    (hcbound : ∀ l c θ X Z, AF.Op.cchild l c θ X Z ∈ ops →
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound)
    (hrec : ∀ l θ X Z, AF.Op.child l θ X Z ∈ ops → ∀ h,
      QubitCount.after (lowerGateRec (rec l θ X Z h)) true Ls = Ls ∧
      (lowerGateRec (rec l θ X Z h)).peakQubitsFor P.negation Ls = Ls.card + e l X Z ∧
      QubitCount.WellFormed (lowerGateRec (rec l θ X Z h)) true Ls)
    (hcrec : ∀ l c θ X Z, AF.Op.cchild l c θ X Z ∈ ops → ∀ h,
      QubitCount.after (lowerGateRec (crec l c θ X Z h)) true Ls = Ls ∧
      (lowerGateRec (crec l c θ X Z h)).peakQubitsFor P.negation Ls = Ls.card + ec l c X Z ∧
      QubitCount.WellFormed (lowerGateRec (crec l c θ X Z h)) true Ls) :
    QubitCount.after (lowerGateRec (AF.opsPlan P n bound rec crec ops)) true Ls = Ls ∧
    (lowerGateRec (AF.opsPlan P n bound rec crec ops)).peakQubitsFor P.negation Ls =
      Ls.card + (ops.map (sf_opv e ec)).foldr max 0 ∧
    QubitCount.WellFormed (lowerGateRec (AF.opsPlan P n bound rec crec ops)) true Ls := by
  induction ops with
  | nil =>
      refine ⟨rfl, ?_, trivial⟩
      show QubitCount.peak _ LowGate.id true Ls = _
      simp [QubitCount.peak]
  | cons o os ih =>
      have ih' := ih (fun o' h => hops o' (List.mem_cons_of_mem _ h))
        (fun l θ X Z hm => hbound l θ X Z (List.mem_cons_of_mem _ hm))
        (fun l c θ X Z hm => hcbound l c θ X Z (List.mem_cons_of_mem _ hm))
        (fun l θ X Z hm h => hrec l θ X Z (List.mem_cons_of_mem _ hm) h)
        (fun l c θ X Z hm h => hcrec l c θ X Z (List.mem_cons_of_mem _ hm) h)
      have ho := sf_n14_op P n bound rec crec e ec Ls o (hops o (List.mem_cons_self ..))
        (fun l θ X Z h => hbound l θ X Z (h ▸ List.mem_cons_self ..))
        (fun l c θ X Z h => hcbound l c θ X Z (h ▸ List.mem_cons_self ..))
        (fun l θ X Z h' h => hrec l θ X Z (h' ▸ List.mem_cons_self ..) h)
        (fun l c θ X Z h' h => hcrec l c θ X Z (h' ▸ List.mem_cons_self ..) h)
      obtain ⟨a1, p1, w1⟩ := ho
      obtain ⟨a2, p2, w2⟩ := ih'
      have e1 : lowerGateRec (AF.opsPlan P n bound rec crec (o :: os)) =
          LowGate.seq (lowerGateRec (AF.opPlan P n bound rec crec o))
            (lowerGateRec (AF.opsPlan P n bound rec crec os)) := rfl
      rw [e1]
      have p1' : QubitCount.peak (QubitCount.scratchFor P.negation)
          (lowerGateRec (AF.opPlan P n bound rec crec o)) true Ls = Ls.card + sf_opv e ec o := p1
      have p2' : QubitCount.peak (QubitCount.scratchFor P.negation)
          (lowerGateRec (AF.opsPlan P n bound rec crec os)) true Ls =
          Ls.card + (os.map (sf_opv e ec)).foldr max 0 := p2
      refine ⟨?_, ?_, ?_⟩
      · exact (by rw [QubitCount.after_seq, a1]; exact a2)
      · show QubitCount.peak _ (LowGate.seq _ _) true Ls = _
        rw [QubitCount.peak_seq, a1, p1', p2']
        simp only [List.map_cons, List.foldr_cons]
        omega
      · rw [QubitCount.wf_seq, a1]; exact ⟨w1, w2⟩

/-- (a) the ops induction.  REPAIR vs the skeleton: the extra hypotheses `hbound`/`hcbound` (every
called child fits under `bound`) are needed; otherwise `opPlan` falls back to `signedBase`, which peaks at
`Ls.card` while the fold may be positive.  They hold for `bodyOps` by `AFP3.bodyOps_narrow`. -/
theorem sf_n14a_opsPlan_walk (P : ShorLoweringPolicy) (n bound : ℕ)
    (rec : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (e : ℕ → Reg → Reg → ℕ) (ec : ℕ → ℕ → Reg → Reg → ℕ)
    (Ls : Finset ℕ) (ops : List AF.Op) (hops : ∀ o ∈ ops, AFP3.OpInS Ls o)
    (hbound : ∀ l θ X Z, AF.Op.child l θ X Z ∈ ops →
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound)
    (hcbound : ∀ l c θ X Z, AF.Op.cchild l c θ X Z ∈ ops →
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound)
    (hrec : ∀ l θ X Z, AF.Op.child l θ X Z ∈ ops → ∀ h,
      QubitCount.after (lowerGateRec (rec l θ X Z h)) true Ls = Ls ∧
      (lowerGateRec (rec l θ X Z h)).peakQubitsFor P.negation Ls = Ls.card + e l X Z ∧
      QubitCount.WellFormed (lowerGateRec (rec l θ X Z h)) true Ls)
    (hcrec : ∀ l c θ X Z, AF.Op.cchild l c θ X Z ∈ ops → ∀ h,
      QubitCount.after (lowerGateRec (crec l c θ X Z h)) true Ls = Ls ∧
      (lowerGateRec (crec l c θ X Z h)).peakQubitsFor P.negation Ls = Ls.card + ec l c X Z ∧
      QubitCount.WellFormed (lowerGateRec (crec l c θ X Z h)) true Ls) :
    QubitCount.after (lowerGateRec (AF.opsPlan P n bound rec crec ops)) true Ls = Ls ∧
    (lowerGateRec (AF.opsPlan P n bound rec crec ops)).peakQubitsFor P.negation Ls =
      Ls.card + (ops.map fun o => match o with
        | .child l _ X Z => e l X Z
        | .cchild l c _ X Z => ec l c X Z
        | _ => 0).foldr max 0 ∧
    QubitCount.WellFormed (lowerGateRec (AF.opsPlan P n bound rec crec ops)) true Ls := by
  have hm : (fun o : AF.Op => match o with
        | .child l _ X Z => e l X Z
        | .cchild l c _ X Z => ec l c X Z
        | _ => 0) = sf_opv e ec := by
    funext o; cases o <;> rfl
  rw [hm]
  exact sf_n14a_core P n bound rec crec e ec Ls ops hops hbound hcbound hrec hcrec

/-! ## N14b -/

theorem sf_foldr_max_le {L : List ℕ} {m : ℕ} (h : ∀ a ∈ L, a ≤ m) : L.foldr max 0 ≤ m := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons b L ih =>
      rw [List.foldr_cons]
      exact max_le (h b (List.mem_cons_self ..)) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem sf_fold_core (P : ShorLoweringPolicy) (arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (ops : List AF.Op) (scw : ℕ → ℕ × ℕ)
    (hch : ∀ l θ X Z, AF.Op.child l θ X Z ∈ ops → l < arity ∧ scw l = (X.width, Z.width))
    (hcch : ∀ l c θ X Z, AF.Op.cchild l c θ X Z ∈ ops → l < arity ∧ scw l = (X.width, Z.width))
    (hcov : ∀ l : Fin arity, (∃ θ X Z, AF.Op.child l.val θ X Z ∈ ops) ∨
      (∃ c θ X Z, AF.Op.cchild l.val c θ X Z ∈ ops) ∨ (scw l.val).1 = 0 ∨ (scw l.val).2 = 0)
    (hz : ∀ l : Fin arity, ((scw l.val).1 = 0 ∨ (scw l.val).2 = 0) →
      AF.mixedPeakNeed P (ch l) (scw l.val).1 (scw l.val).2 = 0) :
    (ops.map (sf_opCost P ch)).foldr max 0 =
      ((List.finRange arity).map fun l =>
        AF.mixedPeakNeed P (ch l) (scw l.val).1 (scw l.val).2).foldr max 0 := by
  apply le_antisymm
  · apply sf_foldr_max_le
    intro a ha
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha
    have key : ∀ (l : ℕ) (X Z : Reg), l < arity → scw l = (X.width, Z.width) →
        (if hl : l < arity then AF.mixedPeakNeed P (ch ⟨l, hl⟩) X.width Z.width else 0) ≤
        ((List.finRange arity).map fun l =>
          AF.mixedPeakNeed P (ch l) (scw l.val).1 (scw l.val).2).foldr max 0 := by
      intro l X Z hl hw
      rw [dite_eq_left hl]
      refine Tree.le_foldr_max (List.mem_map.mpr ⟨⟨l, hl⟩, List.mem_finRange _, ?_⟩)
      simp only [hw]
    cases o with
    | child l θ X Z =>
        obtain ⟨hl, hw⟩ := hch l θ X Z ho
        exact key l X Z hl hw
    | cchild l c θ X Z =>
        obtain ⟨hl, hw⟩ := hcch l c θ X Z ho
        exact key l X Z hl hw
    | _ => exact Nat.zero_le _
  · apply sf_foldr_max_le
    intro a ha
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp ha
    rcases hcov l with ⟨θ, X, Z, hm⟩ | ⟨c, θ, X, Z, hm⟩ | h0 | h0
    · obtain ⟨hl, hw⟩ := hch _ θ X Z hm
      refine le_trans ?_ (Tree.le_foldr_max (List.mem_map.mpr ⟨_, hm, rfl⟩))
      simp only [sf_opCost, dite_eq_left l.isLt, hw]; exact le_refl _
    · obtain ⟨hl, hw⟩ := hcch _ c θ X Z hm
      refine le_trans ?_ (Tree.le_foldr_max (List.mem_map.mpr ⟨_, hm, rfl⟩))
      simp only [sf_opCost, dite_eq_left l.isLt, hw]; exact le_refl _
    · rw [hz l (Or.inl h0)]; exact Nat.zero_le _
    · rw [hz l (Or.inr h0)]; exact Nat.zero_le _

theorem sf_n14b_fold (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (T : ToomCookTable) (_hT : P.tableAt band = some T) (harity : arity = q T.k)
    (phi : Angle) (x z : ExtReg) (hsh : AF.Shaveable T x.width z.width) :
    ((AF.bodyOps T phi x z).map (sf_opCost P ch)).foldr max 0 =
      ((List.finRange arity).map fun l =>
        AF.mixedPeakNeed P (ch l) (AF.shaveChildWidth T x.width z.width l.val).1
          (AF.shaveChildWidth T x.width z.width l.val).2).foldr max 0 := by
  refine sf_fold_core P arity ch _ (AF.shaveChildWidth T x.width z.width) ?_ ?_ ?_ ?_
  · intro l θ X Z hm
    obtain ⟨hl, hw⟩ := sf_n3i_child T phi x z hsh l θ X Z hm
    exact ⟨harity ▸ hl, hw⟩
  · intro l c θ X Z hm
    have := AFP3.body_opsOK T phi x z hsh _ hm
    simp [AFP3.OpOK] at this
  · intro l
    have hl : l.val < q T.k := harity ▸ l.isLt
    rcases sf_n3ii_uncalled T phi x z hsh l.val hl with ⟨θ, X, Z, hm⟩ | h | h
    · exact Or.inl ⟨θ, X, Z, hm⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro l h
    rcases h with h | h
    · rw [h]; exact (sf_n4_peak_zero P (ch l) _).1
    · rw [h]; exact (sf_n4_peak_zero P (ch l) _).2

theorem sf_n14b_cfold (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (T : ToomCookTable) (_hT : P.tableAt band = some T) (harity : arity = q T.k)
    (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (hsh : AF.Shaveable T x.width z.width) :
    ((AF.cBodyOps T ctrl phi x z).map (sf_opCost P ch)).foldr max 0 =
      ((List.finRange arity).map fun l =>
        AF.mixedPeakNeed P (ch l) (AF.shaveChildWidth T x.width z.width l.val).1
          (AF.shaveChildWidth T x.width z.width l.val).2).foldr max 0 := by
  refine sf_fold_core P arity ch _ (AF.shaveChildWidth T x.width z.width) ?_ ?_ ?_ ?_
  · intro l θ X Z hm
    exact absurd hm (sf_n3iii_cBodyOps T ctrl phi x z hsh l θ X Z)
  · intro l c θ X Z hm
    obtain ⟨hl, hw⟩ := sf_n3i_cchild T ctrl phi x z hsh l c θ X Z hm
    exact ⟨harity ▸ hl, hw⟩
  · intro l
    have hl : l.val < q T.k := harity ▸ l.isLt
    rcases sf_n3ii_ucalled T ctrl phi x z hsh l.val hl with ⟨c, θ, X, Z, hm⟩ | h | h
    · exact Or.inr (Or.inl ⟨c, θ, X, Z, hm⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro l h
    rcases h with h | h
    · rw [h]; exact (sf_n4_peak_zero P (ch l) _).1
    · rw [h]; exact (sf_n4_peak_zero P (ch l) _).2

/-! ## N15 / N16 -/

/-- Plan-level walk of tree `t` at every workspace-OK layout and plan index `n`. -/
def sf_WalkAt (P : ShorLoweringPolicy) (t : AF.MixedTree) : Prop :=
  P.Admissible → ∀ (phi : Angle) (x z : ExtReg) (n : ℕ), WorkspaceOKOf (AF.mixedNeed P t) x z →
    ∀ Ls : Finset ℕ, regQubitSet x.active ⊆ Ls → regQubitSet z.active ⊆ Ls →
    _root_.Disjoint Ls (regQubitSet x.reserve ∪ regQubitSet z.reserve) →
    QubitCount.after (lowerGateRec (AF.mixedSignedPlanOf P t phi x z n)) true Ls = Ls ∧
    (lowerGateRec (AF.mixedSignedPlanOf P t phi x z n)).peakQubitsFor P.negation Ls =
      Ls.card + AF.mixedPeakNeed P t x.width z.width ∧
    QubitCount.WellFormed (lowerGateRec (AF.mixedSignedPlanOf P t phi x z n)) true Ls

def sf_CWalkAt (P : ShorLoweringPolicy) (t : AF.MixedTree) : Prop :=
  P.Admissible → ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ), CWorkspaceOKOf (AF.mixedNeed P t) ctrl x z →
    ∀ Ls : Finset ℕ, ctrl ∈ Ls → regQubitSet x.active ⊆ Ls → regQubitSet z.active ⊆ Ls →
    _root_.Disjoint Ls (regQubitSet x.reserve ∪ regQubitSet z.reserve) →
    QubitCount.after (lowerGateRec (AF.mixedCSignedPlanOf P ctrl t phi x z n)) true Ls = Ls ∧
    (lowerGateRec (AF.mixedCSignedPlanOf P ctrl t phi x z n)).peakQubitsFor P.negation Ls =
      Ls.card + AF.mixedPeakNeed P t x.width z.width ∧
    QubitCount.WellFormed (lowerGateRec (AF.mixedCSignedPlanOf P ctrl t phi x z n)) true Ls


/-! ## N16: leaf and bands -/

theorem sf_n16_leaf_bands (P : ShorLoweringPolicy) :
    (sf_WalkAt P .leaf ∧ sf_CWalkAt P .leaf) ∧
    ∀ m : AF.Mode, sf_WalkAt P (.bands m) ∧ sf_CWalkAt P (.bands m) := by
  refine ⟨⟨?_, ?_⟩, fun m => ?_⟩
  · intro hP phi x z n _ Ls hx hz _
    exact QubitCount.base_walk P.negation phi hx hz
  · intro hP ctrl phi x z n _ Ls hc hx hz _
    exact QubitCount.cbase_walk P.negation ctrl phi hc hx hz
  · cases m with
    | grow =>
        refine ⟨?_, ?_⟩
        · intro hP phi x z n hws Ls hx hz hres
          have hws' : Policy.WorkspaceOK P x z := workspaceOKOf_policy_iff.mp hws
          exact QubitCount.policyPlan_walk hP phi x z n hws' _ rfl Ls hx hz hres
        · intro hP ctrl phi x z n hws Ls hc hx hz hres
          have hws' : Policy.CWorkspaceOK P ctrl x z := cWorkspaceOKOf_policy_iff.mp hws
          have h := QubitCount.cSignedPhaseProductPeak P hP ctrl phi x z
            hws' Ls hc hx hz hres
          rw [Policy.lowerCSignedPhaseProd_eq_of P ctrl phi x z n _ rfl] at h
          exact h
    | shave =>
        refine ⟨?_, ?_⟩
        · intro hP phi x z n hws Ls hx hz hres
          have hs := AFP3.n7_shape P phi x z n _ rfl
          exact AFP3.walk_of_shape P.negation _ hs.2.2.1 Ls (fun p hp => hs.2.2.2 Ls hx hz p hp)
        · intro hP ctrl phi x z n hws Ls hc hx hz hres
          have hs := AFP3.n7_cshape P ctrl phi x z n _ rfl
          exact AFP3.walk_of_shape P.negation _ hs.2.2.1 Ls (fun p hp => hs.2.2.2 Ls hc hx hz p hp)

/-! ## N15: grow -/

theorem sf_n15_grow (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (ih : ∀ l, sf_WalkAt P (ch l) ∧ sf_CWalkAt P (ch l)) :
    sf_WalkAt P (.node .grow band arity ch) ∧ sf_CWalkAt P (.node .grow band arity ch) := by
  open QubitCount Tree RecursivePhaseWorkspace in
  refine ⟨?_, ?_⟩
  · intro hP phi x z n hws Ls hx hz hres
    have hxres := hws.x_reserve_sufficient
    have hzres := hws.z_reserve_sufficient
    simp only [AF.mixedNeed, AF.mixedReserveNeed] at hxres hzres
    rw [sf_n1_grow]
    cases hT : P.tableAt band with
    | none =>
        obtain ⟨a, pk, w⟩ := base_walk P.negation (P := P) (n := n) phi hx hz
        simp only [Tree.nodePlan]
        exact ⟨a, by unfold LowGate.peakQubitsFor; rw [pk, AF.mixedPeakNeed, hT]; rfl, w⟩
    | some T =>
        rw [hT] at hxres hzres
        have hnext := Policy.nextSignedWidthBy_eq_widthModel P.widthRule T.ops x z
        by_cases h : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
        · have h' : arity = q T.k ∧ nextWidthBy P.widthRule T.ops x.width z.width < max x.width z.width := by
            rw [hnext]; exact h
          have hspec := node_step hws.owned_disjoint hxres hzres h
          simp only [Tree.nodePlan, dite_eq_left h, lowerGateRec]
          refine stepPlanL_walk' (P := P) P.negation phi _ hspec.valid hspec.capacity
            (fun l => AF.mixedPeakNeed P (ch (Fin.cast h.1.symm l))
              (checkpointWidth P.widthRule T x.width z.width l.val)
              (checkpointWidth P.widthRule T x.width z.width l.val)) ?_ hx hz hres ?_
          · intro l i theta L' hxa hza hra
            have hok := childOK_of_stepSpec (need := fun l w => AF.mixedReserveNeed P (ch l) w w)
              hspec (Fin.cast h.1.symm l) i
            obtain ⟨hlx, hlz⟩ := checkpointWidth_le_slot hspec (Fin.cast h.1.symm l).val i
            obtain ⟨a', p', w'⟩ := (ih (Fin.cast h.1.symm l)).1 hP theta _ _
              (checkpointWidth P.widthRule T x.width z.width l.val) (sf_n5a_grow P _ _ _ hok) L'
              ((narrow_active_subset _ _).trans hxa) ((narrow_active_subset _ _).trans hza)
              (by simpa only [ExtReg.narrow_reserve] using hra)
            refine ⟨a', p'.trans ?_, w'⟩
            rw [ExtReg.narrow_width_of_le _ hlx, ExtReg.narrow_width_of_le _ hlz]
            rfl
          · rw [AF.mixedPeakNeed, hT]
            simp only [hnext]
            rw [dite_eq_left (show arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < max x.width z.width
              from h)]
            omega
        · have h' : ¬ (arity = q T.k ∧ nextWidthBy P.widthRule T.ops x.width z.width < max x.width z.width) := by
            rw [hnext]; exact h
          obtain ⟨a, pk, w⟩ := base_walk P.negation (P := P) (n := n) phi hx hz
          simp only [Tree.nodePlan, dite_eq_right h]
          exact ⟨a, by unfold LowGate.peakQubitsFor; rw [pk, AF.mixedPeakNeed, hT]; simp only [dite_eq_right h']; rfl, w⟩
  · intro hP ctrl phi x z n hws Ls hc hx hz hres
    have hxres := hws.x_reserve_sufficient
    have hzres := hws.z_reserve_sufficient
    simp only [AF.mixedNeed, AF.mixedReserveNeed] at hxres hzres
    rw [sf_n1_cgrow]
    cases hT : P.tableAt band with
    | none =>
        obtain ⟨a, pk, w⟩ := cbase_walk P.negation (P := P) (n := n) ctrl phi hc hx hz
        simp only [Tree.cNodePlan]
        exact ⟨a, by unfold LowGate.peakQubitsFor; rw [pk, AF.mixedPeakNeed, hT]; rfl, w⟩
    | some T =>
        rw [hT] at hxres hzres
        have hnext := Policy.nextSignedWidthBy_eq_widthModel P.widthRule T.ops x z
        by_cases h : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
        · have hspec := node_step hws.owned_disjoint hxres hzres h
          have hctrlLayout := Gate.PhaseProductLayout.controlDisjoint_of_ctrlDisjoint hspec.valid
            hws.control_disjoint
          simp only [Tree.cNodePlan, dite_eq_left h, lowerGateRec]
          refine cStepPlanL_walk' (P := P) P.negation ctrl phi _ hspec.valid hspec.capacity
            (fun l => AF.mixedPeakNeed P (ch (Fin.cast h.1.symm l))
              (checkpointWidth P.widthRule T x.width z.width l.val)
              (checkpointWidth P.widthRule T x.width z.width l.val)) ?_ hc hx hz hres ?_
          · intro l i theta L' hcL hxa hza hra
            have hok := childOK_of_stepSpec (need := fun l w => AF.mixedReserveNeed P (ch l) w w)
              hspec (Fin.cast h.1.symm l) i
            obtain ⟨hlx, hlz⟩ := checkpointWidth_le_slot hspec (Fin.cast h.1.symm l).val i
            obtain ⟨a', p', w'⟩ := (ih (Fin.cast h.1.symm l)).2 hP ctrl theta _ _
              (checkpointWidth P.widthRule T x.width z.width l.val)
              ⟨sf_n5a_grow P _ _ _ hok,
                ExtReg.ctrlDisjoint_narrow (ctrlDisjoint_child (R := P.widthRule) (T := T) hctrlLayout i) _ _⟩
              L' hcL ((narrow_active_subset _ _).trans hxa) ((narrow_active_subset _ _).trans hza)
              (by simpa only [ExtReg.narrow_reserve] using hra)
            refine ⟨a', p'.trans ?_, w'⟩
            rw [ExtReg.narrow_width_of_le _ hlx, ExtReg.narrow_width_of_le _ hlz]
            rfl
          · rw [AF.mixedPeakNeed, hT]
            simp only [hnext]
            rw [dite_eq_left (show arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < max x.width z.width
              from h)]
            omega
        · have h' : ¬ (arity = q T.k ∧ nextWidthBy P.widthRule T.ops x.width z.width < max x.width z.width) := by
            rw [hnext]; exact h
          obtain ⟨a, pk, w⟩ := cbase_walk P.negation (P := P) (n := n) ctrl phi hc hx hz
          simp only [Tree.cNodePlan, dite_eq_right h]
          exact ⟨a, by unfold LowGate.peakQubitsFor; rw [pk, AF.mixedPeakNeed, hT]; simp only [dite_eq_right h']; rfl, w⟩

/-! ## N16: shave -/

/-- helper: the cost of a child call at its operands' widths (zero out of range). -/
def sf_e (P : ShorLoweringPolicy) {arity : ℕ} (ch : Fin arity → AF.MixedTree) (l : ℕ) (X Z : Reg) : ℕ :=
  if hl : l < arity then AF.mixedPeakNeed P (ch ⟨l, hl⟩) X.width Z.width else 0

theorem sf_opv_eq (P : ShorLoweringPolicy) {arity : ℕ} (ch : Fin arity → AF.MixedTree) :
    sf_opv (sf_e P ch) (fun l _ X Z => sf_e P ch l X Z) = sf_opCost P ch := by
  funext o; cases o <;> rfl

theorem sf_n16_shave_u (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (ih : ∀ l, sf_WalkAt P (ch l)) : sf_WalkAt P (.node .shave band arity ch) := by
  intro hP phi x z n hws Ls hx hz hres
  cases hT : P.tableAt band with
  | none =>
      rw [sf_n1_shave_none P band arity ch phi x z n hT]
      obtain ⟨a, pk, w⟩ := QubitCount.base_walk P.negation (P := P) (n := n) phi hx hz
      refine ⟨a, ?_, w⟩
      unfold LowGate.peakQubitsFor
      rw [pk]; simp [AF.mixedPeakNeed, hT]
  | some T =>
      by_cases hf : arity = q T.k ∧ AF.shaveable T x.width z.width = true
      · have hsh : AF.Shaveable T x.width z.width := hf.2
        have hxL : ∀ q ∈ x.active.qubits, q ∈ Ls := (AFP3.regQubitSet_subset_iff _ _).mp hx
        have hzL : ∀ q ∈ z.active.qubits, q ∈ Ls := (AFP3.regQubitSet_subset_iff _ _).mp hz
        rw [sf_n1_shave_fit P band arity ch phi x z n T hT hf]
        have key := sf_n14a_core P n (phaseInputSize x z)
          (fun l θ X Z _ =>
            if hl : l < arity then
              AF.lend θ X Z x z n fun x' z' => AF.mixedSignedPlanOf P (ch ⟨l, hl⟩) θ x' z' n
            else PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (fun _l c θ X Z _ => PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (sf_e P ch) (fun l _ X Z => sf_e P ch l X Z) Ls (AF.bodyOps T phi x z)
          (fun o ho => AFP3.opInS_of_opOK Ls x.active z.active none hxL hzL (by simp) o
            (AFP3.body_opsOK T phi x z hf.2 o ho))
          (fun l θ X Z hm => AFP3.bodyOps_narrow T phi x z hsh l θ X Z hm)
          (fun l c θ X Z hm => by
            have := AFP3.body_opsOK T phi x z hf.2 _ hm
            simp [AFP3.OpOK] at this)
          ?_ (fun l c θ X Z hm => by
            have := AFP3.body_opsOK T phi x z hf.2 _ hm
            simp [AFP3.OpOK] at this)
        · obtain ⟨a, pk, w⟩ := key
          refine ⟨a, ?_, w⟩
          have hM : AF.mixedPeakNeed P (.node .shave band arity ch) x.width z.width =
              ((AF.bodyOps T phi x z).map (sf_opCost P ch)).foldr max 0 := by
            rw [sf_n14b_fold P band arity ch T hT hf.1 phi x z hsh]
            simp only [AF.mixedPeakNeed, hT, ite_eq_left hf]
          rw [hM, ← sf_opv_eq P ch]
          exact pk
        · intro l θ X Z hm h
          obtain ⟨hl, hw⟩ := sf_n3i_child T phi x z hsh l θ X Z hm
          have hl' : l < arity := hf.1 ▸ hl
          have hok := AFP3.body_opsOK T phi x z hsh _ hm
          simp only [AFP3.OpOK] at hok
          obtain ⟨hX, hZ, -, -⟩ := hok
          have h1 : Disjoint X x.reserve := sf_n2_disjoint X x hX
          have h2 : Disjoint Z z.reserve := sf_n2_disjoint Z z hZ
          obtain ⟨hl2, hws'⟩ := sf_n5b_shave P band arity ch T hT hf.1 phi x z hsh hws l θ X Z hm h1 h2
          have hxL' : ∀ q ∈ X.qubits, q ∈ Ls := fun q hq => hxL q (hX q hq)
          have hzL' : ∀ q ∈ Z.qubits, q ∈ Ls := fun q hq => hzL q (hZ q hq)
          have e1 : lowerGateRec ((fun (l : ℕ) (θ : Angle) (X Z : Reg) (_ : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < phaseInputSize x z) =>
              if hl : l < arity then
                AF.lend θ X Z x z n fun x' z' => AF.mixedSignedPlanOf P (ch ⟨l, hl⟩) θ x' z' n
              else PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z)) l θ X Z h) =
              lowerGateRec (AF.mixedSignedPlanOf P (ch ⟨l, hl'⟩) θ (ExtReg.withReserve X x.reserve h1)
                (ExtReg.withReserve Z z.reserve h2) n) := by
            show lowerGateRec (if hl : l < arity then _ else _) = _
            rw [dite_eq_left hl', sf_n2b_lend P θ X Z x z n _ h1 h2]
            rfl
          rw [e1]
          have hres' : _root_.Disjoint Ls (regQubitSet (ExtReg.withReserve X x.reserve h1).reserve ∪
              regQubitSet (ExtReg.withReserve Z z.reserve h2).reserve) := hres
          obtain ⟨a, pk, w⟩ := (ih ⟨l, hl'⟩) hP θ _ _ n hws' Ls
            ((AFP3.regQubitSet_subset_iff _ _).mpr hxL')
            ((AFP3.regQubitSet_subset_iff _ _).mpr hzL') hres'
          refine ⟨a, ?_, w⟩
          rw [pk]
          have hw1 := hw
          simp only [sf_e, dite_eq_left hl']
          rfl
      · rw [sf_n1_shave_nofit P band arity ch phi x z n T hT hf]
        obtain ⟨a, pk, w⟩ := QubitCount.base_walk P.negation (P := P) (n := n) phi hx hz
        refine ⟨a, ?_, w⟩
        unfold LowGate.peakQubitsFor
        rw [pk]; simp [AF.mixedPeakNeed, hT, hf]

theorem sf_n16_shave_c (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (ih : ∀ l, sf_CWalkAt P (ch l)) : sf_CWalkAt P (.node .shave band arity ch) := by
  intro hP ctrl phi x z n hws Ls hc hx hz hres
  cases hT : P.tableAt band with
  | none =>
      rw [AF.mixedCSignedPlanOf, hT]
      obtain ⟨a, pk, w⟩ := QubitCount.cbase_walk P.negation (P := P) (n := n) ctrl phi hc hx hz
      refine ⟨a, ?_, w⟩
      unfold LowGate.peakQubitsFor
      rw [pk]; simp [AF.mixedPeakNeed, hT]
  | some T =>
      by_cases hf : arity = q T.k ∧ AF.shaveable T x.width z.width = true
      · have hsh : AF.Shaveable T x.width z.width := hf.2
        have hxL : ∀ q ∈ x.active.qubits, q ∈ Ls := (AFP3.regQubitSet_subset_iff _ _).mp hx
        have hzL : ∀ q ∈ z.active.qubits, q ∈ Ls := (AFP3.regQubitSet_subset_iff _ _).mp hz
        rw [sf_n1_cshave_fit P ctrl band arity ch phi x z n T hT hf]
        have key := sf_n14a_core P n (phaseInputSize x z)
          (fun _l θ X Z _ => PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (fun l c θ X Z _ =>
            if hl : l < arity then
              AF.cLend c θ X Z x z n fun x' z' => AF.mixedCSignedPlanOf P c (ch ⟨l, hl⟩) θ x' z' n
            else PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (sf_e P ch) (fun l _ X Z => sf_e P ch l X Z) Ls (AF.cBodyOps T ctrl phi x z)
          (fun o ho => AFP3.opInS_of_opOK Ls x.active z.active (some ctrl) hxL hzL
            (fun c hc' => by cases hc'; exact hc) o (AFP3.cBody_opsOK T ctrl phi x z hf.2 o ho))
          (fun l θ X Z hm => absurd hm (sf_n3iii_cBodyOps T ctrl phi x z hsh l θ X Z))
          (fun l c θ X Z hm => (AFP3.cBodyOps_narrow T ctrl phi x z hsh l c θ X Z hm).2)
          (fun l θ X Z hm => absurd hm (sf_n3iii_cBodyOps T ctrl phi x z hsh l θ X Z)) ?_
        · obtain ⟨a, pk, w⟩ := key
          refine ⟨a, ?_, w⟩
          have hM : AF.mixedPeakNeed P (.node .shave band arity ch) x.width z.width =
              ((AF.cBodyOps T ctrl phi x z).map (sf_opCost P ch)).foldr max 0 := by
            rw [sf_n14b_cfold P band arity ch T hT hf.1 ctrl phi x z hsh]
            simp only [AF.mixedPeakNeed, hT, ite_eq_left hf]
          rw [hM, ← sf_opv_eq P ch]
          exact pk
        · intro l c θ X Z hm h
          obtain ⟨hl, hw⟩ := sf_n3i_cchild T ctrl phi x z hsh l c θ X Z hm
          have hl' : l < arity := hf.1 ▸ hl
          have hcc : c = ctrl := (AFP3.cBodyOps_narrow T ctrl phi x z hsh l c θ X Z hm).1
          subst hcc
          have hok := AFP3.cBody_opsOK T c phi x z hsh _ hm
          simp only [AFP3.OpOK] at hok
          obtain ⟨-, hX, hZ, -, -⟩ := hok
          have h1 : Disjoint X x.reserve := sf_n2_disjoint X x hX
          have h2 : Disjoint Z z.reserve := sf_n2_disjoint Z z hZ
          obtain ⟨hl2, hws'⟩ := sf_n5b_cshave P band arity ch T hT hf.1 c phi x z hsh hws l c θ X Z hm h1 h2
          have hxL' : ∀ q ∈ X.qubits, q ∈ Ls := fun q hq => hxL q (hX q hq)
          have hzL' : ∀ q ∈ Z.qubits, q ∈ Ls := fun q hq => hzL q (hZ q hq)
          have e1 : lowerGateRec ((fun (l c : ℕ) (θ : Angle) (X Z : Reg) (_ : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < phaseInputSize x z) =>
              if hl : l < arity then
                AF.cLend c θ X Z x z n fun x' z' => AF.mixedCSignedPlanOf P c (ch ⟨l, hl⟩) θ x' z' n
              else PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)) l c θ X Z h) =
              lowerGateRec (AF.mixedCSignedPlanOf P c (ch ⟨l, hl'⟩) θ (ExtReg.withReserve X x.reserve h1)
                (ExtReg.withReserve Z z.reserve h2) n) := by
            show lowerGateRec (if hl : l < arity then _ else _) = _
            rw [dite_eq_left hl', sf_n2b_cLend P c θ X Z x z n _ h1 h2]
            rfl
          rw [e1]
          have hres' : _root_.Disjoint Ls (regQubitSet (ExtReg.withReserve X x.reserve h1).reserve ∪
              regQubitSet (ExtReg.withReserve Z z.reserve h2).reserve) := hres
          obtain ⟨a, pk, w⟩ := (ih ⟨l, hl'⟩) hP c θ _ _ n hws' Ls hc
            ((AFP3.regQubitSet_subset_iff _ _).mpr hxL')
            ((AFP3.regQubitSet_subset_iff _ _).mpr hzL') hres'
          refine ⟨a, ?_, w⟩
          rw [pk]
          simp only [sf_e, dite_eq_left hl']
          rfl
      · rw [sf_n1_cshave_nofit P ctrl band arity ch phi x z n T hT hf]
        obtain ⟨a, pk, w⟩ := QubitCount.cbase_walk P.negation (P := P) (n := n) ctrl phi hc hx hz
        refine ⟨a, ?_, w⟩
        unfold LowGate.peakQubitsFor
        rw [pk]; simp [AF.mixedPeakNeed, hT, hf]

/-- The shaved node, from the children's walks at the lent registers (N1, N2a, N3, N4, N5b, N14). -/
theorem sf_n16_shave (P : ShorLoweringPolicy) (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (ih : ∀ l, sf_WalkAt P (ch l) ∧ sf_CWalkAt P (ch l)) :
    sf_WalkAt P (.node .shave band arity ch) ∧ sf_CWalkAt P (.node .shave band arity ch) :=
  ⟨sf_n16_shave_u P band arity ch fun l => (ih l).1, sf_n16_shave_c P band arity ch fun l => (ih l).2⟩

theorem sf_n16_walk (P : ShorLoweringPolicy) (t : AF.MixedTree) : sf_WalkAt P t ∧ sf_CWalkAt P t := by
  induction t with
  | leaf => exact (sf_n16_leaf_bands P).1
  | bands m => exact (sf_n16_leaf_bands P).2 m
  | node m band arity ch ih =>
      cases m with
      | grow => exact sf_n15_grow P band arity ch ih
      | shave => exact sf_n16_shave P band arity ch ih


/-! ## node file D_ready -/




section SfdAux
open Operations AF

theorem sfd_n9_toNat_congr {Basis : Type*} [RegEncoding Basis] (r : Reg) (b b' : Basis)
    (h : ∀ q ∈ r.qubits, RegEncoding.bit q b = RegEncoding.bit q b') :
    RegEncoding.toNat r b = RegEncoding.toNat r b' := by
  have h1 := AF.uval_eq_toNat r b
  have h2 := AF.uval_eq_toNat r b'
  have h3 : AF.uval r (fun q => RegEncoding.bit q b) = AF.uval r (fun q => RegEncoding.bit q b') := by
    unfold AF.uval
    exact AF.cc_uval_congr _ _ _ 0 h
  rw [h1, h2] at h3
  exact_mod_cast h3

theorem sfd_n9_reserve_not_active (x z : ExtReg) (hxz : ExtReg.OwnedDisjoint x z) (t : ℕ)
    (ht : t ∈ x.active.qubits ++ z.active.qubits) :
    t ∉ x.reserve.qubits ∧ t ∉ z.reserve.qubits := by
  have hx := x.active_reserve_disjoint
  have hz := z.active_reserve_disjoint
  rw [Shor.Disjoint, List.disjoint_left] at hx hz
  rcases List.mem_append.mp ht with h | h
  · exact ⟨fun h' => hx h h', fun h' => hxz (List.mem_append_left _ h) (List.mem_append_right _ h')⟩
  · exact ⟨fun h' => hxz (List.mem_append_right _ h') (List.mem_append_left _ h), fun h' => hz h h'⟩

theorem sfd_n9_clean_basis_of_bits {Basis : Type*} [RegEncoding Basis] (x z : ExtReg) (t : ℕ)
    (hx : t ∉ x.reserve.qubits) (hz : t ∉ z.reserve.qubits) (b b' : Basis)
    (hb : ∀ q, q ≠ t → RegEncoding.bit q b' = RegEncoding.bit q b)
    (h : RecursiveWorkspaceCleanBasis x z b) : RecursiveWorkspaceCleanBasis x z b' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · unfold ExtReg.FreshFor FreshZero at h1 ⊢
    rw [sfd_n9_toNat_congr _ b' b (fun q hq => hb q (fun hqt => hx (hqt ▸ List.mem_of_mem_take hq)))]
    exact h1
  · unfold ExtReg.FreshFor FreshZero at h2 ⊢
    rw [sfd_n9_toNat_congr _ b' b (fun q hq => hb q (fun hqt => hz (hqt ▸ List.mem_of_mem_take hq)))]
    exact h2

end SfdAux

theorem sf_n9ii_spp (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (x z x' z' : ExtReg)
    (θ : Angle) (ψ : qs.State) (h : RecursiveWorkspaceCleanState qs x z ψ) :
    RecursiveWorkspaceCleanState qs x z (qs.eval (Gate.SignedPhaseProd θ x' z') ψ) := by
  induction h with
  | zero => rw [qs.eval_zero]; exact CleanClosure.zero
  | ket b hb => rw [PhaseSemantics.eval_SignedPhaseProd_ket]; exact CleanClosure.smul _ (CleanClosure.ket b hb)
  | add _ _ ih1 ih2 => rw [qs.eval_add]; exact CleanClosure.add ih1 ih2
  | smul a _ ih => rw [qs.eval_smul]; exact CleanClosure.smul a ih

theorem sf_n9ii_cspp (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (x z x' z' : ExtReg)
    (c : ℕ) (θ : Angle) (ψ : qs.State) (h : RecursiveWorkspaceCleanState qs x z ψ) :
    RecursiveWorkspaceCleanState qs x z (qs.eval (Gate.CSignedPhaseProd c θ x' z') ψ) := by
  induction h with
  | zero => rw [qs.eval_zero]; exact CleanClosure.zero
  | ket b hb =>
      rw [PhaseSemantics.eval_CSignedPhaseProd_ket]
      by_cases hc : RegEncoding.bit c b
      · rw [ite_eq_left hc]; exact CleanClosure.smul _ (CleanClosure.ket b hb)
      · rw [ite_eq_right hc]; exact CleanClosure.ket b hb
  | add _ _ ih1 ih2 => rw [qs.eval_add]; exact CleanClosure.add ih1 ih2
  | smul a _ ih => rw [qs.eval_smul]; exact CleanClosure.smul a ih

theorem sf_n9i_cnot (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (x z : ExtReg)
    (hown : ExtReg.OwnedDisjoint x z) (c t : ℕ)
    (_hc : c ∈ x.active.qubits ++ z.active.qubits) (ht : t ∈ x.active.qubits ++ z.active.qubits)
    (ψ : qs.State) (h : RecursiveWorkspaceCleanState qs x z ψ) :
    RecursiveWorkspaceCleanState qs x z (qs.eval (Gate.CNOT c t) ψ) := by
  obtain ⟨hx, hz⟩ := sfd_n9_reserve_not_active x z hown t ht
  induction h with
  | zero => rw [qs.eval_zero]; exact CleanClosure.zero
  | ket b hb =>
      rw [ClassicalReversibleSemantics.eval_CNOT_ket]
      exact CleanClosure.ket _ (sfd_n9_clean_basis_of_bits x z t hx hz b _
        (fun q hq => LowerGateClass.bit_cnotBasis_of_ne_target c t q b hq) hb)
  | add _ _ ih1 ih2 => rw [qs.eval_add]; exact CleanClosure.add ih1 ih2
  | smul a _ ih => rw [qs.eval_smul]; exact CleanClosure.smul a ih

theorem sf_n9i_toffoli (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (x z : ExtReg)
    (hown : ExtReg.OwnedDisjoint x z) (a b t : ℕ)
    (_ha : a ∈ x.active.qubits ++ z.active.qubits) (_hb : b ∈ x.active.qubits ++ z.active.qubits)
    (ht : t ∈ x.active.qubits ++ z.active.qubits)
    (ψ : qs.State) (h : RecursiveWorkspaceCleanState qs x z ψ) :
    RecursiveWorkspaceCleanState qs x z (qs.eval (Gate.Toffoli a b t) ψ) := by
  obtain ⟨hx, hz⟩ := sfd_n9_reserve_not_active x z hown t ht
  induction h with
  | zero => rw [qs.eval_zero]; exact CleanClosure.zero
  | ket b' hb' =>
      rw [ClassicalReversibleSemantics.eval_Toffoli_ket]
      exact CleanClosure.ket _ (sfd_n9_clean_basis_of_bits x z t hx hz b' _
        (fun q hq => LowerGateClass.bit_toffoliBasis_of_ne_target a b t q b' hq) hb')
  | add _ _ ih1 ih2 => rw [qs.eval_add]; exact CleanClosure.add ih1 ih2
  | smul a _ ih => rw [qs.eval_smul]; exact CleanClosure.smul a ih

theorem sf_n9_cleanClosure_mono (qs : QSemantics) [RegEncoding qs.Basis] {P Q : qs.Basis → Prop}
    (hPQ : ∀ b, P b → Q b) (ψ : qs.State) (h : CleanClosure P ψ) : CleanClosure Q ψ := by
  induction h with
  | zero => exact CleanClosure.zero
  | ket b hb => exact CleanClosure.ket b (hPQ b hb)
  | add _ _ ih1 ih2 => exact CleanClosure.add ih1 ih2
  | smul a _ ih => exact CleanClosure.smul a ih

section SfdAux2
open Operations AF

theorem sfd_n9_eval_op_clean (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    (x z : ExtReg) (hxz : ExtReg.OwnedDisjoint x z) (ctrl : Option ℕ) (o : Op)
    (ho : AFP3.OpOK x.active z.active ctrl o) {ψ : qs.State}
    (h : RecursiveWorkspaceCleanState qs x z ψ) :
    RecursiveWorkspaceCleanState qs x z (qs.eval o.gate ψ) := by
  cases o with
  | cnot c t => exact sf_n9i_cnot qs x z hxz c t ho.1 ho.2 ψ h
  | tof a' b' t => exact sf_n9i_toffoli qs x z hxz a' b' t ho.1 ho.2.1 ho.2.2 ψ h
  | tap θ a b => exact sf_n9ii_spp qs x z _ _ θ ψ h
  | ctap θ c a b => exact sf_n9ii_cspp qs x z _ _ c θ ψ h
  | child l θ X Z => exact sf_n9ii_spp qs x z _ _ θ ψ h
  | cchild l c θ X Z => exact sf_n9ii_cspp qs x z _ _ c θ ψ h

theorem sfd_n10_opsPlan_ready (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) (n bound : ℕ)
    (rec : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (Inv : qs.State → Prop) (ops : List Op)
    (hinv : ∀ o ∈ ops, ∀ ψ, Inv ψ → Inv (qs.eval o.gate ψ))
    (hrec : ∀ l θ X Z, Op.child l θ X Z ∈ ops → ∀ (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      ∀ ψ, Inv ψ → PhaseLoweringOffersReady qs (rec l θ X Z h) ψ)
    (hcrec : ∀ l c θ X Z, Op.cchild l c θ X Z ∈ ops → ∀ (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      ∀ ψ, Inv ψ → PhaseLoweringOffersReady qs (crec l c θ X Z h) ψ) :
    ∀ ψ, Inv ψ → PhaseLoweringOffersReady qs (opsPlan P n bound rec crec ops) ψ := by
  induction ops with
  | nil => intro ψ _; trivial
  | cons o os ih =>
    intro ψ hψ
    have hleft : PhaseLoweringOffersReady qs (opPlan P n bound rec crec o) ψ := by
      cases o with
      | cnot c t => trivial
      | tof a b t => trivial
      | tap θ a b => trivial
      | ctap θ c a b => trivial
      | child l θ X Z =>
        by_cases h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
        · have e : opPlan P n bound rec crec (.child l θ X Z) = rec l θ X Z h := by
            simp [opPlan, h]; rfl
          rw [e]; exact hrec l θ X Z (List.mem_cons_self ..) h ψ hψ
        · have e : opPlan P n bound rec crec (.child l θ X Z) =
              PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
            simp [opPlan, h]; rfl
          rw [e]; trivial
      | cchild l c θ X Z =>
        by_cases h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
        · have e : opPlan P n bound rec crec (.cchild l c θ X Z) = crec l c θ X Z h := by
            simp [opPlan, h]; rfl
          rw [e]; exact hcrec l c θ X Z (List.mem_cons_self ..) h ψ hψ
        · have e : opPlan P n bound rec crec (.cchild l c θ X Z) =
              PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
            simp [opPlan, h]; rfl
          rw [e]; trivial
    refine ⟨hleft, ih (fun o' ho' => hinv o' (List.mem_cons_of_mem _ ho'))
      (fun l θ X Z hm => hrec l θ X Z (List.mem_cons_of_mem _ hm))
      (fun l c θ X Z hm => hcrec l c θ X Z (List.mem_cons_of_mem _ hm)) _ ?_⟩
    rw [evalL_lowerGateRec_correct_offers qs hP _ ψ hleft]
    exact hinv o (List.mem_cons_self ..) ψ hψ

end SfdAux2

theorem sf_n10_opsPlan_ready (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) (n bound : ℕ)
    (rec : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (x z : ExtReg) (hown : ExtReg.OwnedDisjoint x z) (ctrl : Option ℕ) (ops : List AF.Op)
    (hops : ∀ o ∈ ops, AFP3.OpOK x.active z.active ctrl o)
    (hrec : ∀ l θ X Z, AF.Op.child l θ X Z ∈ ops → ∀ (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      ∀ ψ', RecursiveWorkspaceCleanState qs x z ψ' → PhaseLoweringOffersReady qs (rec l θ X Z h) ψ')
    (hcrec : ∀ l c θ X Z, AF.Op.cchild l c θ X Z ∈ ops → ∀ (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      ∀ ψ', RecursiveWorkspaceCleanState qs x z ψ' → PhaseLoweringOffersReady qs (crec l c θ X Z h) ψ') :
    ∀ ψ, RecursiveWorkspaceCleanState qs x z ψ →
      PhaseLoweringOffersReady qs (AF.opsPlan P n bound rec crec ops) ψ := by
  exact sfd_n10_opsPlan_ready qs P hP n bound rec crec (fun ψ => RecursiveWorkspaceCleanState qs x z ψ) ops
    (fun o ho ψ hψ => sfd_n9_eval_op_clean qs x z hown ctrl o (hops o ho) hψ) hrec hcrec

section SfdAux3
open Operations AF

theorem sfd_n8_opsPlan_stepsOK (P : ShorLoweringPolicy) (n bound : ℕ)
    (rec : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (ops : List Op)
    (hrec : ∀ l θ X Z, Op.child l θ X Z ∈ ops → ∀ (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      (rec l θ X Z h).StepsOK)
    (hcrec : ∀ l c θ X Z, Op.cchild l c θ X Z ∈ ops → ∀ (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      (crec l c θ X Z h).StepsOK) :
    (opsPlan P n bound rec crec ops).StepsOK := by
  induction ops with
  | nil => trivial
  | cons o os ih =>
    refine ⟨?_, ih (fun l θ X Z hm => hrec l θ X Z (List.mem_cons_of_mem _ hm))
      (fun l c θ X Z hm => hcrec l c θ X Z (List.mem_cons_of_mem _ hm))⟩
    cases o with
    | cnot c t => trivial
    | tof a b t => trivial
    | tap θ a b => trivial
    | ctap θ c a b => trivial
    | child l θ X Z =>
      by_cases h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
      · have e : opPlan P n bound rec crec (.child l θ X Z) = rec l θ X Z h := by
          simp [opPlan, h]; rfl
        rw [e]; exact hrec l θ X Z (List.mem_cons_self ..) h
      · have e : opPlan P n bound rec crec (.child l θ X Z) =
            PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
          simp [opPlan, h]; rfl
        rw [e]; trivial
    | cchild l c θ X Z =>
      by_cases h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
      · have e : opPlan P n bound rec crec (.cchild l c θ X Z) = crec l c θ X Z h := by
          simp [opPlan, h]; rfl
        rw [e]; exact hcrec l c θ X Z (List.mem_cons_self ..) h
      · have e : opPlan P n bound rec crec (.cchild l c θ X Z) =
            PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
          simp [opPlan, h]; rfl
        rw [e]; trivial

end SfdAux3

theorem sf_n8_stepsOK (P : ShorLoweringPolicy) :
    ∀ (t : AF.MixedTree) (phi : Angle) (x z : ExtReg) (n : ℕ),
      WorkspaceOKOf (AF.mixedNeed P t) x z → (AF.mixedSignedPlanOf P t phi x z n).StepsOK := by
  intro t
  induction t with
  | leaf => intro phi x z n _; trivial
  | bands m =>
      intro phi x z n hws
      cases m with
      | grow =>
          exact (Policy.signedPlanOf_valid P phi x z n (workspaceOKOf_policy_iff.mp hws) _ rfl).stepsOK
      | shave => exact (AFP3.n7_shape P phi x z n _ rfl).1
  | node mode band arity ch ih =>
      intro phi x z n hws
      cases mode with
      | grow =>
          have hx : (Tree.nodeNeed P.widthRule arity (fun l w => AF.mixedReserveNeed P (ch l) w w)
              x.width z.width (P.tableAt band)).1 ≤ x.capacity := hws.x_reserve_sufficient
          have hz : (Tree.nodeNeed P.widthRule arity (fun l w => AF.mixedReserveNeed P (ch l) w w)
              x.width z.width (P.tableAt band)).2 ≤ z.capacity := hws.z_reserve_sufficient
          rw [sf_n1_grow]
          exact Tree.nodePlan_stepsOK phi x z n
            (fun l θ x' z' n' hch => ih l θ x' z' n' (sf_n5a_grow P (ch l) x' z' hch))
            hws.owned_disjoint _ (fun T hT => ShorLoweringPolicy.offers_of_tableAt hT) hx hz
      | shave =>
          rcases hT : P.tableAt band with _ | T
          · rw [sf_n1_shave_none P band arity ch phi x z n hT]; trivial
          · by_cases hs : arity = q T.k ∧ AF.shaveable T x.width z.width = true
            · rw [sf_n1_shave_fit P band arity ch phi x z n T hT hs]
              have hok := AFP3.body_opsOK T phi x z hs.2
              refine sfd_n8_opsPlan_stepsOK P n _ _ _ _ ?_ ?_
              · intro l θ X Z hm hlt
                obtain ⟨hR, hS, -, -⟩ := hok _ hm
                have h1 := sf_n2_disjoint X x hR
                have h2 := sf_n2_disjoint Z z hS
                obtain ⟨hl, hw5⟩ := sf_n5b_shave P band arity ch T hT hs.1 phi x z hs.2 hws l θ X Z hm h1 h2
                show PhaseLoweringPlan.StepsOK (if hl : l < arity then _ else _)
                rw [dite_eq_left hl, sf_n2b_lend P θ X Z x z n _ h1 h2]
                exact ih ⟨l, hl⟩ θ _ _ n hw5
              · intro l c θ X Z hm hlt; trivial
            · rw [sf_n1_shave_nofit P band arity ch phi x z n T hT hs]; trivial

theorem sf_n8_cstepsOK (P : ShorLoweringPolicy) (ctrl : ℕ) :
    ∀ (t : AF.MixedTree) (phi : Angle) (x z : ExtReg) (n : ℕ),
      CWorkspaceOKOf (AF.mixedNeed P t) ctrl x z → (AF.mixedCSignedPlanOf P ctrl t phi x z n).StepsOK := by
  intro t
  induction t with
  | leaf => intro phi x z n _; trivial
  | bands m =>
      intro phi x z n hws
      cases m with
      | grow =>
          exact (Policy.cSignedPlanOf_valid P ctrl phi x z n (cWorkspaceOKOf_policy_iff.mp hws) _ rfl).stepsOK
      | shave => exact (AFP3.n7_cshape P ctrl phi x z n _ rfl).1
  | node mode band arity ch ih =>
      intro phi x z n hws
      cases mode with
      | grow =>
          have hx : (Tree.nodeNeed P.widthRule arity (fun l w => AF.mixedReserveNeed P (ch l) w w)
              x.width z.width (P.tableAt band)).1 ≤ x.capacity := hws.x_reserve_sufficient
          have hz : (Tree.nodeNeed P.widthRule arity (fun l w => AF.mixedReserveNeed P (ch l) w w)
              x.width z.width (P.tableAt band)).2 ≤ z.capacity := hws.z_reserve_sufficient
          rw [sf_n1_cgrow]
          exact Tree.cNodePlan_stepsOK ctrl phi x z n
            (fun l θ x' z' n' hch hc' => ih l θ x' z' n' (sf_n5a_cgrow P (ch l) ctrl x' z' hch hc'))
            hws.owned_disjoint hws.control_disjoint _
            (fun T hT => ShorLoweringPolicy.offers_of_tableAt hT) hx hz
      | shave =>
          rcases hT : P.tableAt band with _ | T
          · rw [sf_n1_cshave_none P ctrl band arity ch phi x z n hT]; trivial
          · by_cases hs : arity = q T.k ∧ AF.shaveable T x.width z.width = true
            · rw [sf_n1_cshave_fit P ctrl band arity ch phi x z n T hT hs]
              have hok := AFP3.cBody_opsOK T ctrl phi x z hs.2
              refine sfd_n8_opsPlan_stepsOK P n _ _ _ _ ?_ ?_
              · intro l θ X Z hm hlt; trivial
              · intro l c θ X Z hm hlt
                obtain ⟨hctl, hR, hS, -, -⟩ := hok _ hm
                have hcc : c = ctrl := (Option.some.inj hctl).symm
                subst hcc
                have h1 := sf_n2_disjoint X x hR
                have h2 := sf_n2_disjoint Z z hS
                obtain ⟨hl, hw5⟩ := sf_n5b_cshave P band arity ch T hT hs.1 c phi x z hs.2 hws l c θ X Z hm h1 h2
                show PhaseLoweringPlan.StepsOK (if hl : l < arity then _ else _)
                rw [dite_eq_left hl, sf_n2b_cLend P c θ X Z x z n _ h1 h2]
                exact ih ⟨l, hl⟩ θ _ _ n hw5
            · rw [sf_n1_cshave_nofit P ctrl band arity ch phi x z n T hT hs]; trivial

/-! ## N11. Readiness at the path-maximum reserve (generalised over the plan index `n`) -/

/-- Plan-level readiness of tree `t` at every layout, clean state and plan index `n`. -/
def sf_ReadyAt (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (t : AF.MixedTree) : Prop :=
  P.Admissible → ∀ (phi : Angle) (x z : ExtReg) (n : ℕ) (ψ : qs.State),
    WorkspaceOKOf (AF.mixedNeed P t) x z → RecursiveWorkspaceCleanState qs x z ψ →
    PhaseLoweringOffersReady qs (AF.mixedSignedPlanOf P t phi x z n) ψ

def sf_CReadyAt (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (t : AF.MixedTree) : Prop :=
  P.Admissible → ∀ (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ) (ψ : qs.State),
    CWorkspaceOKOf (AF.mixedNeed P t) ctrl x z → RecursiveWorkspaceCleanState qs x z ψ →
    PhaseLoweringOffersReady qs (AF.mixedCSignedPlanOf P ctrl t phi x z n) ψ

section Ready
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  (P : ShorLoweringPolicy)

theorem sf_n11_leaf : sf_ReadyAt qs P .leaf ∧ sf_CReadyAt qs P .leaf := by
  refine ⟨fun _ phi x z n ψ _ _ => ?_, fun _ ctrl phi x z n ψ _ _ => ?_⟩
  · show PhaseLoweringOffersReady qs (PhaseLoweringPlan.signedBase phi x z) ψ
    trivial
  · show PhaseLoweringOffersReady qs (PhaseLoweringPlan.cSignedBase ctrl phi x z) ψ
    trivial

theorem sf_n11_bands (m : AF.Mode) : sf_ReadyAt qs P (.bands m) ∧ sf_CReadyAt qs P (.bands m) := by
  cases m with
  | grow =>
    refine ⟨fun hP phi x z n ψ hws hc => ?_, fun hP ctrl phi x z n ψ hws hc => ?_⟩
    · exact Tree.signedPlanOf_ready qs P hP ShorLoweringTree.bands phi x z n ψ
        (Tree.workspaceOK_bands_iff.mpr (workspaceOKOf_policy_iff.mp hws)) hc
    · exact Tree.cSignedPlanOf_ready qs P hP ShorLoweringTree.bands ctrl phi x z n ψ
        (Tree.cWorkspaceOK_bands_iff.mpr (cWorkspaceOKOf_policy_iff.mp hws)) hc
  | shave =>
    refine ⟨fun hP phi x z n ψ hws hc => ?_, fun hP ctrl phi x z n ψ hws hc => ?_⟩
    · exact AF.signedPlanOf_ready qs P hP phi x z n _ rfl ψ hws.owned_disjoint
    · exact AF.cSignedPlanOf_ready qs P hP ctrl phi x z n _ rfl ψ hws.owned_disjoint hws.control_disjoint

theorem sf_n11_grow (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (ih : ∀ l, sf_ReadyAt qs P (ch l) ∧ sf_CReadyAt qs P (ch l)) :
    sf_ReadyAt qs P (.node .grow band arity ch) ∧ sf_CReadyAt qs P (.node .grow band arity ch) := by
  refine ⟨?_, ?_⟩
  · intro hP phi x z n ψ hws hclean
    have hsteps := sf_n8_stepsOK P (.node .grow band arity ch) phi x z n hws
    have hx : (Tree.nodeNeed P.widthRule arity (fun l w => AF.mixedReserveNeed P (ch l) w w)
        x.width z.width (P.tableAt band)).1 ≤ x.capacity := hws.x_reserve_sufficient
    have hz : (Tree.nodeNeed P.widthRule arity (fun l w => AF.mixedReserveNeed P (ch l) w w)
        x.width z.width (P.tableAt band)).2 ≤ z.capacity := hws.z_reserve_sufficient
    rw [sf_n1_grow] at hsteps ⊢
    induction hclean with
    | zero => exact PhaseLoweringOffersReady.zero_of_stepsOK qs _ hsteps
    | ket b hb =>
        exact Tree.nodePlan_ready_ket qs hP phi x z n
          (fun l theta x' z' n' b' hch hcl' =>
            (ih l).1 hP theta x' z' n' (qs.ket b') (sf_n5a_grow P (ch l) x' z' hch)
              (CleanClosure.ket b' hcl'))
          b hws.owned_disjoint hb _ (fun T hT => ShorLoweringPolicy.offers_of_tableAt hT) hx hz
    | add _ _ ih1 ih2 => exact PhaseLoweringOffersReady.add qs _ ih1 ih2
    | smul a _ ih1 => exact PhaseLoweringOffersReady.smul qs _ a ih1
  · intro hP ctrl phi x z n ψ hws hclean
    have hsteps := sf_n8_cstepsOK P ctrl (.node .grow band arity ch) phi x z n hws
    have hx : (Tree.nodeNeed P.widthRule arity (fun l w => AF.mixedReserveNeed P (ch l) w w)
        x.width z.width (P.tableAt band)).1 ≤ x.capacity := hws.x_reserve_sufficient
    have hz : (Tree.nodeNeed P.widthRule arity (fun l w => AF.mixedReserveNeed P (ch l) w w)
        x.width z.width (P.tableAt band)).2 ≤ z.capacity := hws.z_reserve_sufficient
    rw [sf_n1_cgrow] at hsteps ⊢
    induction hclean with
    | zero => exact PhaseLoweringOffersReady.zero_of_stepsOK qs _ hsteps
    | ket b hb =>
        exact Tree.cNodePlan_ready_ket qs hP ctrl phi x z n
          (fun l theta x' z' n' b' hch hctrl' hcl' =>
            (ih l).2 hP ctrl theta x' z' n' (qs.ket b') (sf_n5a_cgrow P (ch l) ctrl x' z' hch hctrl')
              (CleanClosure.ket b' hcl'))
          b hws.owned_disjoint hws.control_disjoint hb _
          (fun T hT => ShorLoweringPolicy.offers_of_tableAt hT) hx hz
    | add _ _ ih1 ih2 => exact PhaseLoweringOffersReady.add qs _ ih1 ih2
    | smul a _ ih1 => exact PhaseLoweringOffersReady.smul qs _ a ih1

theorem sf_n11_shave (band arity : ℕ) (ch : Fin arity → AF.MixedTree)
    (ih : ∀ l, sf_ReadyAt qs P (ch l) ∧ sf_CReadyAt qs P (ch l)) :
    sf_ReadyAt qs P (.node .shave band arity ch) ∧ sf_CReadyAt qs P (.node .shave band arity ch) := by
  refine ⟨?_, ?_⟩
  · intro hP phi x z n ψ hws hclean
    rcases hT : P.tableAt band with _ | T
    · rw [sf_n1_shave_none P band arity ch phi x z n hT]; trivial
    · by_cases hs : arity = q T.k ∧ AF.shaveable T x.width z.width = true
      · rw [sf_n1_shave_fit P band arity ch phi x z n T hT hs]
        have hok := AFP3.body_opsOK T phi x z hs.2
        refine ⟨?_, AF.eval_eq_SPP_of_run qs (AF.body T phi x z) (AFP3.n4_frag_opsGate _) phi x z
          (fun s => AF.body_run T phi x z (hP.of_offers (ShorLoweringPolicy.offers_of_tableAt hT)).1 hs.2
            (AFP3.activeDisjoint_of_owned x z hws.owned_disjoint) s) ψ⟩
        refine sf_n10_opsPlan_ready qs P hP n (phaseInputSize x z) _ _ x z hws.owned_disjoint none
          (AF.bodyOps T phi x z) hok ?_ ?_ ψ hclean
        · intro l θ X Z hm hlt ψ' hψ'
          obtain ⟨hR, hS, -, -⟩ := hok _ hm
          have h1 := sf_n2_disjoint X x hR
          have h2 := sf_n2_disjoint Z z hS
          obtain ⟨hl, hw5⟩ := sf_n5b_shave P band arity ch T hT hs.1 phi x z hs.2 hws l θ X Z hm h1 h2
          show PhaseLoweringOffersReady qs (if hl : l < arity then _ else _) ψ'
          rw [dite_eq_left hl, sf_n2b_lend P θ X Z x z n _ h1 h2]
          exact ⟨(ih ⟨l, hl⟩).1 hP θ _ _ n ψ' hw5 hψ',
            sf_n9_cleanClosure_mono qs (fun b _ => ⟨rfl, rfl⟩) ψ' hψ'⟩
        · intro l c θ X Z hm hlt ψ' hψ'; trivial
      · rw [sf_n1_shave_nofit P band arity ch phi x z n T hT hs]; trivial
  · intro hP ctrl phi x z n ψ hws hclean
    rcases hT : P.tableAt band with _ | T
    · rw [sf_n1_cshave_none P ctrl band arity ch phi x z n hT]; trivial
    · by_cases hs : arity = q T.k ∧ AF.shaveable T x.width z.width = true
      · rw [sf_n1_cshave_fit P ctrl band arity ch phi x z n T hT hs]
        have hok := AFP3.cBody_opsOK T ctrl phi x z hs.2
        refine ⟨?_, AF.eval_eq_CSPP_of_run qs (AF.cBody T ctrl phi x z) (AFP3.n4_frag_opsGate _) ctrl phi x z
          (fun s => AF.cBody_run T ctrl phi x z (hP.of_offers (ShorLoweringPolicy.offers_of_tableAt hT)).1 hs.2
            (AFP3.activeDisjoint_of_owned x z hws.owned_disjoint)
            (fun h' => hws.control_disjoint.1 (List.mem_append_left _ h'))
            (fun h' => hws.control_disjoint.2 (List.mem_append_left _ h')) s) ψ⟩
        refine sf_n10_opsPlan_ready qs P hP n (phaseInputSize x z) _ _ x z hws.owned_disjoint (some ctrl)
          (AF.cBodyOps T ctrl phi x z) hok ?_ ?_ ψ hclean
        · intro l θ X Z hm hlt ψ' hψ'; trivial
        · intro l c θ X Z hm hlt ψ' hψ'
          obtain ⟨hctl, hR, hS, -, -⟩ := hok _ hm
          have hcc : c = ctrl := (Option.some.inj hctl).symm
          subst hcc
          have h1 := sf_n2_disjoint X x hR
          have h2 := sf_n2_disjoint Z z hS
          obtain ⟨hl, hw5⟩ := sf_n5b_cshave P band arity ch T hT hs.1 c phi x z hs.2 hws l c θ X Z hm h1 h2
          show PhaseLoweringOffersReady qs (if hl : l < arity then _ else _) ψ'
          rw [dite_eq_left hl, sf_n2b_cLend P c θ X Z x z n _ h1 h2]
          exact ⟨(ih ⟨l, hl⟩).2 hP c θ _ _ n ψ' hw5 hψ',
            sf_n9_cleanClosure_mono qs (fun b _ => ⟨rfl, rfl⟩) ψ' hψ'⟩
      · rw [sf_n1_cshave_nofit P ctrl band arity ch phi x z n T hT hs]; trivial

theorem sf_n11_ready (t : AF.MixedTree) : sf_ReadyAt qs P t ∧ sf_CReadyAt qs P t := by
  induction t with
  | leaf => exact sf_n11_leaf qs P
  | bands m => exact sf_n11_bands qs P m
  | node mode band arity ch ih =>
      cases mode with
      | grow => exact sf_n11_grow qs P band arity ch ih
      | shave => exact sf_n11_shave qs P band arity ch ih

end Ready


/-! ## node file E_foot -/




/-! ## N12. Footprint with an ambient support set -/

/-- `PhaseLoweringPlan.ViaOK` with an ambient qubit set `S`: a `signedVia`/`cSignedVia` child's support
lies in the parent's gate support or in `S` (the lent reserves are in the ancestors' owned qubits). -/
def sf_ViaOKS (S : Set ℕ) {P : ShorLoweringPolicy} {initSize : ℕ} {U : Gate}
    (plan : PhaseLoweringPlan P initSize U) : Prop := by
  induction plan with
  | id initSize => exact True
  | seq left right okLeft okRight => exact okLeft ∧ okRight
  | H initSize qbit => exact True
  | X initSize qbit => exact True
  | ShiftL initSize r n => exact True
  | ShiftR initSize r n => exact True
  | Negate initSize r => exact True
  | AddScaled initSize dst src negSrc shift => exact True
  | zeroExtend initSize r n => exact True
  | signExtend initSize r n => exact True
  | zeroDealloc initSize r n => exact True
  | signDealloc initSize r n => exact True
  | RadixReverse initSize r m => exact True
  | signedBase phi x z => exact True
  | signedStep phi x z T layout child okChild => exact okChild
  | cSignedBase ctrl phi x z => exact True
  | cSignedStep ctrl phi x z T layout child okChild => exact okChild
  | signedVia phi x z x' z' child okChild =>
      exact (∀ p ∈ (Gate.SignedPhaseProd phi x' z').qubitSupport,
        p ∈ (Gate.SignedPhaseProd phi x z).qubitSupport ∨ p ∈ S) ∧ okChild
  | cSignedVia ctrl phi x z x' z' child okChild =>
      exact (∀ p ∈ (Gate.CSignedPhaseProd ctrl phi x' z').qubitSupport,
        p ∈ (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport ∨ p ∈ S) ∧ okChild
  | CNOT initSize c t => exact True
  | Toffoli initSize c₁ c₂ t => exact True
  | signedBy phi x z G child okChild =>
      exact (∀ p ∈ G.qubitSupport, p ∈ (Gate.SignedPhaseProd phi x z).qubitSupport) ∧ okChild
  | cSignedBy ctrl phi x z G child okChild =>
      exact (∀ p ∈ G.qubitSupport, p ∈ (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport) ∧ okChild

/-- `ViaOK` implies `ViaOKS S` for every `S`. -/
theorem sf_n12_viaOK_toS (S : Set ℕ) {P : ShorLoweringPolicy} {n : ℕ} {U : Gate}
    (plan : PhaseLoweringPlan P n U) (h : plan.ViaOK) : sf_ViaOKS S plan := by
  induction plan with
  | id initSize => trivial
  | seq left right ihL ihR => exact ⟨ihL h.1, ihR h.2⟩
  | H initSize qbit => trivial
  | X initSize qbit => trivial
  | ShiftL initSize r n => trivial
  | ShiftR initSize r n => trivial
  | Negate initSize r => trivial
  | AddScaled initSize dst src negSrc shift => trivial
  | zeroExtend initSize r n => trivial
  | signExtend initSize r n => trivial
  | zeroDealloc initSize r n => trivial
  | signDealloc initSize r n => trivial
  | RadixReverse initSize r m => trivial
  | signedBase phi x z => trivial
  | signedStep phi x z T layout child ih => exact ih h
  | cSignedBase ctrl phi x z => trivial
  | cSignedStep ctrl phi x z T layout child ih => exact ih h
  | signedVia phi x z x' z' child ih => exact ⟨fun p hp => Or.inl (h.1 p hp), ih h.2⟩
  | cSignedVia ctrl phi x z x' z' child ih => exact ⟨fun p hp => Or.inl (h.1 p hp), ih h.2⟩
  | CNOT initSize c t => trivial
  | Toffoli initSize c₁ c₂ t => trivial
  | signedBy phi x z G child ih => exact ⟨h.1, ih h.2⟩
  | cSignedBy ctrl phi x z G child ih => exact ⟨h.1, ih h.2⟩

open Gate Operations Readout in
/-- The footprint core with the ambient set (copy-adapt of `Readout.lowerGateRec_lowFootprint_of`). -/
theorem sf_n12_lowFoot (S : Set ℕ) {P : ShorLoweringPolicy} {n : ℕ} {U : Gate}
    (plan : PhaseLoweringPlan P n U) (hs : plan.StepsOK) (hvia : sf_ViaOKS S plan) :
    ∀ p ∈ (lowerGateRec plan).lowFootprint, p ∈ U.qubitSupport ∨ p ∈ S := by
  have hact : ∀ (e : ExtReg) (p : ℕ), p ∈ e.active.qubits → p ∈ e.ownedQubits :=
    fun e p h => List.mem_append_left _ h
  induction plan with
  | id => intro p hp; simp [lowerGateRec, LowGate.lowFootprint] at hp
  | seq left right ihL ihR =>
    intro p hp
    simp only [lowerGateRec, LowGate.lowFootprint, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact (ihL hs.1 hvia.1 p hp).imp_left Or.inl
    · exact (ihR hs.2 hvia.2 p hp).imp_left Or.inr
  | H _ b => intro p hp; exact Or.inl (by simpa [lowerGateRec, LowGate.lowFootprint, Gate.qubitSupport] using hp)
  | X _ b => intro p hp; exact Or.inl (by simpa [lowerGateRec, LowGate.lowFootprint, Gate.qubitSupport] using hp)
  | ShiftL _ r m | ShiftR _ r m | Negate _ r =>
    intro p hp
    simp only [lowerGateRec, LowGate.lowFootprint, extRegActiveQubits, List.mem_toFinset] at hp
    exact Or.inl (hact r p hp)
  | AddScaled _ d s b m =>
    intro p hp
    simp only [lowerGateRec, LowGate.lowFootprint, extRegActiveQubits, Finset.mem_union,
      List.mem_toFinset] at hp
    rcases hp with hp | hp
    · exact Or.inl (Or.inl (hact d p hp))
    · exact Or.inl (Or.inr (hact s p hp))
  | zeroExtend _ r m | signExtend _ r m | signDealloc _ r m =>
    intro p hp; exact Or.inl (mem_owned_of_grow' hp)
  | zeroDealloc _ r m => intro p hp; simp [lowerGateRec, LowGate.lowFootprint] at hp
  | RadixReverse _ r m =>
    intro p hp
    simp only [lowerGateRec, LowGate.lowFootprint, List.mem_toFinset] at hp
    exact Or.inl hp
  | signedBase phi x z =>
    intro p hp
    rcases foot_naiveSigned phi x z p hp with h | h
    · exact Or.inl (Or.inl (hact x p h))
    · exact Or.inl (Or.inr (hact z p h))
  | signedStep phi x z T layout child ih =>
    intro p hp
    exact (ih hs.2 hvia p hp).imp_left (support_compiledSignedPhaseGateBy hs.1.2.2.1 ·)
  | cSignedBase c phi x z =>
    intro p hp
    rcases foot_naiveCSigned c phi x z p hp with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl (hact x p h)))
    · exact Or.inl (Or.inr (Or.inr (hact z p h)))
  | cSignedStep c phi x z T layout child ih =>
    intro p hp
    rcases ih hs.2 hvia p hp with h | h
    · rcases support_controlPhaseLeaves c
        (compiledSignedPhaseGateBy P.widthRule T.k T.hk T.pts T.hpts T.ops phi x z layout) p h with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inl (Or.inr (support_compiledSignedPhaseGateBy hs.1.1.2.2.1 h'))
    · exact Or.inr h
  | signedVia phi x z x' z' child ih =>
    intro p hp
    rcases ih hs hvia.2 p hp with h | h
    · exact hvia.1 p h
    · exact Or.inr h
  | cSignedVia c phi x z x' z' child ih =>
    intro p hp
    rcases ih hs hvia.2 p hp with h | h
    · exact hvia.1 p h
    · exact Or.inr h
  | CNOT _ c t => intro p hp; exact Or.inl (by simpa [lowerGateRec, LowGate.lowFootprint, Gate.qubitSupport] using hp)
  | Toffoli _ c₁ c₂ t =>
    intro p hp; exact Or.inl (by simpa [lowerGateRec, LowGate.lowFootprint, Gate.qubitSupport] using hp)
  | signedBy phi x z G child ih =>
    intro p hp
    rcases ih hs hvia.2 p hp with h | h
    · exact Or.inl (hvia.1 p h)
    · exact Or.inr h
  | cSignedBy c phi x z G child ih =>
    intro p hp
    rcases ih hs hvia.2 p hp with h | h
    · exact Or.inl (hvia.1 p h)
    · exact Or.inr h

open Gate Operations Readout in
theorem sf_n12_ownedFoot (S : Set ℕ) {P : ShorLoweringPolicy} {n : ℕ} {U : Gate}
    (plan : PhaseLoweringPlan P n U) (hs : plan.StepsOK) (hvia : sf_ViaOKS S plan) :
    ∀ p ∈ (lowerGateRec plan).ownedFoot, p ∈ U.qubitSupport ∨ p ∈ S := by
  have hact : ∀ (e : ExtReg) (p : ℕ), p ∈ e.active.qubits → p ∈ e.ownedQubits :=
    fun e p h => List.mem_append_left _ h
  induction plan with
  | id => intro p hp; simp [lowerGateRec, LowGate.ownedFoot] at hp
  | seq left right ihL ihR =>
    intro p hp
    simp only [lowerGateRec, LowGate.ownedFoot, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact (ihL hs.1 hvia.1 p hp).imp_left Or.inl
    · exact (ihR hs.2 hvia.2 p hp).imp_left Or.inr
  | H _ b => intro p hp; exact Or.inl (by simpa [lowerGateRec, LowGate.ownedFoot, Gate.qubitSupport] using hp)
  | X _ b => intro p hp; exact Or.inl (by simpa [lowerGateRec, LowGate.ownedFoot, Gate.qubitSupport] using hp)
  | ShiftL _ r m | ShiftR _ r m | Negate _ r =>
    intro p hp
    simp only [lowerGateRec, LowGate.ownedFoot, extRegActiveQubits, List.mem_toFinset] at hp
    exact Or.inl (hact r p hp)
  | AddScaled _ d s b m =>
    intro p hp
    simp only [lowerGateRec, LowGate.ownedFoot, extRegActiveQubits, Finset.mem_union,
      List.mem_toFinset] at hp
    rcases hp with hp | hp
    · exact Or.inl (Or.inl (hact d p hp))
    · exact Or.inl (Or.inr (hact s p hp))
  | zeroExtend _ r m | signExtend _ r m | zeroDealloc _ r m | signDealloc _ r m =>
    intro p hp; exact Or.inl (mem_owned_of_grow' hp)
  | RadixReverse _ r m =>
    intro p hp
    simp only [lowerGateRec, LowGate.ownedFoot, List.mem_toFinset] at hp
    exact Or.inl hp
  | signedBase phi x z =>
    intro p hp
    rcases foot_naiveSignedO phi x z p hp with h | h
    · exact Or.inl (Or.inl (hact x p h))
    · exact Or.inl (Or.inr (hact z p h))
  | signedStep phi x z T layout child ih =>
    intro p hp
    exact (ih hs.2 hvia p hp).imp_left (support_compiledSignedPhaseGateBy hs.1.2.2.1 ·)
  | cSignedBase c phi x z =>
    intro p hp
    rcases foot_naiveCSignedO c phi x z p hp with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl (hact x p h)))
    · exact Or.inl (Or.inr (Or.inr (hact z p h)))
  | cSignedStep c phi x z T layout child ih =>
    intro p hp
    rcases ih hs.2 hvia p hp with h | h
    · rcases support_controlPhaseLeaves c
        (compiledSignedPhaseGateBy P.widthRule T.k T.hk T.pts T.hpts T.ops phi x z layout) p h with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inl (Or.inr (support_compiledSignedPhaseGateBy hs.1.1.2.2.1 h'))
    · exact Or.inr h
  | signedVia phi x z x' z' child ih =>
    intro p hp
    rcases ih hs hvia.2 p hp with h | h
    · exact hvia.1 p h
    · exact Or.inr h
  | cSignedVia c phi x z x' z' child ih =>
    intro p hp
    rcases ih hs hvia.2 p hp with h | h
    · exact hvia.1 p h
    · exact Or.inr h
  | CNOT _ c t => intro p hp; exact Or.inl (by simpa [lowerGateRec, LowGate.ownedFoot, Gate.qubitSupport] using hp)
  | Toffoli _ c₁ c₂ t =>
    intro p hp; exact Or.inl (by simpa [lowerGateRec, LowGate.ownedFoot, Gate.qubitSupport] using hp)
  | signedBy phi x z G child ih =>
    intro p hp
    rcases ih hs hvia.2 p hp with h | h
    · exact Or.inl (hvia.1 p h)
    · exact Or.inr h
  | cSignedBy c phi x z G child ih =>
    intro p hp
    rcases ih hs hvia.2 p hp with h | h
    · exact Or.inl (hvia.1 p h)
    · exact Or.inr h

/-! ### helpers for `sf_n12_viaOKS` -/

end AFP10
open AFP10
namespace Shor
open Gate Operations

lemma sf_viaOKS_cast (S : Set ℕ)
    {P : ShorLoweringPolicy} {initSize : ℕ} {U V : Gate}
    (h : V = U) (plan : PhaseLoweringPlan P initSize U) (hv : sf_ViaOKS S plan) :
    sf_ViaOKS S (Eq.mpr (congrArg (PhaseLoweringPlan P initSize) h) plan) := by
  subst V
  exact hv

lemma sf_planCompileAnnotatedOps_viaOKS (S : Set ℕ)
    {P : ShorLoweringPolicy} {k : ℕ} {hk : 1 < k}
    (initSize : ℕ) (phi : Angle) (phaseCoeff : Fin (q k) → ℚ) (st : LayoutState k)
    (recurse : ∀ (_l : Fin (q k)) (i : Fin k) (theta : Angle),
        PhaseLoweringPlan P initSize (Gate.SignedPhaseProd theta (st.xslot i) (st.zslot i)))
    (hrecurse : ∀ l i theta, sf_ViaOKS S (recurse l i theta)) :
    ∀ annotatedOps : List (AnnotatedOp k),
      sf_ViaOKS S (planCompileAnnotatedOpsToSignedGateAuxL (hk := hk) initSize phi phaseCoeff st recurse
        annotatedOps)
  | [] => trivial
  | ⟨op, phaseTerm?⟩ :: rest => by
      have ih := sf_planCompileAnnotatedOps_viaOKS S (hk := hk) initSize phi phaseCoeff st recurse
        hrecurse rest
      cases op with
      | shiftL i n => exact ⟨trivial, trivial, ih⟩
      | shiftR i n => exact ⟨trivial, trivial, ih⟩
      | negate i => exact ⟨trivial, trivial, ih⟩
      | addScaled dst src negSrc shift => exact ⟨trivial, trivial, ih⟩
      | phaseProduct i =>
          cases phaseTerm? with
          | some l => exact ⟨hrecurse _ _ _, ih⟩
          | none => exact ih

lemma sf_planCompileAnnotatedOpsC_viaOKS (S : Set ℕ)
    {P : ShorLoweringPolicy} {k : ℕ} {hk : 1 < k}
    (initSize : ℕ) (ctrl : ℕ) (phi : Angle) (phaseCoeff : Fin (q k) → ℚ) (st : LayoutState k)
    (recurse : ∀ (_l : Fin (q k)) (i : Fin k) (theta : Angle),
        PhaseLoweringPlan P initSize (Gate.CSignedPhaseProd ctrl theta (st.xslot i) (st.zslot i)))
    (hrecurse : ∀ l i theta, sf_ViaOKS S (recurse l i theta)) :
    ∀ annotatedOps : List (AnnotatedOp k),
      sf_ViaOKS S (planCompileAnnotatedOpsToCSignedGateAuxL (hk := hk) initSize ctrl phi phaseCoeff st
        recurse annotatedOps)
  | [] => trivial
  | ⟨op, phaseTerm?⟩ :: rest => by
      have ih := sf_planCompileAnnotatedOpsC_viaOKS S (hk := hk) initSize ctrl phi phaseCoeff st
        recurse hrecurse rest
      cases op with
      | shiftL i n => exact ⟨trivial, trivial, ih⟩
      | shiftR i n => exact ⟨trivial, trivial, ih⟩
      | negate i => exact ⟨trivial, trivial, ih⟩
      | addScaled dst src negSrc shift => exact ⟨trivial, trivial, ih⟩
      | phaseProduct i =>
          cases phaseTerm? with
          | some l => exact ⟨hrecurse _ _ _, ih⟩
          | none => exact ih

lemma sf_stepPlanL_viaOKS (S : Set ℕ)
    (P : ShorLoweringPolicy) (T : ToomCookTable) (phi : Angle) (x z : ExtReg)
    (layout : Gate.PhaseProductLayout x z T.k)
    (recurse :
      let src := initSignedLayoutState layout
      let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
      ∀ (_l : Fin (q T.k)) (i : Fin T.k) (theta : Angle),
        PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
          (Gate.SignedPhaseProd theta (dst.xslot i) (dst.zslot i)))
    (hrecurse : ∀ l i theta, sf_ViaOKS S (recurse l i theta)) :
    sf_ViaOKS S (Tree.stepPlanL P T phi x z layout recurse) := by
  unfold Tree.stepPlanL
  dsimp only
  exact ⟨sf_n12_viaOK_toS S _ (planCompileSignedAllocations_valid _ _ _).viaOK,
    sf_planCompileAnnotatedOps_viaOKS S _ _ _ _ recurse hrecurse _,
    sf_n12_viaOK_toS S _ (planCompileSignedDeallocations_valid _ _ _).viaOK⟩

lemma sf_cStepPlanL_viaOKS (S : Set ℕ)
    (P : ShorLoweringPolicy) (T : ToomCookTable) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (layout : Gate.PhaseProductLayout x z T.k)
    (recurse :
      let src := initSignedLayoutState layout
      let dst := targetSignedLayoutState src (neededWidthsBy P.widthRule x z T.ops)
      ∀ (_l : Fin (q T.k)) (i : Fin T.k) (theta : Angle),
        PhaseLoweringPlan P (nextSignedWidthBy P.widthRule x z T.ops)
          (Gate.CSignedPhaseProd ctrl theta (dst.xslot i) (dst.zslot i)))
    (hrecurse : ∀ l i theta, sf_ViaOKS S (recurse l i theta)) :
    sf_ViaOKS S (Tree.cStepPlanL P T ctrl phi x z layout recurse) := by
  unfold Tree.cStepPlanL
  dsimp only
  exact
    sf_viaOKS_cast S
      (by
        simp [compiledCSignedPhaseGateBy, compileOpsToCSignedGateBy, compileOpsToSignedGateBy,
          controlPhaseLeaves, controlPhaseLeaves_compileSignedAllocations,
          controlPhaseLeaves_compileSignedDeallocations])
      _
      ⟨sf_n12_viaOK_toS S _ (planCompileSignedAllocations_valid _ _ _).viaOK,
        sf_planCompileAnnotatedOpsC_viaOKS S _ _ _ _ _ recurse hrecurse _,
        sf_n12_viaOK_toS S _ (planCompileSignedDeallocations_valid _ _ _).viaOK⟩

namespace Tree
open RecursivePhaseWorkspace

theorem sf_nodePlan_viaOKS (S : Set ℕ) {P : ShorLoweringPolicy} (phi : Angle) (x z : ExtReg) (n : ℕ)
    {arity : ℕ}
    {need : Fin arity → ℕ → ℕ × ℕ}
    {rec : Fin arity → ∀ (theta : Angle) (x' z' : ExtReg) (n' : ℕ),
      PhaseLoweringPlan P n' (Gate.SignedPhaseProd theta x' z')}
    (hS : ∀ p, p ∈ x.ownedQubits ∨ p ∈ z.ownedQubits → p ∈ S)
    (hrec : ∀ l theta x' z' n', ChildOK (need l) x' z' →
      (∀ p, p ∈ x'.ownedQubits ∨ p ∈ z'.ownedQubits → p ∈ S) → sf_ViaOKS S (rec l theta x' z' n'))
    (howned : ExtReg.OwnedDisjoint x z) :
    ∀ (o : Option ToomCookTable),
      (nodeNeed P.widthRule arity need x.width z.width o).1 ≤ x.capacity →
      (nodeNeed P.widthRule arity need x.width z.width o).2 ≤ z.capacity →
      sf_ViaOKS S (nodePlan P phi x z n arity need rec o) := by
  intro o hxres hzres
  cases o with
  | none => trivial
  | some T =>
      by_cases h : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
      · have hspec := node_step howned hxres hzres h
        have hslots := Readout.slotsIn_target (Readout.slotsIn_init hspec.valid)
          (neededWidthsBy P.widthRule x z T.ops)
        simp only [nodePlan, dite_eq_left h]
        apply sf_stepPlanL_viaOKS
        intro l i theta
        refine ⟨fun p hp => Or.inl (support_signedPhaseProd_narrow theta _ _ _ _ p hp),
          hrec _ theta _ _ _ (childOK_of_stepSpec hspec (Fin.cast h.1.symm l) i) ?_⟩
        intro p hp
        apply hS
        rcases hp with hp | hp
        · exact (hslots i).1 p (ExtReg.narrow_owned_subset _ _ hp) |>.imp id id
        · exact (hslots i).2 p (ExtReg.narrow_owned_subset _ _ hp) |>.imp id id
      · simp only [nodePlan, dite_eq_right h]
        trivial

theorem sf_cNodePlan_viaOKS (S : Set ℕ) {P : ShorLoweringPolicy} (ctrl : ℕ) (phi : Angle)
    (x z : ExtReg) (n : ℕ) {arity : ℕ}
    {need : Fin arity → ℕ → ℕ × ℕ}
    {rec : Fin arity → ∀ (theta : Angle) (x' z' : ExtReg) (n' : ℕ),
      PhaseLoweringPlan P n' (Gate.CSignedPhaseProd ctrl theta x' z')}
    (hS : ∀ p, p = ctrl ∨ p ∈ x.ownedQubits ∨ p ∈ z.ownedQubits → p ∈ S)
    (hrec : ∀ l theta x' z' n', ChildOK (need l) x' z' → ExtReg.CtrlDisjoint ctrl x' z' →
      (∀ p, p = ctrl ∨ p ∈ x'.ownedQubits ∨ p ∈ z'.ownedQubits → p ∈ S) →
      sf_ViaOKS S (rec l theta x' z' n'))
    (howned : ExtReg.OwnedDisjoint x z)
    (hctrl : ExtReg.CtrlDisjoint ctrl x z) :
    ∀ (o : Option ToomCookTable),
      (nodeNeed P.widthRule arity need x.width z.width o).1 ≤ x.capacity →
      (nodeNeed P.widthRule arity need x.width z.width o).2 ≤ z.capacity →
      sf_ViaOKS S (cNodePlan P ctrl phi x z n arity need rec o) := by
  intro o hxres hzres
  cases o with
  | none => trivial
  | some T =>
      by_cases h : arity = q T.k ∧ nextSignedWidthBy P.widthRule x z T.ops < phaseInputSize x z
      · have hspec := node_step howned hxres hzres h
        have hslots := Readout.slotsIn_target (Readout.slotsIn_init hspec.valid)
          (neededWidthsBy P.widthRule x z T.ops)
        have hctrlLayout :
            (stepLayout P.widthRule T x z
              (fun _ => maxNeed arity fun l => need l (checkpointWidth P.widthRule T x.width z.width l.val))).ControlDisjoint
              ctrl :=
          Gate.PhaseProductLayout.controlDisjoint_of_ctrlDisjoint hspec.valid hctrl
        simp only [cNodePlan, dite_eq_left h]
        apply sf_cStepPlanL_viaOKS
        intro l i theta
        refine ⟨fun p hp => Or.inl (support_cSignedPhaseProd_narrow ctrl theta _ _ _ _ p hp),
          hrec _ theta _ _ _ (childOK_of_stepSpec hspec (Fin.cast h.1.symm l) i)
            (ExtReg.ctrlDisjoint_narrow (ctrlDisjoint_child hctrlLayout i) _ _) ?_⟩
        intro p hp
        apply hS
        rcases hp with hp | hp | hp
        · exact Or.inl hp
        · exact Or.inr ((hslots i).1 p (ExtReg.narrow_owned_subset _ _ hp) |>.imp id id)
        · exact Or.inr ((hslots i).2 p (ExtReg.narrow_owned_subset _ _ hp) |>.imp id id)
      · simp only [cNodePlan, dite_eq_right h]
        trivial

end Tree

theorem sf_lend_viaOKS (S : Set ℕ) (θ : Angle) (X Z : Reg) (x z : ExtReg) {P : ShorLoweringPolicy} (n : ℕ)
    (k : (x' z' : ExtReg) → PhaseLoweringPlan P n (Gate.SignedPhaseProd θ x' z'))
    (hX : ∀ q ∈ X.qubits, q ∈ x.active.qubits) (hZ : ∀ q ∈ Z.qubits, q ∈ z.active.qubits)
    (hSx : ∀ q ∈ x.reserve.qubits, q ∈ S) (hSz : ∀ q ∈ z.reserve.qubits, q ∈ S)
    (hk : ∀ h1 h2, sf_ViaOKS S (k (ExtReg.withReserve X x.reserve h1) (ExtReg.withReserve Z z.reserve h2))) :
    sf_ViaOKS S (AF.lend θ X Z x z n k) := by
  rw [sf_n2b_lend P θ X Z x z n k (sf_n2_disjoint X x hX) (sf_n2_disjoint Z z hZ)]
  refine ⟨?_, hk _ _⟩
  intro p hp
  simp only [Gate.qubitSupport, Set.mem_ofPred_eq, ExtReg.ownedQubits, ExtReg.withReserve,
    ExtReg.ofReg, Reg.empty, List.mem_append] at hp ⊢
  rcases hp with (hp | hp) | (hp | hp)
  · exact Or.inl (Or.inl (Or.inl hp))
  · exact Or.inr (hSx p hp)
  · exact Or.inl (Or.inr (Or.inl hp))
  · exact Or.inr (hSz p hp)

theorem sf_clend_viaOKS (S : Set ℕ) (c : ℕ) (θ : Angle) (X Z : Reg) (x z : ExtReg) {P : ShorLoweringPolicy}
    (n : ℕ)
    (k : (x' z' : ExtReg) → PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ x' z'))
    (hX : ∀ q ∈ X.qubits, q ∈ x.active.qubits) (hZ : ∀ q ∈ Z.qubits, q ∈ z.active.qubits)
    (hSx : ∀ q ∈ x.reserve.qubits, q ∈ S) (hSz : ∀ q ∈ z.reserve.qubits, q ∈ S)
    (hk : ∀ h1 h2, sf_ViaOKS S (k (ExtReg.withReserve X x.reserve h1) (ExtReg.withReserve Z z.reserve h2))) :
    sf_ViaOKS S (AF.cLend c θ X Z x z n k) := by
  rw [sf_n2b_cLend P c θ X Z x z n k (sf_n2_disjoint X x hX) (sf_n2_disjoint Z z hZ)]
  refine ⟨?_, hk _ _⟩
  intro p hp
  simp only [Gate.qubitSupport, Set.mem_ofPred_eq, ExtReg.ownedQubits, ExtReg.withReserve,
    ExtReg.ofReg, Reg.empty, List.mem_append] at hp ⊢
  rcases hp with hp | (hp | hp) | (hp | hp)
  · exact Or.inl (Or.inl hp)
  · exact Or.inl (Or.inr (Or.inl (Or.inl hp)))
  · exact Or.inr (hSx p hp)
  · exact Or.inl (Or.inr (Or.inr (Or.inl hp)))
  · exact Or.inr (hSz p hp)

theorem sf_opsPlan_viaOKS (S : Set ℕ) (P : ShorLoweringPolicy) (n bound : ℕ)
    (rec : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (ops : List AF.Op)
    (hrec : ∀ l θ X Z, AF.Op.child l θ X Z ∈ ops → ∀ (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      sf_ViaOKS S (rec l θ X Z h))
    (hcrec : ∀ l c θ X Z, AF.Op.cchild l c θ X Z ∈ ops → ∀ (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      sf_ViaOKS S (crec l c θ X Z h)) :
    sf_ViaOKS S (AF.opsPlan P n bound rec crec ops) := by
  induction ops with
  | nil => trivial
  | cons o os ih =>
    refine ⟨?_, ih (fun l θ X Z hm => hrec l θ X Z (List.mem_cons_of_mem _ hm))
      (fun l c θ X Z hm => hcrec l c θ X Z (List.mem_cons_of_mem _ hm))⟩
    cases o with
    | cnot c t => trivial
    | tof a b t => trivial
    | tap θ a b => trivial
    | ctap θ c a b => trivial
    | child l θ X Z =>
      by_cases h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
      · have e : AF.opPlan P n bound rec crec (.child l θ X Z) = rec l θ X Z h := by
          simp [AF.opPlan, h]; rfl
        rw [e]; exact hrec l θ X Z (List.mem_cons_self ..) h
      · have e : AF.opPlan P n bound rec crec (.child l θ X Z) =
            PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
          simp [AF.opPlan, h]; rfl
        rw [e]; trivial
    | cchild l c θ X Z =>
      by_cases h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
      · have e : AF.opPlan P n bound rec crec (.cchild l c θ X Z) = crec l c θ X Z h := by
          simp [AF.opPlan, h]; rfl
        rw [e]; exact hcrec l c θ X Z (List.mem_cons_self ..) h
      · have e : AF.opPlan P n bound rec crec (.cchild l c θ X Z) =
            PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
          simp [AF.opPlan, h]; rfl
        rw [e]; trivial

theorem sf_e12_viaOKS (P : ShorLoweringPolicy) :
    ∀ (t : AF.MixedTree) (phi : Angle) (x z : ExtReg) (n : ℕ) (S : Set ℕ),
      (∀ p, p ∈ x.ownedQubits ∨ p ∈ z.ownedQubits → p ∈ S) →
      WorkspaceOKOf (AF.mixedNeed P t) x z →
      sf_ViaOKS S (AF.mixedSignedPlanOf P t phi x z n) := by
  intro t
  induction t with
  | leaf => intro phi x z n S _ _; rw [AF.mixedSignedPlanOf]; trivial
  | bands m =>
    intro phi x z n S hS hws
    cases m with
    | grow =>
      rw [AF.mixedSignedPlanOf]
      exact sf_n12_viaOK_toS S _
        (Policy.signedPlanOf_valid P phi x z n (workspaceOKOf_policy_iff.mp hws) _ rfl).viaOK
    | shave =>
      rw [AF.mixedSignedPlanOf]
      exact sf_n12_viaOK_toS S _ (AFP3.n7_shape P phi x z n _ rfl).2.1
  | node m band arity ch ih =>
    intro phi x z n S hS hws
    cases m with
    | grow =>
      rw [sf_n1_grow]
      have hx : (Tree.nodeNeed P.widthRule arity (fun l w => AF.mixedReserveNeed P (ch l) w w)
          x.width z.width (P.tableAt band)).1 ≤ x.capacity := hws.x_reserve_sufficient
      have hz : (Tree.nodeNeed P.widthRule arity (fun l w => AF.mixedReserveNeed P (ch l) w w)
          x.width z.width (P.tableAt band)).2 ≤ z.capacity := hws.z_reserve_sufficient
      exact Tree.sf_nodePlan_viaOKS S phi x z n hS
        (fun l θ x' z' n' hch hS' => ih l θ x' z' n' S hS' (sf_n5a_grow P (ch l) x' z' hch))
        hws.owned_disjoint _ hx hz
    | shave =>
      rcases hT : P.tableAt band with _ | T
      · rw [sf_n1_shave_none P band arity ch phi x z n hT]; trivial
      · by_cases hf : arity = q T.k ∧ AF.shaveable T x.width z.width = true
        · rw [sf_n1_shave_fit P band arity ch phi x z n T hT hf]
          have hok := AFP3.body_ok T phi x z hf.2
          have hsup := AFP3.n4_opsGate_support x z (AF.bodyOps T phi x z) hok
          refine ⟨fun p hp => hsup p hp, ?_⟩
          apply sf_opsPlan_viaOKS
          · intro l θ X Z hm h
            have hopok := hok _ hm
            simp only [AFP3.OpOK] at hopok
            obtain ⟨hX, hZ, -, -⟩ := hopok
            have hl : l < arity := by
              rw [hf.1]; exact (sf_n3i_child T phi x z hf.2 l θ X Z hm).1
            show sf_ViaOKS S (dite _ _ _)
            rw [dite_eq_left hl]
            refine sf_lend_viaOKS S θ X Z x z n _ hX hZ
              (fun q hq => hS q (Or.inl (List.mem_append_right _ hq)))
              (fun q hq => hS q (Or.inr (List.mem_append_right _ hq))) ?_
            intro h1 h2
            obtain ⟨hl', hw'⟩ := sf_n5b_shave P band arity ch T hT hf.1 phi x z hf.2 hws l θ X Z hm h1 h2
            refine ih ⟨l, hl⟩ θ _ _ n S ?_ hw'
            intro p hp
            simp only [ExtReg.ownedQubits, List.mem_append, ExtReg.withReserve_active,
              ExtReg.withReserve_reserve] at hp
            rcases hp with (hp | hp) | (hp | hp)
            · exact hS p (Or.inl (List.mem_append_left _ (hX p hp)))
            · exact hS p (Or.inl (List.mem_append_right _ hp))
            · exact hS p (Or.inr (List.mem_append_left _ (hZ p hp)))
            · exact hS p (Or.inr (List.mem_append_right _ hp))
          · intro l c θ X Z hm h
            trivial
        · rw [sf_n1_shave_nofit P band arity ch phi x z n T hT hf]; trivial

theorem sf_e12_cviaOKS (P : ShorLoweringPolicy) (ctrl : ℕ) :
    ∀ (t : AF.MixedTree) (phi : Angle) (x z : ExtReg) (n : ℕ) (S : Set ℕ),
      (∀ p, p = ctrl ∨ p ∈ x.ownedQubits ∨ p ∈ z.ownedQubits → p ∈ S) →
      CWorkspaceOKOf (AF.mixedNeed P t) ctrl x z →
      sf_ViaOKS S (AF.mixedCSignedPlanOf P ctrl t phi x z n) := by
  intro t
  induction t with
  | leaf => intro phi x z n S _ _; rw [AF.mixedCSignedPlanOf]; trivial
  | bands m =>
    intro phi x z n S hS hws
    cases m with
    | grow =>
      rw [AF.mixedCSignedPlanOf]
      exact sf_n12_viaOK_toS S _
        (Policy.cSignedPlanOf_valid P ctrl phi x z n (cWorkspaceOKOf_policy_iff.mp hws) _ rfl).viaOK
    | shave =>
      rw [AF.mixedCSignedPlanOf]
      exact sf_n12_viaOK_toS S _ (AFP3.n7_cshape P ctrl phi x z n _ rfl).2.1
  | node m band arity ch ih =>
    intro phi x z n S hS hws
    cases m with
    | grow =>
      rw [sf_n1_cgrow]
      have hx : (Tree.nodeNeed P.widthRule arity (fun l w => AF.mixedReserveNeed P (ch l) w w)
          x.width z.width (P.tableAt band)).1 ≤ x.capacity := hws.x_reserve_sufficient
      have hz : (Tree.nodeNeed P.widthRule arity (fun l w => AF.mixedReserveNeed P (ch l) w w)
          x.width z.width (P.tableAt band)).2 ≤ z.capacity := hws.z_reserve_sufficient
      exact Tree.sf_cNodePlan_viaOKS S ctrl phi x z n hS
        (fun l θ x' z' n' hch hc' hS' =>
          ih l θ x' z' n' S hS' (sf_n5a_cgrow P (ch l) ctrl x' z' hch hc'))
        hws.owned_disjoint hws.control_disjoint _ hx hz
    | shave =>
      rcases hT : P.tableAt band with _ | T
      · rw [sf_n1_cshave_none P ctrl band arity ch phi x z n hT]; trivial
      · by_cases hf : arity = q T.k ∧ AF.shaveable T x.width z.width = true
        · rw [sf_n1_cshave_fit P ctrl band arity ch phi x z n T hT hf]
          have hok := AFP3.cbody_ok T ctrl phi x z hf.2
          have hsup := AFP3.n4_opsGate_csupport ctrl x z (AF.cBodyOps T ctrl phi x z) hok
          refine ⟨fun p hp => hsup p hp, ?_⟩
          apply sf_opsPlan_viaOKS
          · intro l θ X Z hm h
            trivial
          · intro l c θ X Z hm h
            have hopok := hok _ hm
            simp only [AFP3.OpOK] at hopok
            obtain ⟨hc, hX, hZ, -, -⟩ := hopok
            have hcc : c = ctrl := (Option.some.inj hc).symm
            subst hcc
            have hl : l < arity := by
              rw [hf.1]; exact (sf_n3i_cchild T c phi x z hf.2 l c θ X Z hm).1
            show sf_ViaOKS S (dite _ _ _)
            rw [dite_eq_left hl]
            refine sf_clend_viaOKS S c θ X Z x z n _ hX hZ
              (fun q hq => hS q (Or.inr (Or.inl (List.mem_append_right _ hq))))
              (fun q hq => hS q (Or.inr (Or.inr (List.mem_append_right _ hq)))) ?_
            intro h1 h2
            obtain ⟨hl', hw'⟩ := sf_n5b_cshave P band arity ch T hT hf.1 c phi x z hf.2 hws l c θ X Z hm h1 h2
            refine ih ⟨l, hl⟩ θ _ _ n S ?_ hw'
            intro p hp
            rcases hp with hp | hp | hp
            · exact hS p (Or.inl hp)
            · simp only [ExtReg.ownedQubits, List.mem_append, ExtReg.withReserve_active,
                ExtReg.withReserve_reserve] at hp
              rcases hp with hp | hp
              · exact hS p (Or.inr (Or.inl (List.mem_append_left _ (hX p hp))))
              · exact hS p (Or.inr (Or.inl (List.mem_append_right _ hp)))
            · simp only [ExtReg.ownedQubits, List.mem_append, ExtReg.withReserve_active,
                ExtReg.withReserve_reserve] at hp
              rcases hp with hp | hp
              · exact hS p (Or.inr (Or.inr (List.mem_append_left _ (hZ p hp))))
              · exact hS p (Or.inr (Or.inr (List.mem_append_right _ hp)))
        · rw [sf_n1_cshave_nofit P ctrl band arity ch phi x z n T hT hf]; trivial

end Shor

namespace AFP10
open Shor
/-- Every mixed plan is `ViaOKS S` for any `S` containing its gate's support. -/
theorem sf_n12_viaOKS (P : ShorLoweringPolicy) :
    ∀ (t : AF.MixedTree) (phi : Angle) (x z : ExtReg) (n : ℕ),
      WorkspaceOKOf (AF.mixedNeed P t) x z → ∀ S : Set ℕ,
        (∀ p ∈ (Gate.SignedPhaseProd phi x z).qubitSupport, p ∈ S) →
        sf_ViaOKS S (AF.mixedSignedPlanOf P t phi x z n) := by
  intro t phi x z n hws S hS
  exact Shor.sf_e12_viaOKS P t phi x z n S (fun p hp => hS p hp) hws

theorem sf_n12_cviaOKS (P : ShorLoweringPolicy) (ctrl : ℕ) :
    ∀ (t : AF.MixedTree) (phi : Angle) (x z : ExtReg) (n : ℕ),
      CWorkspaceOKOf (AF.mixedNeed P t) ctrl x z → ∀ S : Set ℕ,
        (∀ p ∈ (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport, p ∈ S) →
        sf_ViaOKS S (AF.mixedCSignedPlanOf P ctrl t phi x z n) := by
  intro t phi x z n hws S hS
  exact Shor.sf_e12_cviaOKS P ctrl t phi x z n S (fun p hp => hS p hp) hws

/-! ## N13. Footprint at the plan level -/

theorem sf_n13_foot (P : ShorLoweringPolicy) (t : AF.MixedTree) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (hws : WorkspaceOKOf (AF.mixedNeed P t) x z) :
    (∀ p ∈ (lowerGateRec (AF.mixedSignedPlanOf P t phi x z n)).lowFootprint,
      p ∈ (Gate.SignedPhaseProd phi x z).qubitSupport) ∧
    (∀ p ∈ (lowerGateRec (AF.mixedSignedPlanOf P t phi x z n)).ownedFoot,
      p ∈ (Gate.SignedPhaseProd phi x z).qubitSupport) := by
  have hs := sf_n8_stepsOK P t phi x z n hws
  have hv := sf_n12_viaOKS P t phi x z n hws (Gate.SignedPhaseProd phi x z).qubitSupport
    (fun p hp => hp)
  exact ⟨fun p hp => (sf_n12_lowFoot _ _ hs hv p hp).elim id id,
    fun p hp => (sf_n12_ownedFoot _ _ hs hv p hp).elim id id⟩

theorem sf_n13_cfoot (P : ShorLoweringPolicy) (t : AF.MixedTree) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (n : ℕ) (hws : CWorkspaceOKOf (AF.mixedNeed P t) ctrl x z) :
    (∀ p ∈ (lowerGateRec (AF.mixedCSignedPlanOf P ctrl t phi x z n)).lowFootprint,
      p ∈ (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport) ∧
    (∀ p ∈ (lowerGateRec (AF.mixedCSignedPlanOf P ctrl t phi x z n)).ownedFoot,
      p ∈ (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport) := by
  have hs := sf_n8_cstepsOK P ctrl t phi x z n hws
  have hv := sf_n12_cviaOKS P ctrl t phi x z n hws (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport
    (fun p hp => hp)
  exact ⟨fun p hp => (sf_n12_lowFoot _ _ hs hv p hp).elim id id,
    fun p hp => (sf_n12_ownedFoot _ _ hs hv p hp).elim id id⟩


open Shor

/-! # Skeleton P-AF10 (run1): mixed grow/shave trees

All definitions are the workbench's (`AF.MixedTree`, `AF.mixedSignedPlanOf`, ...).  New helpers are
prefixed `sf_`: `sf_ViaOKS` (ViaOK with an ambient support set), `sf_opCost`, and the plan-level
induction predicates `sf_ReadyAt`, `sf_CReadyAt`, `sf_WalkAt`, `sf_CWalkAt`.
Node theorems are `sf_nK_*`; claims are `sf_thm_*`, `sf_cor_*`, `sf_lem_*`. -/

/-! ## N1. Equation lemmas for the mixed plans -/

/-! ## N2. `lend` / `cLend` -/

/-! ## N3. Child widths of a shaved node -/

/-! ## N4. Zero-width operands need nothing -/

/-! ## N5. Workspace transport -/

/-! ## N6. All-grow is ForShor's tree -/

/-! ## N7. All-shave is the AF tree -/

/-! ## N8. StepsOK of the mixed plans -/

/-! ## N9. The clean reserves survive the prefix gates -/

/-! ## N10. Readiness of a shaved node's op list (state-threaded) -/

/-! ## N11. Readiness at the path-maximum reserve (generalised over the plan index `n`) -/

section Ready
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
  (P : ShorLoweringPolicy)

end Ready

/-! ## N12. Footprint with an ambient support set -/

/-! ## N13. Footprint at the plan level -/

/-! ## N14. Walk of a shaved node's op list, with the peak fold -/

/-! ## N15 / N16. Walks -/

/-! ## N18. Non-vacuity -/

/-! ## The claims -/

/-- Deps: N11 (and N1, N2, N5, N8, N9, N10 below it). -/
theorem sf_thm_ready (P : ShorLoweringPolicy) (t : AF.MixedTree) :
    AF.MixedPlanReadyStmt P t ∧ AF.MixedCPlanReadyStmt P t := by
  exact ⟨fun qs _ _ _ hP phi x z ψ hws hc => (sf_n11_ready qs P t).1 hP phi x z _ ψ hws hc,
    fun qs _ _ _ hP ctrl phi x z ψ hws hc => (sf_n11_ready qs P t).2 hP ctrl phi x z _ ψ hws hc⟩

/-- Deps: N13 (N12, N8, N5). -/
theorem sf_thm_foot (P : ShorLoweringPolicy) (t : AF.MixedTree) : AF.MixedFootprintStmt P t := by
  intro hr hc
  exact ⟨fun phi x z hws => (sf_n13_foot P t phi x z _ hws).1,
    fun ctrl phi x z hws => (sf_n13_cfoot P t ctrl phi x z _ hws).1,
    fun phi x z hws => (sf_n13_foot P t phi x z _ hws).2,
    fun ctrl phi x z hws => (sf_n13_cfoot P t ctrl phi x z _ hws).2⟩

/-- Deps: N16 (N14, N15, N3, N4, N5; N11 only to form `L`). -/
theorem sf_thm_walk (P : ShorLoweringPolicy) (t : AF.MixedTree) : AF.MixedWalkStmt P t := by
  intro hr hc
  exact ⟨fun hP phi x z hws Ls hx hz hres => (sf_n16_walk P t).1 hP phi x z _ hws Ls hx hz hres,
    fun hP ctrl phi x z hws Ls hc hx hz hres => (sf_n16_walk P t).2 hP ctrl phi x z _ hws Ls hc hx hz hres⟩

/-- Deps: sf_thm_walk (N16), `AF.mixedPeakNeed_allShave`; `hr hc` from sf_thm_ready. -/
theorem sf_cor_allShave (P : ShorLoweringPolicy) (hP : P.Admissible) (t : AF.MixedTree)
    (hall : t.AllShave) (phi : Angle) (x z : ExtReg)
    (hws : (PhaseProductLowerer.ofMixedTreeOf P t (sf_thm_ready P t).1 (sf_thm_ready P t).2).WorkspaceOK x z)
    (Ls : Finset ℕ) (hLs : Ls = regQubitSet x.active ∪ regQubitSet z.active)
    (hres : _root_.Disjoint Ls (regQubitSet x.reserve ∪ regQubitSet z.reserve)) :
    ((PhaseProductLowerer.ofMixedTreeOf P t (sf_thm_ready P t).1 (sf_thm_ready P t).2).lowerSignedPhaseProd
        phi x z).peakQubitsFor P.negation Ls = Ls.card := by
  have hw := (sf_thm_walk P t (sf_thm_ready P t).1 (sf_thm_ready P t).2).1 hP phi x z hws Ls
    (hLs ▸ Finset.subset_union_left) (hLs ▸ Finset.subset_union_right) hres
  have h2 := hw.2.1
  simp only [AF.mixedPeakNeed_allShave P t hall, Nat.add_zero] at h2
  exact h2

/-! ## node file nv -/


theorem sf_lem_nv :
    AF.mixedReserveNeed (standardPolicy 2 (by decide))
      (.node .shave 0 3 ![.node .grow 0 3 ![.leaf, .leaf, .leaf], .bands .grow, .leaf]) 24 24 = (10, 10) ∧
    AF.mixedPeakNeed (standardPolicy 2 (by decide))
      (.node .shave 0 3 ![.node .grow 0 3 ![.leaf, .leaf, .leaf], .bands .grow, .leaf]) 24 24 = 21 := by
  decide +kernel


/-! ## node file ofTree -/


theorem sf_ofTree_need (P : ShorLoweringPolicy) :
    ∀ (t : ShorLoweringTree) (wx wz : ℕ),
      AF.mixedReserveNeed P (AF.MixedTree.ofTree t) wx wz = Tree.reserveNeed P t wx wz
  | .leaf, _, _ => rfl
  | .bands, _, _ => rfl
  | .node b a ch, wx, wz => by
      simp only [AF.MixedTree.ofTree, AF.mixedReserveNeed, Tree.reserveNeed]
      congr 1
      funext l w
      exact sf_ofTree_need P (ch l) w w

theorem sf_ofTree_plan (P : ShorLoweringPolicy) :
    ∀ (t : ShorLoweringTree) (phi : Angle) (x z : ExtReg) (n : ℕ),
      AF.mixedSignedPlanOf P (AF.MixedTree.ofTree t) phi x z n = Tree.signedPlanOf P t phi x z n
  | .leaf, _, _, _, _ => rfl
  | .bands, _, _, _, _ => rfl
  | .node b a ch, phi, x, z, n => by
      have hn : (fun l w => AF.mixedReserveNeed P (AF.MixedTree.ofTree (ch l)) w w) =
          (fun l w => Tree.reserveNeed P (ch l) w w) := by
        funext l w; exact sf_ofTree_need P (ch l) w w
      have hr : (fun (l : Fin a) theta x' z' n' =>
            AF.mixedSignedPlanOf P (AF.MixedTree.ofTree (ch l)) theta x' z' n') =
          (fun l theta x' z' n' => Tree.signedPlanOf P (ch l) theta x' z' n') := by
        funext l theta x' z' n'; exact sf_ofTree_plan P (ch l) theta x' z' n'
      simp only [AF.MixedTree.ofTree, AF.mixedSignedPlanOf, Tree.signedPlanOf]
      rw [hn, hr]

theorem sf_thm_ofTree (P : ShorLoweringPolicy) : AF.MixedOfTreeStmt P := by
  intro t phi x z
  unfold AF.mixedSignedPlan Tree.lowerSignedPhaseProd Tree.signedPlan
  rw [sf_ofTree_plan]


/-! ## node file ofTreeShaved -/


open AF in
theorem sf_opsPlan_congr (P : ShorLoweringPolicy) (n bound : ℕ)
    (rec rec' : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec crec' : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (hrec : ∀ l θ X Z (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      lowerGateRec (rec l θ X Z h) = lowerGateRec (rec' l θ X Z h))
    (hcrec : ∀ l c θ X Z (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      lowerGateRec (crec l c θ X Z h) = lowerGateRec (crec' l c θ X Z h)) :
    ∀ ops : List Op,
      lowerGateRec (opsPlan P n bound rec crec ops) = lowerGateRec (opsPlan P n bound rec' crec' ops) := by
  intro ops
  induction ops with
  | nil => rfl
  | cons o os ih =>
    show LowGate.seq _ _ = LowGate.seq _ _
    have h1 : lowerGateRec (opPlan P n bound rec crec o) = lowerGateRec (opPlan P n bound rec' crec' o) := by
      cases o with
      | cnot c t => rfl
      | tof a b t => rfl
      | tap θ a b => rfl
      | ctap θ c a b => rfl
      | child l θ X Z =>
          by_cases hb : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
          · have e1 : opPlan P n bound rec crec (.child l θ X Z) = rec l θ X Z hb := dite_eq_left hb
            have e2 : opPlan P n bound rec' crec' (.child l θ X Z) = rec' l θ X Z hb := dite_eq_left hb
            rw [e1, e2]; exact hrec _ _ _ _ hb
          · have e1 : opPlan P n bound rec crec (.child l θ X Z) =
                PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := dite_eq_right hb
            have e2 : opPlan P n bound rec' crec' (.child l θ X Z) =
                PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := dite_eq_right hb
            rw [e1, e2]
      | cchild l c θ X Z =>
          by_cases hb : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
          · have e1 : opPlan P n bound rec crec (.cchild l c θ X Z) = crec l c θ X Z hb := dite_eq_left hb
            have e2 : opPlan P n bound rec' crec' (.cchild l c θ X Z) = crec' l c θ X Z hb := dite_eq_left hb
            rw [e1, e2]; exact hcrec _ _ _ _ _ hb
          · have e1 : opPlan P n bound rec crec (.cchild l c θ X Z) =
                PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := dite_eq_right hb
            have e2 : opPlan P n bound rec' crec' (.cchild l c θ X Z) =
                PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := dite_eq_right hb
            rw [e1, e2]
    rw [h1, ih]

open AF in
theorem sf_lend_lower (θ : Angle) (X Z : Reg) (X0 Z0 : Reg) {P : ShorLoweringPolicy} (n : ℕ)
    (k : (x' z' : ExtReg) → PhaseLoweringPlan P n (Gate.SignedPhaseProd θ x' z')) :
    lowerGateRec (lend θ X Z (ExtReg.ofReg X0) (ExtReg.ofReg Z0) n k) =
      lowerGateRec (k (ExtReg.ofReg X) (ExtReg.ofReg Z)) := by
  unfold lend
  split_ifs <;> rfl

open AF in
theorem sf_shaved_plan (P : ShorLoweringPolicy) :
    ∀ (t : ShorLoweringTree) (phi : Angle) (X Z : Reg) (n : ℕ),
      lowerGateRec (mixedSignedPlanOf P (MixedTree.ofTreeShaved t) phi (ExtReg.ofReg X) (ExtReg.ofReg Z) n) =
        lowerGateRec (treeSignedPlanOf P t phi (ExtReg.ofReg X) (ExtReg.ofReg Z) n)
  | .leaf, _, _, _, _ => rfl
  | .bands, _, _, _, _ => rfl
  | .node band arity ch, phi, X, Z, n => by
      simp only [MixedTree.ofTreeShaved, mixedSignedPlanOf, treeSignedPlanOf]
      cases hT : P.tableAt band with
      | none => rfl
      | some T =>
          simp only
          by_cases hc : arity = q T.k ∧ shaveable T (ExtReg.ofReg X).width (ExtReg.ofReg Z).width = true
          · rw [ite_eq_left hc, ite_eq_left hc]
            show lowerGateRec (opsPlan _ _ _ _ _ _) = lowerGateRec (opsPlan _ _ _ _ _ _)
            apply sf_opsPlan_congr
            · intro l θ X' Z' h
              by_cases hl : l < arity
              · rw [dite_eq_left hl, dite_eq_left hl, sf_lend_lower]
                exact sf_shaved_plan P (ch ⟨l, hl⟩) θ X' Z' n
              · rw [dite_eq_right hl, dite_eq_right hl]
            · intro l c θ X' Z' h
              rfl
          · rw [ite_eq_right hc, ite_eq_right hc]

theorem sf_thm_ofTreeShaved (P : ShorLoweringPolicy) : AF.MixedOfTreeShavedStmt P := by
  intro t phi X Z
  unfold AF.mixedSignedPlan AF.treeSignedPlan
  exact sf_shaved_plan P t phi X Z _


end AFP10
open AFP10

/-! ## Reference-name aliases (P-AF10 `_judge/Reference.lean`) -/

namespace Shor
namespace AF

theorem mixedPlan_ready (P : ShorLoweringPolicy) (t : MixedTree) :
    MixedPlanReadyStmt P t ∧ MixedCPlanReadyStmt P t := AFP10.sf_thm_ready P t

theorem mixedFootprint (P : ShorLoweringPolicy) (t : MixedTree) : MixedFootprintStmt P t :=
  AFP10.sf_thm_foot P t

theorem mixedWalk (P : ShorLoweringPolicy) (t : MixedTree) : MixedWalkStmt P t := AFP10.sf_thm_walk P t

theorem mixed_ofTree (P : ShorLoweringPolicy) : MixedOfTreeStmt P := AFP10.sf_thm_ofTree P

theorem mixed_ofTreeShaved (P : ShorLoweringPolicy) : MixedOfTreeShavedStmt P := AFP10.sf_thm_ofTreeShaved P

theorem mixed_allShave_peak (P : ShorLoweringPolicy) (hP : P.Admissible) (t : MixedTree) (ht : t.AllShave)
    (phi : Angle) (x z : ExtReg)
    (hws : (PhaseProductLowerer.ofMixedTreeOf P t (mixedPlan_ready P t).1 (mixedPlan_ready P t).2).WorkspaceOK x z)
    (hres : _root_.Disjoint (regQubitSet x.active ∪ regQubitSet z.active)
      (regQubitSet x.reserve ∪ regQubitSet z.reserve)) :
    ((PhaseProductLowerer.ofMixedTreeOf P t (mixedPlan_ready P t).1 (mixedPlan_ready P t).2).lowerSignedPhaseProd
        phi x z).peakQubitsFor P.negation (regQubitSet x.active ∪ regQubitSet z.active) =
      (regQubitSet x.active ∪ regQubitSet z.active).card :=
  AFP10.sf_cor_allShave P hP t ht phi x z hws _ rfl hres

theorem mixed_nonvacuous :
    mixedReserveNeed (standardPolicy 2 (by decide))
        (.node .shave 0 3 ![.node .grow 0 3 ![.leaf, .leaf, .leaf], .bands .grow, .leaf]) 24 24 = (10, 10) ∧
    mixedPeakNeed (standardPolicy 2 (by decide))
        (.node .shave 0 3 ![.node .grow 0 3 ![.leaf, .leaf, .leaf], .bands .grow, .leaf]) 24 24 = 21 :=
  AFP10.sf_lem_nv

end AF
end Shor
