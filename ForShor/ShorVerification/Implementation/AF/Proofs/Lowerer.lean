import ForShor.ShorVerification.Implementation.Lowerer.AF
import ForShor.ShorVerification.Implementation.Lowerer.Facts
import ForShor.ShorVerification.Implementation.Lowerer.AngleFree
import ForShor.ShorVerification.Implementation.Lowerer.Reference.Main
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.PrimOnly
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.TreeQubits
import ForShor.ShorVerification.Implementation.Readout.Proofs.LowFootprintTree
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Lowering.OffersSemantics
import ForShor.ShorVerification.Submission.Policies.RefPp2048
import ForShor.ShorVerification.Submission.Policies.BoardPP.Row6f036362302e
import ForShor.ShorVerification.Implementation.AF.Proofs.Transport
import ForShor.ShorVerification.Implementation.AF.Proofs.Node

/-!
# Skeleton for P-AF3 (ancilla-free lowerer: readiness, footprint, walk, angle freedom, 2n count)

Every claim of `pkg/source/main.tex` is a theorem with its source label as the name;
internal nodes of `sketch/SKETCH.md` (N1 .. N17) are lemmas named `nK_...`.
Only workbench definitions are used; the one new definition is the predicate `AFP3.OpOK`.
-/

/-!
# The ancilla-free policy lowerer: readiness, footprint, walks, angle freedom, the 2n count (package P-AF3, A9)

Promoted 2026-12-10 from the sketch-first run `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF3/run1`
(`lean/Final.lean`, two segments; CHECK 20/20 declarations, FIDELITY faithful, reference judge 13/13 faithful). The
run's declarations are kept verbatim, except that its claim section is wrapped in `namespace Shor.AFP3C` (the run had
put `thm_ready`, `lem_root`, … directly in `Shor`; generic top-level names would collide with later runs). The last
section adds the reference names of `build_scope/packages/P-AF3/_judge/Reference.lean` in `Shor.AF`.
The closed lowerer `PhaseProductLowerer.ofPolicyShaved` and its corollaries are in `Implementation/Lowerer/AFClosed.lean`.
-/

namespace Shor

open Gate Operations QubitCount AF

namespace AFP3

/-! ## Internal nodes -/

/-- N2: the invariant of a node op over the operand registers `xs`, `zs` and the optional control. -/
def OpOK (xs zs : Reg) (ctrl : Option ℕ) : Op → Prop
  | .cnot c t => c ∈ xs.qubits ++ zs.qubits ∧ t ∈ xs.qubits ++ zs.qubits
  | .tof a b t => a ∈ xs.qubits ++ zs.qubits ∧ b ∈ xs.qubits ++ zs.qubits ∧ t ∈ xs.qubits ++ zs.qubits
  | .tap _ a b => a ∈ xs.qubits ++ zs.qubits ∧ b ∈ xs.qubits ++ zs.qubits
  | .ctap _ c a b => ctrl = some c ∧ a ∈ xs.qubits ++ zs.qubits ∧ b ∈ xs.qubits ++ zs.qubits
  | .child _ _ R S => (∀ q ∈ R.qubits, q ∈ xs.qubits) ∧ (∀ q ∈ S.qubits, q ∈ zs.qubits) ∧
      R.width < xs.width ∧ S.width < zs.width
  | .cchild _ c _ R S => ctrl = some c ∧ (∀ q ∈ R.qubits, q ∈ xs.qubits) ∧
      (∀ q ∈ S.qubits, q ∈ zs.qubits) ∧ R.width < xs.width ∧ S.width < zs.width

def SpecOK (S : Reg) : Spec → Prop
  | .reg R _ => (∀ q ∈ R.qubits, q ∈ S.qubits) ∧ R.width < S.width
  | .row r L _ => L.length = r.length ∧ (L.flatMap Reg.qubits).Nodup ∧
      (∀ R ∈ L, 0 < R.width ∧ R.width < S.width) ∧ (∀ q ∈ L.flatMap Reg.qubits, q ∈ S.qubits)

theorem limbs_ok (x : Reg) (k W : ℕ) (hk : 2 ≤ k) (hW : 1 ≤ W) (hkW : k * W ≤ x.width) :
    ∀ R ∈ limbs x k W, 0 < R.width ∧ R.width < x.width := by
  intro R hR
  refine ⟨limbs_struct x k W (by omega) (by omega) hkW |>.2.2.2.1 R hR, ?_⟩
  simp only [limbs, List.mem_map, List.mem_range] at hR
  obtain ⟨j, hj, rfl⟩ := hR
  have e2 : (j+1) * W ≤ k * W := Nat.mul_le_mul_right _ hj
  have e3 : 2 * W ≤ k * W := Nat.mul_le_mul_right _ hk
  unfold Reg.width at hkW
  have e1 : (j+1) * W = j * W + W := by ring
  split_ifs with h
  · have : 1 ≤ j * W := by
      have : 1 ≤ j := by omega
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    simp only [Reg.width, Reg.drop, List.length_drop]; omega
  · simp only [Reg.width, Reg.drop, Reg.take, List.length_take, List.length_drop]; omega

theorem qAt_mem (A : List ℕ) (i : ℕ) (hi : i < A.length) : qAt A i ∈ A := by
  unfold qAt; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem carryWire_mem (A : List ℕ) (cin i : ℕ) (U : List ℕ) (hc : cin ∈ U) (hA : ∀ q ∈ A, q ∈ U)
    (hi : i < A.length) : carryWire A cin i ∈ U := by
  unfold carryWire; split_ifs
  · exact hc
  · exact hA _ (qAt_mem _ _ (by omega))

theorem majHalf_ok (xs zs : Reg) (ctrl : Option ℕ) (A B : List ℕ) (cin : ℕ)
    (hlen : A.length = B.length) (hA : ∀ q ∈ A, q ∈ xs.qubits ++ zs.qubits)
    (hB : ∀ q ∈ B, q ∈ xs.qubits ++ zs.qubits) (hc : cin ∈ xs.qubits ++ zs.qubits) :
    ∀ o ∈ majHalf A B cin, OpOK xs zs ctrl o := by
  intro o ho
  simp only [majHalf, List.mem_flatMap, List.mem_range] at ho
  obtain ⟨i, hi, ho⟩ := ho
  have hB' : qAt B i ∈ xs.qubits ++ zs.qubits := hB _ (qAt_mem _ _ (by omega))
  have hA' : qAt A i ∈ xs.qubits ++ zs.qubits := hA _ (qAt_mem _ _ hi)
  have hC := carryWire_mem A cin i _ hc hA hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> simp only [OpOK] <;> tauto
theorem umaHalf_ok (xs zs : Reg) (ctrl : Option ℕ) (A B : List ℕ) (cin : ℕ)
    (hlen : A.length = B.length) (hA : ∀ q ∈ A, q ∈ xs.qubits ++ zs.qubits)
    (hB : ∀ q ∈ B, q ∈ xs.qubits ++ zs.qubits) (hc : cin ∈ xs.qubits ++ zs.qubits) :
    ∀ o ∈ umaHalf A B cin, OpOK xs zs ctrl o := by
  intro o ho
  simp only [umaHalf, List.mem_flatMap, List.mem_reverse, List.mem_range] at ho
  obtain ⟨i, hi, ho⟩ := ho
  have hB' : qAt B i ∈ xs.qubits ++ zs.qubits := hB _ (qAt_mem _ _ (by omega))
  have hA' : qAt A i ∈ xs.qubits ++ zs.qubits := hA _ (qAt_mem _ _ hi)
  have hC := carryWire_mem A cin i _ hc hA hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> simp only [OpOK] <;> tauto
theorem addNoCarry_ok (xs zs : Reg) (ctrl : Option ℕ) (A B : List ℕ) (cin : ℕ)
    (hlen : A.length = B.length) (hm : 0 < A.length) (hA : ∀ q ∈ A, q ∈ xs.qubits ++ zs.qubits)
    (hB : ∀ q ∈ B, q ∈ xs.qubits ++ zs.qubits) (hc : cin ∈ xs.qubits ++ zs.qubits) :
    ∀ o ∈ addNoCarry A B cin, OpOK xs zs ctrl o := by
  have hA' : ∀ q ∈ A.take (A.length - 1), q ∈ xs.qubits ++ zs.qubits := fun q h => hA _ (List.mem_of_mem_take h)
  have hB' : ∀ q ∈ B.take (A.length - 1), q ∈ xs.qubits ++ zs.qubits := fun q h => hB _ (List.mem_of_mem_take h)
  have hl' : (A.take (A.length - 1)).length = (B.take (A.length - 1)).length := by simp [hlen]
  have hqa : qAt A (A.length - 1) ∈ xs.qubits ++ zs.qubits := hA _ (qAt_mem _ _ (by omega))
  have hqb : qAt B (A.length - 1) ∈ xs.qubits ++ zs.qubits := hB _ (qAt_mem _ _ (by omega))
  have hcw := carryWire_mem A cin (A.length - 1) _ hc hA (by omega)
  intro o ho
  simp only [addNoCarry, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with (ho | rfl | rfl) | ho
  · exact majHalf_ok xs zs ctrl _ _ cin hl' hA' hB' hc o ho
  · exact ⟨hqa, hqb⟩
  · exact ⟨hcw, hqb⟩
  · exact umaHalf_ok xs zs ctrl _ _ cin hl' hA' hB' hc o ho

theorem accum_keys (U : List ℕ) (m : List (ℕ × ℤ)) (q : ℕ) (v : ℤ) (hq : q ∈ U)
    (hm : ∀ e ∈ m, e.1 ∈ U) : ∀ e ∈ accum m q v, e.1 ∈ U := by
  intro e he
  unfold accum at he
  split_ifs at he with h
  · simp only [List.mem_map] at he
    obtain ⟨e', he', hee⟩ := he
    split_ifs at hee with h2
    · subst hee; exact hm e' he'
    · subst hee; exact hm e' he'
  · rcases List.mem_append.1 he with h | h
    · exact hm e h
    · simp at h; subst h; exact hq
theorem foldl_accum_keys {ι : Type} (U : List ℕ) (l : List ι) (q : ι → ℕ) (v : ι → ℤ)
    (hq : ∀ i ∈ l, q i ∈ U) (m : List (ℕ × ℤ)) (hm : ∀ e ∈ m, e.1 ∈ U) :
    ∀ e ∈ l.foldl (fun st i => accum st (q i) (v i)) m, e.1 ∈ U := by
  induction l generalizing m with
  | nil => exact hm
  | cons i l ih =>
    exact ih (fun j hj => hq j (List.mem_cons_of_mem _ hj)) _
      (accum_keys U m _ _ (hq i List.mem_cons_self) hm)
theorem sideStep_keys (U : List ℕ) (L : List Reg) (f : List Bool) (R : Reg) (md : ℕ) (t : Term)
    (hj : t.j < L.length) (hL : ∀ q ∈ L.flatMap Reg.qubits, q ∈ U)
    (acc : List (ℕ × ℤ) × List Adder × ℤ) (hacc : ∀ e ∈ acc.1, e.1 ∈ U) :
    ∀ e ∈ (sideStep L f R md acc t).1, e.1 ∈ U := by
  have hSj : (L.getD t.j Reg.empty) ∈ L := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have hq : ∀ i, i < (L.getD t.j Reg.empty).width → qAt (L.getD t.j Reg.empty).qubits i ∈ U :=
    fun i hi => hL _ (List.mem_flatMap.2 ⟨_, hSj, qAt_mem _ _ hi⟩)
  have hst := foldl_accum_keys U ((List.range (L.getD t.j Reg.empty).width).filter
      (min (md - t.h) (L.getD t.j Reg.empty).width ≤ ·))
    (fun i => qAt (L.getD t.j Reg.empty).qubits i)
    (fun i => t.s * 2 ^ t.h * (wts (L.getD t.j Reg.empty).width (f.getD t.j false)).getD i 0)
    (fun i hi => hq i (List.mem_range.1 (List.mem_of_mem_filter hi))) acc.1 hacc
  unfold sideStep
  simp only []
  split_ifs with h1 h2
  · exact accum_keys U _ _ _ (hq _ (by simp [Reg.width] at h1 ⊢; omega)) hst
  · exact hst
  · exact hst
theorem sideFold_keys (U : List ℕ) (L : List Reg) (f : List Bool) (R : Reg) (md : ℕ) (ts : List Term)
    (hj : ∀ t ∈ ts, t.j < L.length) (hL : ∀ q ∈ L.flatMap Reg.qubits, q ∈ U)
    (acc : List (ℕ × ℤ) × List Adder × ℤ) (hacc : ∀ e ∈ acc.1, e.1 ∈ U) :
    ∀ e ∈ (ts.foldl (sideStep L f R md) acc).1, e.1 ∈ U := by
  induction ts generalizing acc with
  | nil => exact hacc
  | cons t ts ih =>
    exact ih (fun s hs => hj s (List.mem_cons_of_mem _ hs)) _
      (sideStep_keys U L f R md t (hj t List.mem_cons_self) hL acc hacc)

structure SideOK (U : List ℕ) (sp : SidePlan) : Prop where
  cin : sp.cin ∈ U
  R : ∀ q ∈ sp.R.qubits, q ∈ U
  static : ∀ e ∈ sp.static, e.1 ∈ U
  adders : ∀ ad ∈ sp.adders, ad.A.length = ad.B.length ∧ 0 < ad.A.length ∧
    (∀ q ∈ ad.A, q ∈ U) ∧ (∀ q ∈ ad.B, q ∈ U)

theorem sidePlan_ok (U : List ℕ) (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (hL : ∀ q ∈ L.flatMap Reg.qubits, q ∈ U) : SideOK U (sidePlan L f rp) := by
  obtain ⟨hd, _, _, _, hterms, _⟩ := pl_planRow r f rp hrp
  have hDm := pl_dest_mem L r f rp hrp hlen
  have hjL : ∀ t ∈ rp.terms, t.j < L.length := fun t ht => by
    have := ((pl_support_mem r t.j).1 (hterms t ht).1).1; omega
  have hRU : ∀ q ∈ (sidePlan L f rp).R.qubits, q ∈ U := fun q hq =>
    hL q (sd_mem_flat L _ hDm q (List.mem_of_mem_take hq))
  have hcin : (sidePlan L f rp).cin ∈ U := by
    apply hL
    apply sd_mem_flat L _ hDm
    have hpos := hw _ hDm
    show lastQ (L.getD rp.d Reg.empty) ∈ _
    unfold lastQ
    apply qAt_mem
    simp only [Reg.width] at hpos ⊢; omega
  refine ⟨hcin, hRU, ?_, ?_⟩
  · intro e he
    have hf := sideFold_keys U L f ((L.getD rp.d Reg.empty).take ((L.getD rp.d Reg.empty).width - 1))
      ((L.getD rp.d Reg.empty).width - 1) rp.terms hjL hL ([(lastQ (L.getD rp.d Reg.empty), 0)], [], 0)
      (by intro e he; simp at he; subst he; exact hcin)
    exact accum_keys U _ _ _ hcin hf e he
  · intro ad had
    rw [pl_sidePlan_adders] at had
    obtain ⟨t, ht, hadd⟩ := List.mem_filterMap.1 had
    unfold plAdder at hadd
    split_ifs at hadd with h1
    cases hadd
    obtain ⟨h1', h2', _, _, _, h6, _⟩ := pl_adder_ok L f r rp hrp hlen hnd t ht h1
    obtain ⟨hA, -, -⟩ := sd_mem L f r rp hrp hlen hw t ht
    refine ⟨by rw [h1', h2'], by rw [h1']; omega, fun q hq => hL q (hA q hq), fun q hq => ?_⟩
    exact hRU q (h6 q hq)

theorem sidePlan_R_width (S : Reg) (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hL : ∀ R ∈ L, R.width < S.width) :
    (sidePlan L f rp).R.width < S.width := by
  have hDm := pl_dest_mem L r f rp hrp hlen
  have := hL _ hDm
  show ((L.getD rp.d Reg.empty).take ((L.getD rp.d Reg.empty).width - 1)).width < _
  simp only [Reg.width, Reg.take, List.length_take] at this ⊢
  omega

theorem tapBlock_ok (xs zs : Reg) (ctrl : Option ℕ) (b : ℕ) (lst : List (ℕ × Angle))
    (hb : b ∈ xs.qubits ++ zs.qubits) (hl : ∀ p ∈ lst, p.1 ∈ xs.qubits ++ zs.qubits) :
    ∀ o ∈ tapBlock ctrl b lst, OpOK xs zs ctrl o := by
  intro o ho
  cases ctrl <;> simp only [tapBlock, List.mem_map] at ho <;> obtain ⟨p, hp, rfl⟩ := ho <;>
    simp only [OpOK, true_and] <;> exact ⟨hb, hl p hp⟩

theorem tapsAgainst_ok (xs zs : Reg) (ctrl : Option ℕ) (a : Angle) (P : List (ℕ × ℤ)) (b : ℕ) (γ : ℤ)
    (hb : b ∈ xs.qubits ++ zs.qubits) (hP : ∀ pw ∈ P, pw.1 ∈ xs.qubits ++ zs.qubits) :
    ∀ o ∈ tapsAgainst ctrl a P b γ, OpOK xs zs ctrl o := by
  refine tapBlock_ok xs zs ctrl b _ hb ?_
  intro p hp
  obtain ⟨pw, hpw, rfl⟩ := List.mem_map.1 hp
  exact hP pw hpw

theorem departWith_ok (xs zs : Reg) (ctrl : Option ℕ) (sp : SidePlan) (onBit : ℕ → ℤ → List Op)
    (hsp : SideOK (xs.qubits ++ zs.qubits) sp)
    (hon : ∀ b γ, b ∈ xs.qubits ++ zs.qubits → ∀ o ∈ onBit b γ, OpOK xs zs ctrl o) :
    ∀ o ∈ departWith id sp onBit, OpOK xs zs ctrl o := by
  intro o ho
  unfold departWith at ho
  rcases List.mem_append.1 ho with ho | ho
  · obtain ⟨e, he, ho⟩ := List.mem_flatMap.1 ho
    exact hon _ _ (hsp.static e he) o ho
  · obtain ⟨ad, had, ho⟩ := List.mem_flatMap.1 ho
    obtain ⟨hl, hpos, hA, hB⟩ := hsp.adders ad had
    have hq : qAt ad.A (ad.A.length - 1) ∈ xs.qubits ++ zs.qubits :=
      hA _ (qAt_mem _ _ (by omega))
    split_ifs at ho with hs
    · simp only [List.mem_append, List.mem_map] at ho
      rcases ho with (⟨o', ho', rfl⟩ | ho) | ⟨o', ho', rfl⟩
      · exact majHalf_ok xs zs ctrl _ _ _ hl hA hB hsp.cin o' ho'
      · exact hon _ _ hq o ho
      · exact umaHalf_ok xs zs ctrl _ _ _ hl hA hB hsp.cin o' ho'
    · simp only [List.mem_append, List.mem_map, List.mem_reverse] at ho
      rcases ho with (⟨o', ho', rfl⟩ | ho) | ⟨o', ho', rfl⟩
      · exact umaHalf_ok xs zs ctrl _ _ _ hl hA hB hsp.cin o' ho'
      · exact hon _ _ hq o ho
      · exact majHalf_ok xs zs ctrl _ _ _ hl hA hB hsp.cin o' ho'
theorem retOps_ok (xs zs : Reg) (ctrl : Option ℕ) (sp : SidePlan)
    (hsp : SideOK (xs.qubits ++ zs.qubits) sp) :
    ∀ o ∈ retOps sp, OpOK xs zs ctrl o := by
  intro o ho
  unfold retOps at ho
  obtain ⟨ad, had, ho⟩ := List.mem_flatMap.1 ho
  rw [List.mem_reverse] at had
  obtain ⟨hl, hpos, hA, hB⟩ := hsp.adders ad had
  have h := addNoCarry_ok xs zs ctrl ad.A ad.B sp.cin hl hpos hA hB hsp.cin
  split_ifs at ho
  · exact h o (List.mem_reverse.1 ho)
  · exact h o ho

theorem compOps_ok (xs zs : Reg) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool)
    (hX : ∀ q ∈ X.qubits, q ∈ xs.qubits) (hZ : ∀ q ∈ Z.qubits, q ∈ zs.qubits)
    (hXw : 0 < X.width) (hZw : 0 < Z.width) :
    ∀ o ∈ compOps ctrl a X Z sx sz, OpOK xs zs ctrl o := by
  have hU : ∀ q ∈ X.qubits, q ∈ xs.qubits ++ zs.qubits := fun q h => List.mem_append_left _ (hX q h)
  have hV : ∀ q ∈ Z.qubits, q ∈ xs.qubits ++ zs.qubits := fun q h => List.mem_append_right _ (hZ q h)
  have hlx : lastQ X ∈ xs.qubits ++ zs.qubits := hU _ (qAt_mem _ _ (by simp only [Reg.width] at hXw ⊢; omega))
  have hlz : lastQ Z ∈ xs.qubits ++ zs.qubits := hV _ (qAt_mem _ _ (by simp only [Reg.width] at hZw ⊢; omega))
  have hqz : ∀ j, j < Z.width → qAt Z.qubits j ∈ xs.qubits ++ zs.qubits := fun j hj => hV _ (qAt_mem _ _ hj)
  have hqx : ∀ i, i < X.width → qAt X.qubits i ∈ xs.qubits ++ zs.qubits := fun i hi => hU _ (qAt_mem _ _ hi)
  intro o ho
  unfold compOps at ho
  split_ifs at ho
  · rcases List.mem_append.1 ho with ho | ho
    · refine tapBlock_ok xs zs ctrl _ _ hlx ?_ o ho
      intro p hp; simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp; exact hqz j (by omega)
    · refine tapBlock_ok xs zs ctrl _ _ hlz ?_ o ho
      intro p hp; simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp; exact hqx j (by omega)
  · refine tapBlock_ok xs zs ctrl _ _ hlx ?_ o ho
    intro p hp; simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp; exact hqz j hj
  · refine tapBlock_ok xs zs ctrl _ _ hlz ?_ o ho
    intro p hp; simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp; exact hqx j hj
  · simp at ho
theorem callChild_ok (xs zs : Reg) (ctrl : Option ℕ) (l : ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool)
    (hX : ∀ q ∈ X.qubits, q ∈ xs.qubits) (hZ : ∀ q ∈ Z.qubits, q ∈ zs.qubits)
    (hXw : X.width < xs.width) (hZw : Z.width < zs.width) :
    ∀ o ∈ callChild l ctrl a X Z sx sz, OpOK xs zs ctrl o := by
  intro o ho
  unfold callChild at ho
  split_ifs at ho with h
  · simp at ho
  · simp only [not_or] at h
    rcases List.mem_append.1 ho with ho | ho
    · exact compOps_ok xs zs ctrl a X Z sx sz hX hZ (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2) o ho
    · cases ctrl <;> simp only [List.mem_singleton] at ho <;> subst ho <;> simp only [OpOK, true_and] <;>
        exact ⟨hX, hZ, hXw, hZw⟩

theorem lin_mem (S : Reg) (sp : Spec) (h : SpecOK S sp) : ∀ pw ∈ lin sp, pw.1 ∈ S.qubits := by
  intro pw hpw
  cases sp with
  | reg R sg => exact h.1 _ (lin_facts.2.2.2.1 R sg pw hpw)
  | row r L f => exact h.2.2.2 _ (lin_facts.2.2.2.2 r L f pw hpw)
theorem norm_ok (S : Reg) (sp : Spec) (a : Angle) (h : SpecOK S sp) : SpecOK S (norm sp a).1 := by
  cases sp with
  | reg R sg => exact h
  | row r L f =>
    simp only [AF.norm]
    rcases hs : support r with _ | ⟨j, _ | ⟨j', t⟩⟩
    · exact h
    · dsimp only
      split_ifs with habs
      · have hjm : j ∈ support r := by rw [hs]; simp
        have hjl : j < r.length := ((pl_support_mem r j).1 hjm).1
        have hjL : j < L.length := by rw [h.1]; exact hjl
        have hmem : L.getD j Reg.empty ∈ L := by
          rw [List.getD_eq_getElem _ _ hjL]; exact List.getElem_mem hjL
        exact ⟨fun q hq => h.2.2.2 q (List.mem_flatMap.2 ⟨_, hmem, hq⟩), (h.2.2.1 _ hmem).2⟩
      · exact h
    · exact h

theorem evalPPz_ok (xs zs : Reg) (ctrl : Option ℕ) (l : ℕ) (a : Angle) (X Z : Spec)
    (hX : SpecOK xs X) (hZ : SpecOK zs Z) :
    ∀ o ∈ evalPPz l ctrl a X Z, OpOK xs zs ctrl o := by
  intro o ho
  cases X with
  | row r L f => simp [evalPPz] at ho
  | reg X sx =>
    cases Z with
    | reg Z sz => exact callChild_ok xs zs ctrl l a X Z sx sz hX.1 hZ.1 hX.2 hZ.2 o ho
    | row r L f =>
      obtain ⟨hl, hnd, hw, hfl⟩ := hZ
      rcases hp : planRow r f with _ | rp
      · simp [evalPPz, hp] at ho
      · simp only [evalPPz, hp] at ho
        have hsp := sidePlan_ok (xs.qubits ++ zs.qubits) L f r rp hp hl hnd (fun R hR => (hw R hR).1)
          (fun q hq => List.mem_append_right _ (hfl q hq))
        have hsp' := sidePlan_ok zs.qubits L f r rp hp hl hnd (fun R hR => (hw R hR).1) hfl
        rcases List.mem_append.1 ho with ho | ho
        · rcases List.mem_append.1 ho with ho | ho
          · refine departWith_ok xs zs ctrl _ _ hsp ?_ o ho
            intro b γ hb
            exact tapsAgainst_ok xs zs ctrl _ _ b γ hb
              (fun pw hpw => List.mem_append_left _ (lin_mem xs _ hX pw hpw))
          · exact callChild_ok xs zs ctrl l _ X (sidePlan L f rp).R sx false hX.1 hsp'.R hX.2
              (sidePlan_R_width zs L f r rp hp hl (fun R hR => (hw R hR).2)) o ho
        · exact retOps_ok xs zs ctrl _ hsp o ho
theorem evalPP_ok (xs zs : Reg) (ctrl : Option ℕ) (l : ℕ) (a : Angle) (X Z : Spec)
    (hX : SpecOK xs X) (hZ : SpecOK zs Z) :
    ∀ o ∈ evalPP l ctrl a X Z, OpOK xs zs ctrl o := by
  intro o ho
  have hnx := norm_ok xs X a hX
  have hnz := norm_ok zs Z (norm X a).2 hZ
  simp only [evalPP] at ho
  generalize (norm Z (norm X a).2) = nz at ho hnz
  generalize (norm X a).1 = nx1 at ho hnx
  cases nx1 with
  | reg X' sx => exact evalPPz_ok xs zs ctrl l _ _ _ hnx hnz o ho
  | row r L f =>
    obtain ⟨hl, hnd, hw, hfl⟩ := hnx
    rcases hp : planRow r f with _ | rp
    · simp [hp] at ho
    · simp only [hp] at ho
      have hsp := sidePlan_ok (xs.qubits ++ zs.qubits) L f r rp hp hl hnd (fun R hR => (hw R hR).1)
        (fun q hq => List.mem_append_left _ (hfl q hq))
      have hsp' := sidePlan_ok xs.qubits L f r rp hp hl hnd (fun R hR => (hw R hR).1) hfl
      rcases List.mem_append.1 ho with ho | ho
      · rcases List.mem_append.1 ho with ho | ho
        · refine departWith_ok xs zs ctrl _ _ hsp ?_ o ho
          intro b γ hb
          exact tapsAgainst_ok xs zs ctrl _ _ b γ hb
            (fun pw hpw => List.mem_append_right _ (lin_mem zs _ hnz pw hpw))
        · exact evalPPz_ok xs zs ctrl l _ (.reg (sidePlan L f rp).R false) _
            ⟨hsp'.R, sidePlan_R_width xs L f r rp hp hl (fun R hR => (hw R hR).2)⟩ hnz o ho
      · exact retOps_ok xs zs ctrl _ hsp o ho

theorem nodeOps_ok0 (k W : ℕ) (pts : List Point) (c : ℕ → ℚ) (ctrl : Option ℕ) (phi : Angle)
    (xs zs : Reg) (hk : 2 ≤ k) (hW : 1 ≤ W) (hx : k * W ≤ xs.width) (hz : k * W ≤ zs.width) :
    ∀ o ∈ nodeOps k pts c ctrl phi xs zs W, OpOK xs zs ctrl o := by
  intro o ho
  unfold nodeOps at ho
  simp only [List.mem_flatMap, List.mem_range] at ho
  obtain ⟨l, hl, ho⟩ := ho
  have hxs := limbs_struct xs k W (by omega) (by omega) hx
  have hzs := limbs_struct zs k W (by omega) (by omega) hz
  have hrow : (row k (pts.getD l (.int 0))).length = k := by simp [row]
  refine evalPP_ok xs zs ctrl l _ _ _ ?_ ?_ o ho
  · refine ⟨by rw [hrow, hxs.1], hxs.2.2.1, fun R hR => limbs_ok xs k W hk hW hx R hR,
      fun q hq => ?_⟩
    rw [hxs.2.1] at hq; exact hq
  · refine ⟨by rw [hrow, hzs.1], hzs.2.2.1, fun R hR => limbs_ok zs k W hk hW hz R hR,
      fun q hq => ?_⟩
    rw [hzs.2.1] at hq; exact hq
theorem shaveable_hyp (T : ToomCookTable) (x z : ExtReg) (hsh : Shaveable T x.width z.width) :
    2 ≤ T.k ∧ 1 ≤ phaseLimbWidth x z T.k ∧ T.k * phaseLimbWidth x z T.k ≤ x.active.width ∧
      T.k * phaseLimbWidth x z T.k ≤ z.active.width := by
  have hsh' := hsh
  simp only [Shaveable, shaveable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsh'
  obtain ⟨hW0, -⟩ := hsh'
  refine ⟨T.hk, hW0, ?_, ?_⟩
  · have h1 : phaseLimbWidth x z T.k ≤ x.width / T.k := min_le_left _ _
    have h2 : T.k * (x.width / T.k) ≤ x.width := Nat.mul_div_le _ _
    exact le_trans (Nat.mul_le_mul_left _ h1) h2
  · have h1 : phaseLimbWidth x z T.k ≤ z.width / T.k := min_le_right _ _
    have h2 : T.k * (z.width / T.k) ≤ z.width := Nat.mul_div_le _ _
    exact le_trans (Nat.mul_le_mul_left _ h1) h2

theorem bodyOps_narrow (T : ToomCookTable) (phi : Angle) (x z : ExtReg)
    (hsh : Shaveable T x.width z.width) (l : ℕ) (th : Angle) (X Z : Reg)
    (h : Op.child l th X Z ∈ bodyOps T phi x z) :
    phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < phaseInputSize x z := by
  obtain ⟨hk, hW, hx, hz⟩ := shaveable_hyp T x z hsh
  have := nodeOps_ok0 T.k (phaseLimbWidth x z T.k) T.pts (weight T x z) none phi x.active z.active hk hW hx hz _ h
  obtain ⟨-, -, h1, h2⟩ := this
  show max X.width Z.width < max x.width z.width
  have e1 : x.active.width = x.width := rfl
  have e2 : z.active.width = z.width := rfl
  omega

theorem cBodyOps_narrow (T : ToomCookTable) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (hsh : Shaveable T x.width z.width) (l c : ℕ) (th : Angle) (X Z : Reg)
    (h : Op.cchild l c th X Z ∈ cBodyOps T ctrl phi x z) :
    c = ctrl ∧ phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < phaseInputSize x z := by
  obtain ⟨hk, hW, hx, hz⟩ := shaveable_hyp T x z hsh
  have := nodeOps_ok0 T.k (phaseLimbWidth x z T.k) T.pts (weight T x z) (some ctrl) phi x.active z.active hk hW hx hz _ h
  obtain ⟨hc, -, -, h1, h2⟩ := this
  refine ⟨(Option.some.inj hc).symm, ?_⟩
  show max X.width Z.width < max x.width z.width
  have e1 : x.active.width = x.width := rfl
  have e2 : z.active.width = z.width := rfl
  omega

/-- N1: limb arithmetic for a shaveable node. -/
theorem n1_limbs {T : ToomCookTable} {wx wz : ℕ} (h : shaveable T wx wz = true) :
    2 ≤ T.k ∧ 1 ≤ min (wx / T.k) (wz / T.k) ∧
      T.k * min (wx / T.k) (wz / T.k) ≤ wx ∧ T.k * min (wx / T.k) (wz / T.k) ≤ wz := by
  have hsh' := h
  simp only [shaveable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsh'
  obtain ⟨hW0, -⟩ := hsh'
  refine ⟨T.hk, hW0, ?_, ?_⟩
  · have h1 : min (wx / T.k) (wz / T.k) ≤ wx / T.k := min_le_left _ _
    have h2 : T.k * (wx / T.k) ≤ wx := Nat.mul_div_le _ _
    exact le_trans (Nat.mul_le_mul_left _ h1) h2
  · have h1 : min (wx / T.k) (wz / T.k) ≤ wz / T.k := min_le_right _ _
    have h2 : T.k * (wz / T.k) ≤ wz := Nat.mul_div_le _ _
    exact le_trans (Nat.mul_le_mul_left _ h1) h2

/-- N1: every limb is a nonempty sub-register strictly narrower than the register. -/
theorem n1_limb_narrow (x : Reg) (k W : ℕ) (hk : 2 ≤ k) (hW : 1 ≤ W) (hkW : k * W ≤ x.width) :
    ∀ R ∈ limbs x k W, (∀ q ∈ R.qubits, q ∈ x.qubits) ∧ 0 < R.width ∧ R.width < x.width := by
  intro R hR
  have hxs := limbs_struct x k W (by omega) (by omega) hkW
  refine ⟨fun q hq => ?_, limbs_ok x k W hk hW hkW R hR⟩
  rw [← hxs.2.1]; exact List.mem_flatMap.2 ⟨R, hR, hq⟩

/-- N2: every op of the node program satisfies `OpOK` (uniformly in the points, weights, control). -/
theorem n2_nodeOps_ok (k : ℕ) (pts : List Point) (c : ℕ → ℚ) (ctrl : Option ℕ) (phi : Angle)
    (xs zs : Reg) (W : ℕ) (hk : 2 ≤ k) (hW : 1 ≤ W) (hx : k * W ≤ xs.width) (hz : k * W ≤ zs.width) :
    ∀ o ∈ nodeOps k pts c ctrl phi xs zs W, OpOK xs zs ctrl o :=
  nodeOps_ok0 k W pts c ctrl phi xs zs hk hW hx hz

/-- N6: dispatcher equation, no table (uncontrolled). -/
theorem n6_signedPlanOf_none (P : ShorLoweringPolicy) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (h : P.choose (phaseInputSize x z) = none) :
    signedPlanOf P phi x z n none h = PhaseLoweringPlan.signedBase phi x z := by
  rw [signedPlanOf]

/-- N6: dispatcher equation, table not shaveable (uncontrolled). -/
theorem n6_signedPlanOf_some_noshave (P : ShorLoweringPolicy) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (T : ToomCookTable) (h : P.choose (phaseInputSize x z) = some T)
    (hs : shaveable T x.width z.width = false) :
    signedPlanOf P phi x z n (some T) h = PhaseLoweringPlan.signedBase phi x z := by
  rw [signedPlanOf]; simp [hs]

/-- N6: dispatcher equation, table shaveable (uncontrolled). -/
theorem n6_signedPlanOf_some_shave (P : ShorLoweringPolicy) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (T : ToomCookTable) (h : P.choose (phaseInputSize x z) = some T)
    (hs : shaveable T x.width z.width = true) :
    signedPlanOf P phi x z n (some T) h =
      PhaseLoweringPlan.signedBy phi x z (body T phi x z)
        (opsPlan P n (phaseInputSize x z)
          (fun _l θ X Z _hlt => signedPlanOf P θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
          (fun _l c θ X Z _ => PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (bodyOps T phi x z)) := by
  rw [signedPlanOf]; simp [hs]

/-- N6: controlled dispatcher equation, no table. -/
theorem n6_cSignedPlanOf_none (P : ShorLoweringPolicy) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (h : P.choose (phaseInputSize x z) = none) :
    cSignedPlanOf P ctrl phi x z n none h = PhaseLoweringPlan.cSignedBase ctrl phi x z := by
  rw [cSignedPlanOf]

/-- N6: controlled dispatcher equation, table not shaveable. -/
theorem n6_cSignedPlanOf_some_noshave (P : ShorLoweringPolicy) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (n : ℕ) (T : ToomCookTable) (h : P.choose (phaseInputSize x z) = some T)
    (hs : shaveable T x.width z.width = false) :
    cSignedPlanOf P ctrl phi x z n (some T) h = PhaseLoweringPlan.cSignedBase ctrl phi x z := by
  rw [cSignedPlanOf]; simp [hs]

/-- N6: controlled dispatcher equation, table shaveable. -/
theorem n6_cSignedPlanOf_some_shave (P : ShorLoweringPolicy) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (n : ℕ) (T : ToomCookTable) (h : P.choose (phaseInputSize x z) = some T)
    (hs : shaveable T x.width z.width = true) :
    cSignedPlanOf P ctrl phi x z n (some T) h =
      PhaseLoweringPlan.cSignedBy ctrl phi x z (cBody T ctrl phi x z)
        (opsPlan P n (phaseInputSize x z)
          (fun _l θ X Z _ => PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (fun _l c θ X Z _hlt => cSignedPlanOf P c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
          (cBodyOps T ctrl phi x z)) := by
  rw [cSignedPlanOf]; simp [hs]


/-- N4 (i): an op list is a fragment. -/
theorem n4_frag_opsGate : ∀ ops : List Op, Frag (opsGate ops) := by
  intro ops
  induction ops with
  | nil => simp [opsGate, Frag]
  | cons o os ih =>
    refine ⟨?_, ih⟩
    cases o <;> simp [Op.gate, Frag]

theorem ofReg_ownedQubits (R : Reg) : (ExtReg.ofReg R).ownedQubits = R.qubits := by
  simp [ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty]

theorem bitReg_ownedQubits (a : ℕ) : (bitReg a).ownedQubits = [a] := by
  simp [bitReg, ofReg_ownedQubits, Reg.singleton]

/-- N4 (ii), generic in the optional control. -/
theorem n4_opsGate_support_gen (ctrl : Option ℕ) (x z : ExtReg) (ops : List Op)
    (h : ∀ o ∈ ops, OpOK x.active z.active ctrl o) :
    ∀ p ∈ (opsGate ops).qubitSupport,
      (∃ c, ctrl = some c ∧ p = c) ∨ p ∈ x.ownedQubits ∨ p ∈ z.ownedQubits := by
  have hxz : ∀ q ∈ x.active.qubits ++ z.active.qubits,
      (∃ c, ctrl = some c ∧ q = c) ∨ q ∈ x.ownedQubits ∨ q ∈ z.ownedQubits := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact Or.inr (Or.inl (List.mem_append_left _ h))
    · exact Or.inr (Or.inr (List.mem_append_left _ h))
  induction ops with
  | nil => intro p hp; simp [opsGate, Gate.qubitSupport] at hp
  | cons o os ih =>
    intro p hp
    have ho := h o (List.mem_cons_self ..)
    have ih' := ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
    simp only [opsGate, Gate.qubitSupport, Set.mem_union] at hp
    rcases hp with hp | hp
    · cases o with
      | cnot c t =>
        obtain ⟨hc, ht⟩ := ho
        simp only [Op.gate, Gate.qubitSupport, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl
        · exact hxz _ hc
        · exact hxz _ ht
      | tof a b t =>
        obtain ⟨ha, hb, ht⟩ := ho
        simp only [Op.gate, Gate.qubitSupport, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact hxz _ ha
        · exact hxz _ hb
        · exact hxz _ ht
      | tap θ a b =>
        obtain ⟨ha, hb⟩ := ho
        simp [Op.gate, Gate.qubitSupport, bitReg_ownedQubits] at hp
        rcases hp with rfl | rfl
        · exact hxz _ ha
        · exact hxz _ hb
      | ctap θ c a b =>
        obtain ⟨hc, ha, hb⟩ := ho
        simp [Op.gate, Gate.qubitSupport, bitReg_ownedQubits] at hp
        rcases hp with rfl | rfl | rfl
        · exact Or.inl ⟨_, hc, rfl⟩
        · exact hxz _ ha
        · exact hxz _ hb
      | child l θ R S =>
        obtain ⟨hR, hS, -, -⟩ := ho
        simp [Op.gate, Gate.qubitSupport, ofReg_ownedQubits] at hp
        rcases hp with hp | hp
        · exact Or.inr (Or.inl (List.mem_append_left _ (hR _ hp)))
        · exact Or.inr (Or.inr (List.mem_append_left _ (hS _ hp)))
      | cchild l c θ R S =>
        obtain ⟨hc, hR, hS, -, -⟩ := ho
        simp [Op.gate, Gate.qubitSupport, ofReg_ownedQubits] at hp
        rcases hp with rfl | hp | hp
        · exact Or.inl ⟨_, hc, rfl⟩
        · exact Or.inr (Or.inl (List.mem_append_left _ (hR _ hp)))
        · exact Or.inr (Or.inr (List.mem_append_left _ (hS _ hp)))
    · exact ih' p hp

/-- N4 (ii): support of an op list inside the operands' owned qubits (uncontrolled). -/
theorem n4_opsGate_support (x z : ExtReg) (ops : List Op)
    (h : ∀ o ∈ ops, OpOK x.active z.active none o) :
    ∀ p ∈ (opsGate ops).qubitSupport, p ∈ x.ownedQubits ∨ p ∈ z.ownedQubits := by
  intro p hp
  rcases n4_opsGate_support_gen none x z ops h p hp with ⟨c, hc, _⟩ | h
  · simp at hc
  · exact h

/-- N4 (ii), controlled twin. -/
theorem n4_opsGate_csupport (ctrl : ℕ) (x z : ExtReg) (ops : List Op)
    (h : ∀ o ∈ ops, OpOK x.active z.active (some ctrl) o) :
    ∀ p ∈ (opsGate ops).qubitSupport, p = ctrl ∨ p ∈ x.ownedQubits ∨ p ∈ z.ownedQubits := by
  intro p hp
  rcases n4_opsGate_support_gen (some ctrl) x z ops h p hp with ⟨c, hc, rfl⟩ | h
  · simp at hc; exact Or.inl (by rw [hc])
  · exact Or.inr h


/-- N5 (a): readiness of `opsPlan` from readiness of the supplied child plans. -/
theorem n5_opsPlan_ready (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (n bound : ℕ)
    (rec : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (ops : List Op)
    (hrec : ∀ l θ X Z, Op.child l θ X Z ∈ ops → ∀ (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      ∀ ψ, PhaseLoweringOffersReady qs (rec l θ X Z h) ψ)
    (hcrec : ∀ l c θ X Z, Op.cchild l c θ X Z ∈ ops → ∀ (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      ∀ ψ, PhaseLoweringOffersReady qs (crec l c θ X Z h) ψ) :
    ∀ ψ, PhaseLoweringOffersReady qs (opsPlan P n bound rec crec ops) ψ := by
  induction ops with
  | nil => intro ψ; trivial
  | cons o os ih =>
    intro ψ
    refine ⟨?_, ih (fun l θ X Z hm => hrec l θ X Z (List.mem_cons_of_mem _ hm))
      (fun l c θ X Z hm => hcrec l c θ X Z (List.mem_cons_of_mem _ hm)) _⟩
    cases o with
    | cnot c t => trivial
    | tof a b t => trivial
    | tap θ a b => trivial
    | ctap θ c a b => trivial
    | child l θ X Z =>
      by_cases h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
      · have e : opPlan P n bound rec crec (.child l θ X Z) = rec l θ X Z h := by
          simp [opPlan, h]; rfl
        rw [e]
        exact hrec l θ X Z (List.mem_cons_self ..) h ψ
      · have e : opPlan P n bound rec crec (.child l θ X Z) =
            PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
          simp [opPlan, h]; rfl
        rw [e]; trivial
    | cchild l c θ X Z =>
      by_cases h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
      · have e : opPlan P n bound rec crec (.cchild l c θ X Z) = crec l c θ X Z h := by
          simp [opPlan, h]; rfl
        rw [e]
        exact hcrec l c θ X Z (List.mem_cons_self ..) h ψ
      · have e : opPlan P n bound rec crec (.cchild l c θ X Z) =
            PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
          simp [opPlan, h]; rfl
        rw [e]; trivial



/-- Limb arithmetic of a shaveable node, in the form `n2_nodeOps_ok` consumes. -/
theorem shave_limbs (T : ToomCookTable) (x z : ExtReg) (hs : shaveable T x.width z.width = true) :
    2 ≤ T.k ∧ 1 ≤ phaseLimbWidth x z T.k ∧ T.k * phaseLimbWidth x z T.k ≤ x.active.width ∧
      T.k * phaseLimbWidth x z T.k ≤ z.active.width := by
  have hsh' := hs
  simp only [shaveable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsh'
  obtain ⟨hW0, -⟩ := hsh'
  refine ⟨T.hk, hW0, ?_, ?_⟩
  · have h1 : phaseLimbWidth x z T.k ≤ x.width / T.k := min_le_left _ _
    have h2 : T.k * (x.width / T.k) ≤ x.width := Nat.mul_div_le _ _
    exact le_trans (Nat.mul_le_mul_left _ h1) h2
  · have h1 : phaseLimbWidth x z T.k ≤ z.width / T.k := min_le_right _ _
    have h2 : T.k * (z.width / T.k) ≤ z.width := Nat.mul_div_le _ _
    exact le_trans (Nat.mul_le_mul_left _ h1) h2

theorem body_opsOK (T : ToomCookTable) (phi : Angle) (x z : ExtReg)
    (hs : shaveable T x.width z.width = true) :
    ∀ o ∈ bodyOps T phi x z, OpOK x.active z.active none o := by
  obtain ⟨hk, hW, hx, hz⟩ := shave_limbs T x z hs
  exact n2_nodeOps_ok T.k T.pts (weight T x z) none phi x.active z.active _ hk hW hx hz

theorem cBody_opsOK (T : ToomCookTable) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (hs : shaveable T x.width z.width = true) :
    ∀ o ∈ cBodyOps T ctrl phi x z, OpOK x.active z.active (some ctrl) o := by
  obtain ⟨hk, hW, hx, hz⟩ := shave_limbs T x z hs
  exact n2_nodeOps_ok T.k T.pts (weight T x z) (some ctrl) phi x.active z.active _ hk hW hx hz

theorem ofReg_ownedDisjoint (x z : ExtReg) (X Z : Reg) (hxz : ExtReg.OwnedDisjoint x z)
    (hX : ∀ q ∈ X.qubits, q ∈ x.active.qubits) (hZ : ∀ q ∈ Z.qubits, q ∈ z.active.qubits) :
    ExtReg.OwnedDisjoint (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
  unfold ExtReg.OwnedDisjoint
  rw [ofReg_ownedQubits, ofReg_ownedQubits]
  intro a ha hb
  exact hxz (List.mem_append_left _ (hX a ha)) (List.mem_append_left _ (hZ a hb))

theorem ofReg_ctrlDisjoint (c : ℕ) (x z : ExtReg) (X Z : Reg) (hc : ExtReg.CtrlDisjoint c x z)
    (hX : ∀ q ∈ X.qubits, q ∈ x.active.qubits) (hZ : ∀ q ∈ Z.qubits, q ∈ z.active.qubits) :
    ExtReg.CtrlDisjoint c (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
  unfold ExtReg.CtrlDisjoint
  rw [ofReg_ownedQubits, ofReg_ownedQubits]
  exact ⟨fun h => hc.1 (List.mem_append_left _ (hX c h)),
    fun h => hc.2 (List.mem_append_left _ (hZ c h))⟩

theorem activeDisjoint_of_owned (x z : ExtReg) (hxz : ExtReg.OwnedDisjoint x z) :
    ExtReg.ActiveDisjoint x z := by
  intro a ha hb
  exact hxz (List.mem_append_left _ ha) (List.mem_append_left _ hb)


/-- N8 core (uncontrolled), by strong induction on `phaseInputSize x z`. -/
theorem n8_ready_core (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) :
    ∀ (N : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ) (o : Option ToomCookTable)
      (h : P.choose (phaseInputSize x z) = o), phaseInputSize x z = N →
      ExtReg.OwnedDisjoint x z → ∀ ψ : qs.State,
      PhaseLoweringOffersReady qs (signedPlanOf P phi x z n o h) ψ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro phi x z n o h hN hxz ψ
  cases o with
  | none => rw [n6_signedPlanOf_none P phi x z n h]; trivial
  | some T =>
    by_cases hs : shaveable T x.width z.width = true
    · rw [n6_signedPlanOf_some_shave P phi x z n T h hs]
      have hok := body_opsOK T phi x z hs
      refine ⟨?_, ?_⟩
      · refine n5_opsPlan_ready qs P n (phaseInputSize x z) _ _ (bodyOps T phi x z) ?_ ?_ ψ
        · intro l θ X Z hm hlt ψ'
          obtain ⟨hR, hS, -, -⟩ := hok _ hm
          exact ih _ (hN ▸ hlt) θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl rfl
            (ofReg_ownedDisjoint x z X Z hxz hR hS) ψ'
        · intro l c θ X Z hm hlt ψ'
          trivial
      · exact eval_eq_SPP_of_run qs (body T phi x z) (n4_frag_opsGate _) phi x z
          (fun s => body_run T phi x z (hP.of_choose h).1 hs (activeDisjoint_of_owned x z hxz) s) ψ
    · rw [n6_signedPlanOf_some_noshave P phi x z n T h (by simpa using hs)]; trivial


/-- N8 core (controlled), by strong induction on `phaseInputSize x z`. -/
theorem n8_cready_core (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) :
    ∀ (N : ℕ) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ) (o : Option ToomCookTable)
      (h : P.choose (phaseInputSize x z) = o), phaseInputSize x z = N →
      ExtReg.OwnedDisjoint x z → ExtReg.CtrlDisjoint ctrl x z → ∀ ψ : qs.State,
      PhaseLoweringOffersReady qs (cSignedPlanOf P ctrl phi x z n o h) ψ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro ctrl phi x z n o h hN hxz hc ψ
  cases o with
  | none => rw [n6_cSignedPlanOf_none P ctrl phi x z n h]; trivial
  | some T =>
    by_cases hs : shaveable T x.width z.width = true
    · rw [n6_cSignedPlanOf_some_shave P ctrl phi x z n T h hs]
      have hok := cBody_opsOK T ctrl phi x z hs
      refine ⟨?_, ?_⟩
      · refine n5_opsPlan_ready qs P n (phaseInputSize x z) _ _ (cBodyOps T ctrl phi x z) ?_ ?_ ψ
        · intro l θ X Z hm hlt ψ'
          trivial
        · intro l c' θ X Z hm hlt ψ'
          obtain ⟨hcc, hR, hS, -, -⟩ := hok _ hm
          have hc' : c' = ctrl := by simpa using hcc.symm
          subst hc'
          exact ih _ (hN ▸ hlt) c' θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl rfl
            (ofReg_ownedDisjoint x z X Z hxz hR hS) (ofReg_ctrlDisjoint c' x z X Z hc hR hS) ψ'
      · exact eval_eq_CSPP_of_run qs (cBody T ctrl phi x z) (n4_frag_opsGate _) ctrl phi x z
          (fun s => cBody_run T ctrl phi x z (hP.of_choose h).1 hs (activeDisjoint_of_owned x z hxz)
            (fun h' => hc.1 (List.mem_append_left _ h')) (fun h' => hc.2 (List.mem_append_left _ h')) s) ψ
    · rw [n6_cSignedPlanOf_some_noshave P ctrl phi x z n T h (by simpa using hs)]; trivial
/-! ## N7 / N12 / N13 / N14 (this file) -/

theorem primOnly_sequence : ∀ gs : List LowGate, (∀ g ∈ gs, g.primOnly = true) →
    (LowGate.sequence gs).primOnly = true := by
  intro gs
  induction gs with
  | nil => intro _; simp [LowGate.sequence, LowGate.primOnly]
  | cons g gs ih =>
      intro h
      simp only [LowGate.sequence, LowGate.primOnly, Bool.and_eq_true]
      exact ⟨h g (by simp), ih (fun u hu => h u (by simp [hu]))⟩

theorem primOnly_CPhase (c t : ℕ) (θ : Angle) : (LowGate.CPhase c t θ).primOnly = true := by
  unfold LowGate.CPhase
  split <;> simp [LowGate.primOnly]

theorem primOnly_CCPhase (a b c : ℕ) (θ : Angle) : (LowGate.CCPhase a b c θ).primOnly = true := by
  unfold LowGate.CCPhase
  split
  · exact primOnly_CPhase _ _ _
  · split
    · exact primOnly_CPhase _ _ _
    · split
      · exact primOnly_CPhase _ _ _
      · simp [LowGate.primOnly, primOnly_CPhase]

theorem primOnly_naive (phi : Angle) (x z : ExtReg) :
    (LowGate.Naive_SignedPhaseProd phi x z).primOnly = true := by
  apply primOnly_sequence
  intro g hg
  simp only [LowGate.naiveSignedPhaseGates, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨xt, _, zt, _, rfl⟩ := hg
  exact primOnly_CPhase _ _ _

theorem primOnly_cnaive (ctrl : ℕ) (phi : Angle) (x z : ExtReg) :
    (LowGate.Naive_CSignedPhaseProd ctrl phi x z).primOnly = true := by
  apply primOnly_sequence
  intro g hg
  simp only [LowGate.naiveCSignedPhaseGates, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨xt, _, zt, _, rfl⟩ := hg
  exact primOnly_CCPhase _ _ _ _

theorem used_of_touchIn (L : Finset ℕ) : ∀ g : LowGate, TouchIn L g → g.usedQubits ⊆ L := by
  intro g
  induction g with
  | id => intro _; simp [LowGate.usedQubits]
  | seq U V ihU ihV =>
      intro h
      simp only [LowGate.usedQubits]
      exact Finset.union_subset (ihU h.1) (ihV h.2)
  | adj U ih => intro h; exact ih h
  | zeroExtend _ _ | signExtend _ _ | zeroDealloc _ _ | signDealloc _ _ => intro h; exact h.elim
  | _ => intro h; exact h

theorem touchIn_of_primOnly_used (L : Finset ℕ) : ∀ g : LowGate, g.primOnly = true →
    g.usedQubits ⊆ L → TouchIn L g := by
  intro g
  induction g with
  | id => intro _ _; trivial
  | seq U V ihU ihV =>
      intro h hu
      simp only [LowGate.primOnly, Bool.and_eq_true] at h
      simp only [LowGate.usedQubits] at hu
      exact ⟨ihU h.1 (Finset.union_subset_iff.mp hu).1, ihV h.2 (Finset.union_subset_iff.mp hu).2⟩
  | adj U ih =>
      intro h hu
      exact ih h hu
  | H _ | X _ | Phase _ _ | CNOT _ _ | Toffoli _ _ _ | RadixReverse _ _ =>
      intro _ hu; exact hu
  | _ => intro h; simp [LowGate.primOnly] at h

/-- Shape of a plan relative to a live set `S`. -/
def Shape {P : ShorLoweringPolicy} {n : ℕ} {U : Gate} (S : Finset ℕ)
    (plan : PhaseLoweringPlan P n U) : Prop :=
  plan.StepsOK ∧ plan.ViaOK ∧ (lowerGateRec plan).primOnly = true ∧
    (lowerGateRec plan).usedQubits ⊆ S

theorem regQubitSet_subset_iff (S : Finset ℕ) (R : Reg) :
    regQubitSet R ⊆ S ↔ ∀ q ∈ R.qubits, q ∈ S := by
  simp [regQubitSet, Finset.subset_iff]

theorem shape_id {P : ShorLoweringPolicy} (n : ℕ) (S : Finset ℕ) :
    Shape S (PhaseLoweringPlan.id (P := P) n) := by
  refine ⟨trivial, trivial, ?_, ?_⟩
  · simp [lowerGateRec, LowGate.primOnly]
  · simp [lowerGateRec, LowGate.usedQubits]

theorem shape_seq {P : ShorLoweringPolicy} {n : ℕ} {U V : Gate} (S : Finset ℕ)
    {l : PhaseLoweringPlan P n U} {r : PhaseLoweringPlan P n V}
    (hl : Shape S l) (hr : Shape S r) : Shape S (PhaseLoweringPlan.seq l r) := by
  refine ⟨⟨hl.1, hr.1⟩, ⟨hl.2.1, hr.2.1⟩, ?_, ?_⟩
  · simp only [lowerGateRec, LowGate.primOnly, Bool.and_eq_true]
    exact ⟨hl.2.2.1, hr.2.2.1⟩
  · simp only [lowerGateRec, LowGate.usedQubits]
    exact Finset.union_subset hl.2.2.2 hr.2.2.2

theorem shape_CNOT {P : ShorLoweringPolicy} (n : ℕ) (S : Finset ℕ) {c t : ℕ}
    (hc : c ∈ S) (ht : t ∈ S) : Shape S (PhaseLoweringPlan.CNOT (P := P) n c t) := by
  refine ⟨trivial, trivial, ?_, ?_⟩
  · simp [lowerGateRec, LowGate.primOnly]
  · simp [lowerGateRec, LowGate.usedQubits, Finset.insert_subset_iff, hc, ht]

theorem shape_Toffoli {P : ShorLoweringPolicy} (n : ℕ) (S : Finset ℕ) {a b t : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (ht : t ∈ S) :
    Shape S (PhaseLoweringPlan.Toffoli (P := P) n a b t) := by
  refine ⟨trivial, trivial, ?_, ?_⟩
  · simp [lowerGateRec, LowGate.primOnly]
  · simp [lowerGateRec, LowGate.usedQubits, Finset.insert_subset_iff, ha, hb, ht]

theorem shape_signedBase {P : ShorLoweringPolicy} {n : ℕ} (S : Finset ℕ) (phi : Angle)
    (x z : ExtReg) (hx : regQubitSet x.active ⊆ S) (hz : regQubitSet z.active ⊆ S) :
    Shape S (PhaseLoweringPlan.signedBase (P := P) (initSize := n) phi x z) :=
  ⟨trivial, trivial, primOnly_naive phi x z, used_of_touchIn S _ (touchIn_naive phi hx hz)⟩

theorem shape_cSignedBase {P : ShorLoweringPolicy} {n : ℕ} (S : Finset ℕ) (ctrl : ℕ) (phi : Angle)
    (x z : ExtReg) (hc : ctrl ∈ S) (hx : regQubitSet x.active ⊆ S) (hz : regQubitSet z.active ⊆ S) :
    Shape S (PhaseLoweringPlan.cSignedBase (P := P) (initSize := n) ctrl phi x z) :=
  ⟨trivial, trivial, primOnly_cnaive ctrl phi x z,
    used_of_touchIn S _ (touchIn_cnaive phi hc hx hz)⟩

/-- Every qubit an op names is in `S`. -/
def OpInS (S : Finset ℕ) : Op → Prop
  | .cnot c t => c ∈ S ∧ t ∈ S
  | .tof a b t => a ∈ S ∧ b ∈ S ∧ t ∈ S
  | .tap _ a b => a ∈ S ∧ b ∈ S
  | .ctap _ c a b => c ∈ S ∧ a ∈ S ∧ b ∈ S
  | .child _ _ R Z => (∀ q ∈ R.qubits, q ∈ S) ∧ (∀ q ∈ Z.qubits, q ∈ S)
  | .cchild _ c _ R Z => c ∈ S ∧ (∀ q ∈ R.qubits, q ∈ S) ∧ (∀ q ∈ Z.qubits, q ∈ S)

theorem opsPlan_shape (P : ShorLoweringPolicy) (n bound : ℕ)
    (rec : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (S : Finset ℕ) (ops : List Op) (hops : ∀ o ∈ ops, OpInS S o)
    (hrec : ∀ l θ X Z, Op.child l θ X Z ∈ ops → ∀ (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      Shape S (rec l θ X Z h))
    (hcrec : ∀ l c θ X Z, Op.cchild l c θ X Z ∈ ops → ∀ (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      Shape S (crec l c θ X Z h)) :
    Shape S (opsPlan P n bound rec crec ops) := by
  induction ops with
  | nil => exact shape_id n S
  | cons o os ih =>
      have hos := ih (fun o' ho' => hops o' (List.mem_cons_of_mem _ ho'))
        (fun l θ X Z hm h => hrec l θ X Z (List.mem_cons_of_mem _ hm) h)
        (fun l c θ X Z hm h => hcrec l c θ X Z (List.mem_cons_of_mem _ hm) h)
      have ho := hops o (List.mem_cons_self ..)
      show Shape S (PhaseLoweringPlan.seq (opPlan P n bound rec crec o) (opsPlan P n bound rec crec os))
      refine shape_seq S ?_ hos
      cases o with
      | cnot c t => exact shape_CNOT n S ho.1 ho.2
      | tof a b t => exact shape_Toffoli n S ho.1 ho.2.1 ho.2.2
      | tap θ a b =>
          refine shape_signedBase S θ _ _ ?_ ?_
          · rw [regQubitSet_subset_iff]; intro q hq
            simp [bitReg, ExtReg.ofReg, Reg.singleton] at hq; subst hq; exact ho.1
          · rw [regQubitSet_subset_iff]; intro q hq
            simp [bitReg, ExtReg.ofReg, Reg.singleton] at hq; subst hq; exact ho.2
      | ctap θ c a b =>
          refine shape_cSignedBase S c θ _ _ ho.1 ?_ ?_
          · rw [regQubitSet_subset_iff]; intro q hq
            simp [bitReg, ExtReg.ofReg, Reg.singleton] at hq; subst hq; exact ho.2.1
          · rw [regQubitSet_subset_iff]; intro q hq
            simp [bitReg, ExtReg.ofReg, Reg.singleton] at hq; subst hq; exact ho.2.2
      | child l θ X Z =>
          by_cases h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
          · have e : opPlan P n bound rec crec (.child l θ X Z) = rec l θ X Z h := by
              simp only [opPlan]; exact dite_eq_left_of_eq_true (eq_true h)
            rw [e]
            exact hrec l θ X Z (List.mem_cons_self ..) h
          · have e : opPlan P n bound rec crec (.child l θ X Z) =
                PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
              simp only [opPlan]; exact dite_eq_right_of_eq_false (eq_false h)
            rw [e]
            exact shape_signedBase S θ _ _ ((regQubitSet_subset_iff _ _).mpr ho.1)
              ((regQubitSet_subset_iff _ _).mpr ho.2)
      | cchild l c θ X Z =>
          by_cases h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
          · have e : opPlan P n bound rec crec (.cchild l c θ X Z) = crec l c θ X Z h := by
              simp only [opPlan]; exact dite_eq_left_of_eq_true (eq_true h)
            rw [e]
            exact hcrec l c θ X Z (List.mem_cons_self ..) h
          · have e : opPlan P n bound rec crec (.cchild l c θ X Z) =
                PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) := by
              simp only [opPlan]; exact dite_eq_right_of_eq_false (eq_false h)
            rw [e]
            exact shape_cSignedBase S c θ _ _ ho.1 ((regQubitSet_subset_iff _ _).mpr ho.2.1)
              ((regQubitSet_subset_iff _ _).mpr ho.2.2)

/-- `OpOK` and live-set containment give `OpInS`. -/
theorem opInS_of_opOK (S : Finset ℕ) (xs zs : Reg) (ctrl : Option ℕ)
    (hxs : ∀ q ∈ xs.qubits, q ∈ S) (hzs : ∀ q ∈ zs.qubits, q ∈ S)
    (hc : ∀ c, ctrl = some c → c ∈ S) (o : Op) (h : OpOK xs zs ctrl o) : OpInS S o := by
  have hm : ∀ q ∈ xs.qubits ++ zs.qubits, q ∈ S := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hxs q hq
    · exact hzs q hq
  cases o with
  | cnot c t => exact ⟨hm _ h.1, hm _ h.2⟩
  | tof a b t => exact ⟨hm _ h.1, hm _ h.2.1, hm _ h.2.2⟩
  | tap _ a b => exact ⟨hm _ h.1, hm _ h.2⟩
  | ctap _ c a b => exact ⟨hc c h.1, hm _ h.2.1, hm _ h.2.2⟩
  | child _ _ R Z => exact ⟨fun q hq => hxs q (h.1 q hq), fun q hq => hzs q (h.2.1 q hq)⟩
  | cchild _ c _ R Z =>
      exact ⟨hc c h.1, fun q hq => hxs q (h.2.1 q hq), fun q hq => hzs q (h.2.2.1 q hq)⟩

theorem body_ok (T : ToomCookTable) (phi : Angle) (x z : ExtReg)
    (hs : shaveable T x.width z.width = true) :
    ∀ o ∈ bodyOps T phi x z, OpOK x.active z.active none o := by
  obtain ⟨hk, hW, hx, hz⟩ := n1_limbs hs
  exact n2_nodeOps_ok T.k T.pts (weight T x z) none phi x.active z.active (phaseLimbWidth x z T.k)
    hk hW hx hz

theorem cbody_ok (T : ToomCookTable) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (hs : shaveable T x.width z.width = true) :
    ∀ o ∈ cBodyOps T ctrl phi x z, OpOK x.active z.active (some ctrl) o := by
  obtain ⟨hk, hW, hx, hz⟩ := n1_limbs hs
  exact n2_nodeOps_ok T.k T.pts (weight T x z) (some ctrl) phi x.active z.active
    (phaseLimbWidth x z T.k) hk hW hx hz

theorem n7_shape (P : ShorLoweringPolicy) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (o : Option ToomCookTable) (h : P.choose (phaseInputSize x z) = o) :
    (signedPlanOf P phi x z n o h).StepsOK ∧ (signedPlanOf P phi x z n o h).ViaOK ∧
      (lowerGateRec (signedPlanOf P phi x z n o h)).primOnly = true ∧
      ∀ S : Finset ℕ, regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
        ∀ p ∈ (lowerGateRec (signedPlanOf P phi x z n o h)).usedQubits, p ∈ S := by
  suffices key : ∀ (N : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ) (o : Option ToomCookTable)
      (h : P.choose (phaseInputSize x z) = o), phaseInputSize x z = N →
      (signedPlanOf P phi x z n o h).StepsOK ∧ (signedPlanOf P phi x z n o h).ViaOK ∧
      (lowerGateRec (signedPlanOf P phi x z n o h)).primOnly = true ∧
      ∀ S : Finset ℕ, regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
        (lowerGateRec (signedPlanOf P phi x z n o h)).usedQubits ⊆ S from
    let k := key _ phi x z n o h rfl
    ⟨k.1, k.2.1, k.2.2.1, fun S hx hz => k.2.2.2 S hx hz⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro phi x z n o h hN
    have base : ∀ (hq : signedPlanOf P phi x z n o h = PhaseLoweringPlan.signedBase phi x z),
        (signedPlanOf P phi x z n o h).StepsOK ∧ (signedPlanOf P phi x z n o h).ViaOK ∧
        (lowerGateRec (signedPlanOf P phi x z n o h)).primOnly = true ∧
        ∀ S : Finset ℕ, regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
          (lowerGateRec (signedPlanOf P phi x z n o h)).usedQubits ⊆ S := by
      intro hq
      rw [hq]
      exact ⟨trivial, trivial, primOnly_naive phi x z, fun S hx hz =>
        used_of_touchIn S _ (touchIn_naive phi hx hz)⟩
    cases o with
    | none => exact base (n6_signedPlanOf_none P phi x z n h)
    | some T =>
      by_cases hs : shaveable T x.width z.width = true
      · have hok := body_ok T phi x z hs
        rw [n6_signedPlanOf_some_shave P phi x z n T h hs]
        have hsup := n4_opsGate_support x z (bodyOps T phi x z) hok
        have hfrag : (∀ p ∈ (body T phi x z).qubitSupport, p ∈ (Gate.SignedPhaseProd phi x z).qubitSupport) := by
          intro p hp; exact hsup p hp
        have hmain : ∀ S : Finset ℕ, regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
            Shape S (opsPlan P n (phaseInputSize x z)
              (fun _l θ X Z _hlt => signedPlanOf P θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
              (fun _l c θ X Z _ => PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
              (bodyOps T phi x z)) := by
          intro S hx hz
          rw [regQubitSet_subset_iff] at hx hz
          have hops : ∀ o ∈ bodyOps T phi x z, OpInS S o :=
            fun o ho => opInS_of_opOK S _ _ none hx hz (fun c hc => by simp at hc) o (hok o ho)
          refine opsPlan_shape P n _ _ _ S _ hops ?_ ?_
          · intro l θ X Z hm hlt
            have hX := (opInS_of_opOK S _ _ none hx hz (fun c hc => by simp at hc) _ (hok _ hm))
            have := ih (phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z)) (hN ▸ hlt) θ
              (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl rfl
            exact ⟨this.1, this.2.1, this.2.2.1,
              this.2.2.2 S ((regQubitSet_subset_iff _ _).mpr hX.1) ((regQubitSet_subset_iff _ _).mpr hX.2)⟩
          · intro l c θ X Z hm hlt
            have hX := (opInS_of_opOK S _ _ none hx hz (fun c hc => by simp at hc) _ (hok _ hm))
            exact shape_cSignedBase S c θ _ _ hX.1 ((regQubitSet_subset_iff _ _).mpr hX.2.1)
              ((regQubitSet_subset_iff _ _).mpr hX.2.2)
        have hS0 := hmain _ Finset.subset_union_left Finset.subset_union_right
        exact ⟨hS0.1, ⟨hfrag, hS0.2.1⟩, hS0.2.2.1, fun S hx hz => (hmain S hx hz).2.2.2⟩
      · have hs' : shaveable T x.width z.width = false := by simpa using hs
        exact base (n6_signedPlanOf_some_noshave P phi x z n T h hs')

theorem n7_cshape (P : ShorLoweringPolicy) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (o : Option ToomCookTable) (h : P.choose (phaseInputSize x z) = o) :
    (cSignedPlanOf P ctrl phi x z n o h).StepsOK ∧ (cSignedPlanOf P ctrl phi x z n o h).ViaOK ∧
      (lowerGateRec (cSignedPlanOf P ctrl phi x z n o h)).primOnly = true ∧
      ∀ S : Finset ℕ, ctrl ∈ S → regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
        ∀ p ∈ (lowerGateRec (cSignedPlanOf P ctrl phi x z n o h)).usedQubits, p ∈ S := by
  suffices key : ∀ (N : ℕ) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ) (o : Option ToomCookTable)
      (h : P.choose (phaseInputSize x z) = o), phaseInputSize x z = N →
      (cSignedPlanOf P ctrl phi x z n o h).StepsOK ∧ (cSignedPlanOf P ctrl phi x z n o h).ViaOK ∧
      (lowerGateRec (cSignedPlanOf P ctrl phi x z n o h)).primOnly = true ∧
      ∀ S : Finset ℕ, ctrl ∈ S → regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
        (lowerGateRec (cSignedPlanOf P ctrl phi x z n o h)).usedQubits ⊆ S from
    let k := key _ ctrl phi x z n o h rfl
    ⟨k.1, k.2.1, k.2.2.1, fun S hc hx hz => k.2.2.2 S hc hx hz⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro ctrl phi x z n o h hN
    have base : ∀ (hq : cSignedPlanOf P ctrl phi x z n o h = PhaseLoweringPlan.cSignedBase ctrl phi x z),
        (cSignedPlanOf P ctrl phi x z n o h).StepsOK ∧ (cSignedPlanOf P ctrl phi x z n o h).ViaOK ∧
        (lowerGateRec (cSignedPlanOf P ctrl phi x z n o h)).primOnly = true ∧
        ∀ S : Finset ℕ, ctrl ∈ S → regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
          (lowerGateRec (cSignedPlanOf P ctrl phi x z n o h)).usedQubits ⊆ S := by
      intro hq
      rw [hq]
      exact ⟨trivial, trivial, primOnly_cnaive ctrl phi x z, fun S hc hx hz =>
        used_of_touchIn S _ (touchIn_cnaive phi hc hx hz)⟩
    cases o with
    | none => exact base (n6_cSignedPlanOf_none P ctrl phi x z n h)
    | some T =>
      by_cases hs : shaveable T x.width z.width = true
      · have hok := cbody_ok T ctrl phi x z hs
        rw [n6_cSignedPlanOf_some_shave P ctrl phi x z n T h hs]
        have hsup := n4_opsGate_csupport ctrl x z (cBodyOps T ctrl phi x z) hok
        have hfrag : (∀ p ∈ (cBody T ctrl phi x z).qubitSupport,
            p ∈ (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport) := by
          intro p hp; exact hsup p hp
        have hmain : ∀ S : Finset ℕ, ctrl ∈ S → regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
            Shape S (opsPlan P n (phaseInputSize x z)
              (fun _l θ X Z _ => PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
              (fun _l c θ X Z _hlt => cSignedPlanOf P c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
              (cBodyOps T ctrl phi x z)) := by
          intro S hc hx hz
          rw [regQubitSet_subset_iff] at hx hz
          have hc' : ∀ c, some ctrl = some c → c ∈ S := fun c hc2 => by
            cases hc2; exact hc
          have hops : ∀ o ∈ cBodyOps T ctrl phi x z, OpInS S o :=
            fun o ho => opInS_of_opOK S _ _ (some ctrl) hx hz hc' o (hok o ho)
          refine opsPlan_shape P n _ _ _ S _ hops ?_ ?_
          · intro l θ X Z hm hlt
            have hX := (opInS_of_opOK S _ _ (some ctrl) hx hz hc' _ (hok _ hm))
            exact shape_signedBase S θ _ _ ((regQubitSet_subset_iff _ _).mpr hX.1)
              ((regQubitSet_subset_iff _ _).mpr hX.2)
          · intro l c θ X Z hm hlt
            have hX := (opInS_of_opOK S _ _ (some ctrl) hx hz hc' _ (hok _ hm))
            have := ih (phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z)) (hN ▸ hlt) c θ
              (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl rfl
            exact ⟨this.1, this.2.1, this.2.2.1,
              this.2.2.2 S hX.1 ((regQubitSet_subset_iff _ _).mpr hX.2.1)
                ((regQubitSet_subset_iff _ _).mpr hX.2.2)⟩
        have hS0 := hmain (insert ctrl (regQubitSet x.active ∪ regQubitSet z.active))
          (Finset.mem_insert_self _ _)
          (Finset.subset_union_left.trans (Finset.subset_insert _ _))
          (Finset.subset_union_right.trans (Finset.subset_insert _ _))
        exact ⟨hS0.1, ⟨hfrag, hS0.2.1⟩, hS0.2.2.1, fun S hc hx hz => (hmain S hc hx hz).2.2.2⟩
      · have hs' : shaveable T x.width z.width = false := by simpa using hs
        exact base (n6_cSignedPlanOf_some_noshave P ctrl phi x z n T h hs')

/-! ### N13 -/

theorem walk_of_shape (m : NegationMethod) (g : LowGate) (hp : g.primOnly = true) (Ls : Finset ℕ)
    (hu : g.usedQubits ⊆ Ls) :
    after g true Ls = Ls ∧ g.peakQubitsFor m Ls = Ls.card ∧ WellFormed g true Ls := by
  refine ⟨?_, LowGate.peakQubitsFor_eq_of_support m g hp Ls hu, ?_⟩
  · rw [after_primOnly g hp, Finset.union_eq_left.mpr hu]
  · exact (touch_walk_anc (fun _ => 0) Ls g (touchIn_of_primOnly_used Ls g hp hu) true).2.2

theorem n13_walk_core (P : ShorLoweringPolicy) (phi : Angle) (x z : ExtReg) (Ls : Finset ℕ)
    (hx : regQubitSet x.active ⊆ Ls) (hz : regQubitSet z.active ⊆ Ls) :
    after (lowerGateRec (signedPlan P phi x z)) true Ls = Ls ∧
    (lowerGateRec (signedPlan P phi x z)).peakQubitsFor P.negation Ls = Ls.card ∧
    WellFormed (lowerGateRec (signedPlan P phi x z)) true Ls := by
  have hs := n7_shape P phi x z (phaseInputSize x z) _ rfl
  exact walk_of_shape _ _ hs.2.2.1 Ls (fun p hp => hs.2.2.2 Ls hx hz p hp)

theorem n13_cwalk_core (P : ShorLoweringPolicy) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (Ls : Finset ℕ)
    (hc : ctrl ∈ Ls) (hx : regQubitSet x.active ⊆ Ls) (hz : regQubitSet z.active ⊆ Ls) :
    after (lowerGateRec (cSignedPlan P ctrl phi x z)) true Ls = Ls ∧
    (lowerGateRec (cSignedPlan P ctrl phi x z)).peakQubitsFor P.negation Ls = Ls.card ∧
    WellFormed (lowerGateRec (cSignedPlan P ctrl phi x z)) true Ls := by
  have hs := n7_cshape P ctrl phi x z (phaseInputSize x z) _ rfl
  exact walk_of_shape _ _ hs.2.2.1 Ls (fun p hp => hs.2.2.2 Ls hc hx hz p hp)

/-- N15: erase the angle of an op (angles set to `0`); the structural tag of the op is kept. -/
def Op.eraseTag : Op → Op
  | .cnot c t => .cnot c t
  | .tof a b t => .tof a b t
  | .tap _ a b => .tap 0 a b
  | .ctap _ c a b => .ctap 0 c a b
  | .child l _ R S => .child l 0 R S
  | .cchild l c _ R S => .cchild l c 0 R S

theorem tapBlock_erase_congr (ctrl : Option ℕ) (b : ℕ) {l l' : List (ℕ × Angle)}
    (h : l.map Prod.fst = l'.map Prod.fst) :
    (tapBlock ctrl b l).map Op.eraseTag = (tapBlock ctrl b l').map Op.eraseTag := by
  cases ctrl <;> simp only [tapBlock, List.map_map, Function.comp_def, Op.eraseTag]
  · have h1 : (l.map fun pθ => Op.tap 0 b pθ.1) = (l.map Prod.fst).map (fun q => Op.tap 0 b q) := by
      simp [List.map_map, Function.comp_def]
    have h2 : (l'.map fun pθ => Op.tap 0 b pθ.1) = (l'.map Prod.fst).map (fun q => Op.tap 0 b q) := by
      simp [List.map_map, Function.comp_def]
    rw [h1, h2, h]
  · rename_i c
    have h1 : (l.map fun pθ => Op.ctap 0 c b pθ.1) = (l.map Prod.fst).map (fun q => Op.ctap 0 c b q) := by
      simp [List.map_map, Function.comp_def]
    have h2 : (l'.map fun pθ => Op.ctap 0 c b pθ.1) = (l'.map Prod.fst).map (fun q => Op.ctap 0 c b q) := by
      simp [List.map_map, Function.comp_def]
    rw [h1, h2, h]

theorem tapsAgainst_erase (ctrl : Option ℕ) (a a' : Angle) (P : List (ℕ × ℤ)) (b : ℕ) (γ : ℤ) :
    (tapsAgainst ctrl a P b γ).map Op.eraseTag = (tapsAgainst ctrl a' P b γ).map Op.eraseTag := by
  unfold tapsAgainst
  exact tapBlock_erase_congr _ _ (by simp [List.map_map, Function.comp_def])

theorem compOps_erase (ctrl : Option ℕ) (a a' : Angle) (X Z : Reg) (sx sz : Bool) :
    (compOps ctrl a X Z sx sz).map Op.eraseTag = (compOps ctrl a' X Z sx sz).map Op.eraseTag := by
  unfold compOps
  split_ifs <;> simp only [List.map_append, List.map_nil] <;>
    first
    | (congr 1 <;> exact tapBlock_erase_congr _ _ (by simp [List.map_map, Function.comp_def]))
    | exact tapBlock_erase_congr _ _ (by simp [List.map_map, Function.comp_def])

theorem callChild_erase (l : ℕ) (ctrl : Option ℕ) (a a' : Angle) (X Z : Reg) (sx sz : Bool) :
    (callChild l ctrl a X Z sx sz).map Op.eraseTag = (callChild l ctrl a' X Z sx sz).map Op.eraseTag := by
  unfold callChild
  split_ifs
  · rfl
  · simp only [List.map_append, compOps_erase ctrl a a' X Z sx sz]
    cases ctrl <;> rfl

theorem departWith_erase (sp : SidePlan) (f g : ℕ → ℤ → List Op)
    (h : ∀ b γ, (f b γ).map Op.eraseTag = (g b γ).map Op.eraseTag) :
    (departWith id sp f).map Op.eraseTag = (departWith id sp g).map Op.eraseTag := by
  unfold departWith
  simp only [List.map_append, List.map_flatMap]
  congr 1
  · exact List.flatMap_congr fun e _ => h e.1 e.2
  · refine List.flatMap_congr fun ad _ => ?_
    split_ifs <;> simp [List.map_append, h]

theorem norm_fst (sp : Spec) (a a' : Angle) : (AF.norm sp a).1 = (AF.norm sp a').1 := by
  unfold AF.norm
  split
  · split <;> (try split_ifs) <;> rfl
  · rfl

theorem evalPPz_erase (l : ℕ) (ctrl : Option ℕ) (a a' : Angle) (xs zs : Spec) :
    (evalPPz l ctrl a xs zs).map Op.eraseTag = (evalPPz l ctrl a' xs zs).map Op.eraseTag := by
  unfold evalPPz
  split
  · split
    · rfl
    · simp only [List.map_append]
      congr 2
      · exact departWith_erase _ _ _ (fun b γ => tapsAgainst_erase _ _ _ _ _ _)
      · exact callChild_erase _ _ _ _ _ _ _ _
  · exact callChild_erase _ _ _ _ _ _ _ _
  · rfl

theorem evalPP_erase (l : ℕ) (ctrl : Option ℕ) (a a' : Angle) (xs zs : Spec) :
    (evalPP l ctrl a xs zs).map Op.eraseTag = (evalPP l ctrl a' xs zs).map Op.eraseTag := by
  unfold evalPP
  have h1 := norm_fst xs a a'
  have h2 := norm_fst zs (AF.norm xs a).2 (AF.norm xs a').2
  generalize AF.norm xs a = nx at *
  generalize AF.norm xs a' = nx' at *
  obtain ⟨s1, b1⟩ := nx
  obtain ⟨s1', b1'⟩ := nx'
  simp only at h1 h2 ⊢
  subst h1
  generalize AF.norm zs b1 = nz at *
  generalize AF.norm zs b1' = nz' at *
  obtain ⟨s2, b2⟩ := nz
  obtain ⟨s2', b2'⟩ := nz'
  simp only at h2 ⊢
  subst h2
  split
  · split
    · rfl
    · simp only [List.map_append]
      congr 2
      · exact departWith_erase _ _ _ (fun b γ => tapsAgainst_erase _ _ _ _ _ _)
      · exact evalPPz_erase _ _ _ _ _ _
  · exact evalPPz_erase _ _ _ _ _ _

theorem n15_nodeOps_erase (k : ℕ) (pts : List Point) (c : ℕ → ℚ) (ctrl : Option ℕ) (phi phi' : Angle)
    (x z : Reg) (W : ℕ) :
    (nodeOps k pts c ctrl phi x z W).map Op.eraseTag =
      (nodeOps k pts c ctrl phi' x z W).map Op.eraseTag := by
  unfold nodeOps
  simp only [List.map_flatMap]
  exact List.flatMap_congr fun l _ => evalPP_erase l ctrl _ _ _ _

theorem bodyOps_erase (T : ToomCookTable) (phi phi' : Angle) (x z : ExtReg) :
    (bodyOps T phi x z).map Op.eraseTag = (bodyOps T phi' x z).map Op.eraseTag := by
  unfold bodyOps
  exact n15_nodeOps_erase _ _ _ _ _ _ _ _ _

theorem cBodyOps_erase (T : ToomCookTable) (ctrl : ℕ) (phi phi' : Angle) (x z : ExtReg) :
    (cBodyOps T ctrl phi x z).map Op.eraseTag = (cBodyOps T ctrl phi' x z).map Op.eraseTag := by
  unfold cBodyOps
  exact n15_nodeOps_erase _ _ _ _ _ _ _ _ _
/-- N6: dispatcher equation, no table (uncontrolled). -/

theorem opPlan_erase (P : ShorLoweringPolicy) (n bound : ℕ)
    (rec : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (hrec : ∀ l θ θ' X Z (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      LowGate.eraseAngles (lowerGateRec (rec l θ X Z h)) =
        LowGate.eraseAngles (lowerGateRec (rec l θ' X Z h)))
    (hcrec : ∀ l c θ θ' X Z (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      LowGate.eraseAngles (lowerGateRec (crec l c θ X Z h)) =
        LowGate.eraseAngles (lowerGateRec (crec l c θ' X Z h))) :
    ∀ o o' : Op, Op.eraseTag o = Op.eraseTag o' →
      LowGate.eraseAngles (lowerGateRec (opPlan P n bound rec crec o)) =
        LowGate.eraseAngles (lowerGateRec (opPlan P n bound rec crec o')) := by
  intro o o' h
  cases o <;> cases o' <;> simp only [Op.eraseTag, reduceCtorEq, Op.cnot.injEq, Op.tof.injEq,
    Op.tap.injEq, Op.ctap.injEq, Op.child.injEq, Op.cchild.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · obtain ⟨-, rfl, rfl⟩ := h
    exact AngleFree.eraseAngles_naiveSigned _ _ _ _
  · obtain ⟨-, rfl, rfl, rfl⟩ := h
    exact AngleFree.eraseAngles_naiveCSigned _ _ _ _ _
  · obtain ⟨rfl, -, rfl, rfl⟩ := h
    rename_i l θ X Z θ'
    simp only [opPlan]
    by_cases hb : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
    · simp only [hb, ↓reduceDIte]; exact hrec _ _ _ _ _ hb
    · simp only [hb, ↓reduceDIte]; exact AngleFree.eraseAngles_naiveSigned _ _ _ _
  · obtain ⟨rfl, rfl, -, rfl, rfl⟩ := h
    rename_i l c θ X Z θ'
    simp only [opPlan]
    by_cases hb : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound
    · simp only [hb, ↓reduceDIte]; exact hcrec _ _ _ _ _ _ hb
    · simp only [hb, ↓reduceDIte]; exact AngleFree.eraseAngles_naiveCSigned _ _ _ _ _

theorem opsPlan_erase (P : ShorLoweringPolicy) (n bound : ℕ)
    (rec : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (hrec : ∀ l θ θ' X Z (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      LowGate.eraseAngles (lowerGateRec (rec l θ X Z h)) =
        LowGate.eraseAngles (lowerGateRec (rec l θ' X Z h)))
    (hcrec : ∀ l c θ θ' X Z (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound),
      LowGate.eraseAngles (lowerGateRec (crec l c θ X Z h)) =
        LowGate.eraseAngles (lowerGateRec (crec l c θ' X Z h))) :
    ∀ ops ops' : List Op, ops.map Op.eraseTag = ops'.map Op.eraseTag →
      LowGate.eraseAngles (lowerGateRec (opsPlan P n bound rec crec ops)) =
        LowGate.eraseAngles (lowerGateRec (opsPlan P n bound rec crec ops')) := by
  intro ops
  induction ops with
  | nil =>
    intro ops' h
    cases ops' with
    | nil => rfl
    | cons o os => simp at h
  | cons o os ih =>
    intro ops' h
    cases ops' with
    | nil => simp at h
    | cons o' os' =>
      simp only [List.map_cons, List.cons.injEq] at h
      show LowGate.seq _ _ = LowGate.seq _ _
      have h1 := opPlan_erase P n bound rec crec hrec hcrec o o' h.1
      have h2 := ih os' h.2
      change LowGate.eraseAngles (LowGate.seq _ _) = LowGate.eraseAngles (LowGate.seq _ _)
      show LowGate.seq _ _ = LowGate.seq _ _
      rw [h1, h2]

theorem signedPlanOf_erase (P : ShorLoweringPolicy) : ∀ N : ℕ, ∀ x z : ExtReg,
    phaseInputSize x z = N → ∀ (phi phi' : Angle) (n : ℕ) (o : Option ToomCookTable)
      (h : P.choose (phaseInputSize x z) = o),
      LowGate.eraseAngles (lowerGateRec (signedPlanOf P phi x z n o h)) =
        LowGate.eraseAngles (lowerGateRec (signedPlanOf P phi' x z n o h)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x z hN phi phi' n o h
    rcases o with _ | T
    · rw [n6_signedPlanOf_none P phi x z n h, n6_signedPlanOf_none P phi' x z n h]
      exact AngleFree.eraseAngles_naiveSigned phi phi' x z
    · by_cases hs : shaveable T x.width z.width = true
      · rw [n6_signedPlanOf_some_shave P phi x z n T h hs,
          n6_signedPlanOf_some_shave P phi' x z n T h hs]
        show LowGate.eraseAngles (lowerGateRec (opsPlan P n (phaseInputSize x z) _ _ _)) =
          LowGate.eraseAngles (lowerGateRec (opsPlan P n (phaseInputSize x z) _ _ _))
        refine opsPlan_erase P n (phaseInputSize x z) _ _ ?_ ?_ _ _ (bodyOps_erase T phi phi' x z)
        · intro l θ θ' X Z hlt
          exact ih (phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z)) (hN ▸ hlt)
            (ExtReg.ofReg X) (ExtReg.ofReg Z) rfl θ θ' n _ rfl
        · intro l c θ θ' X Z hlt
          exact AngleFree.eraseAngles_naiveCSigned c θ θ' _ _
      · have hs' : shaveable T x.width z.width = false := by simpa using hs
        rw [n6_signedPlanOf_some_noshave P phi x z n T h hs',
          n6_signedPlanOf_some_noshave P phi' x z n T h hs']
        exact AngleFree.eraseAngles_naiveSigned phi phi' x z

theorem cSignedPlanOf_erase (P : ShorLoweringPolicy) : ∀ N : ℕ, ∀ (ctrl : ℕ) (x z : ExtReg),
    phaseInputSize x z = N → ∀ (phi phi' : Angle) (n : ℕ) (o : Option ToomCookTable)
      (h : P.choose (phaseInputSize x z) = o),
      LowGate.eraseAngles (lowerGateRec (cSignedPlanOf P ctrl phi x z n o h)) =
        LowGate.eraseAngles (lowerGateRec (cSignedPlanOf P ctrl phi' x z n o h)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro ctrl x z hN phi phi' n o h
    rcases o with _ | T
    · rw [n6_cSignedPlanOf_none P ctrl phi x z n h, n6_cSignedPlanOf_none P ctrl phi' x z n h]
      exact AngleFree.eraseAngles_naiveCSigned ctrl phi phi' x z
    · by_cases hs : shaveable T x.width z.width = true
      · rw [n6_cSignedPlanOf_some_shave P ctrl phi x z n T h hs,
          n6_cSignedPlanOf_some_shave P ctrl phi' x z n T h hs]
        show LowGate.eraseAngles (lowerGateRec (opsPlan P n (phaseInputSize x z) _ _ _)) =
          LowGate.eraseAngles (lowerGateRec (opsPlan P n (phaseInputSize x z) _ _ _))
        refine opsPlan_erase P n (phaseInputSize x z) _ _ ?_ ?_ _ _ (cBodyOps_erase T ctrl phi phi' x z)
        · intro l θ θ' X Z hlt
          exact AngleFree.eraseAngles_naiveSigned θ θ' _ _
        · intro l c θ θ' X Z hlt
          exact ih (phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z)) (hN ▸ hlt) c
            (ExtReg.ofReg X) (ExtReg.ofReg Z) rfl θ θ' n _ rfl
      · have hs' : shaveable T x.width z.width = false := by simpa using hs
        rw [n6_cSignedPlanOf_some_noshave P ctrl phi x z n T h hs',
          n6_cSignedPlanOf_some_noshave P ctrl phi' x z n T h hs']
        exact AngleFree.eraseAngles_naiveCSigned ctrl phi phi' x z

end AFP3

namespace AFP3C

/-! ## Claims of the source (`pkg/source/main.tex` Section 4) -/

theorem lem_narrow (T : ToomCookTable) (φ : Angle) (x z : ExtReg)
    (hsh : AF.shaveable T x.width z.width = true) :
    ∀ (l : ℕ) (θ : Angle) (X Z : Reg), Op.child l θ X Z ∈ AF.bodyOps T φ x z →
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < phaseInputSize x z :=
  fun l θ X Z h => AFP3.bodyOps_narrow T φ x z hsh l θ X Z h

theorem lem_narrow_ctrl (T : ToomCookTable) (ctrl : ℕ) (φ : Angle) (x z : ExtReg)
    (hsh : AF.shaveable T x.width z.width = true) :
    ∀ (l c : ℕ) (θ : Angle) (X Z : Reg), Op.cchild l c θ X Z ∈ AF.cBodyOps T ctrl φ x z →
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < phaseInputSize x z :=
  fun l c θ X Z h => (AFP3.cBodyOps_narrow T ctrl φ x z hsh l c θ X Z h).2


theorem lem_root (P : ShorLoweringPolicy) (φ : Angle) (x z : ExtReg)
    (hsh : AF.shavedAt P x.width z.width = true) :
    ∃ (n' : ℕ) (G : Gate) (c : PhaseLoweringPlan P n' G),
      AF.signedPlan P φ x z = PhaseLoweringPlan.signedBy φ x z G c := by
  unfold shavedAt at hsh
  cases hc : P.choose (max x.width z.width) with
  | none => rw [hc] at hsh; simp at hsh
  | some T =>
    rw [hc] at hsh
    have hc' : P.choose (phaseInputSize x z) = some T := hc
    have e : ∀ (o : Option ToomCookTable) (h : P.choose (phaseInputSize x z) = o), o = some T →
        ∃ (G : Gate) (c : PhaseLoweringPlan P (phaseInputSize x z) G),
          signedPlanOf P φ x z (phaseInputSize x z) o h = PhaseLoweringPlan.signedBy φ x z G c := by
      intro o h ho
      subst ho
      rw [AFP3.n6_signedPlanOf_some_shave P φ x z (phaseInputSize x z) T h hsh]
      exact ⟨body T φ x z, _, rfl⟩
    obtain ⟨G, c, hG⟩ := e _ rfl hc'
    exact ⟨_, G, c, hG⟩

theorem lem_root_ctrl (P : ShorLoweringPolicy) (ctrl : ℕ) (φ : Angle) (x z : ExtReg)
    (hsh : AF.shavedAt P x.width z.width = true) :
    ∃ (n' : ℕ) (G : Gate) (c : PhaseLoweringPlan P n' G),
      AF.cSignedPlan P ctrl φ x z = PhaseLoweringPlan.cSignedBy ctrl φ x z G c := by
  unfold shavedAt at hsh
  cases hc : P.choose (max x.width z.width) with
  | none => rw [hc] at hsh; simp at hsh
  | some T =>
    rw [hc] at hsh
    have hc' : P.choose (phaseInputSize x z) = some T := hc
    have e : ∀ (o : Option ToomCookTable) (h : P.choose (phaseInputSize x z) = o), o = some T →
        ∃ (G : Gate) (c : PhaseLoweringPlan P (phaseInputSize x z) G),
          cSignedPlanOf P ctrl φ x z (phaseInputSize x z) o h =
            PhaseLoweringPlan.cSignedBy ctrl φ x z G c := by
      intro o h ho
      subst ho
      rw [AFP3.n6_cSignedPlanOf_some_shave P ctrl φ x z (phaseInputSize x z) T h hsh]
      exact ⟨cBody T ctrl φ x z, _, rfl⟩
    obtain ⟨G, c, hG⟩ := e _ rfl hc'
    exact ⟨_, G, c, hG⟩

theorem thm_readyOf (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) (phi : Angle) (x z : ExtReg)
    (n : ℕ) (o : Option ToomCookTable) (h : P.choose (phaseInputSize x z) = o) (ψ : qs.State)
    (hxz : ExtReg.OwnedDisjoint x z) :
    PhaseLoweringOffersReady qs (AF.signedPlanOf P phi x z n o h) ψ :=
  AFP3.n8_ready_core qs P hP _ phi x z n o h rfl hxz ψ

theorem thm_readyOf_ctrl (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) (ctrl : ℕ) (phi : Angle)
    (x z : ExtReg) (n : ℕ) (o : Option ToomCookTable) (h : P.choose (phaseInputSize x z) = o)
    (ψ : qs.State) (hxz : ExtReg.OwnedDisjoint x z) (hc : ExtReg.CtrlDisjoint ctrl x z) :
    PhaseLoweringOffersReady qs (AF.cSignedPlanOf P ctrl phi x z n o h) ψ :=
  AFP3.n8_cready_core qs P hP _ ctrl phi x z n o h rfl hxz hc ψ

theorem thm_ready (P : ShorLoweringPolicy) : AF.PlanReadyStmt P :=
  fun qs _ _ _ hP phi x z ψ hws _ =>
    thm_readyOf qs P hP phi x z _ _ rfl ψ hws.owned_disjoint

theorem thm_cready (P : ShorLoweringPolicy) : AF.CPlanReadyStmt P :=
  fun qs _ _ _ hP ctrl phi x z ψ hws _ =>
    thm_readyOf_ctrl qs P hP ctrl phi x z _ _ rfl ψ hws.owned_disjoint hws.control_disjoint

theorem cor_certificate {qs : QSemantics} [RegEncoding qs.Basis] [MeasureClass qs]
    [GateSemanticsFacts qs] [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible)
    (m : ℕ) :
    ∀ (T : ℕ → ℕ), ContinuedFractionSearchComplete T →
    ∀ inst : ShorOrderFindingInstance,
      _root_.Shor.Reference.referenceSuccessProbabilityAt m inst.N ≤
        probability_of_success
          (qs := qs)
          (evalC := LowerGateClass.evalL (qs := qs))
          (T := T)
          (verify := fun d => decide ((inst.a ^ d) % inst.N = 1))
          (x := (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofPolicyShavedOf P (thm_ready P) (thm_cready P)) hP m inst).output)
          (r := ord inst.a inst.N inst.coprime)
          (Q := ASize (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofPolicyShavedOf P (thm_ready P) (thm_cready P)) hP m inst).output)
          (C := (PhaseProductLowerer.Reference.referenceProgramAt
            (PhaseProductLowerer.ofPolicyShavedOf P (thm_ready P) (thm_cready P)) hP m inst).circuit)
          (ψ := qs.ket (RegEncoding.zero (Basis := qs.Basis))) :=
  PhaseProductLowerer.Reference.referenceProgramAt_success
    (PhaseProductLowerer.ofPolicyShavedOf P (thm_ready P) (thm_cready P)) hP m

theorem lem_shapeOf (P : ShorLoweringPolicy) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (o : Option ToomCookTable) (h : P.choose (phaseInputSize x z) = o) :
    (AF.signedPlanOf P phi x z n o h).StepsOK ∧ (AF.signedPlanOf P phi x z n o h).ViaOK ∧
      (lowerGateRec (AF.signedPlanOf P phi x z n o h)).primOnly = true :=
  let k := AFP3.n7_shape P phi x z n o h
  ⟨k.1, k.2.1, k.2.2.1⟩

theorem lem_shapeOf_ctrl (P : ShorLoweringPolicy) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (o : Option ToomCookTable) (h : P.choose (phaseInputSize x z) = o) :
    (AF.cSignedPlanOf P ctrl phi x z n o h).StepsOK ∧ (AF.cSignedPlanOf P ctrl phi x z n o h).ViaOK ∧
      (lowerGateRec (AF.cSignedPlanOf P ctrl phi x z n o h)).primOnly = true :=
  let k := AFP3.n7_cshape P ctrl phi x z n o h
  ⟨k.1, k.2.1, k.2.2.1⟩

theorem thm_footprint (P : ShorLoweringPolicy) (hr : AF.PlanReadyStmt P) (hc : AF.CPlanReadyStmt P) :
    PhaseProductLowerer.Footprint (PhaseProductLowerer.ofPolicyShavedOf P hr hc) where
  low phi x z _ := Readout.lowerGateRec_lowFootprint_of (AF.signedPlan P phi x z)
    (lem_shapeOf P phi x z _ _ rfl).1 (lem_shapeOf P phi x z _ _ rfl).2.1
  clow ctrl phi x z _ := Readout.lowerGateRec_lowFootprint_of (AF.cSignedPlan P ctrl phi x z)
    (lem_shapeOf_ctrl P ctrl phi x z _ _ rfl).1 (lem_shapeOf_ctrl P ctrl phi x z _ _ rfl).2.1
  owned phi x z _ := Readout.lowerGateRec_ownedFoot_of (AF.signedPlan P phi x z)
    (lem_shapeOf P phi x z _ _ rfl).1 (lem_shapeOf P phi x z _ _ rfl).2.1
  cowned ctrl phi x z _ := Readout.lowerGateRec_ownedFoot_of (AF.cSignedPlan P ctrl phi x z)
    (lem_shapeOf_ctrl P ctrl phi x z _ _ rfl).1 (lem_shapeOf_ctrl P ctrl phi x z _ _ rfl).2.1

theorem thm_walk (P : ShorLoweringPolicy) (hr : AF.PlanReadyStmt P) (hc : AF.CPlanReadyStmt P) :
    PhaseProductLowerer.PlanWalk (PhaseProductLowerer.ofPolicyShavedOf P hr hc) (fun _ _ => 0) := by
  intro _ phi x z _ Ls hx hz _
  have := AFP3.n13_walk_core P phi x z Ls hx hz
  exact ⟨this.1, this.2.1, this.2.2⟩

theorem thm_cwalk (P : ShorLoweringPolicy) (hr : AF.PlanReadyStmt P) (hc : AF.CPlanReadyStmt P) :
    PhaseProductLowerer.CPlanWalk (PhaseProductLowerer.ofPolicyShavedOf P hr hc) (fun _ _ => 0) := by
  intro _ ctrl phi x z _ Ls hc' hx hz _
  have := AFP3.n13_cwalk_core P ctrl phi x z Ls hc' hx hz
  exact ⟨this.1, this.2.1, this.2.2⟩

theorem thm_qubits2n (P : ShorLoweringPolicy) (hr : AF.PlanReadyStmt P) (hc : AF.CPlanReadyStmt P)
    (φ : Angle) (x z : ExtReg) (hxz : ExtReg.OwnedDisjoint x z) :
    ((PhaseProductLowerer.ofPolicyShavedOf P hr hc).lowerSignedPhaseProd φ x z).peakQubitsFor
        P.negation (regQubitSet x.active ∪ regQubitSet z.active) = x.width + z.width := by
  have := AFP3.n13_walk_core P φ x z _ Finset.subset_union_left Finset.subset_union_right
  exact this.2.1.trans (Tree.card_operands hxz)

theorem thm_qubits2n_ctrl (P : ShorLoweringPolicy) (hr : AF.PlanReadyStmt P) (hc : AF.CPlanReadyStmt P)
    (ctrl : ℕ) (φ : Angle) (x z : ExtReg) (hxz : ExtReg.OwnedDisjoint x z)
    (hctrl : ExtReg.CtrlDisjoint ctrl x z) :
    ((PhaseProductLowerer.ofPolicyShavedOf P hr hc).lowerCSignedPhaseProd ctrl φ x z).peakQubitsFor
        P.negation (insert ctrl (regQubitSet x.active ∪ regQubitSet z.active)) =
      x.width + z.width + 1 := by
  have := AFP3.n13_cwalk_core P ctrl φ x z _ (Finset.mem_insert_self _ _)
    (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  have hn : ctrl ∉ regQubitSet x.active ∪ regQubitSet z.active := by
    simp only [Finset.mem_union, regQubitSet, List.mem_toFinset, not_or]
    exact ⟨fun h => hctrl.1 (List.mem_append_left _ h), fun h => hctrl.2 (List.mem_append_left _ h)⟩
  exact this.2.1.trans (by rw [Finset.card_insert_of_notMem hn, Tree.card_operands hxz])

theorem thm_angleFree (P : ShorLoweringPolicy) (hr : AF.PlanReadyStmt P) (hc : AF.CPlanReadyStmt P) :
    PhaseProductLowerer.AngleFree (PhaseProductLowerer.ofPolicyShavedOf P hr hc) where
  signed φ φ' x z := AFP3.signedPlanOf_erase P _ x z rfl φ φ' _ _ rfl
  csigned ctrl φ φ' x z := AFP3.cSignedPlanOf_erase P _ ctrl x z rfl φ φ' _ _ rfl


set_option maxRecDepth 100000 in
theorem lem_shaves2048_refPp2048 :
    AF.ShavesAt PolicySubmission.Policies.RefPp2048.policy.policy 2048 := by
  unfold AF.ShavesAt AF.shavedAt
  decide +kernel

set_option maxRecDepth 100000 in
theorem lem_shaves2048_row6f :
    AF.ShavesAt PolicySubmission.Policies.BoardPP.Row6f036362302e.policy.policy 2048 := by
  unfold AF.ShavesAt AF.shavedAt
  decide +kernel

theorem lem_nvws :
    WorkspaceOKOf AF.zeroNeed (ExtReg.ofReg (Reg.interval 0 8)) (ExtReg.ofReg (Reg.interval 8 8)) ∧
    CWorkspaceOKOf AF.zeroNeed 16 (ExtReg.ofReg (Reg.interval 0 8)) (ExtReg.ofReg (Reg.interval 8 8)) := by
  have hd : ExtReg.OwnedDisjoint (ExtReg.ofReg (Reg.interval 0 8)) (ExtReg.ofReg (Reg.interval 8 8)) := by
    unfold ExtReg.OwnedDisjoint ExtReg.ownedQubits ExtReg.ofReg
    simp only [Reg.empty, List.append_nil]
    rw [List.disjoint_left]; decide
  have hc : ExtReg.CtrlDisjoint 16 (ExtReg.ofReg (Reg.interval 0 8)) (ExtReg.ofReg (Reg.interval 8 8)) := by
    unfold ExtReg.CtrlDisjoint ExtReg.ownedQubits ExtReg.ofReg
    simp only [Reg.empty, List.append_nil]
    decide
  exact ⟨⟨hd, Nat.zero_le _, Nat.zero_le _⟩, ⟨⟨hd, Nat.zero_le _, Nat.zero_le _⟩, hc⟩⟩

end AFP3C

end Shor

/-! ## Reference-name aliases (P-AF3 `_judge/Reference.lean`) -/

namespace Shor
namespace AF

open Operations QubitCount

/-- `thm:ready`. -/
theorem signedPlan_ready (P : ShorLoweringPolicy) : AF.PlanReadyStmt P := AFP3C.thm_ready P

/-- `thm:cready`. -/
theorem cSignedPlan_ready (P : ShorLoweringPolicy) : AF.CPlanReadyStmt P := AFP3C.thm_cready P

/-- `thm:readyOf`. -/
theorem signedPlanOf_ready (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) (phi : Angle) (x z : ExtReg)
    (n : ℕ) (o : Option ToomCookTable) (h : P.choose (phaseInputSize x z) = o) (ψ : qs.State)
    (hxz : ExtReg.OwnedDisjoint x z) :
    PhaseLoweringOffersReady qs (AF.signedPlanOf P phi x z n o h) ψ :=
  AFP3C.thm_readyOf qs P hP phi x z n o h ψ hxz

theorem cSignedPlanOf_ready (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) (ctrl : ℕ) (phi : Angle)
    (x z : ExtReg) (n : ℕ) (o : Option ToomCookTable) (h : P.choose (phaseInputSize x z) = o)
    (ψ : qs.State) (hxz : ExtReg.OwnedDisjoint x z) (hctrl : ExtReg.CtrlDisjoint ctrl x z) :
    PhaseLoweringOffersReady qs (AF.cSignedPlanOf P ctrl phi x z n o h) ψ :=
  AFP3C.thm_readyOf_ctrl qs P hP ctrl phi x z n o h ψ hxz hctrl

/-- `lem:shapeOf`. -/
theorem signedPlanOf_shape (P : ShorLoweringPolicy) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (o : Option ToomCookTable) (h : P.choose (phaseInputSize x z) = o) :
    (AF.signedPlanOf P phi x z n o h).StepsOK ∧ (AF.signedPlanOf P phi x z n o h).ViaOK ∧
      (lowerGateRec (AF.signedPlanOf P phi x z n o h)).primOnly = true :=
  AFP3C.lem_shapeOf P phi x z n o h

theorem cSignedPlanOf_shape (P : ShorLoweringPolicy) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (o : Option ToomCookTable) (h : P.choose (phaseInputSize x z) = o) :
    (AF.cSignedPlanOf P ctrl phi x z n o h).StepsOK ∧ (AF.cSignedPlanOf P ctrl phi x z n o h).ViaOK ∧
      (lowerGateRec (AF.cSignedPlanOf P ctrl phi x z n o h)).primOnly = true :=
  AFP3C.lem_shapeOf_ctrl P ctrl phi x z n o h

/-- `lem:narrow`. -/
theorem bodyOps_children_narrow (T : ToomCookTable) (phi : Angle) (ctrl : ℕ) (x z : ExtReg)
    (hsh : AF.shaveable T x.width z.width = true) :
    (∀ o ∈ AF.bodyOps T phi x z, ∀ (l : ℕ) (θ : Angle) (X Z : Reg), o = .child l θ X Z →
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < phaseInputSize x z) ∧
    (∀ o ∈ AF.cBodyOps T ctrl phi x z, ∀ (l c : ℕ) (θ : Angle) (X Z : Reg), o = .cchild l c θ X Z →
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < phaseInputSize x z) :=
  ⟨fun _o ho l θ X Z he => AFP3C.lem_narrow T phi x z hsh l θ X Z (he ▸ ho),
   fun _o ho l c θ X Z he => AFP3C.lem_narrow_ctrl T ctrl phi x z hsh l c θ X Z (he ▸ ho)⟩

/-- `lem:root`. -/
theorem signedPlan_root_shaved (P : ShorLoweringPolicy) (phi : Angle) (ctrl : ℕ) (x z : ExtReg)
    (h : AF.shavedAt P x.width z.width = true) :
    (∃ (n' : ℕ) (G : Gate) (c : PhaseLoweringPlan P n' G),
      AF.signedPlan P phi x z = PhaseLoweringPlan.signedBy phi x z G c) ∧
    (∃ (n' : ℕ) (G : Gate) (c : PhaseLoweringPlan P n' G),
      AF.cSignedPlan P ctrl phi x z = PhaseLoweringPlan.cSignedBy ctrl phi x z G c) :=
  ⟨AFP3C.lem_root P phi x z h, AFP3C.lem_root_ctrl P ctrl phi x z h⟩

/-- `lem:shaves2048`. -/
theorem shaves2048 :
    AF.ShavesAt PolicySubmission.Policies.RefPp2048.policy.policy 2048 ∧
    AF.ShavesAt PolicySubmission.Policies.BoardPP.Row6f036362302e.policy.policy 2048 :=
  ⟨AFP3C.lem_shaves2048_refPp2048, AFP3C.lem_shaves2048_row6f⟩

/-- `thm:footprint`. -/
theorem ofPolicyShavedOf_footprint (P : ShorLoweringPolicy) (hr : AF.PlanReadyStmt P)
    (hc : AF.CPlanReadyStmt P) :
    PhaseProductLowerer.Footprint (PhaseProductLowerer.ofPolicyShavedOf P hr hc) :=
  AFP3C.thm_footprint P hr hc

/-- `thm:walk`. -/
theorem ofPolicyShavedOf_walk (P : ShorLoweringPolicy) (hr : AF.PlanReadyStmt P)
    (hc : AF.CPlanReadyStmt P) :
    PhaseProductLowerer.PlanWalk (PhaseProductLowerer.ofPolicyShavedOf P hr hc) (fun _ _ => 0) ∧
    PhaseProductLowerer.CPlanWalk (PhaseProductLowerer.ofPolicyShavedOf P hr hc) (fun _ _ => 0) :=
  ⟨AFP3C.thm_walk P hr hc, AFP3C.thm_cwalk P hr hc⟩

/-- `thm:angleFree`. -/
theorem ofPolicyShavedOf_angleFree (P : ShorLoweringPolicy) (hr : AF.PlanReadyStmt P)
    (hc : AF.CPlanReadyStmt P) :
    PhaseProductLowerer.AngleFree (PhaseProductLowerer.ofPolicyShavedOf P hr hc) :=
  AFP3C.thm_angleFree P hr hc

/-- `thm:qubits2n`. -/
theorem signedPhaseProductQubits (P : ShorLoweringPolicy) (hr : AF.PlanReadyStmt P)
    (hc : AF.CPlanReadyStmt P) (phi : Angle) (x z : ExtReg) (hxz : ExtReg.OwnedDisjoint x z) :
    ((PhaseProductLowerer.ofPolicyShavedOf P hr hc).lowerSignedPhaseProd phi x z).peakQubitsFor P.negation
        (regQubitSet x.active ∪ regQubitSet z.active) = x.width + z.width :=
  AFP3C.thm_qubits2n P hr hc phi x z hxz

theorem cSignedPhaseProductQubits (P : ShorLoweringPolicy) (hr : AF.PlanReadyStmt P)
    (hc : AF.CPlanReadyStmt P) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (hxz : ExtReg.OwnedDisjoint x z) (hctrl : ExtReg.CtrlDisjoint ctrl x z) :
    ((PhaseProductLowerer.ofPolicyShavedOf P hr hc).lowerCSignedPhaseProd ctrl phi x z).peakQubitsFor
        P.negation (insert ctrl (regQubitSet x.active ∪ regQubitSet z.active)) = x.width + z.width + 1 :=
  AFP3C.thm_qubits2n_ctrl P hr hc ctrl phi x z hxz hctrl

/-- `lem:nvws`. -/
theorem workspace_nonvacuous :
    WorkspaceOKOf AF.zeroNeed (ExtReg.ofReg (Reg.interval 0 8)) (ExtReg.ofReg (Reg.interval 8 8)) ∧
    CWorkspaceOKOf AF.zeroNeed 16 (ExtReg.ofReg (Reg.interval 0 8)) (ExtReg.ofReg (Reg.interval 8 8)) :=
  AFP3C.lem_nvws

end AF
end Shor
