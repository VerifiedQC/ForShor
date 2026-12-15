import ForShor.ShorVerification.Implementation.AF.Bits
import ForShor.ShorVerification.Implementation.AF.Node
import ForShor.Shared.PhaseProduct.Physical.Adder

/-!
# Ancilla-free phase products: Cuccaro halves and the departure identity (package P-AF2a, claims A1, A2)

Promoted 2026-12-10 from the sketch-first run `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF2a/run1`
(`lean/Final.lean`; CHECK 11/11, FIDELITY faithful, reference judge 9/9 faithful, no toy definitions). The run's
declarations are kept verbatim (helpers `Lam`, `Wt`, `pl*`, `cc_*`, `Alg*`, `sdCtrl`, `L₀`, `f₀`, `regA`, `regB`);
the last section adds the reference names of `build_scope/packages/P-AF2a/_judge/Reference.lean`.

| claim | run's name | reference name |
|---|---|---|
| `lem:maj` | `maj_half` | `majHalf_run` |
| `lem:majUma` | `majUma_full` | `majUma_run` |
| `lem:sandwich` | `sandwich_diag` | `majTapsUma_run` |
| `lem:sub` | `sub_half`, `sub_full` | `subHalves_run` |
| `lem:noCarry` | `noCarry_eq` | `addNoCarry_run` |
| `thm:side` | `side_id` | `depart_run` |
| `thm:cside` | `cside_id` | `cdepart_run` |
| `thm:sideRet` | `sideRet` | `departRet_run` |
| `lem:nv` | `nv_a`, `nv_b` | `depart_nonvacuous` |

Original run header:

SideFull.lean: concatenation of Plan.lean (N6-N12), Cuccaro.lean (N2-N5b), Alg.lean (run algebra)
and Side.lean's new part (N13-N17), ending with `side_id` and `cside_id`. No stubs.
-/

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Shor
namespace AF

open Operations

/-!
Plan.lean (N6-N12), final statement forms (all proved). Definitions: `Wt s m` (= `Lam m s` by rfl),
`plA L md t = min (md - t.h) (L.getD t.j Reg.empty).width`, `plSt L f md s t` (= st_t(s)), `plInj L md t`
(= if 1 ≤ plA then t.s*2^t.h else 0), `plAdderOf L R md t : Adder`, `plAdder .. : Option Adder`,
`plVal L f s j` (= Wt s (limb j zip wts)), `plMd L rp = (L.getD rp.d Reg.empty).width - 1`.
* pl_nafAux/pl_naf: digits ±1, `Σ e.2*2^e.1 = v`.
* pl_planRow (h : planRow r f = some rp): d ∈ support r ∧ sigma = r.getD d 0 ∧ natAbs sigma = 1 ∧ sigma*sigma = 1 ∧
  (∀ t ∈ terms, t.j ∈ support r ∧ t.j ≠ d ∧ (t.s = 1 ∨ t.s = -1)) ∧
  ∀ g, Σ_{t∈terms} t.s*2^t.h*g t.j = Σ_{j ∈ (support r).filter (· ≠ d)} sigma*r_j*g j.
* pl_accum (hm : (m.map Prod.fst).Nodup): `Wt s (accum m q v) = Wt s m + if s q then v else 0`; pl_accum_keys preserves it;
  pl_foldl_accum: nodup keys ∧ `Wt s (foldl ..) = Wt s m + Σ if s (q i) then v i else 0`.
* pl_sideFold (hnd : acc0 keys nodup): for `acc = ts.foldl (sideStep L f R md) acc0`: keys nodup ∧
  `Wt s acc.1 = Wt s acc0.1 + Σ plSt` ∧ `acc.2.1 = acc0.2.1 ++ ts.filterMap (plAdder L R md)` ∧ `acc.2.2 = acc0.2.2 + Σ plInj`.
* pl_split: `plSt .. + t.s*2^t.h*uvalAux s 0 (Sj.qubits.take (plA ..)) = t.s*2^t.h*plVal L f s t.j`.
* pl_val_dest (0 < D.width): `plVal d = uval sp.R s + ε*[s sp.cin]`; pl_V: `sigma * Wt s (lin (.row r L f)) = plVal d + Σ t.s*2^t.h*plVal t.j`.
* pl_sidePlan_adders: `sp.adders = rp.terms.filterMap (plAdder L sp.R (plMd L rp))`; pl_static: `Wt s sp.static = Σ plSt + (εd - Σ plInj)*[s sp.cin]`.
* pl_total (hrp hlen hw): `Wt s sp.static + Σ_t (if 1 ≤ plA then t.s*2^t.h*(uvalAux s 0 (plAdderOf ..).A + [s sp.cin]) else 0)
   = sigma * Wt s (lin (.row r L f)) - uval sp.R s`.
* pl_adder_ok (hrp hlen hnd, t ∈ rp.terms, 1 ≤ plA): ad := plAdderOf L sp.R (plMd L rp) t; |ad.A| = |ad.B| = plA ∧
  Nodup (sp.cin :: ad.A ++ ad.B) ∧ (∀ q ∈ ad.A, q ∉ sp.R.qubits) ∧ sp.cin ∉ sp.R.qubits ∧ (∀ q ∈ ad.B, q ∈ sp.R.qubits) ∧
  ad.s = t.s ∧ ad.kappa = t.s*2^(t.h + plA).
-/

/-- `Λ_P(s) = Σ_{(q,w) ∈ P} [s q] w`. -/
def Lam (P : List (ℕ × ℤ)) (s : ℕ → Bool) : ℤ :=
  (P.map fun pw => if s pw.1 then pw.2 else 0).sum

/-- Weighted sum of a weight map. `Lam P s = Wt s P` by `rfl`. -/
def Wt (s : ℕ → Bool) (m : List (ℕ × ℤ)) : ℤ :=
  (m.map fun e => if s e.1 then e.2 else 0).sum

theorem pl_Lam_eq (P : List (ℕ × ℤ)) (s : ℕ → Bool) : Lam P s = Wt s P := rfl

/-- `a_t = min (md - h) w_j`. -/
def plA (L : List Reg) (md : ℕ) (t : Term) : ℕ :=
  min (md - t.h) (L.getD t.j Reg.empty).width

/-- `st_t(s)`. -/
def plSt (L : List Reg) (f : List Bool) (md : ℕ) (s : ℕ → Bool) (t : Term) : ℤ :=
  let Sj := L.getD t.j Reg.empty
  let wj := Sj.width
  let om := wts wj (f.getD t.j false)
  let a := plA L md t
  (((List.range wj).filter (a ≤ ·)).map fun i =>
      if s (qAt Sj.qubits i) then t.s * 2 ^ t.h * om.getD i 0 else 0).sum +
    (if 1 ≤ a then
      (if f.getD t.j false && decide (a = wj) then
        (if s (qAt Sj.qubits (wj - 1)) then t.s * 2 ^ t.h * (-((2 : ℤ) ^ wj)) else 0)
      else 0)
    else 0)

/-- Injected total of a term. -/
def plInj (L : List Reg) (md : ℕ) (t : Term) : ℤ :=
  if 1 ≤ plA L md t then t.s * 2 ^ t.h else 0

/-- The adder of a term (when `1 ≤ a`). -/
def plAdderOf (L : List Reg) (R : Reg) (md : ℕ) (t : Term) : Adder :=
  ⟨(L.getD t.j Reg.empty).qubits.take (plA L md t), ((R.drop t.h).take (plA L md t)).qubits,
    t.s, t.s * 2 ^ (t.h + plA L md t)⟩

def plAdder (L : List Reg) (R : Reg) (md : ℕ) (t : Term) : Option Adder :=
  if 1 ≤ plA L md t then some (plAdderOf L R md t) else none

/-- `val_j(s)`: the (signed) value of limb `j`. -/
def plVal (L : List Reg) (f : List Bool) (s : ℕ → Bool) (j : ℕ) : ℤ :=
  Wt s ((L.getD j Reg.empty).qubits.zip (wts (L.getD j Reg.empty).width (f.getD j false)))

/-- `md = |D| - 1` for the destination `D` of the plan. -/
def plMd (L : List Reg) (rp : RowPlan) : ℕ := (L.getD rp.d Reg.empty).width - 1

/-! N6 -/

theorem pl_nafAux (fuel v h : ℕ) (hv : v ≤ fuel) :
    (∀ e ∈ nafAux fuel v h, e.2 = 1 ∨ e.2 = -1) ∧
    ((nafAux fuel v h).map fun e => e.2 * 2 ^ e.1).sum = (v : ℤ) * 2 ^ h := by
  induction fuel generalizing v h with
  | zero =>
    have : v = 0 := by omega
    subst this
    simp [nafAux]
  | succ n ih =>
    unfold nafAux
    by_cases h0 : v = 0
    · simp [h0]
    · simp only [h0, ite_false]
      by_cases h2 : v % 2 = 1
      · simp only [h2, ite_true]
        by_cases h4 : v % 4 = 1
        · simp only [h4, ite_true]
          obtain ⟨ih1, ih2⟩ := ih ((v - 1) / 2) (h + 1) (by omega)
          refine ⟨?_, ?_⟩
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · simp
            · exact ih1 e he
          · simp only [List.map_cons, List.sum_cons, ih2]
            obtain ⟨k, hk⟩ : ∃ k, v = 2 * k + 1 := ⟨v / 2, by omega⟩
            have : (v - 1) / 2 = k := by omega
            rw [this, hk]; push_cast; ring
        · simp only [h4, ite_false]
          obtain ⟨ih1, ih2⟩ := ih ((v + 1) / 2) (h + 1) (by omega)
          refine ⟨?_, ?_⟩
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · simp
            · exact ih1 e he
          · simp only [List.map_cons, List.sum_cons, ih2]
            obtain ⟨k, hk⟩ : ∃ k, v = 2 * k + 1 := ⟨v / 2, by omega⟩
            have : (v + 1) / 2 = k + 1 := by omega
            rw [this, hk]; push_cast; ring
      · simp only [h2, ite_false]
        obtain ⟨ih1, ih2⟩ := ih (v / 2) (h + 1) (by omega)
        refine ⟨ih1, ?_⟩
        rw [ih2]
        obtain ⟨k, hk⟩ : ∃ k, v = 2 * k := ⟨v / 2, by omega⟩
        have : v / 2 = k := by omega
        rw [this, hk]; push_cast; ring

theorem pl_naf (v : ℕ) :
    (∀ e ∈ naf v, e.2 = 1 ∨ e.2 = -1) ∧
    ((naf v).map fun e => e.2 * 2 ^ e.1).sum = (v : ℤ) := by
  have := pl_nafAux (v + 1) v 0 (by omega)
  simpa [naf] using this

/-! N7 -/

theorem pl_sum_flatMap {α β : Type} (l : List α) (F : α → List β) (g : β → ℤ) :
    ((l.flatMap F).map g).sum = (l.map fun a => ((F a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem pl_sum_flatMap' {α : Type} (l : List α) (F : α → List ℤ) :
    (l.flatMap F).sum = (l.map fun a => (F a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem pl_sum_scale (l : List (ℕ × ℤ)) (c G : ℤ) :
    (l.map fun e => (c * e.2) * 2 ^ e.1 * G).sum = c * G * (l.map fun e => e.2 * 2 ^ e.1).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem pl_support_mem (r : List ℤ) (j : ℕ) :
    j ∈ support r ↔ j < r.length ∧ r.getD j 0 ≠ 0 := by
  simp [support, List.mem_filter, List.mem_range]

theorem pl_dest (r : List ℤ) (f : List Bool) (d : ℕ) (h : dest? r f = some d) :
    d ∈ support r ∧ (r.getD d 0).natAbs = 1 := by
  unfold dest? at h
  simp only at h
  split at h
  · rename_i d' l hl
    cases h
    have hm : d ∈ ((support r).filter fun j => (r.getD j 0).natAbs = 1).filter
        (fun j => !f.getD j false) := by rw [hl]; simp
    simp only [List.mem_filter, decide_eq_true_eq] at hm
    exact ⟨hm.1.1, hm.1.2⟩
  · have hm : d ∈ (support r).filter fun j => (r.getD j 0).natAbs = 1 :=
      List.mem_of_mem_head? h
    simp only [List.mem_filter, decide_eq_true_eq] at hm
    exact ⟨hm.1, hm.2⟩

theorem pl_planRow (r : List ℤ) (f : List Bool) (rp : RowPlan) (h : planRow r f = some rp) :
    rp.d ∈ support r ∧ rp.sigma = r.getD rp.d 0 ∧ rp.sigma.natAbs = 1 ∧
    rp.sigma * rp.sigma = 1 ∧
    (∀ t ∈ rp.terms, t.j ∈ support r ∧ t.j ≠ rp.d ∧ (t.s = 1 ∨ t.s = -1)) ∧
    ∀ g : ℕ → ℤ, (rp.terms.map fun t => t.s * 2 ^ t.h * g t.j).sum =
      (((support r).filter (· ≠ rp.d)).map fun j => rp.sigma * r.getD j 0 * g j).sum := by
  unfold planRow at h
  split at h
  · cases h
  · rename_i d hd
    cases h
    obtain ⟨hd1, hd2⟩ := pl_dest r f d hd
    simp only
    have hsig : (r.getD d 0 * r.getD d 0) = 1 := by
      rcases Int.natAbs_eq_iff.1 hd2 with h' | h' <;> rw [h'] <;> norm_num
    refine ⟨hd1, trivial, hd2, hsig, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht
      obtain ⟨j, ⟨hj, hjd⟩, hs, hsm, rfl⟩ := ht
      refine ⟨hj, hjd, ?_⟩
      obtain ⟨he, _⟩ := pl_naf (r.getD d 0 * r.getD j 0).natAbs
      rcases he hs hsm with h1 | h1 <;> simp only [h1] <;> split_ifs <;> simp
    · intro g
      rw [List.map_flatMap, pl_sum_flatMap']
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [List.map_map, Function.comp_def]
      obtain ⟨_, hsum⟩ := pl_naf (r.getD d 0 * r.getD j 0).natAbs
      by_cases hv : 0 < r.getD d 0 * r.getD j 0
      · simp only [hv, ite_true]
        have := pl_sum_scale (naf (r.getD d 0 * r.getD j 0).natAbs) 1 (g j)
        simp only [one_mul] at this
        rw [this, hsum]
        have : ((r.getD d 0 * r.getD j 0).natAbs : ℤ) = r.getD d 0 * r.getD j 0 := Int.natAbs_of_nonneg hv.le
        rw [this]; ring
      · simp only [hv, ite_false]
        have := pl_sum_scale (naf (r.getD d 0 * r.getD j 0).natAbs) (-1) (g j)
        simp only [neg_one_mul] at this
        rw [this, hsum]
        have : ((r.getD d 0 * r.getD j 0).natAbs : ℤ) = -(r.getD d 0 * r.getD j 0) :=
          Int.ofNat_natAbs_of_nonpos (by omega)
        rw [this]; ring

/-! N8 -/

theorem pl_accum_keys (m : List (ℕ × ℤ)) (q : ℕ) (v : ℤ) (hm : (m.map Prod.fst).Nodup) :
    ((accum m q v).map Prod.fst).Nodup := by
  unfold accum
  split_ifs with h
  · have : (m.map fun e => if e.1 = q then (e.1, e.2 + v) else e).map Prod.fst = m.map Prod.fst := by
      rw [List.map_map]
      apply List.map_congr_left
      intro e _
      by_cases he : e.1 = q <;> simp [he]
    rw [this]; exact hm
  · rw [List.map_append, List.nodup_append]
    refine ⟨hm, by simp, ?_⟩
    intro x hx y hy
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hy
    intro hxy
    subst hxy
    apply h
    simp only [List.any_eq_true, decide_eq_true_eq]
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact ⟨e, he, rfl⟩

theorem pl_accum_aux (s : ℕ → Bool) (m : List (ℕ × ℤ)) (q : ℕ) (v : ℤ)
    (hm : (m.map Prod.fst).Nodup) (hq : q ∈ m.map Prod.fst) :
    Wt s (m.map fun e => if e.1 = q then (e.1, e.2 + v) else e) = Wt s m + (if s q then v else 0) := by
  induction m with
  | nil => simp at hq
  | cons e m ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hm hq
    obtain ⟨hn, hnd⟩ := hm
    unfold Wt at *
    simp only [List.map_cons, List.sum_cons]
    by_cases he : e.1 = q
    · have hq' : q ∉ m.map Prod.fst := by
        rw [← he]; intro h; exact hn (List.mem_map.2 (by simpa using h))
      have hid : (m.map fun e => if e.1 = q then (e.1, e.2 + v) else e) = m := by
        conv_rhs => rw [← List.map_id m]
        apply List.map_congr_left
        intro x hx
        have : x.1 ≠ q := fun h => hq' (List.mem_map.2 ⟨x, hx, h⟩)
        simp [this]
      rw [hid]
      simp only [he, ite_true]
      subst he
      by_cases hs : s e.1 <;> simp [hs]; ring
    · have hq2 : q ∈ m.map Prod.fst := by
        rcases hq with h | h
        · exact absurd h.symm he
        · exact h
      have := ih hnd hq2
      simp only [he, ite_false]
      rw [this]; ring

theorem pl_accum (s : ℕ → Bool) (m : List (ℕ × ℤ)) (q : ℕ) (v : ℤ)
    (hm : (m.map Prod.fst).Nodup) :
    Wt s (accum m q v) = Wt s m + (if s q then v else 0) := by
  unfold accum
  by_cases h : (m.any fun e => decide (e.1 = q)) = true
  · simp only [h, ite_true]
    apply pl_accum_aux s m q v hm
    simp only [List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨e, he, rfl⟩ := h
    exact List.mem_map.2 ⟨e, he, rfl⟩
  · simp only [h]
    unfold Wt
    by_cases hs : s q <;> simp [hs]

theorem pl_foldl_accum {ι : Type} (s : ℕ → Bool) (l : List ι) (q : ι → ℕ) (v : ι → ℤ)
    (m : List (ℕ × ℤ)) (hm : (m.map Prod.fst).Nodup) :
    ((l.foldl (fun st i => accum st (q i) (v i)) m).map Prod.fst).Nodup ∧
    Wt s (l.foldl (fun st i => accum st (q i) (v i)) m) =
      Wt s m + (l.map fun i => if s (q i) then v i else 0).sum := by
  induction l generalizing m with
  | nil => simpa using hm
  | cons i l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    obtain ⟨h1, h2⟩ := ih (accum m (q i) (v i)) (pl_accum_keys m _ _ hm)
    refine ⟨h1, ?_⟩
    rw [h2, pl_accum s m _ _ hm]; ring

/-! N9 -/

theorem pl_sideStep (L : List Reg) (f : List Bool) (R : Reg) (md : ℕ) (s : ℕ → Bool)
    (acc : List (ℕ × ℤ) × List Adder × ℤ) (t : Term)
    (hnd : (acc.1.map Prod.fst).Nodup) :
    ((sideStep L f R md acc t).1.map Prod.fst).Nodup ∧
    Wt s (sideStep L f R md acc t).1 = Wt s acc.1 + plSt L f md s t ∧
    (sideStep L f R md acc t).2.1 = acc.2.1 ++ (plAdder L R md t).toList ∧
    (sideStep L f R md acc t).2.2 = acc.2.2 + plInj L md t := by
  obtain ⟨h1, h2⟩ := pl_foldl_accum s
    (((List.range (L.getD t.j Reg.empty).width)).filter (plA L md t ≤ ·))
    (fun i => qAt (L.getD t.j Reg.empty).qubits i)
    (fun i => t.s * 2 ^ t.h * (wts (L.getD t.j Reg.empty).width (f.getD t.j false)).getD i 0)
    acc.1 hnd
  have hA : min (md - t.h) (L.getD t.j Reg.empty).width = plA L md t := rfl
  unfold sideStep plAdder plInj plSt
  simp only [hA]
  by_cases ha : 1 ≤ plA L md t
  · simp only [ha, ite_true]
    by_cases hf : (f.getD t.j false && decide (plA L md t = (L.getD t.j Reg.empty).width)) = true
    · simp only [hf, ite_true]
      obtain ⟨h3, h4⟩ := pl_accum_keys _ _ _ h1 |> fun k => And.intro k (pl_accum s _ (qAt (L.getD t.j Reg.empty).qubits ((L.getD t.j Reg.empty).width - 1)) (t.s * 2 ^ t.h * (-((2 : ℤ) ^ (L.getD t.j Reg.empty).width))) h1)
      refine ⟨h3, ?_, ?_, ?_⟩
      · rw [h4, h2]; ring
      · simp [plAdderOf]
      · simp
    · simp only [hf, ite_false, Bool.false_eq_true]
      refine ⟨h1, ?_, ?_, ?_⟩
      · rw [h2]; ring
      · simp [plAdderOf]
      · simp
  · simp only [ha, ite_false]
    refine ⟨h1, ?_, ?_, ?_⟩
    · rw [h2]; ring
    · simp
    · simp

theorem pl_sideFold (L : List Reg) (f : List Bool) (R : Reg) (md : ℕ) (s : ℕ → Bool)
    (ts : List Term) (acc0 : List (ℕ × ℤ) × List Adder × ℤ)
    (hnd : (acc0.1.map Prod.fst).Nodup) :
    ((ts.foldl (sideStep L f R md) acc0).1.map Prod.fst).Nodup ∧
    Wt s (ts.foldl (sideStep L f R md) acc0).1 = Wt s acc0.1 + (ts.map (plSt L f md s)).sum ∧
    (ts.foldl (sideStep L f R md) acc0).2.1 = acc0.2.1 ++ ts.filterMap (plAdder L R md) ∧
    (ts.foldl (sideStep L f R md) acc0).2.2 = acc0.2.2 + (ts.map (plInj L md)).sum := by
  induction ts generalizing acc0 with
  | nil => simpa using hnd
  | cons t ts ih =>
    obtain ⟨a1, a2, a3, a4⟩ := pl_sideStep L f R md s acc0 t hnd
    obtain ⟨b1, b2, b3, b4⟩ := ih (sideStep L f R md acc0 t) a1
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    refine ⟨b1, ?_, ?_, ?_⟩
    · rw [b2, a2]; ring
    · rw [b3, a3, List.filterMap_cons]
      cases plAdder L R md t <;> simp
    · rw [b4, a4]; ring

/-! N10 -/

theorem pl_uvalAux_idx (s : ℕ → Bool) (l : List ℕ) (k : ℕ) :
    uvalAux s k l = ((List.range l.length).map fun i => if s (qAt l i) then (2 : ℤ) ^ (k + i) else 0).sum := by
  induction l generalizing k with
  | nil => simp [uvalAux]
  | cons q l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [uvalAux, ih (k + 1)]
    congr 2
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, qAt, List.getD_cons_succ]
    have : k + (i + 1) = k + 1 + i := by omega
    simp only [this]
    try rfl

theorem pl_Wt_zip (s : ℕ → Bool) (qs : List ℕ) (ws : List ℤ) (h : ws.length = qs.length) :
    Wt s (qs.zip ws) = ((List.range qs.length).map fun i => if s (qAt qs i) then ws.getD i 0 else 0).sum := by
  induction qs generalizing ws with
  | nil => simp [Wt]
  | cons q qs ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have := ih ws h
      unfold Wt at this ⊢
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, this]
      congr 1

theorem pl_range_split (G : ℕ → ℤ) (a w : ℕ) :
    ((List.range w).map G).sum =
      ((List.range (min a w)).map G).sum + (((List.range w).filter (a ≤ ·)).map G).sum := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.filter_append, List.map_append,
      List.sum_append, ih]
    by_cases h : a ≤ w
    · have h1 : min a (w + 1) = a := by omega
      have h2 : min a w = a := by omega
      rw [h1, h2]
      simp [h]; ring
    · have h1 : min a (w + 1) = w + 1 := by omega
      have h2 : min a w = w := by omega
      rw [h1, h2, List.range_succ]
      simp [h]; ring

theorem pl_core (s : ℕ → Bool) (qs : List ℕ) (sg : Bool) (c : ℤ) (a : ℕ) (ha : a ≤ qs.length) :
    (((List.range qs.length).filter (a ≤ ·)).map fun i =>
        if s (qAt qs i) then c * (wts qs.length sg).getD i 0 else 0).sum +
      (if 1 ≤ a then
        (if sg && decide (a = qs.length) then
          (if s (qAt qs (qs.length - 1)) then c * (-((2 : ℤ) ^ qs.length)) else 0)
        else 0)
      else 0) + c * uvalAux s 0 (qs.take a) =
    c * Wt s (qs.zip (wts qs.length sg)) := by
  have hlen : (wts qs.length sg).length = qs.length := by simp [wts]
  rw [pl_Wt_zip s qs _ hlen]
  have hom : ∀ i, i < qs.length → (wts qs.length sg).getD i 0 =
      if sg && decide (i + 1 = qs.length) then -((2 : ℤ) ^ i) else (2 : ℤ) ^ i := by
    intro i hi
    simp [wts, hi]
  have hmin : min a qs.length = a := by omega
  have hsplit := pl_range_split
    (fun i => if s (qAt qs i) then c * (wts qs.length sg).getD i 0 else 0) a qs.length
  rw [hmin] at hsplit
  have hmul : c * ((List.range qs.length).map fun i =>
      if s (qAt qs i) then (wts qs.length sg).getD i 0 else 0).sum =
      ((List.range qs.length).map fun i =>
        if s (qAt qs i) then c * (wts qs.length sg).getD i 0 else 0).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro i _
    split_ifs <;> simp
  rw [hmul, hsplit]
  have hu : uvalAux s 0 (qs.take a) = ((List.range a).map fun i =>
      if s (qAt qs i) then (2 : ℤ) ^ i else 0).sum := by
    rw [pl_uvalAux_idx]
    have : (qs.take a).length = a := by simp; omega
    rw [this]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi' : i < a := List.mem_range.1 hi
    simp [qAt, hi']
  rw [hu, ← List.sum_map_mul_left]
  by_cases hcase : 1 ≤ a ∧ sg = true ∧ a = qs.length
  · obtain ⟨h1, h2, h3⟩ := hcase
    obtain ⟨w', hw'⟩ : ∃ w', qs.length = w' + 1 := ⟨qs.length - 1, by omega⟩
    subst h3
    subst h2
    simp only [h1, ite_true, Bool.true_and, decide_true]
    have hfil : (List.range qs.length).filter (fun x => decide (qs.length ≤ x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      have := List.mem_range.1 hx
      simp; omega
    rw [hfil]
    simp only [List.map_nil, List.sum_nil, add_zero]
    have hr : List.range qs.length = List.range w' ++ [w'] := by rw [hw', List.range_succ]
    rw [hr, List.map_append, List.sum_append, List.map_append, List.sum_append]
    have hcong : ((List.range w').map fun i => if s (qAt qs i) then c * (wts qs.length true).getD i 0 else 0) =
        ((List.range w').map fun i => c * if s (qAt qs i) then (2:ℤ)^i else 0) := by
      apply List.map_congr_left
      intro i hi
      have hi' : i < w' := List.mem_range.1 hi
      rw [hom i (by omega)]
      have : ¬ (i + 1 = qs.length) := by omega
      simp [this]
    rw [hcong]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hom w' (by omega)]
    have : w' + 1 = qs.length := hw'.symm
    simp only [this, Bool.true_and, decide_true, ite_true]
    have hq : qAt qs (qs.length - 1) = qAt qs w' := by rw [hw']; rfl
    by_cases hs : s (qAt qs w') = true
    · simp [hs, hw', pow_succ]
      ring
    · simp [hs, hq]
  · have h0 : (if 1 ≤ a then
        (if sg && decide (a = qs.length) then
          (if s (qAt qs (qs.length - 1)) then c * (-((2 : ℤ) ^ qs.length)) else 0)
        else 0)
      else 0) = 0 := by
      by_cases h1 : 1 ≤ a
      · by_cases h2 : sg = true
        · have : ¬ a = qs.length := fun h3 => hcase ⟨h1, h2, h3⟩
          simp [h1, this]
        · simp [h1, h2]
      · simp [h1]
    rw [h0, add_zero]
    have hcong : ((List.range a).map fun i => if s (qAt qs i) then c * (wts qs.length sg).getD i 0 else 0) =
        ((List.range a).map fun i => c * if s (qAt qs i) then (2:ℤ)^i else 0) := by
      apply List.map_congr_left
      intro i hi
      have hi' : i < a := List.mem_range.1 hi
      rw [hom i (by omega)]
      have : ¬ (sg && decide (i + 1 = qs.length)) = true := by
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hcase ⟨by omega, h.1, by omega⟩
      rw [ite_eq_right this]
      split_ifs <;> simp
    rw [hcong]
    ring

theorem pl_split (L : List Reg) (f : List Bool) (md : ℕ) (s : ℕ → Bool) (t : Term) :
    plSt L f md s t + t.s * 2 ^ t.h *
        uvalAux s 0 ((L.getD t.j Reg.empty).qubits.take (plA L md t)) =
      t.s * 2 ^ t.h * plVal L f s t.j := by
  have := pl_core s (L.getD t.j Reg.empty).qubits (f.getD t.j false) (t.s * 2 ^ t.h)
    (plA L md t) (min_le_right _ _)
  unfold plSt plVal
  simp only [Reg.width]
  exact this

/-! N11 -/

theorem pl_uval_take (s : ℕ → Bool) (qs : List ℕ) (a : ℕ) (ha : a ≤ qs.length) :
    uvalAux s 0 (qs.take a) = ((List.range a).map fun i =>
      if s (qAt qs i) then (2 : ℤ) ^ i else 0).sum := by
  rw [pl_uvalAux_idx]
  have : (qs.take a).length = a := by simp; omega
  rw [this]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' : i < a := List.mem_range.1 hi
  simp [qAt, hi']

theorem pl_wts_getD (w : ℕ) (sg : Bool) (i : ℕ) (hi : i < w) :
    (wts w sg).getD i 0 = if sg && decide (i + 1 = w) then -((2 : ℤ) ^ i) else (2 : ℤ) ^ i := by
  simp [wts, hi]

theorem pl_val_split (s : ℕ → Bool) (qs : List ℕ) (sg : Bool) (hw : 0 < qs.length) :
    Wt s (qs.zip (wts qs.length sg)) = uvalAux s 0 (qs.take (qs.length - 1)) +
      (if sg then -((2 : ℤ) ^ (qs.length - 1)) else (2 : ℤ) ^ (qs.length - 1)) *
        (if s (qAt qs (qs.length - 1)) then 1 else 0) := by
  have hlen : (wts qs.length sg).length = qs.length := by simp [wts]
  rw [pl_Wt_zip s qs _ hlen, pl_uval_take s qs _ (by omega)]
  obtain ⟨m, hm⟩ : ∃ m, qs.length = m + 1 := ⟨qs.length - 1, by omega⟩
  have hr : List.range qs.length = List.range m ++ [m] := by rw [hm, List.range_succ]
  have hm1 : qs.length - 1 = m := by omega
  rw [hr, List.map_append, List.sum_append, hm1]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro i hi
    have hi' : i < m := List.mem_range.1 hi
    have : ¬ (i + 1 = qs.length) := by omega
    rw [pl_wts_getD _ _ _ (by omega)]
    simp [this]
  · have : (wts qs.length sg).getD m 0 = if sg then -((2 : ℤ) ^ m) else (2 : ℤ) ^ m := by
      rw [pl_wts_getD _ _ _ (by omega)]
      simp [hm]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, this]
    by_cases h : s (qAt qs m) = true <;> simp [h]

theorem pl_val_dest (L : List Reg) (f : List Bool) (rp : RowPlan) (s : ℕ → Bool)
    (hd : 0 < (L.getD rp.d Reg.empty).width) :
    plVal L f s rp.d = uval (sidePlan L f rp).R s +
      (if f.getD rp.d false then -((2 : ℤ) ^ plMd L rp) else (2 : ℤ) ^ plMd L rp) *
        (if s (sidePlan L f rp).cin then 1 else 0) := by
  have := pl_val_split s (L.getD rp.d Reg.empty).qubits (f.getD rp.d false) hd
  unfold plVal
  simp only [Reg.width] at this ⊢
  rw [this]
  rfl

theorem pl_sum_filter (p : ℕ → Prop) [DecidablePred p] (l : List ℕ) (g : ℕ → ℤ) :
    ((l.filter fun x => decide (p x)).map g).sum = (l.map fun x => if p x then g x else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : p x <;> simp [h, ih]

theorem pl_sum_erase (l : List ℕ) (hl : l.Nodup) (d : ℕ) (hd : d ∈ l) (g : ℕ → ℤ) :
    (l.map g).sum = g d + (((l.filter (· ≠ d)).map g)).sum := by
  induction l with
  | nil => simp at hd
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    by_cases hx : x = d
    · subst hx
      have : l.filter (· ≠ x) = l := by
        rw [List.filter_eq_self]
        intro y hy
        have : y ≠ x := fun h => hl.1 (h ▸ hy)
        simpa using this
      rw [List.filter_cons_of_neg (by simp), this]; simp
    · have hd' : d ∈ l := by
        rcases List.mem_cons.1 hd with h | h
        · exact absurd h.symm hx
        · exact h
      have := ih hl.2 hd'
      simp [hx, this]
      ring

theorem pl_V (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (s : ℕ → Bool) :
    rp.sigma * Wt s (lin (.row r L f)) =
      plVal L f s rp.d + (rp.terms.map fun t => t.s * 2 ^ t.h * plVal L f s t.j).sum := by
  obtain ⟨hd, hsig, _, hsig2, _, hsum⟩ := pl_planRow r f rp hrp
  have hlin : Wt s (lin (.row r L f)) =
      (((support r).map fun j => r.getD j 0 * plVal L f s j)).sum := by
    unfold lin Wt
    rw [pl_sum_flatMap]
    unfold support
    rw [pl_sum_filter (fun j => r.getD j 0 ≠ 0) (List.range r.length)
      (fun j => r.getD j 0 * plVal L f s j)]
    congr 1
    apply List.map_congr_left
    intro j _
    by_cases h : r.getD j 0 = 0
    · rw [ite_eq_left h, ite_eq_right (not_not.2 h)]; simp
    · simp only [h, ite_false, ne_eq, not_false_eq_true, ite_true]
      unfold plVal Wt
      rw [List.map_map, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro x _
      by_cases hs : s x.1 = true <;> simp [hs]
  have hnd : (support r).Nodup := List.Nodup.filter _ (List.nodup_range)
  rw [hlin, ← List.sum_map_mul_left]
  have h1 := pl_sum_erase (support r) hnd rp.d hd (fun j => rp.sigma * (r.getD j 0 * plVal L f s j))
  have h2 := hsum (plVal L f s)
  rw [h1, h2]
  congr 1
  · rw [← hsig]
    rw [← mul_assoc, hsig2, one_mul]
  · congr 1
    apply List.map_congr_left
    intro j _
    ring

theorem pl_sidePlan_adders (L : List Reg) (f : List Bool) (rp : RowPlan) :
    (sidePlan L f rp).adders =
      rp.terms.filterMap (plAdder L (sidePlan L f rp).R (plMd L rp)) := by
  have h := (pl_sideFold L f ((L.getD rp.d Reg.empty).take (plMd L rp)) (plMd L rp) (fun _ => true)
    rp.terms ([(lastQ (L.getD rp.d Reg.empty), 0)], [], 0) (by simp)).2.2.1
  simpa [sidePlan, plMd] using h

theorem pl_static (L : List Reg) (f : List Bool) (rp : RowPlan) (s : ℕ → Bool) :
    Wt s (sidePlan L f rp).static =
      (rp.terms.map (plSt L f (plMd L rp) s)).sum +
      ((if f.getD rp.d false then -((2 : ℤ) ^ plMd L rp) else (2 : ℤ) ^ plMd L rp) -
          (rp.terms.map (plInj L (plMd L rp))).sum) *
        (if s (sidePlan L f rp).cin then 1 else 0) := by
  obtain ⟨h1, h2, _, h4⟩ := pl_sideFold L f ((L.getD rp.d Reg.empty).take (plMd L rp)) (plMd L rp) s
    rp.terms ([(lastQ (L.getD rp.d Reg.empty), 0)], [], 0) (by simp)
  have h5 := pl_accum s _ (lastQ (L.getD rp.d Reg.empty))
    ((if f.getD rp.d false then -((2 : ℤ) ^ plMd L rp) else (2 : ℤ) ^ plMd L rp) -
      (rp.terms.foldl (sideStep L f ((L.getD rp.d Reg.empty).take (plMd L rp)) (plMd L rp))
        ([(lastQ (L.getD rp.d Reg.empty), 0)], [], 0)).2.2) h1
  have e : (sidePlan L f rp).static = accum
      (rp.terms.foldl (sideStep L f ((L.getD rp.d Reg.empty).take (plMd L rp)) (plMd L rp))
        ([(lastQ (L.getD rp.d Reg.empty), 0)], [], 0)).1 (lastQ (L.getD rp.d Reg.empty))
      ((if f.getD rp.d false then -((2 : ℤ) ^ plMd L rp) else (2 : ℤ) ^ plMd L rp) -
      (rp.terms.foldl (sideStep L f ((L.getD rp.d Reg.empty).take (plMd L rp)) (plMd L rp))
        ([(lastQ (L.getD rp.d Reg.empty), 0)], [], 0)).2.2) := rfl
  rw [e, h5, h2, h4]
  have h0 : Wt s [(lastQ (L.getD rp.d Reg.empty), 0)] = 0 := by
    unfold Wt; by_cases h : s (lastQ (L.getD rp.d Reg.empty)) = true <;> simp
  rw [h0]
  show _ = _ + _ * (if s (lastQ (L.getD rp.d Reg.empty)) = true then 1 else 0)
  by_cases h : s (lastQ (L.getD rp.d Reg.empty)) = true <;> simp

theorem pl_sum_pw {α : Type} (l : List α) (f g h k : α → ℤ)
    (hh : ∀ x ∈ l, g x = h x - f x + k x) :
    (l.map g).sum = (l.map h).sum - (l.map f).sum + (l.map k).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih (fun y hy => hh y (List.mem_cons_of_mem _ hy)),
      hh x (List.mem_cons_self)]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem pl_dest_mem (L : List Reg) (r : List ℤ) (f : List Bool) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length) :
    L.getD rp.d Reg.empty ∈ L := by
  obtain ⟨hd, _⟩ := pl_planRow r f rp hrp
  have := ((pl_support_mem r rp.d).1 hd).1
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

/-- The algebraic core of the departure identity (static part plus adder additions). -/
theorem pl_total (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length) (hw : ∀ R ∈ L, 0 < R.width)
    (s : ℕ → Bool) :
    Wt s (sidePlan L f rp).static +
      (rp.terms.map fun t =>
        if 1 ≤ plA L (plMd L rp) t then
          t.s * 2 ^ t.h * (uvalAux s 0 (plAdderOf L (sidePlan L f rp).R (plMd L rp) t).A +
            (if s (sidePlan L f rp).cin then 1 else 0))
        else 0).sum =
      rp.sigma * Wt s (lin (.row r L f)) - uval (sidePlan L f rp).R s := by
  have hd := hw _ (pl_dest_mem L r f rp hrp hlen)
  rw [pl_static, pl_V L f r rp hrp s, pl_val_dest L f rp s hd]
  set b : ℤ := if s (sidePlan L f rp).cin then 1 else 0 with hb
  have hsum := pl_sum_pw rp.terms (plSt L f (plMd L rp) s)
    (fun t => if 1 ≤ plA L (plMd L rp) t then
          t.s * 2 ^ t.h * (uvalAux s 0 (plAdderOf L (sidePlan L f rp).R (plMd L rp) t).A + b)
        else 0) (fun t => t.s * 2 ^ t.h * plVal L f s t.j)
    (fun t => plInj L (plMd L rp) t * b) ?_
  · rw [hsum, List.sum_map_mul_right]
    ring
  · intro t _
    have h := pl_split L f (plMd L rp) s t
    unfold plInj
    by_cases ha : 1 ≤ plA L (plMd L rp) t
    · simp only [ha, ite_true]
      have : (plAdderOf L (sidePlan L f rp).R (plMd L rp) t).A =
          (L.getD t.j Reg.empty).qubits.take (plA L (plMd L rp) t) := rfl
      rw [this]
      linarith
    · simp only [ha, ite_false]
      have h0 : plA L (plMd L rp) t = 0 := by omega
      rw [h0] at h
      simp [uvalAux] at h
      linarith

/-! N12 -/

theorem pl_disj (L : List Reg) (hnd : (L.flatMap Reg.qubits).Nodup) (i j : ℕ)
    (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j) :
    ∀ q ∈ L[i].qubits, q ∉ L[j].qubits := by
  obtain ⟨_, hp⟩ := List.nodup_flatMap.1 hnd
  rw [List.pairwise_iff_getElem] at hp
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact fun q hq hq' => hp i j hi hj h hq hq'
  · exact fun q hq hq' => hp j i hj hi h hq' hq

theorem pl_adder_ok (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (t : Term) (ht : t ∈ rp.terms)
    (h1 : 1 ≤ plA L (plMd L rp) t) :
    let sp := sidePlan L f rp
    let ad := plAdderOf L sp.R (plMd L rp) t
    ad.A.length = plA L (plMd L rp) t ∧ ad.B.length = plA L (plMd L rp) t ∧
    (sp.cin :: (ad.A ++ ad.B)).Nodup ∧
    (∀ q ∈ ad.A, q ∉ sp.R.qubits) ∧ sp.cin ∉ sp.R.qubits ∧ (∀ q ∈ ad.B, q ∈ sp.R.qubits) ∧
    ad.s = t.s ∧ ad.kappa = t.s * 2 ^ (t.h + plA L (plMd L rp) t) := by
  obtain ⟨hd, _, _, _, hterms, _⟩ := pl_planRow r f rp hrp
  obtain ⟨htj, htd, _⟩ := hterms t ht
  have hdL : rp.d < L.length := by have := ((pl_support_mem r rp.d).1 hd).1; omega
  have htL : t.j < L.length := by have := ((pl_support_mem r t.j).1 htj).1; omega
  have hDe : L.getD rp.d Reg.empty = L[rp.d] := List.getD_eq_getElem _ _ hdL
  have hSe : L.getD t.j Reg.empty = L[t.j] := List.getD_eq_getElem _ _ htL
  have hdis := pl_disj L hnd t.j rp.d htL hdL htd
  -- abbreviations
  have hmd : plMd L rp = L[rp.d].qubits.length - 1 := by
    simp only [plMd, hDe, Reg.width]
  have ha1 : plA L (plMd L rp) t = min (plMd L rp - t.h) L[t.j].qubits.length := by
    simp only [plA, hSe, Reg.width]
  have hR : (sidePlan L f rp).R = L[rp.d].take (plMd L rp) := by
    show (L.getD rp.d Reg.empty).take (plMd L rp) = _
    rw [hDe]
  have hcin : (sidePlan L f rp).cin = qAt L[rp.d].qubits (plMd L rp) := by
    show lastQ (L.getD rp.d Reg.empty) = _
    rw [hDe]; simp only [lastQ, Reg.width, hmd]
  have hAe : (plAdderOf L (sidePlan L f rp).R (plMd L rp) t).A =
      L[t.j].qubits.take (plA L (plMd L rp) t) := by
    simp only [plAdderOf, hSe]
  have hBe : (plAdderOf L (sidePlan L f rp).R (plMd L rp) t).B =
      ((L[rp.d].qubits.take (plMd L rp)).drop t.h).take (plA L (plMd L rp) t) := by
    simp only [plAdderOf, hR]
    rfl
  intro sp ad
  have hs : ad.s = t.s := rfl
  have hk : ad.kappa = t.s * 2 ^ (t.h + plA L (plMd L rp) t) := rfl
  have hA : ad.A = L[t.j].qubits.take (plA L (plMd L rp) t) := hAe
  have hB : ad.B = ((L[rp.d].qubits.take (plMd L rp)).drop t.h).take (plA L (plMd L rp) t) := hBe
  have hRq : sp.R.qubits = L[rp.d].qubits.take (plMd L rp) := by rw [hR]; rfl
  have hcin' : sp.cin = qAt L[rp.d].qubits (plMd L rp) := hcin
  have hmd1 : 1 ≤ plMd L rp := by omega
  have hDl : L[rp.d].qubits.length = plMd L rp + 1 := by omega
  have hAle : plA L (plMd L rp) t ≤ L[t.j].qubits.length := by omega
  have hAmd : plA L (plMd L rp) t ≤ plMd L rp - t.h := by omega
  have hQnd := L[rp.d].nodup
  have hPnd := L[t.j].nodup
  generalize plMd L rp = md at *
  generalize plA L md t = a at *
  generalize L[rp.d].qubits = qs at *
  generalize L[t.j].qubits = ps at *
  have hsplit := List.take_append_drop md qs
  have hcinmem : qAt qs md ∈ qs := by
    simp only [qAt]
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hcinR : qAt qs md ∉ qs.take md := by
    have hn := hQnd
    rw [← hsplit, List.nodup_append] at hn
    intro hc
    have hc2 : qAt qs md ∈ qs.drop md := by
      simp only [qAt]
      rw [List.getD_eq_getElem _ _ (by omega)]
      have : qs[md] = (qs.drop md)[0]'(by simp; omega) := by simp
      rw [this]
      exact List.getElem_mem _
    exact hn.2.2 _ hc _ hc2 rfl
  have hBsub : ∀ q ∈ ((qs.take md).drop t.h).take a, q ∈ qs.take md := fun q hq =>
    (List.drop_sublist _ _).subset ((List.take_sublist _ _).subset hq)
  have hAsub : ∀ q ∈ ps.take a, q ∈ ps := fun q hq => (List.take_sublist _ _).subset hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hs, hk⟩
  · rw [hA]; simp only [List.length_take]; omega
  · rw [hB]; simp only [List.length_take, List.length_drop]; omega
  · rw [hA, hB, hcin', List.nodup_cons, List.nodup_append]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hc
      rcases List.mem_append.1 hc with h | h
      · exact hdis _ (hAsub _ h) hcinmem
      · exact hcinR (hBsub _ h)
    · exact hPnd.sublist (List.take_sublist _ _)
    · exact hQnd.sublist ((List.take_sublist _ _).trans ((List.drop_sublist _ _).trans
        (List.take_sublist _ _)))
    · intro x hx y hy hxy
      subst hxy
      exact hdis _ (hAsub _ hx) ((List.take_sublist _ _).subset (hBsub _ hy))
  · intro q hq
    rw [hA] at hq
    rw [hRq]
    intro hq'
    exact hdis _ (hAsub _ hq) ((List.take_sublist _ _).subset hq')
  · rw [hcin', hRq]; exact hcinR
  · intro q hq
    rw [hB] at hq
    rw [hRq]; exact hBsub _ hq

/-!
# Cuccaro halves via the Physical Cuccaro adder (nodes N2, N2b-d, N3, N5, N5b)

Helper lemmas are prefixed `cc_`.  Final summary lemma `cc_adder_summary` (N5b):

For `A B : List ℕ`, `cin`, with `|A| = |B| = m > 0` and `(cin :: (A ++ B)).Nodup`, any `T : List Op`
consisting only of `tap`/`ctap` ops, any state `s`, and `sg : ℤ` with `sg = 1 ∨ sg = -1`:
let
  `mid := if 0 < sg then (run (opsGate (majHalf A B cin)) s).1
          else (run (opsGate (umaHalf A B cin).reverse) s).1`,
  `dep := if 0 < sg then majHalf ++ T ++ umaHalf else (umaHalf).reverse ++ T ++ (majHalf).reverse`,
  `res := run (opsGate dep) s`.
Then
 (a) `∀ q ∉ B, res.1 q = s q`;
 (b) `res.2 = (run (opsGate T) mid).2`;
 (c) `∀ q ∉ cin :: (A ++ B), mid q = s q`;
 (d) `uvalAux res.1 0 B = uvalAux s 0 B + sg * (uvalAux s 0 A + [s cin]) - sg * 2^m * c`
     where `c : ℤ := if mid (qAt A (m-1)) then 1 else 0` (so `c ∈ {0,1}`).
(See the statement of `cc_adder_summary` below for the exact form.)
-/

/-! ### bridge to the Physical gates -/

def cc_toPhys : Op → PhaseProduct.Physical.Gate ℕ
  | .cnot c t => .cx c t
  | .tof a b t => .ccx a b t
  | _ => .x 0

def cc_O0 (l : List Op) : Prop :=
  ∀ o ∈ l, (∃ c t, o = Op.cnot c t) ∨ (∃ a b t, o = Op.tof a b t)

theorem cc_run_nil (s : ℕ → Bool) : run (opsGate []) s = (s, 0) := by
  simp [opsGate, run]

theorem cc_run_cons (o : Op) (l : List Op) (s : ℕ → Bool) :
    run (opsGate (o :: l)) s =
      ((run (opsGate l) (run o.gate s).1).1,
        (run o.gate s).2 + (run (opsGate l) (run o.gate s).1).2) := by
  simp [opsGate, run]

theorem cc_run_append (l1 l2 : List Op) (s : ℕ → Bool) :
    run (opsGate (l1 ++ l2)) s =
      ((run (opsGate l2) (run (opsGate l1) s).1).1,
        (run (opsGate l1) s).2 + (run (opsGate l2) (run (opsGate l1) s).1).2) := by
  induction l1 generalizing s with
  | nil => simp [cc_run_nil]
  | cons o l ih =>
    rw [List.cons_append, cc_run_cons, ih, cc_run_cons]
    simp [add_assoc]

theorem cc_step (o : Op) (ho : (∃ c t, o = Op.cnot c t) ∨ (∃ a b t, o = Op.tof a b t))
    (hv : (cc_toPhys o).Valid) (s : ℕ → Bool) :
    run o.gate s = ((cc_toPhys o).step s, 0) := by
  rcases ho with ⟨c, t, rfl⟩ | ⟨a, b, t, rfl⟩
  · have hct : c ≠ t := hv
    simp only [Op.gate, run, cc_toPhys, PhaseProduct.Physical.Gate.step, hct, ite_false]
    by_cases hc : s c
    · simp [hc, flip]
    · simp [hc]
  · obtain ⟨hab, hat, hbt⟩ := (hv : a ≠ b ∧ a ≠ t ∧ b ≠ t)
    simp only [Op.gate, run, cc_toPhys, PhaseProduct.Physical.Gate.step, hab, hat, hbt,
      or_self, ite_false]
    by_cases hc : s a && s b
    · simp [hc, flip]
    · simp [hc]

theorem cc_bridge (l : List Op) (h0 : cc_O0 l)
    (hv : PhaseProduct.Physical.Valid (l.map cc_toPhys)) (s : ℕ → Bool) :
    run (opsGate l) s = ((PhaseProduct.Physical.run (l.map cc_toPhys) s).1, 0) := by
  induction l generalizing s with
  | nil => simp [cc_run_nil]
  | cons o l ih =>
    have ho := h0 o (by simp)
    have hvo : (cc_toPhys o).Valid := hv _ (by simp)
    have h0' : cc_O0 l := fun o' ho' => h0 o' (by simp [ho'])
    have hv' : PhaseProduct.Physical.Valid (l.map cc_toPhys) :=
      fun g hg => hv g (by simp [hg])
    rw [cc_run_cons, cc_step o ho hvo, List.map_cons, PhaseProduct.Physical.run_cons, ih h0' hv']
    simp


/-! ### value lemmas -/

theorem cc_uval_shift (s : ℕ → Bool) (l : List ℕ) (i : ℕ) :
    uvalAux s (i + 1) l = 2 * uvalAux s i l := by
  induction l generalizing i with
  | nil => simp [uvalAux]
  | cons q qs ih =>
    simp only [uvalAux, ih (i + 1), pow_succ]
    split_ifs <;> ring

theorem cc_uval_cons (s : ℕ → Bool) (q : ℕ) (l : List ℕ) :
    uvalAux s 0 (q :: l) = (if s q then 1 else 0) + 2 * uvalAux s 0 l := by
  simp [uvalAux, cc_uval_shift]

theorem cc_uval_bound (s : ℕ → Bool) (l : List ℕ) :
    0 ≤ uvalAux s 0 l ∧ uvalAux s 0 l < 2 ^ l.length := by
  induction l with
  | nil => simp [uvalAux]
  | cons q qs ih =>
    rw [cc_uval_cons, List.length_cons, pow_succ]
    obtain ⟨h1, h2⟩ := ih
    generalize uvalAux s 0 qs = u at *
    generalize (2 : ℤ) ^ qs.length = M at *
    split_ifs <;> omega

theorem cc_uval_congr (s t : ℕ → Bool) (l : List ℕ) (i : ℕ) (h : ∀ q ∈ l, s q = t q) :
    uvalAux s i l = uvalAux t i l := by
  induction l generalizing i with
  | nil => rfl
  | cons q qs ih =>
    simp only [uvalAux, h q (by simp)]
    rw [ih (i + 1) (fun x hx => h x (by simp [hx]))]

/-! ### shape of the halves -/

theorem cc_qAt_cons_succ (a : ℕ) (A : List ℕ) (i : ℕ) : qAt (a :: A) (i + 1) = qAt A i := by
  simp [qAt]

theorem cc_qAt_cons_zero (a : ℕ) (A : List ℕ) : qAt (a :: A) 0 = a := by
  simp [qAt]

theorem cc_carry_cons_succ (a cin : ℕ) (A : List ℕ) (i : ℕ) :
    carryWire (a :: A) cin (i + 1) = carryWire A a i := by
  cases i with
  | zero => simp [carryWire, qAt]
  | succ j => simp [carryWire, qAt]

theorem cc_carry_cons_zero (a cin : ℕ) (A : List ℕ) : carryWire (a :: A) cin 0 = cin := by
  simp [carryWire]

theorem cc_maj_cons (a b cin : ℕ) (A B : List ℕ) :
    majHalf (a :: A) (b :: B) cin =
      [Op.cnot a b, Op.cnot a cin, Op.tof cin b a] ++ majHalf A B a := by
  unfold majHalf
  rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [cc_qAt_cons_succ, cc_qAt_cons_zero, cc_carry_cons_succ, cc_carry_cons_zero]

theorem cc_uma_cons (a b cin : ℕ) (A B : List ℕ) :
    umaHalf (a :: A) (b :: B) cin =
      umaHalf A B a ++ [Op.tof cin b a, Op.cnot a cin, Op.cnot cin b] := by
  unfold umaHalf
  rw [List.length_cons, List.range_succ_eq_map, List.reverse_cons, List.flatMap_append,
    ← List.map_reverse, List.flatMap_map]
  simp only [cc_qAt_cons_succ, cc_carry_cons_succ]
  simp [qAt, carryWire]

theorem cc_maj_phys (A B : List ℕ) (cin : ℕ) (hlen : A.length = B.length) :
    (majHalf A B cin).map cc_toPhys = PhaseProduct.Physical.Cuccaro.up cin (A.zip B) := by
  induction A generalizing B cin with
  | nil =>
    cases B with
    | nil => simp [majHalf, PhaseProduct.Physical.Cuccaro.up]
    | cons => simp at hlen
  | cons a A ih =>
    cases B with
    | nil => simp at hlen
    | cons b B =>
      rw [cc_maj_cons, List.zip_cons_cons, PhaseProduct.Physical.Cuccaro.up, List.map_append,
        ih B a (by simpa using hlen)]
      simp [PhaseProduct.Physical.Cuccaro.maj, cc_toPhys]

theorem cc_uma_phys (A B : List ℕ) (cin : ℕ) (hlen : A.length = B.length) :
    (umaHalf A B cin).map cc_toPhys = PhaseProduct.Physical.Cuccaro.down cin (A.zip B) := by
  induction A generalizing B cin with
  | nil =>
    cases B with
    | nil => simp [umaHalf, PhaseProduct.Physical.Cuccaro.down]
    | cons => simp at hlen
  | cons a A ih =>
    cases B with
    | nil => simp at hlen
    | cons b B =>
      rw [cc_uma_cons, List.zip_cons_cons, PhaseProduct.Physical.Cuccaro.down, List.map_append,
        ih B a (by simpa using hlen)]
      simp [PhaseProduct.Physical.Cuccaro.uma, cc_toPhys]

theorem cc_maj_O0 (A B : List ℕ) (cin : ℕ) : cc_O0 (majHalf A B cin) := by
  intro o ho
  simp only [majHalf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ho
  obtain ⟨i, _, rfl | rfl | rfl⟩ := ho
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inr ⟨_, _, _, rfl⟩

theorem cc_uma_O0 (A B : List ℕ) (cin : ℕ) : cc_O0 (umaHalf A B cin) := by
  intro o ho
  simp only [umaHalf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ho
  obtain ⟨i, _, rfl | rfl | rfl⟩ := ho
  · exact Or.inr ⟨_, _, _, rfl⟩
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inl ⟨_, _, rfl⟩

theorem cc_O0_append {l1 l2 : List Op} (h1 : cc_O0 l1) (h2 : cc_O0 l2) : cc_O0 (l1 ++ l2) := by
  intro o ho
  rcases List.mem_append.mp ho with h | h
  · exact h1 o h
  · exact h2 o h

theorem cc_O0_reverse {l : List Op} (h : cc_O0 l) : cc_O0 l.reverse := by
  intro o ho
  exact h o (List.mem_reverse.mp ho)

/-! ### Good from Nodup -/

theorem cc_mem_addr (A B : List ℕ) (hlen : A.length = B.length) (q : ℕ) :
    q ∈ PhaseProduct.Physical.Cuccaro.addr (A.zip B) ↔ q ∈ A ∨ q ∈ B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => simp
    | cons => simp at hlen
  | cons a A ih =>
    cases B with
    | nil => simp at hlen
    | cons b B =>
      rw [List.zip_cons_cons, PhaseProduct.Physical.Cuccaro.mem_addr_cons,
        ih B (by simpa using hlen)]
      simp only [List.mem_cons]
      tauto

theorem cc_good (A B : List ℕ) (cin : ℕ) (hlen : A.length = B.length)
    (hnd : (cin :: (A ++ B)).Nodup) :
    PhaseProduct.Physical.Cuccaro.Good cin (A.zip B) := by
  induction A generalizing B cin with
  | nil =>
    cases B with
    | nil => simp [PhaseProduct.Physical.Cuccaro.Good]
    | cons => simp at hlen
  | cons a A ih =>
    cases B with
    | nil => simp at hlen
    | cons b B =>
      have hl : A.length = B.length := by simpa using hlen
      rw [List.zip_cons_cons]
      simp only [PhaseProduct.Physical.Cuccaro.Good]
      simp only [cc_mem_addr A B hl]
      have hnd' : (a :: (A ++ B)).Nodup := by
        refine List.Nodup.sublist ?_ hnd
        exact List.Sublist.cons _ (List.Sublist.cons_cons _
          (List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ih B a hl hnd'⟩
      all_goals
        simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append,
          List.nodup_append] at hnd
      all_goals grind


/-! ### tip, word, bits -/

theorem cc_tip (A B : List ℕ) (c : ℕ) (hlen : A.length = B.length) (hm : 0 < A.length) :
    PhaseProduct.Physical.Cuccaro.tip c (A.zip B) = qAt A (A.length - 1) := by
  induction A generalizing B c with
  | nil => simp at hm
  | cons a A ih =>
    cases B with
    | nil => simp at hlen
    | cons b B =>
      rw [List.zip_cons_cons, PhaseProduct.Physical.Cuccaro.tip]
      rcases A with _ | ⟨a', A'⟩
      · cases B with
        | nil => simp [PhaseProduct.Physical.Cuccaro.tip, qAt]
        | cons => simp at hlen
      · cases B with
        | nil => simp at hlen
        | cons b' B' =>
          rw [ih (b' :: B') a (by simpa using hlen) (by simp)]
          simp [qAt]

theorem cc_word_fst (A B : List ℕ) (s : ℕ → Bool) (hlen : A.length = B.length) :
    PhaseProduct.Physical.Cuccaro.word Prod.fst s (A.zip B) = ((uvalAux s 0 A : ℤ) : ℚ) := by
  induction A generalizing B with
  | nil => simp [PhaseProduct.Physical.Cuccaro.word, uvalAux]
  | cons a A ih =>
    cases B with
    | nil => simp at hlen
    | cons b B =>
      rw [List.zip_cons_cons, PhaseProduct.Physical.Cuccaro.word, ih B (by simpa using hlen),
        cc_uval_cons]
      cases s a <;> simp [PhaseProduct.Physical.Cuccaro.bit]

theorem cc_word_snd (A B : List ℕ) (s : ℕ → Bool) (hlen : A.length = B.length) :
    PhaseProduct.Physical.Cuccaro.word Prod.snd s (A.zip B) = ((uvalAux s 0 B : ℤ) : ℚ) := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => simp [PhaseProduct.Physical.Cuccaro.word, uvalAux]
    | cons => simp at hlen
  | cons a A ih =>
    cases B with
    | nil => simp at hlen
    | cons b B =>
      rw [List.zip_cons_cons, PhaseProduct.Physical.Cuccaro.word, ih B (by simpa using hlen),
        cc_uval_cons]
      cases s b <;> simp [PhaseProduct.Physical.Cuccaro.bit]

theorem cc_bit (b : Bool) :
    PhaseProduct.Physical.Cuccaro.bit b = (((if b then 1 else 0 : ℤ)) : ℚ) := by
  cases b <;> simp [PhaseProduct.Physical.Cuccaro.bit]

/-! ### validity and support -/

theorem cc_valid_maj (A B : List ℕ) (cin : ℕ) (hlen : A.length = B.length)
    (hnd : (cin :: (A ++ B)).Nodup) :
    PhaseProduct.Physical.Valid ((majHalf A B cin).map cc_toPhys) := by
  rw [cc_maj_phys A B cin hlen]
  exact (PhaseProduct.Physical.Cuccaro.valid _ _ (cc_good A B cin hlen hnd)).1

theorem cc_valid_uma (A B : List ℕ) (cin : ℕ) (hlen : A.length = B.length)
    (hnd : (cin :: (A ++ B)).Nodup) :
    PhaseProduct.Physical.Valid ((umaHalf A B cin).map cc_toPhys) := by
  rw [cc_uma_phys A B cin hlen]
  exact (PhaseProduct.Physical.Cuccaro.valid _ _ (cc_good A B cin hlen hnd)).2

theorem cc_valid_rev {l : List Op} (h : PhaseProduct.Physical.Valid (l.map cc_toPhys)) :
    PhaseProduct.Physical.Valid (l.reverse.map cc_toPhys) := by
  intro g hg
  rw [List.map_reverse, List.mem_reverse] at hg
  exact h g hg

theorem cc_valid_append {l1 l2 : List Op} (h1 : PhaseProduct.Physical.Valid (l1.map cc_toPhys))
    (h2 : PhaseProduct.Physical.Valid (l2.map cc_toPhys)) :
    PhaseProduct.Physical.Valid ((l1 ++ l2).map cc_toPhys) := by
  intro g hg
  rw [List.map_append, List.mem_append] at hg
  rcases hg with hg | hg
  · exact h1 g hg
  · exact h2 g hg

theorem cc_supp_up (A B : List ℕ) (cin : ℕ) (hlen : A.length = B.length) :
    PhaseProduct.Physical.Supported (PhaseProduct.Physical.Cuccaro.up cin (A.zip B))
      {q | q ∈ cin :: (A ++ B)} ∧
    PhaseProduct.Physical.Supported (PhaseProduct.Physical.Cuccaro.down cin (A.zip B))
      {q | q ∈ cin :: (A ++ B)} := by
  refine PhaseProduct.Physical.Cuccaro.supported _ _ _ (by simp) ?_
  intro q hq
  rw [cc_mem_addr A B hlen] at hq
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_append]
  tauto

/-! ### involution (Physical.run_inverse) -/

theorem cc_phys_inv_rev (l : List Op) (h0 : cc_O0 l) :
    PhaseProduct.Physical.inverse (l.map cc_toPhys) = (l.reverse).map cc_toPhys := by
  unfold PhaseProduct.Physical.inverse
  rw [← List.map_reverse, List.map_map]
  apply List.map_congr_left
  intro o ho
  have := h0 o (List.mem_reverse.mp ho)
  rcases this with ⟨c, t, rfl⟩ | ⟨a, b, t, rfl⟩ <;> rfl

theorem cc_inv (l : List Op) (h0 : cc_O0 l) (hv : PhaseProduct.Physical.Valid (l.map cc_toPhys))
    (s : ℕ → Bool) :
    (run (opsGate l.reverse) (run (opsGate l) s).1).1 = s := by
  rw [cc_bridge l h0 hv, cc_bridge l.reverse (cc_O0_reverse h0) (cc_valid_rev hv),
    ← cc_phys_inv_rev l h0, PhaseProduct.Physical.run_inverse hv]

theorem cc_inv' (l : List Op) (h0 : cc_O0 l) (hv : PhaseProduct.Physical.Valid (l.map cc_toPhys))
    (s : ℕ → Bool) :
    (run (opsGate l) (run (opsGate l.reverse) s).1).1 = s := by
  have := cc_inv l.reverse (cc_O0_reverse h0) (cc_valid_rev hv) s
  simpa using this


/-! ### the core identity (N3) -/

theorem cc_run_maj (A B : List ℕ) (cin : ℕ) (hlen : A.length = B.length)
    (hnd : (cin :: (A ++ B)).Nodup) (z : ℕ → Bool) :
    run (opsGate (majHalf A B cin)) z =
      ((PhaseProduct.Physical.run (PhaseProduct.Physical.Cuccaro.up cin (A.zip B)) z).1, 0) := by
  rw [cc_bridge _ (cc_maj_O0 A B cin) (cc_valid_maj A B cin hlen hnd), cc_maj_phys A B cin hlen]

theorem cc_run_uma (A B : List ℕ) (cin : ℕ) (hlen : A.length = B.length)
    (hnd : (cin :: (A ++ B)).Nodup) (z : ℕ → Bool) :
    run (opsGate (umaHalf A B cin)) z =
      ((PhaseProduct.Physical.run (PhaseProduct.Physical.Cuccaro.down cin (A.zip B)) z).1, 0) := by
  rw [cc_bridge _ (cc_uma_O0 A B cin) (cc_valid_uma A B cin hlen hnd), cc_uma_phys A B cin hlen]

theorem cc_run_majuma (A B : List ℕ) (cin : ℕ) (hlen : A.length = B.length)
    (hnd : (cin :: (A ++ B)).Nodup) (z : ℕ → Bool) :
    run (opsGate (majHalf A B cin ++ umaHalf A B cin)) z =
      ((PhaseProduct.Physical.run (PhaseProduct.Physical.Cuccaro.down cin (A.zip B))
        (PhaseProduct.Physical.run (PhaseProduct.Physical.Cuccaro.up cin (A.zip B)) z).1).1, 0) := by
  rw [cc_bridge _ (cc_O0_append (cc_maj_O0 A B cin) (cc_uma_O0 A B cin))
    (cc_valid_append (cc_valid_maj A B cin hlen hnd) (cc_valid_uma A B cin hlen hnd)),
    List.map_append, cc_maj_phys A B cin hlen, cc_uma_phys A B cin hlen,
    PhaseProduct.Physical.run_append]

theorem cc_core (A B : List ℕ) (cin : ℕ) (hlen : A.length = B.length) (hm : 0 < A.length)
    (hnd : (cin :: (A ++ B)).Nodup) (z : ℕ → Bool) :
    (run (opsGate (majHalf A B cin)) z).2 = 0 ∧
    (∀ q, q ∉ cin :: (A ++ B) → (run (opsGate (majHalf A B cin)) z).1 q = z q) ∧
    (run (opsGate (majHalf A B cin ++ umaHalf A B cin)) z).2 = 0 ∧
    (∀ q, q ∉ B → (run (opsGate (majHalf A B cin ++ umaHalf A B cin)) z).1 q = z q) ∧
    uvalAux (run (opsGate (majHalf A B cin ++ umaHalf A B cin)) z).1 0 B +
      2 ^ A.length * (if (run (opsGate (majHalf A B cin)) z).1 (qAt A (A.length - 1))
        then 1 else 0) =
    uvalAux z 0 A + uvalAux z 0 B + (if z cin then 1 else 0) := by
  have hgood := cc_good A B cin hlen hnd
  obtain ⟨frame, eq⟩ := PhaseProduct.Physical.Cuccaro.ripple cin (A.zip B) z hgood
  obtain ⟨hsu, -⟩ := cc_supp_up A B cin hlen
  refine ⟨by rw [cc_run_maj A B cin hlen hnd], ?_, by rw [cc_run_majuma A B cin hlen hnd], ?_, ?_⟩
  · intro q hq
    rw [cc_run_maj A B cin hlen hnd]
    exact PhaseProduct.Physical.run_frame hsu z hq
  · intro q hq
    rw [cc_run_majuma A B cin hlen hnd]
    apply frame
    intro j hj
    have : j.2 ∈ B := (List.of_mem_zip hj).2
    intro h
    exact hq (h ▸ this)
  · rw [cc_run_majuma A B cin hlen hnd, cc_run_maj A B cin hlen hnd]
    simp only
    rw [cc_word_fst A B z hlen, cc_word_snd A B z hlen, cc_tip A B cin hlen hm,
      List.length_zip, ← hlen, min_self, cc_bit, cc_bit] at eq
    rw [cc_word_snd A B _ hlen] at eq
    have eq' : ((uvalAux (PhaseProduct.Physical.run (PhaseProduct.Physical.Cuccaro.down cin
        (A.zip B)) (PhaseProduct.Physical.run (PhaseProduct.Physical.Cuccaro.up cin (A.zip B)) z).1).1 0 B
        + 2 ^ A.length * (if (PhaseProduct.Physical.run (PhaseProduct.Physical.Cuccaro.up cin
        (A.zip B)) z).1 (qAt A (A.length - 1)) then 1 else 0)
        : ℤ) : ℚ) = ((uvalAux z 0 A + uvalAux z 0 B + (if z cin then 1 else 0) : ℤ) : ℚ) := by
      push_cast
      exact_mod_cast eq
    exact_mod_cast eq'


theorem maj_half (A B : List ℕ) (cin : ℕ) (s : ℕ → Bool)
    (hlen : A.length = B.length) (hm : 0 < A.length) (hnd : (cin :: (A ++ B)).Nodup) :
    (run (opsGate (majHalf A B cin)) s).2 = 0 ∧
    (∀ q, q ∉ cin :: (A ++ B) → (run (opsGate (majHalf A B cin)) s).1 q = s q) ∧
    (run (opsGate (majHalf A B cin)) s).1 (qAt A (A.length - 1)) =
      decide ((2 : ℤ) ^ A.length ≤ uvalAux s 0 A + uvalAux s 0 B + (if s cin then 1 else 0)) := by
  obtain ⟨h1, h2, -, -, h5⟩ := cc_core A B cin hlen hm hnd s
  refine ⟨h1, h2, ?_⟩
  have hb := cc_uval_bound (run (opsGate (majHalf A B cin ++ umaHalf A B cin)) s).1 B
  rw [← hlen] at hb
  generalize uvalAux (run (opsGate (majHalf A B cin ++ umaHalf A B cin)) s).1 0 B = u at *
  generalize (2 : ℤ) ^ A.length = M at *
  cases hc : (run (opsGate (majHalf A B cin)) s).1 (qAt A (A.length - 1)) <;>
    rw [hc] at h5 <;> simp at h5 ⊢ <;> omega

theorem cc_emod_of (u S M c : ℤ) (h0 : 0 ≤ u) (h1 : u < M) (h : u + M * c = S) :
    u = S % M := by
  rw [← h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

theorem majUma_full (A B : List ℕ) (cin : ℕ) (s : ℕ → Bool)
    (hlen : A.length = B.length) (hm : 0 < A.length) (hnd : (cin :: (A ++ B)).Nodup) :
    (run (opsGate (majHalf A B cin ++ umaHalf A B cin)) s).2 = 0 ∧
    (∀ q, q ∉ B → (run (opsGate (majHalf A B cin ++ umaHalf A B cin)) s).1 q = s q) ∧
    uvalAux (run (opsGate (majHalf A B cin ++ umaHalf A B cin)) s).1 0 B =
      (uvalAux s 0 A + uvalAux s 0 B + (if s cin then 1 else 0)) % (2 : ℤ) ^ A.length := by
  obtain ⟨-, -, h3, h4, h5⟩ := cc_core A B cin hlen hm hnd s
  refine ⟨h3, h4, ?_⟩
  have hb := cc_uval_bound (run (opsGate (majHalf A B cin ++ umaHalf A B cin)) s).1 B
  rw [← hlen] at hb
  exact cc_emod_of _ _ _ _ hb.1 hb.2 h5


/-! ### subtraction (N5) -/

theorem cc_disj (A B : List ℕ) (cin : ℕ) (hnd : (cin :: (A ++ B)).Nodup) :
    cin ∉ B ∧ (∀ q ∈ A, q ∉ B) := by
  rw [List.nodup_cons, List.nodup_append] at hnd
  obtain ⟨hc, -, -, hd⟩ := hnd
  refine ⟨fun h => hc (List.mem_append.mpr (Or.inr h)), ?_⟩
  intro q hq hqB
  exact hd q hq q hqB rfl

theorem cc_rev_append (A B : List ℕ) (cin : ℕ) :
    (umaHalf A B cin).reverse ++ (majHalf A B cin).reverse =
      (majHalf A B cin ++ umaHalf A B cin).reverse := List.reverse_append.symm

theorem cc_sub_core (A B : List ℕ) (cin : ℕ) (s : ℕ → Bool)
    (hlen : A.length = B.length) (hm : 0 < A.length) (hnd : (cin :: (A ++ B)).Nodup) :
    (run (opsGate ((umaHalf A B cin).reverse ++ (majHalf A B cin).reverse)) s).2 = 0 ∧
    (∀ q, q ∉ B →
      (run (opsGate ((umaHalf A B cin).reverse ++ (majHalf A B cin).reverse)) s).1 q = s q) ∧
    uvalAux s 0 B + 2 ^ A.length *
        (if (run (opsGate (umaHalf A B cin).reverse) s).1 (qAt A (A.length - 1)) then 1 else 0) =
      uvalAux s 0 A + uvalAux
        (run (opsGate ((umaHalf A B cin).reverse ++ (majHalf A B cin).reverse)) s).1 0 B +
        (if s cin then 1 else 0) ∧
    (∀ q, q ∉ cin :: (A ++ B) → (run (opsGate (umaHalf A B cin).reverse) s).1 q = s q) := by
  have h0 := cc_O0_append (cc_maj_O0 A B cin) (cc_uma_O0 A B cin)
  have hv := cc_valid_append (cc_valid_maj A B cin hlen hnd) (cc_valid_uma A B cin hlen hnd)
  rw [cc_rev_append]
  set t := (run (opsGate (majHalf A B cin ++ umaHalf A B cin).reverse) s).1 with ht
  have hinv : (run (opsGate (majHalf A B cin ++ umaHalf A B cin)) t).1 = s :=
    cc_inv' _ h0 hv s
  obtain ⟨-, h2, -, h4, h5⟩ := cc_core A B cin hlen hm hnd t
  rw [hinv] at h4 h5
  obtain ⟨hcB, hAB⟩ := cc_disj A B cin hnd
  have hts : ∀ q, q ∉ B → t q = s q := fun q hq => (h4 q hq).symm
  have hA : uvalAux t 0 A = uvalAux s 0 A :=
    cc_uval_congr _ _ _ _ (fun q hq => hts q (hAB q hq))
  have hcin : t cin = s cin := hts cin hcB
  -- the mid state
  have hmid : (run (opsGate (umaHalf A B cin).reverse) s).1 =
      (run (opsGate (majHalf A B cin)) t).1 := by
    have e : (run (opsGate (umaHalf A B cin)) (run (opsGate (majHalf A B cin)) t).1).1 = s := by
      rw [← hinv, cc_run_append]
    rw [← e]
    exact cc_inv (umaHalf A B cin) (cc_uma_O0 A B cin) (cc_valid_uma A B cin hlen hnd) _
  refine ⟨?_, fun q hq => hts q hq, ?_, ?_⟩
  · rw [cc_bridge _ (cc_O0_reverse h0) (cc_valid_rev hv)]
  · rw [hmid]
    rw [hA, hcin] at h5
    exact h5
  · intro q hq
    rw [hmid, h2 q hq]
    exact hts q (fun h => hq (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr h))))

theorem sub_half (A B : List ℕ) (cin : ℕ) (s : ℕ → Bool)
    (hlen : A.length = B.length) (hm : 0 < A.length) (hnd : (cin :: (A ++ B)).Nodup) :
    (run (opsGate (umaHalf A B cin).reverse) s).1 (qAt A (A.length - 1)) =
      decide (uvalAux s 0 B < uvalAux s 0 A + (if s cin then 1 else 0)) := by
  obtain ⟨-, -, h5, -⟩ := cc_sub_core A B cin s hlen hm hnd
  have hb := cc_uval_bound
    (run (opsGate ((umaHalf A B cin).reverse ++ (majHalf A B cin).reverse)) s).1 B
  have hx := cc_uval_bound s B
  rw [← hlen] at hb hx
  generalize uvalAux (run (opsGate ((umaHalf A B cin).reverse ++ (majHalf A B cin).reverse)) s).1 0 B
    = u at *
  generalize (2 : ℤ) ^ A.length = M at *
  cases hc : (run (opsGate (umaHalf A B cin).reverse) s).1 (qAt A (A.length - 1)) <;>
    rw [hc] at h5 <;> simp at h5 ⊢ <;> omega

theorem sub_full (A B : List ℕ) (cin : ℕ) (s : ℕ → Bool)
    (hlen : A.length = B.length) (hm : 0 < A.length) (hnd : (cin :: (A ++ B)).Nodup) :
    (run (opsGate ((umaHalf A B cin).reverse ++ (majHalf A B cin).reverse)) s).2 = 0 ∧
    (∀ q, q ∉ B →
      (run (opsGate ((umaHalf A B cin).reverse ++ (majHalf A B cin).reverse)) s).1 q = s q) ∧
    uvalAux (run (opsGate ((umaHalf A B cin).reverse ++ (majHalf A B cin).reverse)) s).1 0 B =
      (uvalAux s 0 B - uvalAux s 0 A - (if s cin then 1 else 0)) % (2 : ℤ) ^ A.length := by
  obtain ⟨h1, h2, h5, -⟩ := cc_sub_core A B cin s hlen hm hnd
  refine ⟨h1, h2, ?_⟩
  have hb := cc_uval_bound
    (run (opsGate ((umaHalf A B cin).reverse ++ (majHalf A B cin).reverse)) s).1 B
  rw [← hlen] at hb
  generalize (run (opsGate (umaHalf A B cin).reverse) s).1 (qAt A (A.length - 1)) = bt at h5
  refine cc_emod_of _ _ _ (if bt then -1 else 0) hb.1 hb.2 ?_
  cases bt <;> simp at h5 ⊢ <;> linarith


/-! ### adder summary (N5b) -/

theorem cc_diag_bits (T : List Op)
    (hT : ∀ o ∈ T, (∃ θ a b, o = Op.tap θ a b) ∨ (∃ θ c a b, o = Op.ctap θ c a b))
    (z : ℕ → Bool) : (run (opsGate T) z).1 = z := by
  induction T generalizing z with
  | nil => simp [cc_run_nil]
  | cons o T ih =>
    have h' : ∀ o' ∈ T, (∃ θ a b, o' = Op.tap θ a b) ∨ (∃ θ c a b, o' = Op.ctap θ c a b) :=
      fun o' ho' => hT o' (by simp [ho'])
    have ho := hT o (by simp)
    have e : (run o.gate z).1 = z := by
      rcases ho with ⟨θ, a, b, rfl⟩ | ⟨θ, c, a, b, rfl⟩
      · simp [Op.gate, run]
      · simp only [Op.gate, run]
    rw [cc_run_cons, e, ih h']

theorem cc_sandwich (X T Y : List Op) (hX : ∀ z, (run (opsGate X) z).2 = 0)
    (hY : ∀ z, (run (opsGate Y) z).2 = 0) (hT : ∀ z, (run (opsGate T) z).1 = z)
    (s : ℕ → Bool) :
    run (opsGate (X ++ T ++ Y)) s =
      ((run (opsGate (X ++ Y)) s).1, (run (opsGate T) (run (opsGate X) s).1).2) := by
  rw [cc_run_append, cc_run_append, cc_run_append]
  simp [hT, hX, hY]

theorem cc_adder_summary (A B : List ℕ) (cin : ℕ) (s : ℕ → Bool)
    (hlen : A.length = B.length) (hm : 0 < A.length) (hnd : (cin :: (A ++ B)).Nodup)
    (T : List Op)
    (hT : ∀ o ∈ T, (∃ θ a b, o = Op.tap θ a b) ∨ (∃ θ c a b, o = Op.ctap θ c a b))
    (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) :
    let mid : ℕ → Bool :=
      if 0 < sg then (run (opsGate (majHalf A B cin)) s).1
      else (run (opsGate (umaHalf A B cin).reverse) s).1
    let dep : List Op :=
      if 0 < sg then majHalf A B cin ++ T ++ umaHalf A B cin
      else (umaHalf A B cin).reverse ++ T ++ (majHalf A B cin).reverse
    let res := run (opsGate dep) s
    (∀ q, q ∉ B → res.1 q = s q) ∧
    res.2 = (run (opsGate T) mid).2 ∧
    (∀ q, q ∉ cin :: (A ++ B) → mid q = s q) ∧
    uvalAux res.1 0 B =
      uvalAux s 0 B + sg * (uvalAux s 0 A + (if s cin then 1 else 0)) -
        sg * 2 ^ A.length * (if mid (qAt A (A.length - 1)) then 1 else 0) := by
  intro mid dep res
  have hTb := cc_diag_bits T hT
  by_cases hp : 0 < sg
  · have hs1 : sg = 1 := by omega
    have e1 : mid = (run (opsGate (majHalf A B cin)) s).1 := by simp only [mid, hp, ite_true]
    have e2 : dep = majHalf A B cin ++ T ++ umaHalf A B cin := ite_eq_left hp
    have hres : res = run (opsGate (majHalf A B cin ++ T ++ umaHalf A B cin)) s := by
      simp only [res, e2]
    rw [e1, hres, cc_sandwich _ _ _ (fun z => (cc_core A B cin hlen hm hnd z).1)
      (fun z => by rw [cc_run_uma A B cin hlen hnd]) hTb]
    obtain ⟨-, h2, h3, h4, h5⟩ := cc_core A B cin hlen hm hnd s
    refine ⟨h4, rfl, h2, ?_⟩
    subst hs1
    have hb := h5
    linarith
  · have hs1 : sg = -1 := by omega
    have e1 : mid = (run (opsGate (umaHalf A B cin).reverse) s).1 := by
      simp only [mid, hp, ite_false]
    have e2 : dep = (umaHalf A B cin).reverse ++ T ++ (majHalf A B cin).reverse := by
      simp only [dep, hp, ite_false]
    have hres : res = run (opsGate ((umaHalf A B cin).reverse ++ T ++
        (majHalf A B cin).reverse)) s := by
      simp only [res, e2]
    rw [e1, hres, cc_sandwich _ _ _
      (fun z => by rw [cc_bridge _ (cc_O0_reverse (cc_uma_O0 A B cin))
        (cc_valid_rev (cc_valid_uma A B cin hlen hnd))])
      (fun z => by rw [cc_bridge _ (cc_O0_reverse (cc_maj_O0 A B cin))
        (cc_valid_rev (cc_valid_maj A B cin hlen hnd))]) hTb]
    obtain ⟨-, h2, h5, h6⟩ := cc_sub_core A B cin s hlen hm hnd
    refine ⟨h2, rfl, h6, ?_⟩
    subst hs1
    linarith

/-
Reusable lemmas (all in namespace Shor.AF), for the Cuccaro arithmetic nodes N3/N5/N5b:
  Defs: AlgOps0 l (only cnot/tof), AlgFix l (bits preserved), AlgDiag l (only tap/ctap).
  alg_run_nil, alg_run_cons, alg_run_append      : run (opsGate (l1 ++ l2)) s as a pair
  alg_op_phase, alg_op_inv                       : single cnot/tof: phase 0, involutive
  alg_ops0_phase                                 : l in Ops0 => phase 0
  alg_ops0_append, alg_ops0_reverse, alg_ops0_cons
  alg_majHalf_ops0, alg_umaHalf_ops0, alg_addNoCarry_ops0
  alg_cancel_pair l1 l2 o                        : run (l1 ++ o::o::l2) = run (l1 ++ l2)
  alg_self_rev, alg_rev_self                     : run (l ++ l.reverse) s = (s,0), likewise reversed
  alg_sandwich_gen X T Y                         : bits of X++T++Y = bits of X++Y, phase = T's at X-output
  alg_majHalf_succ, alg_umaHalf_succ             : peel the top position (A.length = k+1)
  alg_noCarry_gen                                : addNoCarry = maj++uma (only 0 < |A|)
  alg_tapBlock_diag, alg_tapsAgainst_fix, alg_diag_fix, alg_fix_append, alg_fix_flatMap
  alg_ad_cancel, alg_adders, alg_depart_ret      : dep ++ ret restores bits (0<|A| only)
  alg_sidePlan_adders_pos                        : adders of sidePlan have 0 < |A|
-/

/-- Lists of `cnot` / `tof` ops only. -/
def AlgOps0 (l : List Op) : Prop :=
  ∀ o ∈ l, (∃ c t, o = Op.cnot c t) ∨ (∃ a b t, o = Op.tof a b t)

theorem alg_run_nil (s : ℕ → Bool) : run (opsGate []) s = (s, 0) := by
  simp [opsGate, run]

theorem alg_run_cons (o : Op) (l : List Op) (s : ℕ → Bool) :
    run (opsGate (o :: l)) s =
      ((run (opsGate l) (run o.gate s).1).1,
        (run o.gate s).2 + (run (opsGate l) (run o.gate s).1).2) := by
  simp [opsGate, run]

theorem alg_run_append (l1 l2 : List Op) (s : ℕ → Bool) :
    run (opsGate (l1 ++ l2)) s =
      ((run (opsGate l2) (run (opsGate l1) s).1).1,
        (run (opsGate l1) s).2 + (run (opsGate l2) (run (opsGate l1) s).1).2) := by
  induction l1 generalizing s with
  | nil => simp [alg_run_nil]
  | cons o l ih =>
    rw [List.cons_append, alg_run_cons, ih, alg_run_cons]
    simp [add_assoc]

theorem alg_op_phase {o : Op}
    (h : (∃ c t, o = Op.cnot c t) ∨ (∃ a b t, o = Op.tof a b t)) (s : ℕ → Bool) :
    (run o.gate s).2 = 0 := by
  rcases h with ⟨c, t, rfl⟩ | ⟨a, b, t, rfl⟩
  · simp only [Op.gate, run]; split_ifs <;> rfl
  · simp only [Op.gate, run]; split_ifs <;> rfl

theorem alg_op_inv {o : Op}
    (h : (∃ c t, o = Op.cnot c t) ∨ (∃ a b t, o = Op.tof a b t)) (s : ℕ → Bool) :
    (run o.gate (run o.gate s).1).1 = s := by
  have hf : ∀ t (s : ℕ → Bool), flip t (flip t s) = s := by
    intro t s; funext q; by_cases hq : q = t <;> simp [flip, hq]
  rcases h with ⟨c, t, rfl⟩ | ⟨a, b, t, rfl⟩
  · by_cases hct : c = t
    · simp [Op.gate, run, hct]
    · by_cases hc : s c
      · have : flip t s c = true := by simp [flip, hct, hc]
        simp [Op.gate, run, hct, hc, this, hf]
      · simp [Op.gate, run, hct, hc]
  · by_cases hd : a = b ∨ a = t ∨ b = t
    · simp [Op.gate, run, hd]
    · have ha : a ≠ t := fun h => hd (Or.inr (Or.inl h))
      have hb : b ≠ t := fun h => hd (Or.inr (Or.inr h))
      by_cases hab : s a && s b
      · have h1 : flip t s a = s a := by simp [flip, ha]
        have h2 : flip t s b = s b := by simp [flip, hb]
        simp [Op.gate, run, hd, hab, h1, h2, hf]
      · simp [Op.gate, run, hd, hab]


theorem alg_ops0_phase {l : List Op} (h : AlgOps0 l) (s : ℕ → Bool) :
    (run (opsGate l) s).2 = 0 := by
  induction l generalizing s with
  | nil => simp [alg_run_nil]
  | cons o l ih =>
    rw [alg_run_cons, alg_op_phase (h o (by simp)),
      ih (fun o' ho' => h o' (by simp [ho'])), zero_add]

theorem alg_ops0_cons {o : Op} {l : List Op} (h : AlgOps0 (o :: l)) :
    AlgOps0 l := fun o' ho' => h o' (by simp [ho'])

theorem alg_ops0_append {l1 l2 : List Op} :
    AlgOps0 (l1 ++ l2) ↔ AlgOps0 l1 ∧ AlgOps0 l2 := by
  unfold AlgOps0
  simp only [List.mem_append]
  constructor
  · intro h; exact ⟨fun o ho => h o (Or.inl ho), fun o ho => h o (Or.inr ho)⟩
  · rintro ⟨h1, h2⟩ o (ho | ho)
    exacts [h1 o ho, h2 o ho]

theorem alg_ops0_reverse {l : List Op} (h : AlgOps0 l) : AlgOps0 l.reverse :=
  fun o ho => h o (List.mem_reverse.mp ho)

/-- Cancelling an adjacent pair of equal `cnot`/`tof` ops. -/
theorem alg_cancel_pair (l1 l2 : List Op) (o : Op)
    (ho : (∃ c t, o = Op.cnot c t) ∨ (∃ a b t, o = Op.tof a b t)) (s : ℕ → Bool) :
    run (opsGate (l1 ++ o :: o :: l2)) s = run (opsGate (l1 ++ l2)) s := by
  rw [alg_run_append, alg_run_append, alg_run_cons, alg_run_cons, alg_op_inv ho, alg_op_phase ho,
    alg_op_phase ho]
  simp

/-- `l ++ l.reverse` acts trivially. -/
theorem alg_self_rev {l : List Op} (h : AlgOps0 l) (s : ℕ → Bool) :
    run (opsGate (l ++ l.reverse)) s = (s, 0) := by
  induction l generalizing s with
  | nil => simp [alg_run_nil]
  | cons o l ih =>
    have ho := h o (by simp)
    have h' := alg_ops0_cons h
    have e : (o :: l) ++ (o :: l).reverse = o :: ((l ++ l.reverse) ++ [o]) := by simp
    rw [e, alg_run_cons, alg_run_append, ih h', alg_run_cons, alg_run_nil]
    simp [alg_op_inv ho, alg_op_phase ho]

theorem alg_rev_self {l : List Op} (h : AlgOps0 l) (s : ℕ → Bool) :
    run (opsGate (l.reverse ++ l)) s = (s, 0) := by
  have := alg_self_rev (alg_ops0_reverse h) s
  simpa using this

/-- Generic sandwich: a bit-preserving middle does not change the bits and contributes only its phase. -/
theorem alg_sandwich_gen (X T Y : List Op) (hX : AlgOps0 X) (hY : AlgOps0 Y)
    (hT : ∀ s', (run (opsGate T) s').1 = s') (s : ℕ → Bool) :
    run (opsGate (X ++ T ++ Y)) s =
      ((run (opsGate (X ++ Y)) s).1, (run (opsGate T) (run (opsGate X) s).1).2) := by
  rw [alg_run_append, alg_run_append, alg_run_append]
  simp [hT, alg_ops0_phase hX, alg_ops0_phase hY]

theorem alg_majHalf_ops0 (A B : List ℕ) (cin : ℕ) : AlgOps0 (majHalf A B cin) := by
  intro o ho
  simp only [majHalf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ho
  obtain ⟨i, _, rfl | rfl | rfl⟩ := ho
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inr ⟨_, _, _, rfl⟩

theorem alg_umaHalf_ops0 (A B : List ℕ) (cin : ℕ) : AlgOps0 (umaHalf A B cin) := by
  intro o ho
  simp only [umaHalf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ho
  obtain ⟨i, _, rfl | rfl | rfl⟩ := ho
  · exact Or.inr ⟨_, _, _, rfl⟩
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inl ⟨_, _, rfl⟩

theorem sandwich_diag (A B : List ℕ) (cin : ℕ) (s : ℕ → Bool) (T : List Op)
    (hT : ∀ s', (run (opsGate T) s').1 = s') :
    (run (opsGate (majHalf A B cin ++ T ++ umaHalf A B cin)) s).1 =
      (run (opsGate (majHalf A B cin ++ umaHalf A B cin)) s).1 ∧
    (run (opsGate (majHalf A B cin ++ T ++ umaHalf A B cin)) s).2 =
      (run (opsGate T) (run (opsGate (majHalf A B cin)) s).1).2 := by
  rw [alg_sandwich_gen _ _ _ (alg_majHalf_ops0 A B cin) (alg_umaHalf_ops0 A B cin) hT]
  exact ⟨rfl, rfl⟩


theorem alg_qAt_take (A : List ℕ) (k i : ℕ) (hi : i < k) : qAt (A.take k) i = qAt A i := by
  simp [qAt, List.getD_eq_getElem?_getD, hi]

theorem alg_carryWire_take (A : List ℕ) (cin k i : ℕ) (hi : i < k) :
    carryWire (A.take k) cin i = carryWire A cin i := by
  unfold carryWire
  split_ifs with h
  · rfl
  · exact alg_qAt_take A k (i - 1) (by omega)

theorem alg_majHalf_succ (A B : List ℕ) (cin k : ℕ) (hlen : A.length = k + 1) :
    majHalf A B cin = majHalf (A.take k) (B.take k) cin ++
      [Op.cnot (qAt A k) (qAt B k), Op.cnot (qAt A k) (carryWire A cin k),
        Op.tof (carryWire A cin k) (qAt B k) (qAt A k)] := by
  have hl : (A.take k).length = k := by simp [List.length_take]; omega
  unfold majHalf
  rw [hl, hlen, List.range_succ, List.flatMap_append]
  congr 1
  apply List.flatMap_congr
  intro i hi
  have hi' : i < k := List.mem_range.mp hi
  rw [alg_qAt_take A k i hi', alg_qAt_take B k i hi', alg_carryWire_take A cin k i hi']

theorem alg_umaHalf_succ (A B : List ℕ) (cin k : ℕ) (hlen : A.length = k + 1) :
    umaHalf A B cin =
      [Op.tof (carryWire A cin k) (qAt B k) (qAt A k), Op.cnot (qAt A k) (carryWire A cin k),
        Op.cnot (carryWire A cin k) (qAt B k)] ++ umaHalf (A.take k) (B.take k) cin := by
  have hl : (A.take k).length = k := by simp [List.length_take]; omega
  unfold umaHalf
  rw [hl, hlen, List.range_succ, List.reverse_append, List.flatMap_append]
  congr 1
  apply List.flatMap_congr
  intro i hi
  have hi' : i < k := List.mem_range.mp (List.mem_reverse.mp hi)
  rw [alg_qAt_take A k i hi', alg_qAt_take B k i hi', alg_carryWire_take A cin k i hi']

theorem alg_mid (M0 U0 : List Op) (a b c : ℕ) (s : ℕ → Bool) :
    run (opsGate (M0 ++ Op.cnot a b :: Op.cnot c b :: U0)) s =
      run (opsGate (M0 ++ Op.cnot a b :: Op.cnot a c :: Op.tof c b a :: Op.tof c b a ::
        Op.cnot a c :: Op.cnot c b :: U0)) s := by
  have c1 := alg_cancel_pair (M0 ++ [Op.cnot a b, Op.cnot a c])
    (Op.cnot a c :: Op.cnot c b :: U0) (Op.tof c b a) (Or.inr ⟨_, _, _, rfl⟩) s
  have c2 := alg_cancel_pair (M0 ++ [Op.cnot a b]) (Op.cnot c b :: U0) (Op.cnot a c)
    (Or.inl ⟨_, _, rfl⟩) s
  simp only [List.append_assoc, List.cons_append, List.nil_append] at c1 c2
  exact c2.symm.trans c1.symm

/-- `addNoCarry` acts as `majHalf ++ umaHalf`; no `Nodup` and no length hypothesis on `B`. -/
theorem alg_noCarry_gen (A B : List ℕ) (cin : ℕ) (s : ℕ → Bool) (hm : 0 < A.length) :
    run (opsGate (addNoCarry A B cin)) s =
      run (opsGate (majHalf A B cin ++ umaHalf A B cin)) s := by
  obtain ⟨k, hk⟩ : ∃ k, A.length = k + 1 := ⟨A.length - 1, by omega⟩
  have hk' : A.length - 1 = k := by omega
  unfold addNoCarry
  simp only [hk']
  rw [alg_majHalf_succ A B cin k hk, alg_umaHalf_succ A B cin k hk]
  have := alg_mid (majHalf (A.take k) (B.take k) cin) (umaHalf (A.take k) (B.take k) cin)
    (qAt A k) (qAt B k) (carryWire A cin k) s
  simpa using this

theorem alg_addNoCarry_ops0 (A B : List ℕ) (cin : ℕ) : AlgOps0 (addNoCarry A B cin) := by
  unfold addNoCarry
  simp only [alg_ops0_append]
  refine ⟨⟨alg_majHalf_ops0 _ _ _, ?_⟩, alg_umaHalf_ops0 _ _ _⟩
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inl ⟨_, _, rfl⟩

/-- Bit-preserving op lists. -/
def AlgFix (l : List Op) : Prop := ∀ s, (run (opsGate l) s).1 = s

theorem alg_fix_nil : AlgFix [] := fun s => by simp [alg_run_nil]

theorem alg_fix_append {l1 l2 : List Op} (h1 : AlgFix l1) (h2 : AlgFix l2) :
    AlgFix (l1 ++ l2) := fun s => by
  rw [alg_run_append, h1, h2]

theorem alg_fix_flatMap {α : Type} (xs : List α) (f : α → List Op) (h : ∀ x, AlgFix (f x)) :
    AlgFix (xs.flatMap f) := by
  induction xs with
  | nil => simpa using alg_fix_nil
  | cons x xs ih => simpa using alg_fix_append (h x) ih

/-- Lists of `tap` / `ctap` ops only. -/
def AlgDiag (l : List Op) : Prop :=
  ∀ o ∈ l, (∃ θ a b, o = Op.tap θ a b) ∨ (∃ θ c a b, o = Op.ctap θ c a b)

theorem alg_diag_fix {l : List Op} (h : AlgDiag l) : AlgFix l := by
  intro s
  induction l generalizing s with
  | nil => simp [alg_run_nil]
  | cons o l ih =>
    have ho := h o (by simp)
    have h' : AlgDiag l := fun o' ho' => h o' (by simp [ho'])
    have : (run o.gate s).1 = s := by
      rcases ho with ⟨θ, a, b, rfl⟩ | ⟨θ, c, a, b, rfl⟩
      · simp [Op.gate, run]
      · simp [Op.gate, run]
    rw [alg_run_cons, this, ih h']

theorem alg_tapBlock_diag (ctrl : Option ℕ) (b : ℕ) (lst : List (ℕ × Angle)) :
    AlgDiag (tapBlock ctrl b lst) := by
  intro o ho
  cases ctrl with
  | none =>
    simp only [tapBlock, List.mem_map] at ho
    obtain ⟨x, _, rfl⟩ := ho
    exact Or.inl ⟨_, _, _, rfl⟩
  | some c =>
    simp only [tapBlock, List.mem_map] at ho
    obtain ⟨x, _, rfl⟩ := ho
    exact Or.inr ⟨_, _, _, _, rfl⟩

theorem alg_tapsAgainst_fix (ctrl : Option ℕ) (a : Angle) (P : List (ℕ × ℤ)) (b : ℕ) (γ : ℤ) :
    AlgFix (tapsAgainst ctrl a P b γ) :=
  alg_diag_fix (alg_tapBlock_diag _ _ _)

/-- The departure ops of one adder (the body of `departWith id`). -/
def algDep (cin : ℕ) (T : ℕ → ℤ → List Op) (ad : Adder) : List Op :=
  if 0 < ad.s then
    (majHalf ad.A ad.B cin).map id ++ T (qAt ad.A (ad.A.length - 1)) ad.kappa ++
      (umaHalf ad.A ad.B cin).map id
  else
    (umaHalf ad.A ad.B cin).reverse.map id ++ T (qAt ad.A (ad.A.length - 1)) ad.kappa ++
      (majHalf ad.A ad.B cin).reverse.map id

/-- The return ops of one adder (the body of `retOps`). -/
def algRet (cin : ℕ) (ad : Adder) : List Op :=
  if 0 < ad.s then (addNoCarry ad.A ad.B cin).reverse else addNoCarry ad.A ad.B cin

theorem alg_departWith_eq (sp : SidePlan) (T : ℕ → ℤ → List Op) :
    departWith id sp T = (sp.static.flatMap fun e => T e.1 e.2) ++
      sp.adders.flatMap (algDep sp.cin T) := rfl

theorem alg_retOps_eq (sp : SidePlan) :
    retOps sp = sp.adders.reverse.flatMap (algRet sp.cin) := rfl

/-- Per-adder bit cancellation: the departure followed by the return restores the bits and adds
only the departure's phase. Only `0 < |A|` is needed. -/
theorem alg_ad_cancel (cin : ℕ) (T : ℕ → ℤ → List Op) (hT : ∀ b γ, AlgFix (T b γ)) (ad : Adder)
    (hm : 0 < ad.A.length) (s : ℕ → Bool) :
    run (opsGate (algDep cin T ad ++ algRet cin ad)) s = (s, (run (opsGate (algDep cin T ad)) s).2) := by
  have hg := alg_addNoCarry_ops0 ad.A ad.B cin
  have hM := alg_majHalf_ops0 ad.A ad.B cin
  have hU := alg_umaHalf_ops0 ad.A ad.B cin
  unfold algDep algRet
  by_cases hs : 0 < ad.s
  · simp only [hs, ite_true, List.map_id]
    rw [alg_run_append, alg_sandwich_gen _ _ _ hM hU (hT _ _)]
    have hz := alg_ops0_phase (alg_ops0_reverse hg)
    simp only [hz, add_zero]
    rw [← alg_noCarry_gen _ _ _ _ hm]
    have := alg_self_rev hg s
    rw [alg_run_append] at this
    rw [Prod.ext_iff] at this ⊢
    refine ⟨this.1, ?_⟩
    simp
  · simp only [hs, ite_false, List.map_id]
    have hM' := alg_ops0_reverse hM
    have hU' := alg_ops0_reverse hU
    rw [alg_run_append, alg_sandwich_gen _ _ _ hU' hM' (hT _ _)]
    have hz := alg_ops0_phase hg
    simp only [hz, add_zero]
    have e : (umaHalf ad.A ad.B cin).reverse ++ (majHalf ad.A ad.B cin).reverse =
        (majHalf ad.A ad.B cin ++ umaHalf ad.A ad.B cin).reverse := by simp
    rw [e, alg_noCarry_gen _ _ _ _ hm]
    have := alg_rev_self (alg_ops0_append.mpr ⟨hM, hU⟩) s
    rw [alg_run_append] at this
    rw [Prod.ext_iff] at this ⊢
    refine ⟨this.1, ?_⟩
    simp

/-- The adders list: departures followed by the returns in reverse order. -/
theorem alg_adders (cin : ℕ) (T : ℕ → ℤ → List Op) (hT : ∀ b γ, AlgFix (T b γ))
    (ads : List Adder) (h : ∀ ad ∈ ads, 0 < ad.A.length) (s : ℕ → Bool) :
    run (opsGate (ads.flatMap (algDep cin T) ++ ads.reverse.flatMap (algRet cin))) s =
      (s, (run (opsGate (ads.flatMap (algDep cin T))) s).2) := by
  induction ads generalizing s with
  | nil => simp [alg_run_nil]
  | cons ad ads ih =>
    have h1 : 0 < ad.A.length := h ad (by simp)
    have h2 : ∀ ad' ∈ ads, 0 < ad'.A.length := fun ad' hh => h ad' (by simp [hh])
    have e : (ad :: ads).flatMap (algDep cin T) ++ (ad :: ads).reverse.flatMap (algRet cin) =
        algDep cin T ad ++ (ads.flatMap (algDep cin T) ++ ads.reverse.flatMap (algRet cin)) ++
          algRet cin ad := by
      simp [List.flatMap_append]
    have e' : (ad :: ads).flatMap (algDep cin T) =
        algDep cin T ad ++ ads.flatMap (algDep cin T) := by simp
    have hc := alg_ad_cancel cin T hT ad h1 s
    rw [e, e', alg_run_append, alg_run_append, ih h2, alg_run_append (algDep cin T ad)]
    rw [alg_run_append] at hc
    obtain ⟨hc1, hc2⟩ := Prod.mk.inj hc
    have hr : (run (opsGate (algRet cin ad)) (run (opsGate (algDep cin T ad)) s).1).2 = 0 := by
      linarith
    dsimp only
    rw [hc1, hr]
    simp

theorem alg_sideStep_adders (L : List Reg) (f : List Bool) (R : Reg) (md : ℕ)
    (acc : List (ℕ × ℤ) × List Adder × ℤ) (t : Term)
    (h : ∀ ad ∈ acc.2.1, 0 < ad.A.length) :
    ∀ ad ∈ (sideStep L f R md acc t).2.1, 0 < ad.A.length := by
  intro ad had
  unfold sideStep at had
  by_cases h1 : 1 ≤ min (md - t.h) (L.getD t.j Reg.empty).width
  · simp only [h1, ite_true] at had
    simp only [List.mem_append, List.mem_singleton] at had
    rcases had with had | rfl
    · exact h ad had
    · simp only [List.length_take, Reg.width] at h1 ⊢
      omega
  · simp only [h1, ite_false] at had
    exact h ad had

theorem alg_foldl_adders (L : List Reg) (f : List Bool) (R : Reg) (md : ℕ) (ts : List Term)
    (acc : List (ℕ × ℤ) × List Adder × ℤ) (h : ∀ ad ∈ acc.2.1, 0 < ad.A.length) :
    ∀ ad ∈ (ts.foldl (sideStep L f R md) acc).2.1, 0 < ad.A.length := by
  induction ts generalizing acc with
  | nil => simpa using h
  | cons t ts ih =>
    rw [List.foldl_cons]
    exact ih _ (alg_sideStep_adders L f R md acc t h)

/-- Every adder of a side plan has a nonempty `A`. -/
theorem alg_sidePlan_adders_pos (L : List Reg) (f : List Bool) (rp : RowPlan) :
    ∀ ad ∈ (sidePlan L f rp).adders, 0 < ad.A.length := by
  unfold sidePlan
  exact alg_foldl_adders _ _ _ _ _ _ (by simp)

/-- Reusable: departure followed by return of any side plan whose adders have `0 < |A|` and whose
bit-callback preserves bits. -/
theorem alg_depart_ret (sp : SidePlan) (T : ℕ → ℤ → List Op) (hT : ∀ b γ, AlgFix (T b γ))
    (hA : ∀ ad ∈ sp.adders, 0 < ad.A.length) (s : ℕ → Bool) :
    run (opsGate (departWith id sp T ++ retOps sp)) s =
      (s, (run (opsGate (departWith id sp T)) s).2) := by
  have hst : AlgFix (sp.static.flatMap fun e => T e.1 e.2) :=
    alg_fix_flatMap _ _ (fun e => hT e.1 e.2)
  rw [alg_departWith_eq, alg_retOps_eq, List.append_assoc,
    alg_run_append (sp.static.flatMap fun e => T e.1 e.2)
      (sp.adders.flatMap (algDep sp.cin T) ++ sp.adders.reverse.flatMap (algRet sp.cin)),
    alg_run_append (sp.static.flatMap fun e => T e.1 e.2) (sp.adders.flatMap (algDep sp.cin T)),
    hst, alg_adders _ _ hT _ hA]

theorem sideRet (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (_hrp : planRow r f = some rp) (_hlen : L.length = r.length)
    (_hnd : (L.flatMap Reg.qubits).Nodup) (_hw : ∀ R ∈ L, 0 < R.width)
    (P : List (ℕ × ℤ)) (_hP : ∀ pw ∈ P, pw.1 ∉ L.flatMap Reg.qubits) (a : Angle)
    (ctrl : Option ℕ) (_hc : ∀ c, ctrl = some c → c ∉ L.flatMap Reg.qubits) (s : ℕ → Bool) :
    let sp := sidePlan L f rp
    run (opsGate (departWith id sp (tapsAgainst ctrl a P) ++ retOps sp)) s =
      (s, (run (opsGate (departWith id sp (tapsAgainst ctrl a P))) s).2) :=
  alg_depart_ret _ _ (fun b γ => alg_tapsAgainst_fix ctrl a P b γ)
    (alg_sidePlan_adders_pos L f rp) s

theorem noCarry_eq (A B : List ℕ) (cin : ℕ) (s : ℕ → Bool)
    (_hlen : A.length = B.length) (hm : 0 < A.length) (_hnd : (cin :: (A ++ B)).Nodup) :
    run (opsGate (addNoCarry A B cin)) s =
      run (opsGate (majHalf A B cin ++ umaHalf A B cin)) s :=
  alg_noCarry_gen A B cin s hm

/-! ## New part: N13-N17 (tap phases, slice delta, adder step, adders fold, side/cside) -/

/-- The control factor `[c]_s` (or `1` for an uncontrolled block). -/
def sdCtrl (ctrl : Option ℕ) (s : ℕ → Bool) : ℚ :=
  match ctrl with
  | none => 1
  | some c => if s c then 1 else 0

theorem sd_sval_bit (q : ℕ) (s : ℕ → Bool) : sval (bitReg q) s = if s q then -1 else 0 := by
  simp [sval, bitReg, ExtReg.ofReg, Reg.singleton, ExtReg.width, regSize, Reg.width, svalAux,
    bitWeight]

theorem sd_tap (θ : Angle) (a b : ℕ) (s : ℕ → Bool) :
    run (Op.tap θ a b).gate s = (s, θ * (if s a then 1 else 0) * (if s b then 1 else 0)) := by
  simp only [Op.gate, run, sd_sval_bit]
  by_cases ha : s a <;> by_cases hb : s b <;> simp [ha, hb]

theorem sd_ctap (θ : Angle) (c a b : ℕ) (s : ℕ → Bool) :
    run (Op.ctap θ c a b).gate s =
      (s, (if s c then 1 else 0) * (θ * (if s a then 1 else 0) * (if s b then 1 else 0))) := by
  simp only [Op.gate, run, sd_sval_bit]
  by_cases hc : s c <;> by_cases ha : s a <;> by_cases hb : s b <;> simp [hc, ha, hb]

theorem sd_tapBlock_phase (ctrl : Option ℕ) (b : ℕ) (lst : List (ℕ × Angle)) (s : ℕ → Bool) :
    (run (opsGate (tapBlock ctrl b lst)) s).2 =
      sdCtrl ctrl s * (if s b then 1 else 0) *
        (lst.map fun pθ => pθ.2 * (if s pθ.1 then 1 else 0)).sum := by
  induction lst with
  | nil => cases ctrl <;> simp [tapBlock, opsGate, run]
  | cons x lst ih =>
    cases ctrl with
    | none =>
      simp only [tapBlock] at ih ⊢
      rw [List.map_cons, alg_run_cons, sd_tap]
      simp only [List.map_cons, List.sum_cons, sdCtrl]
      rw [ih]
      simp only [sdCtrl]
      ring
    | some c =>
      simp only [tapBlock] at ih ⊢
      rw [List.map_cons, alg_run_cons, sd_ctap]
      simp only [List.map_cons, List.sum_cons, sdCtrl]
      rw [ih]
      simp only [sdCtrl]
      ring

theorem sd_cast_sum (a γ : ℚ) (s : ℕ → Bool) (P : List (ℕ × ℤ)) :
    (P.map fun pw => (a * γ * (pw.2 : ℚ)) * (if s pw.1 then 1 else 0)).sum =
      a * γ * ((Lam P s : ℤ) : ℚ) := by
  induction P with
  | nil => simp [Lam]
  | cons x P ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold Lam
    simp only [List.map_cons, List.sum_cons]
    by_cases h : s x.1 <;> simp [h] <;> ring

theorem sd_taps_phase (ctrl : Option ℕ) (a : Angle) (P : List (ℕ × ℤ)) (b : ℕ) (γ : ℤ)
    (s : ℕ → Bool) :
    (run (opsGate (tapsAgainst ctrl a P b γ)) s).2 =
      sdCtrl ctrl s * (if s b then 1 else 0) * (a * (γ : ℚ) * ((Lam P s : ℤ) : ℚ)) := by
  unfold tapsAgainst
  rw [sd_tapBlock_phase, List.map_map]
  have := sd_cast_sum a (γ : ℚ) s P
  simp only [Function.comp_def]
  rw [this]

theorem sd_static_phase (ctrl : Option ℕ) (a : Angle) (P : List (ℕ × ℤ)) (st : List (ℕ × ℤ))
    (s : ℕ → Bool) :
    (run (opsGate (st.flatMap fun e => tapsAgainst ctrl a P e.1 e.2)) s).2 =
      sdCtrl ctrl s * (a * ((Lam P s : ℤ) : ℚ)) * ((Wt s st : ℤ) : ℚ) := by
  induction st with
  | nil => simp [alg_run_nil, Wt]
  | cons e st ih =>
    rw [List.flatMap_cons, alg_run_append, alg_tapsAgainst_fix, ih, sd_taps_phase]
    unfold Wt at *
    simp only [List.map_cons, List.sum_cons]
    by_cases h : s e.1 <;> simp [h] <;> push_cast <;> ring

/-! ### N13 slice delta -/

theorem sd_uvalAux_append (s : ℕ → Bool) (k : ℕ) (l1 l2 : List ℕ) :
    uvalAux s k (l1 ++ l2) = uvalAux s k l1 + uvalAux s (k + l1.length) l2 := by
  induction l1 generalizing k with
  | nil => simp [uvalAux]
  | cons q l1 ih =>
    rw [List.cons_append]
    simp only [uvalAux, ih (k + 1), List.length_cons]
    have : k + 1 + l1.length = k + (l1.length + 1) := by omega
    rw [this]; ring

theorem sd_uvalAux_shift (s : ℕ → Bool) (l : List ℕ) (i k : ℕ) :
    uvalAux s (i + k) l = 2 ^ k * uvalAux s i l := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have : i + (k + 1) = (i + 1) + k := by omega
    rw [this, ih, cc_uval_shift]; ring

theorem sd_uvalAux_shift' (s : ℕ → Bool) (l : List ℕ) (k : ℕ) :
    uvalAux s k l = 2 ^ k * uvalAux s 0 l := by
  simpa using sd_uvalAux_shift s l 0 k

theorem sd_slice (Q : List ℕ) (hQ : Q.Nodup) (h m : ℕ) (hh : h ≤ Q.length) (s s' : ℕ → Bool)
    (hs : ∀ q, q ∉ (Q.drop h).take m → s' q = s q) :
    uvalAux s' 0 Q - uvalAux s 0 Q =
      2 ^ h * (uvalAux s' 0 ((Q.drop h).take m) - uvalAux s 0 ((Q.drop h).take m)) := by
  have hQe : Q = Q.take h ++ (((Q.drop h).take m) ++ ((Q.drop h).drop m)) := by
    rw [List.take_append_drop, List.take_append_drop]
  have hlen : (Q.take h).length = h := by simp; omega
  have hnd := hQ
  rw [hQe, List.nodup_append, List.nodup_append] at hnd
  obtain ⟨_, ⟨_, _, hBY⟩, hXBY⟩ := hnd
  have hX : ∀ q ∈ Q.take h, s' q = s q := by
    intro q hq
    apply hs
    intro hqB
    exact hXBY q hq q (List.mem_append_left _ hqB) rfl
  have hY : ∀ q ∈ (Q.drop h).drop m, s' q = s q := by
    intro q hq
    apply hs
    intro hqB
    exact hBY q hqB q hq rfl
  have e : ∀ z : ℕ → Bool, uvalAux z 0 Q = uvalAux z 0 (Q.take h) +
      (2 ^ h * uvalAux z 0 ((Q.drop h).take m) +
        2 ^ (h + ((Q.drop h).take m).length) * uvalAux z 0 ((Q.drop h).drop m)) := by
    intro z
    conv_lhs => rw [hQe]
    rw [sd_uvalAux_append, sd_uvalAux_append, hlen, zero_add, sd_uvalAux_shift' z _ h,
      sd_uvalAux_shift' z _ (h + ((Q.drop h).take m).length)]
  rw [e s', e s, cc_uval_congr s' s _ 0 hX, cc_uval_congr s' s ((Q.drop h).drop m) 0 hY]
  ring

/-! ### membership helpers -/

theorem sd_getD_mem (L : List Reg) (j : ℕ) (hj : j < L.length) : L.getD j Reg.empty ∈ L := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem _

theorem sd_mem_flat (L : List Reg) (R : Reg) (hR : R ∈ L) (q : ℕ) (hq : q ∈ R.qubits) :
    q ∈ L.flatMap Reg.qubits :=
  List.mem_flatMap.2 ⟨R, hR, hq⟩

theorem sd_lam_congr (P : List (ℕ × ℤ)) (s s' : ℕ → Bool) (h : ∀ pw ∈ P, s pw.1 = s' pw.1) :
    Lam P s = Lam P s' := by
  unfold Lam
  congr 1
  apply List.map_congr_left
  intro pw hpw
  rw [h pw hpw]

theorem sd_mem (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length) (hw : ∀ R ∈ L, 0 < R.width)
    (t : Term) (ht : t ∈ rp.terms) :
    let sp := sidePlan L f rp
    (∀ q ∈ (plAdderOf L sp.R (plMd L rp) t).A, q ∈ L.flatMap Reg.qubits) ∧
    (∀ q ∈ sp.R.qubits, q ∈ L.flatMap Reg.qubits) ∧ sp.cin ∈ L.flatMap Reg.qubits := by
  intro sp
  obtain ⟨hd, _, _, _, hterms, _⟩ := pl_planRow r f rp hrp
  obtain ⟨htj, _, _⟩ := hterms t ht
  have htL : t.j < L.length := by have := ((pl_support_mem r t.j).1 htj).1; omega
  have hDm := pl_dest_mem L r f rp hrp hlen
  have hSm := sd_getD_mem L t.j htL
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    exact sd_mem_flat L _ hSm q (List.mem_of_mem_take hq)
  · intro q hq
    exact sd_mem_flat L _ hDm q (List.mem_of_mem_take hq)
  · apply sd_mem_flat L _ hDm
    have hpos := hw _ hDm
    show lastQ (L.getD rp.d Reg.empty) ∈ _
    unfold lastQ qAt
    have hidx : (L.getD rp.d Reg.empty).width - 1 < (L.getD rp.d Reg.empty).qubits.length := by
      simp only [Reg.width] at hpos ⊢; omega
    rw [List.getD_eq_getElem (L.getD rp.d Reg.empty).qubits 0 hidx]
    exact List.getElem_mem _

/-! ### N14 adder step -/

theorem sd_summary (A B : List ℕ) (cin : ℕ) (s : ℕ → Bool)
    (hlen : A.length = B.length) (hm : 0 < A.length) (hnd : (cin :: (A ++ B)).Nodup)
    (T : List Op)
    (hT : ∀ o ∈ T, (∃ θ a b, o = Op.tap θ a b) ∨ (∃ θ c a b, o = Op.ctap θ c a b))
    (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) (ops : List Op)
    (hops : ops = if 0 < sg then majHalf A B cin ++ T ++ umaHalf A B cin
      else (umaHalf A B cin).reverse ++ T ++ (majHalf A B cin).reverse) :
    ∃ mid : ℕ → Bool,
      (∀ q, q ∉ B → (run (opsGate ops) s).1 q = s q) ∧
      (run (opsGate ops) s).2 = (run (opsGate T) mid).2 ∧
      (∀ q, q ∉ cin :: (A ++ B) → mid q = s q) ∧
      uvalAux (run (opsGate ops) s).1 0 B =
        uvalAux s 0 B + sg * (uvalAux s 0 A + (if s cin then 1 else 0)) -
          sg * 2 ^ A.length * (if mid (qAt A (A.length - 1)) then 1 else 0) := by
  subst hops
  exact ⟨_, cc_adder_summary A B cin s hlen hm hnd T hT sg hsg⟩

theorem sd_step (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (P : List (ℕ × ℤ)) (hP : ∀ pw ∈ P, pw.1 ∉ L.flatMap Reg.qubits) (a : Angle)
    (ctrl : Option ℕ) (hc : ∀ c, ctrl = some c → c ∉ L.flatMap Reg.qubits)
    (s s' : ℕ → Bool) (t : Term) (ht : t ∈ rp.terms) (h1 : 1 ≤ plA L (plMd L rp) t)
    (hInv : ∀ q, q ∉ (sidePlan L f rp).R.qubits → s' q = s q) :
    let sp := sidePlan L f rp
    let ad := plAdderOf L sp.R (plMd L rp) t
    let res := run (opsGate (algDep sp.cin (tapsAgainst ctrl a P) ad)) s'
    (∀ q, q ∉ sp.R.qubits → res.1 q = s q) ∧
    res.2 = sdCtrl ctrl s * (a * ((Lam P s : ℤ) : ℚ)) *
      ((t.s * 2 ^ t.h * (uvalAux s 0 ad.A + (if s sp.cin then 1 else 0)) -
        (uval sp.R res.1 - uval sp.R s') : ℤ) : ℚ) := by
  intro sp ad res
  have hres : res = run (opsGate (algDep sp.cin (tapsAgainst ctrl a P) ad)) s' := rfl
  obtain ⟨hAl, hBl, hnd', hAR, hcinR, hBR, hs, hk⟩ := pl_adder_ok L f r rp hrp hlen hnd t ht h1
  obtain ⟨hAL, hRL, hcinL⟩ := sd_mem L f r rp hrp hlen hw t ht
  obtain ⟨_, _, _, _, hterms, _⟩ := pl_planRow r f rp hrp
  obtain ⟨_, _, hts⟩ := hterms t ht
  have hsg : ad.s = 1 ∨ ad.s = -1 := by rw [hs]; exact hts
  have hAl' : ad.A.length = plA L (plMd L rp) t := hAl
  have hBl' : ad.B.length = plA L (plMd L rp) t := hBl
  have hm : 0 < ad.A.length := by omega
  have hlenAB : ad.A.length = ad.B.length := by omega
  have hdiag : ∀ o ∈ tapsAgainst ctrl a P (qAt ad.A (ad.A.length - 1)) ad.kappa,
      (∃ θ a b, o = Op.tap θ a b) ∨ (∃ θ c a b, o = Op.ctap θ c a b) :=
    fun o ho => alg_tapBlock_diag _ _ _ o ho
  obtain ⟨mid, ha, hb, hcm, hd⟩ := sd_summary ad.A ad.B sp.cin s' hlenAB hm hnd' _ hdiag ad.s hsg
    (algDep sp.cin (tapsAgainst ctrl a P) ad) (by simp only [algDep, List.map_id])
  rw [← hres] at ha hb hd
  have hfar : ∀ q, q ∉ L.flatMap Reg.qubits → mid q = s q := by
    intro q hq
    rw [hcm q, hInv q]
    · exact fun h => hq (hRL q h)
    · simp only [List.mem_cons, List.mem_append, not_or]
      refine ⟨fun h => hq (h ▸ hcinL), fun h => hq (hAL q h), fun h => hq (hRL q (hBR q h))⟩
  have hlam : Lam P mid = Lam P s := sd_lam_congr P mid s (fun pw hpw => hfar _ (hP pw hpw))
  have hsd : sdCtrl ctrl mid = sdCtrl ctrl s := by
    cases ctrl with
    | none => rfl
    | some c => simp only [sdCtrl, hfar c (hc c rfl)]
  have hframe : ∀ q, q ∉ sp.R.qubits → res.1 q = s q := by
    intro q hq
    rw [ha q (fun h => hq (hBR q h))]
    exact hInv q hq
  refine ⟨hframe, ?_⟩
  -- arithmetic
  have hBe : ad.B = ((sp.R.qubits).drop t.h).take (plA L (plMd L rp) t) := rfl
  have hhh : t.h ≤ sp.R.qubits.length := by
    have := hBl
    rw [hBe] at this
    simp only [List.length_take, List.length_drop] at this
    omega
  have hsl := sd_slice sp.R.qubits sp.R.nodup t.h (plA L (plMd L rp) t) hhh s' res.1
    (fun q hq => ha q hq)
  have hA' : uvalAux s' 0 ad.A = uvalAux s 0 ad.A :=
    cc_uval_congr s' s ad.A 0 (fun q hq => hInv q (hAR q hq))
  have hc' : s' sp.cin = s sp.cin := hInv _ hcinR
  rw [hA', hc', hs] at hd
  have hZ : t.s * 2 ^ t.h * (uvalAux s 0 ad.A + (if s sp.cin then 1 else 0)) -
      (uval sp.R res.1 - uval sp.R s') =
      ad.kappa * (if mid (qAt ad.A (ad.A.length - 1)) then 1 else 0) := by
    rw [hk]
    have hsl' : uval sp.R res.1 - uval sp.R s' =
        2 ^ t.h * (uvalAux res.1 0 ad.B - uvalAux s' 0 ad.B) := hsl
    rw [hsl']
    rw [hd, hAl', pow_add]
    ring
  rw [hZ, hb, sd_taps_phase, hsd, hlam]
  by_cases hmt : mid (qAt ad.A (ad.A.length - 1)) = true
  · simp only [hmt, ite_true, mul_one]; push_cast; ring
  · simp only [hmt, ite_false, Bool.false_eq_true]; push_cast; ring

/-! ### N15 adders fold -/

theorem sd_fold (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (P : List (ℕ × ℤ)) (hP : ∀ pw ∈ P, pw.1 ∉ L.flatMap Reg.qubits) (a : Angle)
    (ctrl : Option ℕ) (hc : ∀ c, ctrl = some c → c ∉ L.flatMap Reg.qubits)
    (s : ℕ → Bool) (ts : List Term) (hts : ∀ t ∈ ts, t ∈ rp.terms) :
    ∀ s' : ℕ → Bool, (∀ q, q ∉ (sidePlan L f rp).R.qubits → s' q = s q) →
    let sp := sidePlan L f rp
    let res := run (opsGate ((ts.filterMap (plAdder L sp.R (plMd L rp))).flatMap
      (algDep sp.cin (tapsAgainst ctrl a P)))) s'
    (∀ q, q ∉ sp.R.qubits → res.1 q = s q) ∧
    res.2 = sdCtrl ctrl s * (a * ((Lam P s : ℤ) : ℚ)) *
      (((ts.map fun t => if 1 ≤ plA L (plMd L rp) t then
          t.s * 2 ^ t.h * (uvalAux s 0 (plAdderOf L sp.R (plMd L rp) t).A +
            (if s sp.cin then 1 else 0)) else 0).sum -
        (uval sp.R res.1 - uval sp.R s') : ℤ) : ℚ) := by
  induction ts with
  | nil =>
    intro s' hInv sp res
    have hres : res = (s', 0) := by
      show run (opsGate ([].flatMap (algDep sp.cin (tapsAgainst ctrl a P)))) s' = _
      simp [alg_run_nil]
    rw [hres]
    refine ⟨hInv, ?_⟩
    simp
  | cons t ts ih =>
    intro s' hInv sp res
    have hts' : ∀ t' ∈ ts, t' ∈ rp.terms := fun t' h => hts t' (List.mem_cons_of_mem _ h)
    have htt : t ∈ rp.terms := hts t (List.mem_cons_self)
    by_cases h1 : 1 ≤ plA L (plMd L rp) t
    · have hfm : (t :: ts).filterMap (plAdder L sp.R (plMd L rp)) =
          plAdderOf L sp.R (plMd L rp) t :: ts.filterMap (plAdder L sp.R (plMd L rp)) := by
        rw [List.filterMap_cons]
        simp [plAdder, h1]
      have hres : res = run (opsGate (algDep sp.cin (tapsAgainst ctrl a P)
          (plAdderOf L sp.R (plMd L rp) t) ++
          (ts.filterMap (plAdder L sp.R (plMd L rp))).flatMap
            (algDep sp.cin (tapsAgainst ctrl a P)))) s' := by
        show run (opsGate (((t :: ts).filterMap (plAdder L sp.R (plMd L rp))).flatMap _)) s' = _
        rw [hfm, List.flatMap_cons]
      obtain ⟨hf1, hp1⟩ := sd_step L f r rp hrp hlen hnd hw P hP a ctrl hc s s' t htt h1 hInv
      obtain ⟨hf2, hp2⟩ := ih hts' (run (opsGate (algDep sp.cin (tapsAgainst ctrl a P)
          (plAdderOf L sp.R (plMd L rp) t))) s').1 hf1
      rw [hres, alg_run_append]
      refine ⟨hf2, ?_⟩
      simp only [] at hp1 hp2 ⊢
      rw [hp1, hp2]
      simp only [List.map_cons, List.sum_cons, h1, ite_true]
      push_cast
      ring
    · have hfm : (t :: ts).filterMap (plAdder L sp.R (plMd L rp)) =
          ts.filterMap (plAdder L sp.R (plMd L rp)) := by
        rw [List.filterMap_cons]
        simp [plAdder, h1]
      have hres : res = run (opsGate ((ts.filterMap (plAdder L sp.R (plMd L rp))).flatMap
            (algDep sp.cin (tapsAgainst ctrl a P)))) s' := by
        show run (opsGate (((t :: ts).filterMap (plAdder L sp.R (plMd L rp))).flatMap _)) s' = _
        rw [hfm]
      obtain ⟨hf2, hp2⟩ := ih hts' s' hInv
      rw [hres]
      refine ⟨hf2, ?_⟩
      rw [hp2]
      simp only [List.map_cons, List.sum_cons, h1, ite_false, zero_add]
      rfl

/-! ### N17 -/

theorem side_gen (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (P : List (ℕ × ℤ)) (hP : ∀ pw ∈ P, pw.1 ∉ L.flatMap Reg.qubits) (a : Angle)
    (ctrl : Option ℕ) (hc : ∀ c, ctrl = some c → c ∉ L.flatMap Reg.qubits) (s : ℕ → Bool) :
    let sp := sidePlan L f rp
    let res := run (opsGate (departWith id sp (tapsAgainst ctrl a P))) s
    (∀ q, q ∉ sp.R.qubits → res.1 q = s q) ∧
    res.2 = sdCtrl ctrl s * (a * (Lam P s : ℚ) *
      ((rp.sigma * Lam (lin (.row r L f)) s - uval sp.R res.1 : ℤ) : ℚ)) := by
  intro sp res
  have hres : res = run (opsGate ((sp.static.flatMap fun e => tapsAgainst ctrl a P e.1 e.2) ++
      sp.adders.flatMap (algDep sp.cin (tapsAgainst ctrl a P)))) s := by
    show run (opsGate (departWith id sp _)) s = _
    rw [alg_departWith_eq]
  have hadd : sp.adders = rp.terms.filterMap (plAdder L sp.R (plMd L rp)) :=
    pl_sidePlan_adders L f rp
  rw [hadd] at hres
  have hst : AlgFix (sp.static.flatMap fun e => tapsAgainst ctrl a P e.1 e.2) :=
    alg_fix_flatMap _ _ (fun e => alg_tapsAgainst_fix ctrl a P e.1 e.2)
  obtain ⟨hf, hp⟩ := sd_fold L f r rp hrp hlen hnd hw P hP a ctrl hc s rp.terms (fun t h => h) s
    (fun _ _ => rfl)
  have htot := pl_total L f r rp hrp hlen hw s
  rw [hres, alg_run_append, hst]
  refine ⟨hf, ?_⟩
  rw [sd_static_phase]
  rw [hp]
  have e : Lam (lin (.row r L f)) s = Wt s (lin (.row r L f)) := rfl
  rw [e]
  generalize hS : (rp.terms.map fun t => if 1 ≤ plA L (plMd L rp) t then
          t.s * 2 ^ t.h * (uvalAux s 0 (plAdderOf L sp.R (plMd L rp) t).A +
            (if s sp.cin then 1 else 0)) else 0).sum = S at *
  generalize hW : Wt s sp.static = W at *
  generalize hU : uval sp.R (run (opsGate ((rp.terms.filterMap (plAdder L sp.R (plMd L rp))).flatMap
      (algDep sp.cin (tapsAgainst ctrl a P)))) s).1 = U' at *
  generalize hU0 : uval sp.R s = U0 at *
  have hZ : W + (S - (U' - U0)) = rp.sigma * Wt s (lin (.row r L f)) - U' := by linarith
  have hQ : ((W + (S - (U' - U0)) : ℤ) : ℚ) = ((rp.sigma * Wt s (lin (.row r L f)) - U' : ℤ) : ℚ) := by
    rw [hZ]
  push_cast at hQ ⊢
  linear_combination (sdCtrl ctrl s * (a * ((Lam P s : ℤ) : ℚ))) * hQ

theorem side_id (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (P : List (ℕ × ℤ)) (hP : ∀ pw ∈ P, pw.1 ∉ L.flatMap Reg.qubits) (a : Angle) (s : ℕ → Bool) :
    let sp := sidePlan L f rp
    let res := run (opsGate (departWith id sp (tapsAgainst none a P))) s
    (∀ q, q ∉ sp.R.qubits → res.1 q = s q) ∧
    res.2 = a * (Lam P s : ℚ) *
      ((rp.sigma * Lam (lin (.row r L f)) s - uval sp.R res.1 : ℤ) : ℚ) := by
  have h := side_gen L f r rp hrp hlen hnd hw P hP a none (fun c h => by cases h) s
  simp only [sdCtrl, one_mul] at h
  exact h

theorem cside_id (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (P : List (ℕ × ℤ)) (hP : ∀ pw ∈ P, pw.1 ∉ L.flatMap Reg.qubits) (a : Angle)
    (c : ℕ) (hc : c ∉ L.flatMap Reg.qubits) (s : ℕ → Bool) :
    let sp := sidePlan L f rp
    let res := run (opsGate (departWith id sp (tapsAgainst (some c) a P))) s
    (∀ q, q ∉ sp.R.qubits → res.1 q = s q) ∧
    res.2 = (if s c then 1 else 0) * (a * (Lam P s : ℚ) *
      ((rp.sigma * Lam (lin (.row r L f)) s - uval sp.R res.1 : ℤ) : ℚ)) :=
  side_gen L f r rp hrp hlen hnd hw P hP a (some c)
    (fun c' h => by cases h; exact hc) s


/-- The two registers of lem:nv. -/
def regA : Reg := ⟨[0, 1, 2], by decide⟩
def regB : Reg := ⟨[3, 4, 5], by decide⟩
def L₀ : List Reg := [regA, regB]
def f₀ : List Bool := [false, true]

theorem nv_a :
    ∃ rp : RowPlan, planRow (row 2 (.int (-1))) f₀ = some rp ∧
      (L₀.length = (row 2 (.int (-1))).length ∧
       (L₀.flatMap Reg.qubits).Nodup ∧ (∀ R ∈ L₀, 0 < R.width) ∧
       ∀ P : List (ℕ × ℤ), (∀ pw ∈ P, 6 ≤ pw.1) → ∀ pw ∈ P, pw.1 ∉ L₀.flatMap Reg.qubits) ∧
      ∃ ad ∈ (sidePlan L₀ f₀ rp).adders, ad.s < 0 := by
  have h1 : planRow (row 2 (.int (-1))) f₀ = some ⟨0, 1, [⟨1, 0, -1⟩]⟩ := by rfl
  refine ⟨_, h1, ⟨by decide, by decide, by decide, ?_⟩, ?_⟩
  · intro P hP pw hpw hmem
    have := hP pw hpw
    have h2 : pw.1 ∈ [0,1,2,3,4,5] := by simpa [L₀, regA, regB, Reg.qubits] using hmem
    simp at h2; omega
  · have h3 : (sidePlan L₀ f₀ ⟨0, 1, [⟨1, 0, -1⟩]⟩).adders.map (fun a => (a.A, a.B, a.s, a.kappa)) = [([3,4],[0,1],-1,-4)] := by decide
    generalize (sidePlan L₀ f₀ ⟨0, 1, [⟨1, 0, -1⟩]⟩).adders = l at h3 ⊢
    cases l with
    | nil => simp at h3
    | cons a t => exact ⟨a, by simp, by simp at h3; omega⟩

theorem nv_b :
    ∃ rp : RowPlan, planRow (row 2 (.frac 2)) f₀ = some rp ∧ rp.d = 1 ∧
      (sidePlan L₀ f₀ rp).adders ≠ [] := by
  have h1 : planRow (row 2 (.frac 2)) f₀ = some ⟨1, 1, [⟨0, 1, 1⟩]⟩ := by rfl
  refine ⟨_, h1, rfl, ?_⟩
  have h3 : (sidePlan L₀ f₀ ⟨1, 1, [⟨0, 1, 1⟩]⟩).adders.map (fun a => (a.A, a.B, a.s, a.kappa)) = [([0],[4],1,4)] := by decide
  intro h; rw [h] at h3; simp at h3


end AF
end Shor

/-! ## Reference-name aliases (P-AF2a `_judge/Reference.lean`; `Λ_P` is `Lam`, `[q]_s` is inline) -/

namespace Shor
namespace AF

open Operations

/-- `lem:maj`. -/
theorem majHalf_run (A B : List ℕ) (cin : ℕ) (hlen : A.length = B.length) (hpos : 0 < A.length)
    (hnd : (cin :: (A ++ B)).Nodup) (s : ℕ → Bool) :
    (AF.run (AF.opsGate (AF.majHalf A B cin)) s).2 = 0 ∧
    (∀ q, q ∉ cin :: (A ++ B) → (AF.run (AF.opsGate (AF.majHalf A B cin)) s).1 q = s q) ∧
    (AF.run (AF.opsGate (AF.majHalf A B cin)) s).1 (AF.qAt A (A.length - 1)) =
      decide ((2 : ℤ) ^ A.length ≤ AF.uvalAux s 0 A + AF.uvalAux s 0 B + (if s cin then 1 else 0)) :=
  maj_half A B cin s hlen hpos hnd

/-- `lem:majUma`. -/
theorem majUma_run (A B : List ℕ) (cin : ℕ) (hlen : A.length = B.length) (hpos : 0 < A.length)
    (hnd : (cin :: (A ++ B)).Nodup) (s : ℕ → Bool) :
    (AF.run (AF.opsGate (AF.majHalf A B cin ++ AF.umaHalf A B cin)) s).2 = 0 ∧
    (∀ q, q ∉ B → (AF.run (AF.opsGate (AF.majHalf A B cin ++ AF.umaHalf A B cin)) s).1 q = s q) ∧
    AF.uvalAux (AF.run (AF.opsGate (AF.majHalf A B cin ++ AF.umaHalf A B cin)) s).1 0 B =
      (AF.uvalAux s 0 A + AF.uvalAux s 0 B + (if s cin then 1 else 0)) % 2 ^ A.length :=
  majUma_full A B cin s hlen hpos hnd

/-- `lem:sandwich`. -/
theorem majTapsUma_run (A B : List ℕ) (cin : ℕ) (T : List AF.Op)
    (hT : ∀ s' : ℕ → Bool, (AF.run (AF.opsGate T) s').1 = s') (s : ℕ → Bool) :
    AF.run (AF.opsGate (AF.majHalf A B cin ++ T ++ AF.umaHalf A B cin)) s =
      ((AF.run (AF.opsGate (AF.majHalf A B cin ++ AF.umaHalf A B cin)) s).1,
       (AF.run (AF.opsGate T) (AF.run (AF.opsGate (AF.majHalf A B cin)) s).1).2) :=
  Prod.ext (sandwich_diag A B cin s T hT).1 (sandwich_diag A B cin s T hT).2

/-- `lem:sub`. -/
theorem subHalves_run (A B : List ℕ) (cin : ℕ) (hlen : A.length = B.length) (hpos : 0 < A.length)
    (hnd : (cin :: (A ++ B)).Nodup) (s : ℕ → Bool) :
    (AF.run (AF.opsGate (AF.umaHalf A B cin).reverse) s).1 (AF.qAt A (A.length - 1)) =
      decide (AF.uvalAux s 0 B < AF.uvalAux s 0 A + (if s cin then 1 else 0)) ∧
    (AF.run (AF.opsGate ((AF.umaHalf A B cin).reverse ++ (AF.majHalf A B cin).reverse)) s).2 = 0 ∧
    (∀ q, q ∉ B →
      (AF.run (AF.opsGate ((AF.umaHalf A B cin).reverse ++ (AF.majHalf A B cin).reverse)) s).1 q = s q) ∧
    AF.uvalAux (AF.run (AF.opsGate ((AF.umaHalf A B cin).reverse ++ (AF.majHalf A B cin).reverse)) s).1 0 B =
      (AF.uvalAux s 0 B - AF.uvalAux s 0 A - (if s cin then 1 else 0)) % 2 ^ A.length :=
  ⟨sub_half A B cin s hlen hpos hnd, sub_full A B cin s hlen hpos hnd⟩

/-- `lem:noCarry`. -/
theorem addNoCarry_run (A B : List ℕ) (cin : ℕ) (hlen : A.length = B.length) (hpos : 0 < A.length)
    (hnd : (cin :: (A ++ B)).Nodup) (s : ℕ → Bool) :
    AF.run (AF.opsGate (AF.addNoCarry A B cin)) s =
      AF.run (AF.opsGate (AF.majHalf A B cin ++ AF.umaHalf A B cin)) s :=
  noCarry_eq A B cin s hlen hpos hnd

/-- `thm:side`. -/
theorem depart_run (L : List Reg) (f : List Bool) (r : List ℤ) (rp : AF.RowPlan)
    (hp : AF.planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (P : List (ℕ × ℤ)) (hP : ∀ pw ∈ P, pw.1 ∉ L.flatMap Reg.qubits)
    (a : Angle) (s : ℕ → Bool) :
    (∀ q, q ∉ (AF.sidePlan L f rp).R.qubits →
      (AF.run (AF.opsGate (AF.departWith id (AF.sidePlan L f rp) (AF.tapsAgainst none a P))) s).1 q = s q) ∧
    (AF.run (AF.opsGate (AF.departWith id (AF.sidePlan L f rp) (AF.tapsAgainst none a P))) s).2 =
      a * (Lam P s : ℚ) *
        ((rp.sigma * Lam (AF.lin (.row r L f)) s -
          AF.uval (AF.sidePlan L f rp).R
            (AF.run (AF.opsGate (AF.departWith id (AF.sidePlan L f rp) (AF.tapsAgainst none a P))) s).1 : ℤ) : ℚ) :=
  side_id L f r rp hp hlen hnd hw P hP a s

/-- `thm:cside`. -/
theorem cdepart_run (L : List Reg) (f : List Bool) (r : List ℤ) (rp : AF.RowPlan)
    (hp : AF.planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (P : List (ℕ × ℤ)) (hP : ∀ pw ∈ P, pw.1 ∉ L.flatMap Reg.qubits)
    (c : ℕ) (hc : c ∉ L.flatMap Reg.qubits) (a : Angle) (s : ℕ → Bool) :
    (∀ q, q ∉ (AF.sidePlan L f rp).R.qubits →
      (AF.run (AF.opsGate (AF.departWith id (AF.sidePlan L f rp) (AF.tapsAgainst (some c) a P))) s).1 q = s q) ∧
    (AF.run (AF.opsGate (AF.departWith id (AF.sidePlan L f rp) (AF.tapsAgainst (some c) a P))) s).2 =
      (if s c then 1 else 0) * a * (Lam P s : ℚ) *
        ((rp.sigma * Lam (AF.lin (.row r L f)) s -
          AF.uval (AF.sidePlan L f rp).R
            (AF.run (AF.opsGate (AF.departWith id (AF.sidePlan L f rp) (AF.tapsAgainst (some c) a P))) s).1 : ℤ) : ℚ) := by
  have h := cside_id L f r rp hp hlen hnd hw P hP a c hc s
  refine ⟨h.1, ?_⟩
  rw [h.2]
  ring

/-- `thm:sideRet`. -/
theorem departRet_run (L : List Reg) (f : List Bool) (r : List ℤ) (rp : AF.RowPlan)
    (hp : AF.planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (P : List (ℕ × ℤ)) (hP : ∀ pw ∈ P, pw.1 ∉ L.flatMap Reg.qubits)
    (ctrl : Option ℕ) (hc : ∀ c, ctrl = some c → c ∉ L.flatMap Reg.qubits)
    (a : Angle) (s : ℕ → Bool) :
    AF.run (AF.opsGate (AF.departWith id (AF.sidePlan L f rp) (AF.tapsAgainst ctrl a P) ++
        AF.retOps (AF.sidePlan L f rp))) s =
      (s, (AF.run (AF.opsGate (AF.departWith id (AF.sidePlan L f rp) (AF.tapsAgainst ctrl a P))) s).2) :=
  sideRet L f r rp hp hlen hnd hw P hP a ctrl hc s

/-- `lem:nv` (`L₀ = [[0,1,2],[3,4,5]]`, `f₀ = [false, true]`). -/
theorem depart_nonvacuous :
    (∃ rp, AF.planRow (AF.row 2 (.int (-1))) [false, true] = some rp ∧
      L₀.length = (AF.row 2 (.int (-1))).length ∧ (L₀.flatMap Reg.qubits).Nodup ∧
      (∀ R ∈ L₀, 0 < R.width) ∧
      (AF.sidePlan L₀ [false, true] rp).adders.any (fun ad => decide (ad.s < 0)) = true) ∧
    (∃ rp, AF.planRow (AF.row 2 (.frac 2)) [false, true] = some rp ∧ rp.d = 1 ∧
      (AF.sidePlan L₀ [false, true] rp).adders.isEmpty = false) :=
  ⟨⟨_, rfl, by decide, by decide, by decide, by decide⟩, ⟨_, rfl, rfl, by decide⟩⟩

end AF
end Shor
