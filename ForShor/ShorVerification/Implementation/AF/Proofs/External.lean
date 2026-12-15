import ForShor.ShorVerification.Implementation.Lowerer.AFExternal
import ForShor.ShorVerification.Implementation.AF.Proofs.Node
import ForShor.ShorVerification.Implementation.AF.Proofs.Transport
import ForShor.ShorVerification.Implementation.AF.Proofs.Lowerer
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed
import ForShor.ShorVerification.Submission.Policies.AfPp2048

/-!
# Ancilla-free phase products with an external dirty borrow: proofs (package P-AF8, M5b, A10)

Promoted 2026-12-10 from `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF8/run1` (`lean/Final.lean`; CHECK 7/7 after a
manual check-final re-run, sf-judge re-run 7/7 faithful, reference judge 7/7 faithful). Run declarations verbatim
(`sf_*`), wrapped in `namespace Shor.AFP8`. The last section adds the reference names of
`build_scope/packages/P-AF8/_judge/Reference.lean` in `Shor.AF`.

Results: the external node acts as the signed product for every value of the borrowed wire (`ExtBodyRunStmt`, controlled
twin); the external plans are ready and ket-exact for every borrow choice; footprint inside operands, control and
`freshLent J`; walks with no extra qubit once `J` is live; order finding borrowing the flag, unconditionally.
-/

namespace Shor

namespace AFP8


section SfSide
open AF

/-- N1: the external side plan. -/
theorem sf_n1_sidePlanExt (g : ℕ) (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (_hrp : planRow r f = some rp) (_hlen : L.length = r.length)
    (hD : 0 < (L.getD rp.d Reg.empty).width) (hg : g ∉ (L.getD rp.d Reg.empty).qubits) (s : ℕ → Bool) :
    (sidePlanExt g L f rp).R = L.getD rp.d Reg.empty ∧ (sidePlanExt g L f rp).cin = g ∧
    (sidePlanExt g L f rp).adders =
      rp.terms.filterMap (plAdder L (L.getD rp.d Reg.empty) (L.getD rp.d Reg.empty).width) ∧
    Wt s (sidePlanExt g L f rp).static =
      (rp.terms.map (plSt L f (L.getD rp.d Reg.empty).width s)).sum +
      (if f.getD rp.d false then -((2 : ℤ) ^ (L.getD rp.d Reg.empty).width) *
          (if s (lastQ (L.getD rp.d Reg.empty)) then 1 else 0) else 0) -
      (rp.terms.map (plInj L (L.getD rp.d Reg.empty).width)).sum * (if s g then 1 else 0) := by
  have hlq : lastQ (L.getD rp.d Reg.empty) ∈ (L.getD rp.d Reg.empty).qubits := by
    unfold lastQ qAt
    have hidx : (L.getD rp.d Reg.empty).width - 1 < (L.getD rp.d Reg.empty).qubits.length := by
      simp only [Reg.width] at hD ⊢; omega
    rw [List.getD_eq_getElem (L.getD rp.d Reg.empty).qubits 0 hidx]
    exact List.getElem_mem _
  have hne : g ≠ lastQ (L.getD rp.d Reg.empty) := fun h => hg (h ▸ hlq)
  by_cases hf : f.getD rp.d false = true
  · have hacc := pl_sideFold L f (L.getD rp.d Reg.empty) (L.getD rp.d Reg.empty).width s rp.terms
      ([(g, 0), (lastQ (L.getD rp.d Reg.empty), -((2 : ℤ) ^ (L.getD rp.d Reg.empty).width))], [], 0)
      (by simpa using hne)
    obtain ⟨h1, h2, h3, h4⟩ := hacc
    have h5 := pl_accum s _ g (-((rp.terms.foldl (sideStep L f (L.getD rp.d Reg.empty)
      (L.getD rp.d Reg.empty).width) ([(g, 0), (lastQ (L.getD rp.d Reg.empty),
        -((2 : ℤ) ^ (L.getD rp.d Reg.empty).width))], [], 0)).2.2)) h1
    have hD' : decide (0 < (L.getD rp.d Reg.empty).width) = true := by simpa using hD
    have e : sidePlanExt g L f rp = ⟨accum (rp.terms.foldl (sideStep L f (L.getD rp.d Reg.empty)
      (L.getD rp.d Reg.empty).width) ([(g, 0), (lastQ (L.getD rp.d Reg.empty),
        -((2 : ℤ) ^ (L.getD rp.d Reg.empty).width))], [], 0)).1 g
      (-((rp.terms.foldl (sideStep L f (L.getD rp.d Reg.empty)
      (L.getD rp.d Reg.empty).width) ([(g, 0), (lastQ (L.getD rp.d Reg.empty),
        -((2 : ℤ) ^ (L.getD rp.d Reg.empty).width))], [], 0)).2.2)),
      (rp.terms.foldl (sideStep L f (L.getD rp.d Reg.empty)
      (L.getD rp.d Reg.empty).width) ([(g, 0), (lastQ (L.getD rp.d Reg.empty),
        -((2 : ℤ) ^ (L.getD rp.d Reg.empty).width))], [], 0)).2.1,
      L.getD rp.d Reg.empty, g⟩ := by
      unfold sidePlanExt
      simp only [hf, hD', Bool.and_self, ite_true]
    refine ⟨by rw [e], by rw [e], ?_, ?_⟩
    · rw [e]; simp only []; rw [h3]; simp
    · rw [e]; simp only []
      rw [h5, h2, h4]
      have h0 : Wt s [(g, 0), (lastQ (L.getD rp.d Reg.empty),
          -((2 : ℤ) ^ (L.getD rp.d Reg.empty).width))] =
          -((2 : ℤ) ^ (L.getD rp.d Reg.empty).width) *
            (if s (lastQ (L.getD rp.d Reg.empty)) then 1 else 0) := by
        unfold Wt
        by_cases h : s (lastQ (L.getD rp.d Reg.empty)) = true <;> by_cases h' : s g = true <;>
          simp [h']
      rw [h0, ite_eq_left hf]
      by_cases h' : s g = true <;> simp [h'] <;> ring
  · have hf' : f.getD rp.d false = false := by simpa using hf
    have hacc := pl_sideFold L f (L.getD rp.d Reg.empty) (L.getD rp.d Reg.empty).width s rp.terms
      ([(g, 0)], [], 0) (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := hacc
    have h5 := pl_accum s _ g (-((rp.terms.foldl (sideStep L f (L.getD rp.d Reg.empty)
      (L.getD rp.d Reg.empty).width) ([(g, 0)], [], 0)).2.2)) h1
    have e : sidePlanExt g L f rp = ⟨accum (rp.terms.foldl (sideStep L f (L.getD rp.d Reg.empty)
      (L.getD rp.d Reg.empty).width) ([(g, 0)], [], 0)).1 g
      (-((rp.terms.foldl (sideStep L f (L.getD rp.d Reg.empty)
      (L.getD rp.d Reg.empty).width) ([(g, 0)], [], 0)).2.2)),
      (rp.terms.foldl (sideStep L f (L.getD rp.d Reg.empty)
      (L.getD rp.d Reg.empty).width) ([(g, 0)], [], 0)).2.1,
      L.getD rp.d Reg.empty, g⟩ := by
      unfold sidePlanExt
      simp only [hf', Bool.false_and, Bool.false_eq_true, ite_false]
    refine ⟨by rw [e], by rw [e], ?_, ?_⟩
    · rw [e]; simp only []; rw [h3]; simp
    · rw [e]; simp only []
      rw [h5, h2, h4]
      have h0 : Wt s [(g, (0:ℤ))] = 0 := by
        unfold Wt; by_cases h' : s g = true <;> simp [h']
      rw [h0, ite_eq_right hf]
      by_cases h' : s g = true <;> simp [h']; ring


theorem sf_uval_top (s : ℕ → Bool) (qs : List ℕ) (hw : 0 < qs.length) :
    uvalAux s 0 qs = uvalAux s 0 (qs.take (qs.length - 1)) +
      (2 : ℤ) ^ (qs.length - 1) * (if s (qAt qs (qs.length - 1)) then 1 else 0) := by
  have h1 := pl_uval_take s qs qs.length le_rfl
  rw [List.take_length] at h1
  rw [h1, pl_uval_take s qs _ (by omega)]
  obtain ⟨m, hm⟩ : ∃ m, qs.length = m + 1 := ⟨qs.length - 1, by omega⟩
  have hr : List.range qs.length = List.range m ++ [m] := by rw [hm, List.range_succ]
  have hm1 : qs.length - 1 = m := by omega
  rw [hr, List.map_append, List.sum_append, hm1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  by_cases h : s (qAt qs m) = true <;> simp [h]

theorem sf_val_dest_aux (s : ℕ → Bool) (qs : List ℕ) (sg : Bool) (hw : 0 < qs.length) :
    Wt s (qs.zip (wts qs.length sg)) = uvalAux s 0 qs +
      (if sg then -((2 : ℤ) ^ qs.length) else 0) * (if s (qAt qs (qs.length - 1)) then 1 else 0) := by
  rw [pl_val_split s qs sg hw, sf_uval_top s qs hw]
  have hp : (2 : ℤ) ^ qs.length = 2 * (2 : ℤ) ^ (qs.length - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hp]
  generalize uvalAux s 0 (qs.take (qs.length - 1)) = u
  generalize (2 : ℤ) ^ (qs.length - 1) = M
  by_cases hf : sg = true <;> by_cases ht : s (qAt qs (qs.length - 1)) = true <;> simp [hf, ht]; ring

theorem sf_val_dest_ext (L : List Reg) (f : List Bool) (rp : RowPlan) (s : ℕ → Bool)
    (hd : 0 < (L.getD rp.d Reg.empty).width) :
    plVal L f s rp.d = uval (L.getD rp.d Reg.empty) s +
      (if f.getD rp.d false then -((2 : ℤ) ^ (L.getD rp.d Reg.empty).width) else 0) *
        (if s (lastQ (L.getD rp.d Reg.empty)) then 1 else 0) :=
  sf_val_dest_aux s (L.getD rp.d Reg.empty).qubits (f.getD rp.d false) hd

/-- N2: algebraic core of the external side plan. -/
theorem sf_n2_total_ext (g : ℕ) (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length) (hw : ∀ R ∈ L, 0 < R.width)
    (hg : g ∉ (L.getD rp.d Reg.empty).qubits) (s : ℕ → Bool) :
    Wt s (sidePlanExt g L f rp).static +
      (rp.terms.map fun t =>
        if 1 ≤ plA L (L.getD rp.d Reg.empty).width t then
          t.s * 2 ^ t.h * (uvalAux s 0 (plAdderOf L (L.getD rp.d Reg.empty)
              (L.getD rp.d Reg.empty).width t).A + (if s g then 1 else 0))
        else 0).sum =
      rp.sigma * Wt s (lin (.row r L f)) - uval (L.getD rp.d Reg.empty) s := by
  have hd := hw _ (pl_dest_mem L r f rp hrp hlen)
  obtain ⟨_, _, _, h4⟩ := sf_n1_sidePlanExt g L f r rp hrp hlen hd hg s
  rw [h4, pl_V L f r rp hrp s, sf_val_dest_ext L f rp s hd]
  set b : ℤ := if s g then 1 else 0 with hb
  have hsum := pl_sum_pw rp.terms (plSt L f (L.getD rp.d Reg.empty).width s)
    (fun t => if 1 ≤ plA L (L.getD rp.d Reg.empty).width t then
          t.s * 2 ^ t.h * (uvalAux s 0 (plAdderOf L (L.getD rp.d Reg.empty)
            (L.getD rp.d Reg.empty).width t).A + b)
        else 0) (fun t => t.s * 2 ^ t.h * plVal L f s t.j)
    (fun t => plInj L (L.getD rp.d Reg.empty).width t * b) ?_
  · have hinj : (rp.terms.map fun t => plInj L (L.getD rp.d Reg.empty).width t * b).sum =
        (rp.terms.map (plInj L (L.getD rp.d Reg.empty).width)).sum * b := List.sum_map_mul_right _ _ _
    rw [hsum, hinj]
    split_ifs <;> ring
  · intro t _
    have h := pl_split L f (L.getD rp.d Reg.empty).width s t
    unfold plInj
    by_cases ha : 1 ≤ plA L (L.getD rp.d Reg.empty).width t
    · simp only [ha, ite_true]
      have : (plAdderOf L (L.getD rp.d Reg.empty) (L.getD rp.d Reg.empty).width t).A =
          (L.getD t.j Reg.empty).qubits.take (plA L (L.getD rp.d Reg.empty).width t) := rfl
      rw [this]
      linarith
    · simp only [ha, ite_false]
      have h0 : plA L (L.getD rp.d Reg.empty).width t = 0 := by omega
      rw [h0] at h
      simp only [List.take_zero, uvalAux] at h
      linarith

/-- N3: adder well-formedness for the external side plan. -/
theorem sf_n3_adder_ok (g : ℕ) (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hg : g ∉ L.flatMap Reg.qubits)
    (t : Term) (ht : t ∈ rp.terms)
    (h1 : 1 ≤ plA L (L.getD rp.d Reg.empty).width t) :
    let D := L.getD rp.d Reg.empty
    let ad := plAdderOf L D D.width t
    ad.A.length = plA L D.width t ∧ ad.B.length = plA L D.width t ∧
    (g :: (ad.A ++ ad.B)).Nodup ∧
    (∀ q ∈ ad.A, q ∉ D.qubits) ∧ g ∉ D.qubits ∧ (∀ q ∈ ad.B, q ∈ D.qubits) ∧
    ad.s = t.s ∧ ad.kappa = t.s * 2 ^ (t.h + plA L D.width t) := by
  obtain ⟨hd, _, _, _, hterms, _⟩ := pl_planRow r f rp hrp
  obtain ⟨htj, htd, _⟩ := hterms t ht
  have hdL : rp.d < L.length := by have := ((pl_support_mem r rp.d).1 hd).1; omega
  have htL : t.j < L.length := by have := ((pl_support_mem r t.j).1 htj).1; omega
  have hDe : L.getD rp.d Reg.empty = L[rp.d] := List.getD_eq_getElem _ _ hdL
  have hSe : L.getD t.j Reg.empty = L[t.j] := List.getD_eq_getElem _ _ htL
  have hdis := pl_disj L hnd t.j rp.d htL hdL htd
  have hgD : g ∉ L[rp.d].qubits := fun h => hg (sd_mem_flat L _ (List.getElem_mem _) g h)
  have hgS : g ∉ L[t.j].qubits := fun h => hg (sd_mem_flat L _ (List.getElem_mem _) g h)
  have ha1 : plA L (L.getD rp.d Reg.empty).width t = min (L[rp.d].qubits.length - t.h) L[t.j].qubits.length := by
    simp only [plA, hSe, hDe, Reg.width]
  have hAe : (plAdderOf L (L.getD rp.d Reg.empty) (L.getD rp.d Reg.empty).width t).A =
      L[t.j].qubits.take (plA L (L.getD rp.d Reg.empty).width t) := by
    simp only [plAdderOf, hSe]
  have hBe : (plAdderOf L (L.getD rp.d Reg.empty) (L.getD rp.d Reg.empty).width t).B =
      (L[rp.d].qubits.drop t.h).take (plA L (L.getD rp.d Reg.empty).width t) := by
    simp only [plAdderOf, hDe]
    rfl
  intro D ad
  have hs : ad.s = t.s := rfl
  have hk : ad.kappa = t.s * 2 ^ (t.h + plA L D.width t) := rfl
  have hA : ad.A = L[t.j].qubits.take (plA L D.width t) := hAe
  have hB : ad.B = (L[rp.d].qubits.drop t.h).take (plA L D.width t) := hBe
  have hDq : D.qubits = L[rp.d].qubits := by simp only [D, hDe]
  rw [hDq]
  have hQnd := L[rp.d].nodup
  have hPnd := L[t.j].nodup
  generalize plA L D.width t = a at *
  generalize L[rp.d].qubits = qs at *
  generalize L[t.j].qubits = ps at *
  have hAsub : ∀ q ∈ ps.take a, q ∈ ps := fun q hq => (List.take_sublist _ _).subset hq
  have hBsub : ∀ q ∈ (qs.drop t.h).take a, q ∈ qs := fun q hq =>
    (List.drop_sublist _ _).subset ((List.take_sublist _ _).subset hq)
  refine ⟨?_, ?_, ?_, ?_, hgD, ?_, hs, hk⟩
  · rw [hA]; simp only [List.length_take]; omega
  · rw [hB]; simp only [List.length_take, List.length_drop]; omega
  · rw [hA, hB, List.nodup_cons, List.nodup_append]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hc
      rcases List.mem_append.1 hc with h | h
      · exact hgS (hAsub _ h)
      · exact hgD (hBsub _ h)
    · exact hPnd.sublist (List.take_sublist _ _)
    · exact hQnd.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
    · intro x hx y hy hxy
      subst hxy
      exact hdis _ (hAsub _ hx) (hBsub _ hy)
  · intro q hq hq'
    rw [hA] at hq
    exact hdis _ (hAsub _ hq) hq'
  · intro q hq
    rw [hB] at hq
    exact hBsub _ hq

theorem sf_mem_ext (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (t : Term) (ht : t ∈ rp.terms) :
    (∀ q ∈ (plAdderOf L (L.getD rp.d Reg.empty) (L.getD rp.d Reg.empty).width t).A,
        q ∈ L.flatMap Reg.qubits) ∧
    (∀ q ∈ (L.getD rp.d Reg.empty).qubits, q ∈ L.flatMap Reg.qubits) := by
  obtain ⟨hd, _, _, _, hterms, _⟩ := pl_planRow r f rp hrp
  obtain ⟨htj, _, _⟩ := hterms t ht
  have htL : t.j < L.length := by have := ((pl_support_mem r t.j).1 htj).1; omega
  have hDm := pl_dest_mem L r f rp hrp hlen
  have hSm := sd_getD_mem L t.j htL
  refine ⟨?_, ?_⟩
  · intro q hq
    exact sd_mem_flat L _ hSm q (List.mem_of_mem_take hq)
  · intro q hq
    exact sd_mem_flat L _ hDm q hq

/-- N4: one adder step with a dirty external carry `g`. -/
theorem sf_n4_step_ext (g : ℕ) (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup)
    (P : List (ℕ × ℤ)) (hP : ∀ pw ∈ P, pw.1 ∉ L.flatMap Reg.qubits) (a : Angle)
    (ctrl : Option ℕ) (hc : ∀ c, ctrl = some c → c ∉ L.flatMap Reg.qubits)
    (hg : g ∉ L.flatMap Reg.qubits) (hPg : ∀ pw ∈ P, pw.1 ≠ g)
    (hcg : ∀ c, ctrl = some c → c ≠ g)
    (s s' : ℕ → Bool) (t : Term) (ht : t ∈ rp.terms)
    (h1 : 1 ≤ plA L (L.getD rp.d Reg.empty).width t)
    (hInv : ∀ q, q ∉ (L.getD rp.d Reg.empty).qubits → s' q = s q) :
    let D := L.getD rp.d Reg.empty
    let ad := plAdderOf L D D.width t
    let res := run (opsGate (algDep g (tapsAgainst ctrl a P) ad)) s'
    (∀ q, q ∉ D.qubits → res.1 q = s q) ∧
    res.2 = sdCtrl ctrl s * (a * ((Lam P s : ℤ) : ℚ)) *
      ((t.s * 2 ^ t.h * (uvalAux s 0 ad.A + (if s g then 1 else 0)) -
        (uval D res.1 - uval D s') : ℤ) : ℚ) := by
  intro D ad res
  have hres : res = run (opsGate (algDep g (tapsAgainst ctrl a P) ad)) s' := rfl
  obtain ⟨hAl, hBl, hnd', hAR, hgR, hBR, hs, hk⟩ := sf_n3_adder_ok g L f r rp hrp hlen hnd hg t ht h1
  obtain ⟨hAL, hRL⟩ := sf_mem_ext L f r rp hrp hlen t ht
  obtain ⟨_, _, _, _, hterms, _⟩ := pl_planRow r f rp hrp
  obtain ⟨_, _, hts⟩ := hterms t ht
  have hsg : ad.s = 1 ∨ ad.s = -1 := by rw [hs]; exact hts
  have hAl' : ad.A.length = plA L D.width t := hAl
  have hBl' : ad.B.length = plA L D.width t := hBl
  have h1' : 1 ≤ plA L D.width t := h1
  have hm : 0 < ad.A.length := by omega
  have hlenAB : ad.A.length = ad.B.length := by omega
  have hdiag : ∀ o ∈ tapsAgainst ctrl a P (qAt ad.A (ad.A.length - 1)) ad.kappa,
      (∃ θ a b, o = Op.tap θ a b) ∨ (∃ θ c a b, o = Op.ctap θ c a b) :=
    fun o ho => alg_tapBlock_diag _ _ _ o ho
  obtain ⟨mid, ha, hb, hcm, hd⟩ := sd_summary ad.A ad.B g s' hlenAB hm hnd' _ hdiag ad.s hsg
    (algDep g (tapsAgainst ctrl a P) ad) (by simp only [algDep, List.map_id])
  rw [← hres] at ha hb hd
  have hfar : ∀ q, q ∉ L.flatMap Reg.qubits → q ≠ g → mid q = s q := by
    intro q hq hqg
    rw [hcm q, hInv q]
    · exact fun h => hq (hRL q h)
    · simp only [List.mem_cons, List.mem_append, not_or]
      refine ⟨hqg, fun h => hq (hAL q h), fun h => hq (hRL q (hBR q h))⟩
  have hlam : Lam P mid = Lam P s :=
    sd_lam_congr P mid s (fun pw hpw => hfar _ (hP pw hpw) (hPg pw hpw))
  have hsd : sdCtrl ctrl mid = sdCtrl ctrl s := by
    cases ctrl with
    | none => rfl
    | some c => simp only [sdCtrl, hfar c (hc c rfl) (hcg c rfl)]
  have hframe : ∀ q, q ∉ D.qubits → res.1 q = s q := by
    intro q hq
    rw [ha q (fun h => hq (hBR q h))]
    exact hInv q hq
  refine ⟨hframe, ?_⟩
  have hBe : ad.B = (D.qubits.drop t.h).take (plA L D.width t) := rfl
  have hhh : t.h ≤ D.qubits.length := by
    have := hBl
    rw [hBe] at this
    simp only [List.length_take, List.length_drop] at this
    omega
  have hsl := sd_slice D.qubits D.nodup t.h (plA L D.width t) hhh s' res.1
    (fun q hq => ha q hq)
  have hA' : uvalAux s' 0 ad.A = uvalAux s 0 ad.A :=
    cc_uval_congr s' s ad.A 0 (fun q hq => hInv q (hAR q hq))
  have hc' : s' g = s g := hInv _ hgR
  rw [hA', hc', hs] at hd
  have hZ : t.s * 2 ^ t.h * (uvalAux s 0 ad.A + (if s g then 1 else 0)) -
      (uval D res.1 - uval D s') =
      ad.kappa * (if mid (qAt ad.A (ad.A.length - 1)) then 1 else 0) := by
    rw [hk]
    have hsl' : uval D res.1 - uval D s' =
        2 ^ t.h * (uvalAux res.1 0 ad.B - uvalAux s' 0 ad.B) := hsl
    rw [hsl']
    rw [hd, hAl', pow_add]
    ring
  rw [hZ, hb, sd_taps_phase, hsd, hlam]
  by_cases hmt : mid (qAt ad.A (ad.A.length - 1)) = true
  · simp only [hmt, ite_true, mul_one]; ring
  · simp only [hmt, ite_false, Bool.false_eq_true]; push_cast; ring

/-- N5: the adders fold with a dirty carry. -/
theorem sf_n5_fold_ext (g : ℕ) (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup)
    (P : List (ℕ × ℤ)) (hP : ∀ pw ∈ P, pw.1 ∉ L.flatMap Reg.qubits) (a : Angle)
    (ctrl : Option ℕ) (hc : ∀ c, ctrl = some c → c ∉ L.flatMap Reg.qubits)
    (hg : g ∉ L.flatMap Reg.qubits) (hPg : ∀ pw ∈ P, pw.1 ≠ g)
    (hcg : ∀ c, ctrl = some c → c ≠ g)
    (s : ℕ → Bool) (ts : List Term) (hts : ∀ t ∈ ts, t ∈ rp.terms) :
    ∀ s' : ℕ → Bool, (∀ q, q ∉ (L.getD rp.d Reg.empty).qubits → s' q = s q) →
    let D := L.getD rp.d Reg.empty
    let res := run (opsGate ((ts.filterMap (plAdder L D D.width)).flatMap
      (algDep g (tapsAgainst ctrl a P)))) s'
    (∀ q, q ∉ D.qubits → res.1 q = s q) ∧
    res.2 = sdCtrl ctrl s * (a * ((Lam P s : ℤ) : ℚ)) *
      (((ts.map fun t => if 1 ≤ plA L D.width t then
          t.s * 2 ^ t.h * (uvalAux s 0 (plAdderOf L D D.width t).A +
            (if s g then 1 else 0)) else 0).sum -
        (uval D res.1 - uval D s') : ℤ) : ℚ) := by
  induction ts with
  | nil =>
    intro s' hInv D res
    have hres : res = (s', 0) := by
      show run (opsGate ([].flatMap (algDep g (tapsAgainst ctrl a P)))) s' = _
      simp [alg_run_nil]
    rw [hres]
    refine ⟨hInv, ?_⟩
    simp
  | cons t ts ih =>
    intro s' hInv D res
    have hts' : ∀ t' ∈ ts, t' ∈ rp.terms := fun t' h => hts t' (List.mem_cons_of_mem _ h)
    have htt : t ∈ rp.terms := hts t (List.mem_cons_self)
    by_cases h1 : 1 ≤ plA L D.width t
    · have hfm : (t :: ts).filterMap (plAdder L D D.width) =
          plAdderOf L D D.width t :: ts.filterMap (plAdder L D D.width) := by
        rw [List.filterMap_cons]
        simp [plAdder, h1]
      have hres : res = run (opsGate (algDep g (tapsAgainst ctrl a P)
          (plAdderOf L D D.width t) ++
          (ts.filterMap (plAdder L D D.width)).flatMap
            (algDep g (tapsAgainst ctrl a P)))) s' := by
        show run (opsGate (((t :: ts).filterMap (plAdder L D D.width)).flatMap _)) s' = _
        rw [hfm, List.flatMap_cons]
      obtain ⟨hf1, hp1⟩ := sf_n4_step_ext g L f r rp hrp hlen hnd P hP a ctrl hc hg hPg hcg s s'
        t htt h1 hInv
      obtain ⟨hf2, hp2⟩ := ih hts' (run (opsGate (algDep g (tapsAgainst ctrl a P)
          (plAdderOf L D D.width t))) s').1 hf1
      rw [hres, alg_run_append]
      refine ⟨hf2, ?_⟩
      simp only [] at hp1 hp2 ⊢
      rw [hp1, hp2]
      simp only [List.map_cons, List.sum_cons, h1, ite_true]
      push_cast
      ring
    · have hfm : (t :: ts).filterMap (plAdder L D D.width) =
          ts.filterMap (plAdder L D D.width) := by
        rw [List.filterMap_cons]
        simp [plAdder, h1]
      have hres : res = run (opsGate ((ts.filterMap (plAdder L D D.width)).flatMap
            (algDep g (tapsAgainst ctrl a P)))) s' := by
        show run (opsGate (((t :: ts).filterMap (plAdder L D D.width)).flatMap _)) s' = _
        rw [hfm]
      obtain ⟨hf2, hp2⟩ := ih hts' s' hInv
      rw [hres]
      refine ⟨hf2, ?_⟩
      rw [hp2]
      simp only [List.map_cons, List.sum_cons, h1, ite_false, zero_add]
      rfl

theorem sf_adders_pos_ext (g : ℕ) (L : List Reg) (f : List Bool) (rp : RowPlan)
    (_hD : 0 < (L.getD rp.d Reg.empty).width) :
    ∀ ad ∈ (sidePlanExt g L f rp).adders, 0 < ad.A.length := by
  unfold sidePlanExt
  exact alg_foldl_adders _ _ _ _ _ _ (by simp)

/-- I1 (N6, departure): `side_gen` for the external side plan. -/
theorem sf_side_gen_ext (g : ℕ) (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (P : List (ℕ × ℤ)) (hP : ∀ pw ∈ P, pw.1 ∉ L.flatMap Reg.qubits) (a : Angle)
    (ctrl : Option ℕ) (hc : ∀ c, ctrl = some c → c ∉ L.flatMap Reg.qubits)
    (hg : g ∉ L.flatMap Reg.qubits) (hPg : ∀ pw ∈ P, pw.1 ≠ g)
    (hcg : ∀ c, ctrl = some c → c ≠ g) (s : ℕ → Bool) :
    let sp := sidePlanExt g L f rp
    let res := run (opsGate (departWith id sp (tapsAgainst ctrl a P))) s
    (∀ q, q ∉ sp.R.qubits → res.1 q = s q) ∧
    res.2 = sdCtrl ctrl s * (a * (Lam P s : ℚ) *
      ((rp.sigma * Lam (lin (.row r L f)) s - uval sp.R res.1 : ℤ) : ℚ)) := by
  intro sp res
  have hDm := pl_dest_mem L r f rp hrp hlen
  have hD := hw _ hDm
  have hgD : g ∉ (L.getD rp.d Reg.empty).qubits := fun h => hg (sd_mem_flat L _ hDm g h)
  obtain ⟨hR, hcin, hadd, _⟩ := sf_n1_sidePlanExt g L f r rp hrp hlen hD hgD s
  have hres : res = run (opsGate ((sp.static.flatMap fun e => tapsAgainst ctrl a P e.1 e.2) ++
      sp.adders.flatMap (algDep sp.cin (tapsAgainst ctrl a P)))) s := by
    show run (opsGate (departWith id sp _)) s = _
    rw [alg_departWith_eq]
  rw [hadd, hcin] at hres
  have hst : AlgFix (sp.static.flatMap fun e => tapsAgainst ctrl a P e.1 e.2) :=
    alg_fix_flatMap _ _ (fun e => alg_tapsAgainst_fix ctrl a P e.1 e.2)
  obtain ⟨hf, hp⟩ := sf_n5_fold_ext g L f r rp hrp hlen hnd P hP a ctrl hc hg hPg hcg s rp.terms
    (fun t h => h) s (fun _ _ => rfl)
  have htot := sf_n2_total_ext g L f r rp hrp hlen hw hgD s
  rw [hR]
  rw [hres, alg_run_append, hst]
  refine ⟨hf, ?_⟩
  have hstat : sp.static = (sidePlanExt g L f rp).static := rfl
  rw [sd_static_phase]
  rw [hp]
  have e : Lam (lin (.row r L f)) s = Wt s (lin (.row r L f)) := rfl
  rw [e]
  generalize hS : (rp.terms.map fun t => if 1 ≤ plA L (L.getD rp.d Reg.empty).width t then
          t.s * 2 ^ t.h * (uvalAux s 0 (plAdderOf L (L.getD rp.d Reg.empty)
            (L.getD rp.d Reg.empty).width t).A + (if s g then 1 else 0)) else 0).sum = S at *
  generalize hW : Wt s sp.static = W at *
  generalize hU : uval (L.getD rp.d Reg.empty) (run (opsGate ((rp.terms.filterMap
      (plAdder L (L.getD rp.d Reg.empty) (L.getD rp.d Reg.empty).width)).flatMap
      (algDep g (tapsAgainst ctrl a P)))) s).1 = U' at *
  generalize hU0 : uval (L.getD rp.d Reg.empty) s = U0 at *
  have hZ : W + (S - (U' - U0)) = rp.sigma * Wt s (lin (.row r L f)) - U' := by linarith
  have hQ : ((W + (S - (U' - U0)) : ℤ) : ℚ) = ((rp.sigma * Wt s (lin (.row r L f)) - U' : ℤ) : ℚ) := by
    rw [hZ]
  push_cast at hQ ⊢
  linear_combination (sdCtrl ctrl s * (a * ((Lam P s : ℤ) : ℚ))) * hQ

/-- I2 (N6, departure then return): the return restores the state. -/
theorem sf_departRet_ext (g : ℕ) (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hp : planRow r f = some rp) (hlen : L.length = r.length)
    (_hnd : (L.flatMap Reg.qubits).Nodup) (hw : ∀ R ∈ L, 0 < R.width)
    (P : List (ℕ × ℤ)) (_hP : ∀ pw ∈ P, pw.1 ∉ L.flatMap Reg.qubits)
    (ctrl : Option ℕ) (_hc : ∀ c, ctrl = some c → c ∉ L.flatMap Reg.qubits)
    (_hg : g ∉ L.flatMap Reg.qubits) (_hPg : ∀ pw ∈ P, pw.1 ≠ g)
    (_hcg : ∀ c, ctrl = some c → c ≠ g) (a : Angle) (s : ℕ → Bool) :
    run (opsGate (departWith id (sidePlanExt g L f rp) (tapsAgainst ctrl a P) ++
        retOps (sidePlanExt g L f rp))) s =
      (s, (run (opsGate (departWith id (sidePlanExt g L f rp) (tapsAgainst ctrl a P))) s).2) :=
  alg_depart_ret _ _ (fun b γ => alg_tapsAgainst_fix ctrl a P b γ)
    (sf_adders_pos_ext g L f rp (hw _ (pl_dest_mem L r f rp hp hlen))) s

end SfSide

section SfOps
open AF
open AFP3


/-- Weak node-op invariant: wires in `U`, children inside `xs`, `zs`. -/
def SfOk (xs zs : Reg) (U : List ℕ) (ctrl : Option ℕ) : Op → Prop
  | .cnot c t => c ∈ U ∧ t ∈ U
  | .tof a b t => a ∈ U ∧ b ∈ U ∧ t ∈ U
  | .tap _ a b => a ∈ U ∧ b ∈ U
  | .ctap _ c a b => ctrl = some c ∧ a ∈ U ∧ b ∈ U
  | .child _ _ R S => (∀ q ∈ R.qubits, q ∈ xs.qubits) ∧ (∀ q ∈ S.qubits, q ∈ zs.qubits)
  | .cchild _ c _ R S => ctrl = some c ∧ (∀ q ∈ R.qubits, q ∈ xs.qubits) ∧
      (∀ q ∈ S.qubits, q ∈ zs.qubits)

theorem sf_majHalf_ok (xs zs : Reg) (U : List ℕ) (ctrl : Option ℕ) (A B : List ℕ) (cin : ℕ)
    (hlen : A.length = B.length) (hA : ∀ q ∈ A, q ∈ U)
    (hB : ∀ q ∈ B, q ∈ U) (hc : cin ∈ U) :
    ∀ o ∈ majHalf A B cin, SfOk xs zs U ctrl o := by
  intro o ho
  simp only [majHalf, List.mem_flatMap, List.mem_range] at ho
  obtain ⟨i, hi, ho⟩ := ho
  have hB' : qAt B i ∈ U := hB _ (qAt_mem _ _ (by omega))
  have hA' : qAt A i ∈ U := hA _ (qAt_mem _ _ hi)
  have hC := carryWire_mem A cin i _ hc hA hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> simp only [SfOk] <;> tauto
theorem sf_umaHalf_ok (xs zs : Reg) (U : List ℕ) (ctrl : Option ℕ) (A B : List ℕ) (cin : ℕ)
    (hlen : A.length = B.length) (hA : ∀ q ∈ A, q ∈ U)
    (hB : ∀ q ∈ B, q ∈ U) (hc : cin ∈ U) :
    ∀ o ∈ umaHalf A B cin, SfOk xs zs U ctrl o := by
  intro o ho
  simp only [umaHalf, List.mem_flatMap, List.mem_reverse, List.mem_range] at ho
  obtain ⟨i, hi, ho⟩ := ho
  have hB' : qAt B i ∈ U := hB _ (qAt_mem _ _ (by omega))
  have hA' : qAt A i ∈ U := hA _ (qAt_mem _ _ hi)
  have hC := carryWire_mem A cin i _ hc hA hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> simp only [SfOk] <;> tauto
theorem sf_addNoCarry_ok (xs zs : Reg) (U : List ℕ) (ctrl : Option ℕ) (A B : List ℕ) (cin : ℕ)
    (hlen : A.length = B.length) (hm : 0 < A.length) (hA : ∀ q ∈ A, q ∈ U)
    (hB : ∀ q ∈ B, q ∈ U) (hc : cin ∈ U) :
    ∀ o ∈ addNoCarry A B cin, SfOk xs zs U ctrl o := by
  have hA' : ∀ q ∈ A.take (A.length - 1), q ∈ U := fun q h => hA _ (List.mem_of_mem_take h)
  have hB' : ∀ q ∈ B.take (A.length - 1), q ∈ U := fun q h => hB _ (List.mem_of_mem_take h)
  have hl' : (A.take (A.length - 1)).length = (B.take (A.length - 1)).length := by simp [hlen]
  have hqa : qAt A (A.length - 1) ∈ U := hA _ (qAt_mem _ _ (by omega))
  have hqb : qAt B (A.length - 1) ∈ U := hB _ (qAt_mem _ _ (by omega))
  have hcw := carryWire_mem A cin (A.length - 1) _ hc hA (by omega)
  intro o ho
  simp only [addNoCarry, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with (ho | rfl | rfl) | ho
  · exact sf_majHalf_ok xs zs U ctrl _ _ cin hl' hA' hB' hc o ho
  · exact ⟨hqa, hqb⟩
  · exact ⟨hcw, hqb⟩
  · exact sf_umaHalf_ok xs zs U ctrl _ _ cin hl' hA' hB' hc o ho
theorem sf_tapBlock_ok (xs zs : Reg) (U : List ℕ) (ctrl : Option ℕ) (b : ℕ) (lst : List (ℕ × Angle))
    (hb : b ∈ U) (hl : ∀ p ∈ lst, p.1 ∈ U) :
    ∀ o ∈ tapBlock ctrl b lst, SfOk xs zs U ctrl o := by
  intro o ho
  cases ctrl <;> simp only [tapBlock, List.mem_map] at ho <;> obtain ⟨p, hp, rfl⟩ := ho <;>
    simp only [SfOk, true_and] <;> exact ⟨hb, hl p hp⟩

theorem sf_tapsAgainst_ok (xs zs : Reg) (U : List ℕ) (ctrl : Option ℕ) (a : Angle) (P : List (ℕ × ℤ)) (b : ℕ) (γ : ℤ)
    (hb : b ∈ U) (hP : ∀ pw ∈ P, pw.1 ∈ U) :
    ∀ o ∈ tapsAgainst ctrl a P b γ, SfOk xs zs U ctrl o := by
  refine sf_tapBlock_ok xs zs U ctrl b _ hb ?_
  intro p hp
  obtain ⟨pw, hpw, rfl⟩ := List.mem_map.1 hp
  exact hP pw hpw

theorem sf_departWith_ok (xs zs : Reg) (U : List ℕ) (ctrl : Option ℕ) (sp : SidePlan) (onBit : ℕ → ℤ → List Op)
    (hsp : SideOK (U) sp)
    (hon : ∀ b γ, b ∈ U → ∀ o ∈ onBit b γ, SfOk xs zs U ctrl o) :
    ∀ o ∈ departWith id sp onBit, SfOk xs zs U ctrl o := by
  intro o ho
  unfold departWith at ho
  rcases List.mem_append.1 ho with ho | ho
  · obtain ⟨e, he, ho⟩ := List.mem_flatMap.1 ho
    exact hon _ _ (hsp.static e he) o ho
  · obtain ⟨ad, had, ho⟩ := List.mem_flatMap.1 ho
    obtain ⟨hl, hpos, hA, hB⟩ := hsp.adders ad had
    have hq : qAt ad.A (ad.A.length - 1) ∈ U :=
      hA _ (qAt_mem _ _ (by omega))
    split_ifs at ho with hs
    · simp only [List.mem_append, List.mem_map] at ho
      rcases ho with (⟨o', ho', rfl⟩ | ho) | ⟨o', ho', rfl⟩
      · exact sf_majHalf_ok xs zs U ctrl _ _ _ hl hA hB hsp.cin o' ho'
      · exact hon _ _ hq o ho
      · exact sf_umaHalf_ok xs zs U ctrl _ _ _ hl hA hB hsp.cin o' ho'
    · simp only [List.mem_append, List.mem_map, List.mem_reverse] at ho
      rcases ho with (⟨o', ho', rfl⟩ | ho) | ⟨o', ho', rfl⟩
      · exact sf_umaHalf_ok xs zs U ctrl _ _ _ hl hA hB hsp.cin o' ho'
      · exact hon _ _ hq o ho
      · exact sf_majHalf_ok xs zs U ctrl _ _ _ hl hA hB hsp.cin o' ho'
theorem sf_retOps_ok (xs zs : Reg) (U : List ℕ) (ctrl : Option ℕ) (sp : SidePlan)
    (hsp : SideOK (U) sp) :
    ∀ o ∈ retOps sp, SfOk xs zs U ctrl o := by
  intro o ho
  unfold retOps at ho
  obtain ⟨ad, had, ho⟩ := List.mem_flatMap.1 ho
  rw [List.mem_reverse] at had
  obtain ⟨hl, hpos, hA, hB⟩ := hsp.adders ad had
  have h := sf_addNoCarry_ok xs zs U ctrl ad.A ad.B sp.cin hl hpos hA hB hsp.cin
  split_ifs at ho
  · exact h o (List.mem_reverse.1 ho)
  · exact h o ho

theorem sf_compOps_ok (xs zs : Reg) (U : List ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool)
    (hxU : ∀ q ∈ xs.qubits, q ∈ U) (hzU : ∀ q ∈ zs.qubits, q ∈ U)
    (hX : ∀ q ∈ X.qubits, q ∈ xs.qubits) (hZ : ∀ q ∈ Z.qubits, q ∈ zs.qubits)
    (hXw : 0 < X.width) (hZw : 0 < Z.width) :
    ∀ o ∈ compOps ctrl a X Z sx sz, SfOk xs zs U ctrl o := by
  have hU : ∀ q ∈ X.qubits, q ∈ U := fun q h => hxU q (hX q h)
  have hV : ∀ q ∈ Z.qubits, q ∈ U := fun q h => hzU q (hZ q h)
  have hlx : lastQ X ∈ U := hU _ (qAt_mem _ _ (by simp only [Reg.width] at hXw ⊢; omega))
  have hlz : lastQ Z ∈ U := hV _ (qAt_mem _ _ (by simp only [Reg.width] at hZw ⊢; omega))
  have hqz : ∀ j, j < Z.width → qAt Z.qubits j ∈ U := fun j hj => hV _ (qAt_mem _ _ hj)
  have hqx : ∀ i, i < X.width → qAt X.qubits i ∈ U := fun i hi => hU _ (qAt_mem _ _ hi)
  intro o ho
  unfold compOps at ho
  split_ifs at ho
  · rcases List.mem_append.1 ho with ho | ho
    · refine sf_tapBlock_ok xs zs U ctrl _ _ hlx ?_ o ho
      intro p hp; simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp; exact hqz j (by omega)
    · refine sf_tapBlock_ok xs zs U ctrl _ _ hlz ?_ o ho
      intro p hp; simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp; exact hqx j (by omega)
  · refine sf_tapBlock_ok xs zs U ctrl _ _ hlx ?_ o ho
    intro p hp; simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp; exact hqz j hj
  · refine sf_tapBlock_ok xs zs U ctrl _ _ hlz ?_ o ho
    intro p hp; simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp; exact hqx j hj
  · simp at ho
theorem sf_callChild_ok (xs zs : Reg) (U : List ℕ) (ctrl : Option ℕ) (l : ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool)
    (hxU : ∀ q ∈ xs.qubits, q ∈ U) (hzU : ∀ q ∈ zs.qubits, q ∈ U)
    (hX : ∀ q ∈ X.qubits, q ∈ xs.qubits) (hZ : ∀ q ∈ Z.qubits, q ∈ zs.qubits) :
    ∀ o ∈ callChild l ctrl a X Z sx sz, SfOk xs zs U ctrl o := by
  intro o ho
  unfold callChild at ho
  split_ifs at ho with h
  · simp at ho
  · simp only [not_or] at h
    rcases List.mem_append.1 ho with ho | ho
    · exact sf_compOps_ok xs zs U ctrl a X Z sx sz hxU hzU hX hZ (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2) o ho
    · cases ctrl <;> simp only [List.mem_singleton] at ho <;> subst ho <;> simp only [SfOk, true_and] <;>
        exact ⟨hX, hZ⟩

/-! ## The external side plan is well-formed -/

theorem sf_sidePlanExt_ok (g : ℕ) (U : List ℕ) (L : List Reg) (f : List Bool) (r : List ℤ)
    (rp : RowPlan) (hrp : planRow r f = some rp) (hlen : L.length = r.length)
    (hw : ∀ R ∈ L, 0 < R.width) (hL : ∀ q ∈ L.flatMap Reg.qubits, q ∈ U) (hgU : g ∈ U)
    (hgL : g ∉ L.flatMap Reg.qubits) : SideOK U (sidePlanExt g L f rp) := by
  obtain ⟨hd, _, _, _, hterms, _⟩ := pl_planRow r f rp hrp
  have hDm := pl_dest_mem L r f rp hrp hlen
  have hjL : ∀ t ∈ rp.terms, t.j < L.length := fun t ht => by
    have := ((pl_support_mem r t.j).1 (hterms t ht).1).1; omega
  have hDU : ∀ q ∈ (L.getD rp.d Reg.empty).qubits, q ∈ U := fun q hq =>
    hL q (sd_mem_flat L _ hDm q hq)
  have hlastD : lastQ (L.getD rp.d Reg.empty) ∈ U := by
    have hpos := hw _ hDm
    apply hDU
    unfold lastQ
    apply qAt_mem
    simp only [Reg.width] at hpos ⊢; omega
  have hlastL : lastQ (L.getD rp.d Reg.empty) ∈ L.flatMap Reg.qubits := by
    have hpos := hw _ hDm
    apply sd_mem_flat L _ hDm
    unfold lastQ
    apply qAt_mem
    simp only [Reg.width] at hpos ⊢; omega
  have hne : g ≠ lastQ (L.getD rp.d Reg.empty) := fun h => hgL (h ▸ hlastL)
  have hst0 : ∀ e ∈ (if f.getD rp.d false && decide (0 < (L.getD rp.d Reg.empty).width)
      then [(g, (0 : ℤ)), (lastQ (L.getD rp.d Reg.empty), -((2 : ℤ) ^ (L.getD rp.d Reg.empty).width))]
      else [(g, (0 : ℤ))]), e.1 ∈ U := by
    intro e he
    split_ifs at he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hgU
      · exact hlastD
    · simp only [List.mem_singleton] at he
      subst he; exact hgU
  have hnd0 : ((if f.getD rp.d false && decide (0 < (L.getD rp.d Reg.empty).width)
      then [(g, (0 : ℤ)), (lastQ (L.getD rp.d Reg.empty), -((2 : ℤ) ^ (L.getD rp.d Reg.empty).width))]
      else [(g, (0 : ℤ))]).map Prod.fst).Nodup := by
    split_ifs
    · simpa using hne
    · simp
  have key : ∀ st0 : List (ℕ × ℤ), (∀ e ∈ st0, e.1 ∈ U) → (st0.map Prod.fst).Nodup →
      SideOK U ⟨accum (rp.terms.foldl (sideStep L f (L.getD rp.d Reg.empty)
          (L.getD rp.d Reg.empty).width) (st0, [], 0)).1 g
          (-(rp.terms.foldl (sideStep L f (L.getD rp.d Reg.empty)
          (L.getD rp.d Reg.empty).width) (st0, [], 0)).2.2),
        (rp.terms.foldl (sideStep L f (L.getD rp.d Reg.empty)
          (L.getD rp.d Reg.empty).width) (st0, [], 0)).2.1, L.getD rp.d Reg.empty, g⟩ := by
    intro st0 hk hnd
    refine ⟨hgU, fun q hq => hDU q hq, ?_, ?_⟩
    · intro e he
      have hf := sideFold_keys U L f (L.getD rp.d Reg.empty) (L.getD rp.d Reg.empty).width rp.terms
        hjL hL (st0, [], 0) hk
      exact accum_keys U _ _ _ hgU hf e he
    · intro ad had
      have h3 := (pl_sideFold L f (L.getD rp.d Reg.empty) (L.getD rp.d Reg.empty).width
        (fun _ => true) rp.terms (st0, [], 0) hnd).2.2.1
      simp only [List.nil_append] at h3
      have had' : ad ∈ rp.terms.filterMap (plAdder L (L.getD rp.d Reg.empty)
          (L.getD rp.d Reg.empty).width) := by rw [← h3]; exact had
      obtain ⟨t, ht, hadd⟩ := List.mem_filterMap.1 had'
      unfold plAdder at hadd
      split_ifs at hadd with h1
      cases hadd
      have htL := hjL t ht
      have hSm := sd_getD_mem L t.j htL
      unfold plA at h1
      unfold plAdderOf plA
      simp only [Reg.width, Reg.drop, Reg.take, List.length_take, List.length_drop] at h1 ⊢
      refine ⟨by omega, by omega, fun q hq => hL q (sd_mem_flat L _ hSm q (List.mem_of_mem_take hq)),
        fun q hq => hDU q ?_⟩
      exact List.mem_of_mem_drop (List.mem_of_mem_take hq)
  exact key _ hst0 hnd0


/-! ## evalPPBy / nodeOpsBy -/

def SfSpecOK (S : Reg) : Spec → Prop
  | .reg R _ => ∀ q ∈ R.qubits, q ∈ S.qubits
  | .row r L _ => L.length = r.length ∧ (L.flatMap Reg.qubits).Nodup ∧
      (∀ R ∈ L, 0 < R.width) ∧ (∀ q ∈ L.flatMap Reg.qubits, q ∈ S.qubits)

theorem sf_lin_mem (S : Reg) (sp : Spec) (h : SfSpecOK S sp) : ∀ pw ∈ lin sp, pw.1 ∈ S.qubits := by
  intro pw hpw
  cases sp with
  | reg R sg => exact h _ (lin_facts.2.2.2.1 R sg pw hpw)
  | row r L f => exact h.2.2.2 _ (lin_facts.2.2.2.2 r L f pw hpw)

theorem sf_norm_ok (S : Reg) (sp : Spec) (a : Angle) (h : SfSpecOK S sp) :
    SfSpecOK S (AF.norm sp a).1 := by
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
        exact fun q hq => h.2.2.2 q (List.mem_flatMap.2 ⟨_, hmem, hq⟩)
      · exact h
    · exact h

theorem sf_R_mem (g : ℕ) (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hp : planRow r f = some rp) (hlen : L.length = r.length) :
    ∀ q ∈ (sidePlanExt g L f rp).R.qubits, q ∈ L.flatMap Reg.qubits := by
  intro q hq
  exact sd_mem_flat L _ (pl_dest_mem L r f rp hp hlen) q hq

theorem sf_evalPPzBy_ok (g : ℕ) (xs zs : Reg) (U : List ℕ) (ctrl : Option ℕ) (l : ℕ) (a : Angle)
    (X Z : Spec) (hxU : ∀ q ∈ xs.qubits, q ∈ U) (hzU : ∀ q ∈ zs.qubits, q ∈ U) (hgU : g ∈ U)
    (hgz : g ∉ zs.qubits) (hX : SfSpecOK xs X) (hZ : SfSpecOK zs Z) :
    ∀ o ∈ evalPPzBy (sidePlanExt g) l ctrl a X Z, SfOk xs zs U ctrl o := by
  intro o ho
  cases X with
  | row r L f => simp [evalPPzBy] at ho
  | reg X sx =>
    cases Z with
    | reg Z sz => exact sf_callChild_ok xs zs U ctrl l a X Z sx sz hxU hzU hX hZ o ho
    | row r L f =>
      obtain ⟨hl, hnd, hw, hfl⟩ := hZ
      rcases hp : planRow r f with _ | rp
      · simp [evalPPzBy, hp] at ho
      · simp only [evalPPzBy, hp] at ho
        have hsp := sf_sidePlanExt_ok g U L f r rp hp hl hw (fun q hq => hzU q (hfl q hq)) hgU
          (fun h => hgz (hfl _ h))
        rcases List.mem_append.1 ho with ho | ho
        · rcases List.mem_append.1 ho with ho | ho
          · refine sf_departWith_ok xs zs U ctrl _ _ hsp ?_ o ho
            intro b γ hb
            exact sf_tapsAgainst_ok xs zs U ctrl _ _ b γ hb
              (fun pw hpw => hxU _ (sf_lin_mem xs _ hX pw hpw))
          · exact sf_callChild_ok xs zs U ctrl l _ X (sidePlanExt g L f rp).R sx false hxU hzU hX
              (fun q hq => hfl q (sf_R_mem g L f r rp hp hl q hq)) o ho
        · exact sf_retOps_ok xs zs U ctrl _ hsp o ho

theorem sf_evalPPBy_ok (g : ℕ) (xs zs : Reg) (U : List ℕ) (ctrl : Option ℕ) (l : ℕ) (a : Angle)
    (X Z : Spec) (hxU : ∀ q ∈ xs.qubits, q ∈ U) (hzU : ∀ q ∈ zs.qubits, q ∈ U) (hgU : g ∈ U)
    (hgx : g ∉ xs.qubits) (hgz : g ∉ zs.qubits) (hX : SfSpecOK xs X) (hZ : SfSpecOK zs Z) :
    ∀ o ∈ evalPPBy (sidePlanExt g) l ctrl a X Z, SfOk xs zs U ctrl o := by
  intro o ho
  have hnx := sf_norm_ok xs X a hX
  have hnz := sf_norm_ok zs Z (AF.norm X a).2 hZ
  simp only [evalPPBy] at ho
  generalize (AF.norm Z (AF.norm X a).2) = nz at ho hnz
  generalize (AF.norm X a).1 = nx1 at ho hnx
  cases nx1 with
  | reg X' sx => exact sf_evalPPzBy_ok g xs zs U ctrl l _ _ _ hxU hzU hgU hgz hnx hnz o ho
  | row r L f =>
    obtain ⟨hl, hnd, hw, hfl⟩ := hnx
    rcases hp : planRow r f with _ | rp
    · simp [hp] at ho
    · simp only [hp] at ho
      have hsp := sf_sidePlanExt_ok g U L f r rp hp hl hw (fun q hq => hxU q (hfl q hq)) hgU
        (fun h => hgx (hfl _ h))
      rcases List.mem_append.1 ho with ho | ho
      · rcases List.mem_append.1 ho with ho | ho
        · refine sf_departWith_ok xs zs U ctrl _ _ hsp ?_ o ho
          intro b γ hb
          exact sf_tapsAgainst_ok xs zs U ctrl _ _ b γ hb
            (fun pw hpw => hzU _ (sf_lin_mem zs _ hnz pw hpw))
        · exact sf_evalPPzBy_ok g xs zs U ctrl l _ (.reg (sidePlanExt g L f rp).R false) _ hxU hzU hgU
            hgz (fun q hq => hfl q (sf_R_mem g L f r rp hp hl q hq)) hnz o ho
      · exact sf_retOps_ok xs zs U ctrl _ hsp o ho

theorem sf_nodeOpsBy_ok (g : ℕ) (k W : ℕ) (pts : List Operations.Point) (c : ℕ → ℚ) (ctrl : Option ℕ)
    (phi : Angle) (xs zs : Reg) (U : List ℕ) (hxU : ∀ q ∈ xs.qubits, q ∈ U)
    (hzU : ∀ q ∈ zs.qubits, q ∈ U) (hgU : g ∈ U) (hgx : g ∉ xs.qubits) (hgz : g ∉ zs.qubits)
    (hk : 2 ≤ k) (hW : 1 ≤ W) (hx : k * W ≤ xs.width) (hz : k * W ≤ zs.width) :
    ∀ o ∈ nodeOpsBy (sidePlanExt g) k pts c ctrl phi xs zs W, SfOk xs zs U ctrl o := by
  intro o ho
  unfold nodeOpsBy at ho
  simp only [List.mem_flatMap, List.mem_range] at ho
  obtain ⟨l, hl, ho⟩ := ho
  have hxs := limbs_struct xs k W (by omega) (by omega) hx
  have hzs := limbs_struct zs k W (by omega) (by omega) hz
  have hrow : (row k (pts.getD l (.int 0))).length = k := by simp [row]
  refine sf_evalPPBy_ok g xs zs U ctrl l _ _ _ hxU hzU hgU hgx hgz ?_ ?_ o ho
  · refine ⟨by rw [hrow, hxs.1], hxs.2.2.1, hxs.2.2.2.1, fun q hq => ?_⟩
    rw [hxs.2.1] at hq; exact hq
  · refine ⟨by rw [hrow, hzs.1], hzs.2.2.1, hzs.2.2.2.1, fun q hq => ?_⟩
    rw [hzs.2.1] at hq; exact hq


/-! ## The weak interface lemmas -/

theorem sf_bodyOpsExt_ok (T : ToomCookTable) (g : ℕ) (phi : Angle) (x z : ExtReg)
    (hs : Shaveable T x.width z.width) (hgx : g ∉ x.active.qubits) (hgz : g ∉ z.active.qubits) :
    ∀ o ∈ bodyOpsExt T g phi x z,
      SfOk x.active z.active (x.active.qubits ++ z.active.qubits ++ [g]) none o := by
  obtain ⟨hk, hW, hx, hz⟩ := shaveable_hyp T x z hs
  exact sf_nodeOpsBy_ok g T.k (phaseLimbWidth x z T.k) T.pts (weight T x z) none phi x.active z.active
    _ (fun q hq => by simp [hq]) (fun q hq => by simp [hq]) (by simp) hgx hgz hk hW hx hz

theorem sf_cBodyOpsExt_ok (T : ToomCookTable) (g ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (hs : Shaveable T x.width z.width) (hgx : g ∉ x.active.qubits) (hgz : g ∉ z.active.qubits) :
    ∀ o ∈ cBodyOpsExt T g ctrl phi x z,
      SfOk x.active z.active (x.active.qubits ++ z.active.qubits ++ [g]) (some ctrl) o := by
  obtain ⟨hk, hW, hx, hz⟩ := shaveable_hyp T x z hs
  exact sf_nodeOpsBy_ok g T.k (phaseLimbWidth x z T.k) T.pts (weight T x z) (some ctrl) phi
    x.active z.active _ (fun q hq => by simp [hq]) (fun q hq => by simp [hq]) (by simp) hgx hgz
    hk hW hx hz

theorem sf_inS_of_SfOk (S : Finset ℕ) (xs zs : Reg) (U : List ℕ) (ctrl : Option ℕ)
    (hxs : ∀ q ∈ xs.qubits, q ∈ S) (hzs : ∀ q ∈ zs.qubits, q ∈ S) (hU : ∀ q ∈ U, q ∈ S)
    (hc : ∀ c, ctrl = some c → c ∈ S) (o : Op) (h : SfOk xs zs U ctrl o) : OpInS S o := by
  cases o with
  | cnot c t => exact ⟨hU _ h.1, hU _ h.2⟩
  | tof a b t => exact ⟨hU _ h.1, hU _ h.2.1, hU _ h.2.2⟩
  | tap _ a b => exact ⟨hU _ h.1, hU _ h.2⟩
  | ctap _ c a b => exact ⟨hc c h.1, hU _ h.2.1, hU _ h.2.2⟩
  | child _ _ R Z => exact ⟨fun q hq => hxs q (h.1 q hq), fun q hq => hzs q (h.2 q hq)⟩
  | cchild _ c _ R Z =>
      exact ⟨hc c h.1, fun q hq => hxs q (h.2.1 q hq), fun q hq => hzs q (h.2.2 q hq)⟩

theorem sf_extOps_children (T : ToomCookTable) (β : ExtBorrow) (phi : Angle)
    (x z : ExtReg) (hs : Shaveable T x.width z.width) :
    ∀ l θ X Z, Op.child l θ X Z ∈ extOps T β phi x z →
      (∀ q ∈ X.qubits, q ∈ x.active.qubits) ∧ (∀ q ∈ Z.qubits, q ∈ z.active.qubits) := by
  intro l θ X Z h
  rcases hg : extWire β none x z with _ | g
  · simp only [extOps, hg] at h
    have := body_ok T phi x z hs _ h
    exact ⟨this.1, this.2.1⟩
  · simp only [extOps, hg] at h
    obtain ⟨h1, h2⟩ := extWire_outside hg
    exact sf_bodyOpsExt_ok T g phi x z hs (fun h' => h1 (List.mem_append_left _ h'))
      (fun h' => h2 (List.mem_append_left _ h')) _ h

theorem sf_cextOps_children (T : ToomCookTable) (β : ExtBorrow) (ctrl : ℕ)
    (phi : Angle) (x z : ExtReg) (hs : Shaveable T x.width z.width) :
    ∀ l c θ X Z, Op.cchild l c θ X Z ∈ cExtOps T β ctrl phi x z →
      c = ctrl ∧ (∀ q ∈ X.qubits, q ∈ x.active.qubits) ∧ (∀ q ∈ Z.qubits, q ∈ z.active.qubits) := by
  intro l c θ X Z h
  rcases hg : extWire β (some ctrl) x z with _ | g
  · simp only [cExtOps, hg] at h
    have := cbody_ok T ctrl phi x z hs _ h
    exact ⟨(Option.some.inj this.1).symm, this.2.1, this.2.2.1⟩
  · simp only [cExtOps, hg] at h
    obtain ⟨h1, h2⟩ := extWire_outside hg
    have := sf_cBodyOpsExt_ok T g ctrl phi x z hs (fun h' => h1 (List.mem_append_left _ h'))
      (fun h' => h2 (List.mem_append_left _ h')) _ h
    exact ⟨(Option.some.inj this.1).symm, this.2.1, this.2.2⟩

theorem sf_extOps_inS (T : ToomCookTable) (β : ExtBorrow) (phi : Angle)
    (x z : ExtReg) (hs : Shaveable T x.width z.width)
    (S : Finset ℕ) (hx : ∀ q ∈ x.active.qubits, q ∈ S) (hz : ∀ q ∈ z.active.qubits, q ∈ S)
    (hg : ∀ g, extWire β none x z = some g → g ∈ S) :
    ∀ o ∈ extOps T β phi x z, AFP3.OpInS S o := by
  intro o h
  rcases hg' : extWire β none x z with _ | g
  · simp only [extOps, hg'] at h
    exact opInS_of_opOK S x.active z.active none hx hz (by simp) o (body_ok T phi x z hs o h)
  · simp only [extOps, hg'] at h
    obtain ⟨h1, h2⟩ := extWire_outside hg'
    have hgS := hg g hg'
    exact sf_inS_of_SfOk S x.active z.active _ none hx hz
      (fun q hq => by
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with (hq | hq) | hq
        · exact hx q hq
        · exact hz q hq
        · exact hq ▸ hgS) (by simp) o
      (sf_bodyOpsExt_ok T g phi x z hs (fun h' => h1 (List.mem_append_left _ h'))
        (fun h' => h2 (List.mem_append_left _ h')) o h)

theorem sf_cextOps_inS (T : ToomCookTable) (β : ExtBorrow) (ctrl : ℕ)
    (phi : Angle) (x z : ExtReg) (hs : Shaveable T x.width z.width)
    (S : Finset ℕ) (hctrl : ctrl ∈ S)
    (hx : ∀ q ∈ x.active.qubits, q ∈ S) (hz : ∀ q ∈ z.active.qubits, q ∈ S)
    (hg : ∀ g, extWire β (some ctrl) x z = some g → g ∈ S) :
    ∀ o ∈ cExtOps T β ctrl phi x z, AFP3.OpInS S o := by
  intro o h
  have hc : ∀ c, some ctrl = some c → c ∈ S := fun c hc' => by
    rw [← Option.some.inj hc']; exact hctrl
  rcases hg' : extWire β (some ctrl) x z with _ | g
  · simp only [cExtOps, hg'] at h
    exact opInS_of_opOK S x.active z.active (some ctrl) hx hz hc o (cbody_ok T ctrl phi x z hs o h)
  · simp only [cExtOps, hg'] at h
    obtain ⟨h1, h2⟩ := extWire_outside hg'
    have hgS := hg g hg'
    exact sf_inS_of_SfOk S x.active z.active _ (some ctrl) hx hz
      (fun q hq => by
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with (hq | hq) | hq
        · exact hx q hq
        · exact hz q hq
        · exact hq ▸ hgS) hc o
      (sf_cBodyOpsExt_ok T g ctrl phi x z hs (fun h' => h1 (List.mem_append_left _ h'))
        (fun h' => h2 (List.mem_append_left _ h')) o h)

end SfOps

section SfBody
open AF
/-! ## N7 -/

theorem sf_n6_norm (r : List ℤ) (L : List Reg) (f : List Bool) (a : Angle)
    (hsupp : ∀ j, support r ≠ [j]) : AF.norm (.row r L f) a = (.row r L f, a) := by
  simp only [AF.norm]

theorem sf_n6_evalPP_eq_ext (g : ℕ) (l : ℕ) (ctrl : Option ℕ) (a : Angle) (r : List ℤ)
    (f : List Bool) (Lx Lz : List Reg) (rp : RowPlan) (hp : planRow r f = some rp)
    (hsupp : ∀ j, support r ≠ [j]) :
    evalPPBy (sidePlanExt g) l ctrl a (.row r Lx f) (.row r Lz f) =
      departWith id (sidePlanExt g Lx f rp)
          (tapsAgainst ctrl (a * (rp.sigma : ℚ)) (lin (.row r Lz f))) ++
        (departWith id (sidePlanExt g Lz f rp)
            (tapsAgainst ctrl (a * (rp.sigma : ℚ) * (rp.sigma : ℚ))
              (lin (.reg (sidePlanExt g Lx f rp).R false))) ++
          callChild l ctrl (a * (rp.sigma : ℚ) * (rp.sigma : ℚ))
            (sidePlanExt g Lx f rp).R (sidePlanExt g Lz f rp).R false false ++
          retOps (sidePlanExt g Lz f rp)) ++
        retOps (sidePlanExt g Lx f rp) := by
  simp only [evalPPBy, sf_n6_norm r Lx f a hsupp, sf_n6_norm r Lz f a hsupp, hp, evalPPzBy]

theorem sf_n7_single (spf : List Reg → List Bool → RowPlan → SidePlan) (l : ℕ)
    (ctrl : Option ℕ) (a : Angle) (r : List ℤ) (f : List Bool)
    (Lx Lz : List Reg) (rp : RowPlan) (hp : planRow r f = some rp) (j : ℕ)
    (hj : support r = [j]) :
    evalPPBy spf l ctrl a (.row r Lx f) (.row r Lz f) =
      evalPP l ctrl a (.row r Lx f) (.row r Lz f) := by
  obtain ⟨hd, hsig, habs, -, -⟩ := pl_planRow r f rp hp
  rw [hj] at hd
  have hdj : rp.d = j := by simpa using hd
  rw [hdj] at hsig
  rw [hsig] at habs
  have h1 : evalPPBy spf l ctrl a (.row r Lx f) (.row r Lz f) =
      callChild l ctrl (a * ((r.getD j 0 : ℤ) : ℚ) * ((r.getD j 0 : ℤ) : ℚ))
        (Lx.getD j Reg.empty) (Lz.getD j Reg.empty) (f.getD j false) (f.getD j false) := by
    simp only [evalPPBy, evalPPzBy, AF.norm, hj, habs, ite_true]
  have h2 : evalPP l ctrl a (.row r Lx f) (.row r Lz f) =
      callChild l ctrl (a * ((r.getD j 0 : ℤ) : ℚ) * ((r.getD j 0 : ℤ) : ℚ))
        (Lx.getD j Reg.empty) (Lz.getD j Reg.empty) (f.getD j false) (f.getD j false) := by
    simp only [evalPP, evalPPz, AF.norm, hj, habs, ite_true]
  rw [h1, h2]

theorem sf_point_B_ext (spf : List Reg → List Bool → RowPlan → SidePlan) (l : ℕ)
    (ctrl : Option ℕ) (a : Angle) (r : List ℤ) (f : List Bool)
    (Lx Lz : List Reg) (rp : RowPlan) (hp : planRow r f = some rp) (j : ℕ)
    (hj : support r = [j]) (hLx : Lx.length = r.length) (hLz : Lz.length = r.length)
    (s : ℕ → Bool) :
    run (opsGate (evalPPBy spf l ctrl a (.row r Lx f) (.row r Lz f))) s =
      (s, sdCtrl ctrl s * a * (Lam (lin (.row r Lx f)) s : ℚ) * (Lam (lin (.row r Lz f)) s : ℚ)) := by
  rw [sf_n7_single spf l ctrl a r f Lx Lz rp hp j hj]
  exact point_B l ctrl a r f Lx Lz rp hp j hj hLx hLz s
theorem sf_n6_R_mem (g : ℕ) (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hp : planRow r f = some rp) (hlen : L.length = r.length) :
    ∀ q ∈ (sidePlanExt g L f rp).R.qubits, q ∈ L.flatMap Reg.qubits := by
  intro q hq
  exact sd_mem_flat L _ (pl_dest_mem L r f rp hp hlen) q hq

theorem sf_n6_ctrl (ctrl : Option ℕ) (s s' : ℕ → Bool) (h : ∀ c, ctrl = some c → s' c = s c) :
    sdCtrl ctrl s' = sdCtrl ctrl s := by
  cases ctrl with
  | none => rfl
  | some c => simp only [sdCtrl, h c rfl]

theorem sf_point_A_ext (g : ℕ) (l : ℕ) (ctrl : Option ℕ) (a : Angle) (r : List ℤ) (f : List Bool)
    (Lx Lz : List Reg) (rp : RowPlan) (hp : planRow r f = some rp)
    (hsupp : ∀ j, support r ≠ [j])
    (hLx : Lx.length = r.length) (hLz : Lz.length = r.length)
    (hndx : (Lx.flatMap Reg.qubits).Nodup) (hndz : (Lz.flatMap Reg.qubits).Nodup)
    (hwx : ∀ R ∈ Lx, 0 < R.width) (hwz : ∀ R ∈ Lz, 0 < R.width)
    (hdisj : List.Disjoint (Lx.flatMap Reg.qubits) (Lz.flatMap Reg.qubits))
    (hc : ∀ c, ctrl = some c → c ∉ Lx.flatMap Reg.qubits ∧ c ∉ Lz.flatMap Reg.qubits)
    (hgx : g ∉ Lx.flatMap Reg.qubits) (hgz : g ∉ Lz.flatMap Reg.qubits)
    (hcg : ∀ c, ctrl = some c → c ≠ g) (s : ℕ → Bool) :
    run (opsGate (evalPPBy (sidePlanExt g) l ctrl a (.row r Lx f) (.row r Lz f))) s =
      (s, sdCtrl ctrl s * a * (Lam (lin (.row r Lx f)) s : ℚ) * (Lam (lin (.row r Lz f)) s : ℚ)) := by
  rw [sf_n6_evalPP_eq_ext g l ctrl a r f Lx Lz rp hp hsupp]
  obtain ⟨-, -, -, hsig, -⟩ := pl_planRow r f rp hp
  obtain ⟨hlin_u, -, -, hlin_reg, hlin_row⟩ := lin_facts
  have hRx := sf_n6_R_mem g Lx f r rp hp hLx
  have hRz := sf_n6_R_mem g Lz f r rp hp hLz
  have hPZ : ∀ pw ∈ lin (.row r Lz f), pw.1 ∉ Lx.flatMap Reg.qubits :=
    fun pw h hx => hdisj hx (hlin_row r Lz f pw h)
  have hPX : ∀ pw ∈ lin (.reg (sidePlanExt g Lx f rp).R false), pw.1 ∉ Lz.flatMap Reg.qubits :=
    fun pw h hz => hdisj (hRx _ (hlin_reg _ _ pw h)) hz
  have hPZg : ∀ pw ∈ lin (.row r Lz f), pw.1 ≠ g :=
    fun pw h hg' => hgz (hg' ▸ hlin_row r Lz f pw h)
  have hPXg : ∀ pw ∈ lin (.reg (sidePlanExt g Lx f rp).R false), pw.1 ≠ g :=
    fun pw h hg' => hgx (hg' ▸ hRx _ (hlin_reg _ _ pw h))
  have hcx : ∀ c, ctrl = some c → c ∉ Lx.flatMap Reg.qubits := fun c h => (hc c h).1
  have hcz : ∀ c, ctrl = some c → c ∉ Lz.flatMap Reg.qubits := fun c h => (hc c h).2
  have hDRx : ∀ s, _ := fun s => sf_departRet_ext g Lx f r rp hp hLx hndx hwx _ hPZ ctrl hcx hgx
    hPZg hcg (a * (rp.sigma : ℚ)) s
  have hDRz : ∀ s, _ := fun s => sf_departRet_ext g Lz f r rp hp hLz hndz hwz _ hPX ctrl hcz hgz
    hPXg hcg (a * (rp.sigma : ℚ) * (rp.sigma : ℚ)) s
  have hC := call_child l ctrl (a * (rp.sigma : ℚ) * (rp.sigma : ℚ))
    (sidePlanExt g Lx f rp).R (sidePlanExt g Lz f rp).R false false
  obtain ⟨hzin, hzfix⟩ := sandwich _ _ _ hC.1 hDRz
  obtain ⟨hout, -⟩ := sandwich _ _ _ hzfix hDRx
  rw [hout s, hzin]
  have gx := sf_side_gen_ext g Lx f r rp hp hLx hndx hwx _ hPZ (a * (rp.sigma : ℚ)) ctrl hcx
    hgx hPZg hcg s
  dsimp only at gx
  obtain ⟨hx1, hx2⟩ := gx
  generalize hs1 : (run (opsGate (departWith id (sidePlanExt g Lx f rp)
    (tapsAgainst ctrl (a * (rp.sigma : ℚ)) (lin (.row r Lz f))))) s).1 = s1 at hx1 hx2 ⊢
  have gz := sf_side_gen_ext g Lz f r rp hp hLz hndz hwz _ hPX
    (a * (rp.sigma : ℚ) * (rp.sigma : ℚ)) ctrl hcz hgz hPXg hcg s1
  dsimp only at gz
  obtain ⟨hz1, hz2⟩ := gz
  generalize hs2 : (run (opsGate (departWith id (sidePlanExt g Lz f rp)
    (tapsAgainst ctrl (a * (rp.sigma : ℚ) * (rp.sigma : ℚ))
      (lin (.reg (sidePlanExt g Lx f rp).R false))))) s1).1 = s2 at hz1 hz2 ⊢
  rw [hx2, hz2, hC.2 s2]
  have hs1x : ∀ q, q ∉ Lx.flatMap Reg.qubits → s1 q = s q :=
    fun q hq => hx1 q (fun h => hq (hRx q h))
  have hs2z : ∀ q, q ∉ Lz.flatMap Reg.qubits → s2 q = s1 q :=
    fun q hq => hz1 q (fun h => hq (hRz q h))
  have hc1 : sdCtrl ctrl s1 = sdCtrl ctrl s := sf_n6_ctrl ctrl s s1 (fun c h => hs1x c (hcx c h))
  have hc2 : sdCtrl ctrl s2 = sdCtrl ctrl s := by
    rw [sf_n6_ctrl ctrl s1 s2 (fun c h => hs2z c (hcz c h)), hc1]
  have hLZ : Lam (lin (.row r Lz f)) s1 = Lam (lin (.row r Lz f)) s :=
    sd_lam_congr _ _ _ (fun pw h => hs1x _ (hPZ pw h))
  have hX2 : Lam (lin (.reg (sidePlanExt g Lx f rp).R false)) s2 =
      Lam (lin (.reg (sidePlanExt g Lx f rp).R false)) s1 :=
    sd_lam_congr _ _ _ (fun pw h => hs2z _ (hPX pw h))
  rw [hc1, hc2, hLZ, hX2, hlin_u (sidePlanExt g Lx f rp).R s1, hlin_u (sidePlanExt g Lz f rp).R s2]
  have hsigQ : (rp.sigma : ℚ) * (rp.sigma : ℚ) = 1 := by exact_mod_cast hsig
  refine Prod.ext rfl ?_
  dsimp only
  push_cast
  linear_combination (sdCtrl ctrl s * a * (Lam (lin (.row r Lx f)) s : ℚ) *
      (Lam (lin (.row r Lz f)) s : ℚ) +
    sdCtrl ctrl s * a * (rp.sigma : ℚ) * (uval (sidePlanExt g Lx f rp).R s1 : ℚ) *
      (Lam (lin (.row r Lz f)) s : ℚ)) * hsigQ

theorem sf_n8_point_A_ext (g : ℕ) (l : ℕ) (ctrl : Option ℕ) (a : Angle) (r : List ℤ) (f : List Bool)
    (Lx Lz : List Reg) (rp : RowPlan) (hp : planRow r f = some rp)
    (hsupp : ∀ j, support r ≠ [j])
    (hLx : Lx.length = r.length) (hLz : Lz.length = r.length)
    (hndx : (Lx.flatMap Reg.qubits).Nodup) (hndz : (Lz.flatMap Reg.qubits).Nodup)
    (hwx : ∀ R ∈ Lx, 0 < R.width) (hwz : ∀ R ∈ Lz, 0 < R.width)
    (hdisj : List.Disjoint (Lx.flatMap Reg.qubits) (Lz.flatMap Reg.qubits))
    (hc : ∀ c, ctrl = some c → c ∉ Lx.flatMap Reg.qubits ∧ c ∉ Lz.flatMap Reg.qubits)
    (hgx : g ∉ Lx.flatMap Reg.qubits) (hgz : g ∉ Lz.flatMap Reg.qubits)
    (hcg : ∀ c, ctrl = some c → c ≠ g) (s : ℕ → Bool) :
    run (opsGate (evalPPBy (sidePlanExt g) l ctrl a (.row r Lx f) (.row r Lz f))) s =
      (s, sdCtrl ctrl s * a * (Lam (lin (.row r Lx f)) s : ℚ) * (Lam (lin (.row r Lz f)) s : ℚ)) :=
  sf_point_A_ext g l ctrl a r f Lx Lz rp hp hsupp hLx hLz hndx hndz hwx hwz hdisj hc hgx hgz hcg s

/-! ## N9 -/

theorem sf_point_run_ext (g : ℕ) (k W : ℕ) (hk : 2 ≤ k) (hW : 1 ≤ W) (x z : Reg)
    (hx : k * W ≤ x.width) (hz : k * W ≤ z.width) (hdisj : List.Disjoint x.qubits z.qubits)
    (pt : Operations.Point) (hplan : (planRow (row k pt) (limbFlags k true)).isSome)
    (ctrl : Option ℕ) (hcx : ∀ c, ctrl = some c → c ∉ x.qubits)
    (hcz : ∀ c, ctrl = some c → c ∉ z.qubits)
    (hgx : g ∉ x.qubits) (hgz : g ∉ z.qubits) (hcg : ∀ c, ctrl = some c → c ≠ g)
    (l : ℕ) (α : Angle) (s : ℕ → Bool) :
    run (opsGate (evalPPBy (sidePlanExt g) l ctrl α
        (.row (row k pt) (limbs x k W) (limbFlags k true))
        (.row (row k pt) (limbs z k W) (limbFlags k true)))) s =
      (s, sdCtrl ctrl s * α *
        (Lam (lin (.row (row k pt) (limbs x k W) (limbFlags k true))) s : ℚ) *
        (Lam (lin (.row (row k pt) (limbs z k W) (limbFlags k true))) s : ℚ)) := by
  obtain ⟨rp, hp⟩ := Option.isSome_iff_exists.1 hplan
  obtain ⟨hx1, hx2, hx3, hx4, -⟩ := limbs_struct x k W (by omega) (by omega) hx
  obtain ⟨hz1, hz2, hz3, hz4, -⟩ := limbs_struct z k W (by omega) (by omega) hz
  have hrl : (row k pt).length = k := by simp [row]
  by_cases h : ∃ j, support (row k pt) = [j]
  · obtain ⟨j, hj⟩ := h
    exact sf_point_B_ext (sidePlanExt g) l ctrl α (row k pt) (limbFlags k true) (limbs x k W)
      (limbs z k W) rp hp j hj (by rw [hx1, hrl]) (by rw [hz1, hrl]) s
  · have hsupp : ∀ j, support (row k pt) ≠ [j] := fun j hj => h ⟨j, hj⟩
    refine sf_n8_point_A_ext g l ctrl α (row k pt) (limbFlags k true) (limbs x k W) (limbs z k W)
      rp hp hsupp (by rw [hx1, hrl]) (by rw [hz1, hrl]) hx3 hz3
      hx4 hz4 (by rw [hx2, hz2]; exact hdisj) ?_ (by rw [hx2]; exact hgx) (by rw [hz2]; exact hgz)
      hcg s
    intro c hc
    rw [hx2, hz2]
    exact ⟨hcx c hc, hcz c hc⟩

/-! ## N10 -/

theorem sf_n12_core_ext (T : ToomCookTable) (g : ℕ) (ctrl : Option ℕ) (φ : Angle) (x z : ExtReg)
    (hgood : GoodToomCookPoints T.k T.pts T.hpts) (hsh : Shaveable T x.width z.width)
    (hdisj : ExtReg.ActiveDisjoint x z)
    (hcx : ∀ c, ctrl = some c → c ∉ x.active.qubits)
    (hcz : ∀ c, ctrl = some c → c ∉ z.active.qubits)
    (hgx : g ∉ x.active.qubits) (hgz : g ∉ z.active.qubits)
    (hcg : ∀ c, ctrl = some c → c ≠ g) (s : ℕ → Bool) :
    run (opsGate (nodeOpsExt g T.k T.pts (weight T x z) ctrl φ x.active z.active
        (phaseLimbWidth x z T.k))) s =
      (s, sdCtrl ctrl s * φ * (sval x s : ℚ) * (sval z s : ℚ)) := by
  have hsh' := hsh
  simp only [Shaveable, shaveable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsh'
  obtain ⟨hW0, hplan⟩ := hsh'
  have hW : 1 ≤ phaseLimbWidth x z T.k := hW0
  have hk2 : 2 ≤ T.k := T.hk
  have hkx : T.k * phaseLimbWidth x z T.k ≤ x.active.width := by
    have h1 : phaseLimbWidth x z T.k ≤ x.width / T.k := min_le_left _ _
    have h2 : T.k * (x.width / T.k) ≤ x.width := Nat.mul_div_le _ _
    exact le_trans (Nat.mul_le_mul_left _ h1) h2
  have hkz : T.k * phaseLimbWidth x z T.k ≤ z.active.width := by
    have h1 : phaseLimbWidth x z T.k ≤ z.width / T.k := min_le_right _ _
    have h2 : T.k * (z.width / T.k) ≤ z.width := Nat.mul_div_le _ _
    exact le_trans (Nat.mul_le_mul_left _ h1) h2
  have hdq : List.Disjoint x.active.qubits z.active.qubits := hdisj
  unfold nodeOpsExt nodeOpsBy
  simp only []
  rw [nodeOps_fold (fun l => evalPPBy (sidePlanExt g) l ctrl (φ * weight T x z l)
        (.row (row T.k (T.pts.getD l (.int 0))) (limbs x.active T.k (phaseLimbWidth x z T.k))
          (limbFlags T.k true))
        (.row (row T.k (T.pts.getD l (.int 0))) (limbs z.active T.k (phaseLimbWidth x z T.k))
          (limbFlags T.k true)))
      (fun l s => sdCtrl ctrl s * (φ * weight T x z l) *
        (Lam (lin (.row (row T.k (T.pts.getD l (.int 0)))
          (limbs x.active T.k (phaseLimbWidth x z T.k)) (limbFlags T.k true))) s : ℚ) *
        (Lam (lin (.row (row T.k (T.pts.getD l (.int 0)))
          (limbs z.active T.k (phaseLimbWidth x z T.k)) (limbFlags T.k true))) s : ℚ))
      (List.range T.pts.length)]
  · congr 1
    have ht := tcid T hgood x z hW s
    have hsum : ((List.range T.pts.length).map fun l => sdCtrl ctrl s * (φ * weight T x z l) *
        (Lam (lin (.row (row T.k (T.pts.getD l (.int 0)))
          (limbs x.active T.k (phaseLimbWidth x z T.k)) (limbFlags T.k true))) s : ℚ) *
        (Lam (lin (.row (row T.k (T.pts.getD l (.int 0)))
          (limbs z.active T.k (phaseLimbWidth x z T.k)) (limbFlags T.k true))) s : ℚ)).sum =
        ∑ l ∈ Finset.range T.pts.length, sdCtrl ctrl s * φ * (weight T x z l *
        (Lam (lin (.row (row T.k (T.pts.getD l (.int 0)))
          (limbs x.active T.k (phaseLimbWidth x z T.k)) (limbFlags T.k true))) s : ℚ) *
        (Lam (lin (.row (row T.k (T.pts.getD l (.int 0)))
          (limbs z.active T.k (phaseLimbWidth x z T.k)) (limbFlags T.k true))) s : ℚ)) := by
      rw [Finset.sum_eq_multiset_sum]
      rw [Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
      congr 1
      apply List.map_congr_left
      intro l _
      ring
    rw [hsum, ← Finset.mul_sum, T.hpts, ← ht]
    ring
  · intro l hl s'
    have hl' : l < T.pts.length := List.mem_range.mp hl
    have hpl := hplan (T.pts.getD l (.int 0)) (by
      rw [List.getD_eq_getElem _ _ hl']
      exact List.getElem_mem hl')
    exact sf_point_run_ext g T.k (phaseLimbWidth x z T.k) hk2 hW x.active z.active hkx hkz hdq _ hpl
      ctrl hcx hcz hgx hgz hcg l _ s'

theorem sf_thm_body : AF.ExtBodyRunStmt ∧ AF.ExtCBodyRunStmt := by
  refine ⟨?_, ?_⟩
  · intro T g phi x z hT hxz hsh hgx hgz s
    have h := sf_n12_core_ext T g none phi x z hT.1 hsh (AFP3.activeDisjoint_of_owned x z hxz)
      (by simp) (by simp)
      (fun h => hgx (List.mem_append_left _ h)) (fun h => hgz (List.mem_append_left _ h))
      (by simp) s
    simpa [bodyOpsExt, sdCtrl] using h
  · intro T g ctrl phi x z hT hxz hc hsh hgx hgz hgc s
    have h := sf_n12_core_ext T g (some ctrl) phi x z hT.1 hsh (AFP3.activeDisjoint_of_owned x z hxz)
      (by simpa using fun h' => hc.1 (List.mem_append_left _ h'))
      (by simpa using fun h' => hc.2 (List.mem_append_left _ h'))
      (fun h => hgx (List.mem_append_left _ h)) (fun h => hgz (List.mem_append_left _ h))
      (by simpa using hgc.symm) s
    simp only [cBodyOpsExt]
    rw [h]
    by_cases hs : s ctrl <;> simp [sdCtrl, hs]

end SfBody

section SfReady
open AF
/-! ## Equation lemmas -/

theorem sf_signedPlanExtOf_none (P : ShorLoweringPolicy) (β : ExtBorrow) (phi : Angle)
    (x z : ExtReg) (n : ℕ) (h : P.choose (phaseInputSize x z) = none) :
    signedPlanExtOf P β phi x z n none h = PhaseLoweringPlan.signedBase phi x z := by
  rw [signedPlanExtOf]

theorem sf_signedPlanExtOf_noshave (P : ShorLoweringPolicy) (β : ExtBorrow) (phi : Angle)
    (x z : ExtReg) (n : ℕ) (T : ToomCookTable) (h : P.choose (phaseInputSize x z) = some T)
    (hs : shaveable T x.width z.width = false) :
    signedPlanExtOf P β phi x z n (some T) h = PhaseLoweringPlan.signedBase phi x z := by
  rw [signedPlanExtOf]; simp [hs]

theorem sf_signedPlanExtOf_shave (P : ShorLoweringPolicy) (β : ExtBorrow) (phi : Angle)
    (x z : ExtReg) (n : ℕ) (T : ToomCookTable) (h : P.choose (phaseInputSize x z) = some T)
    (hs : shaveable T x.width z.width = true) :
    signedPlanExtOf P β phi x z n (some T) h =
      PhaseLoweringPlan.signedBy phi x z (opsGate (extOps T β phi x z))
        (opsPlan P n (phaseInputSize x z)
          (fun _l θ X Z _hlt => signedPlanExtOf P β θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
          (fun _l c θ X Z _ => PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (extOps T β phi x z)) := by
  rw [signedPlanExtOf]; simp [hs]

theorem sf_cSignedPlanExtOf_none (P : ShorLoweringPolicy) (β : ExtBorrow) (ctrl : ℕ)
    (phi : Angle) (x z : ExtReg) (n : ℕ) (h : P.choose (phaseInputSize x z) = none) :
    cSignedPlanExtOf P β ctrl phi x z n none h = PhaseLoweringPlan.cSignedBase ctrl phi x z := by
  rw [cSignedPlanExtOf]

theorem sf_cSignedPlanExtOf_noshave (P : ShorLoweringPolicy) (β : ExtBorrow) (ctrl : ℕ)
    (phi : Angle) (x z : ExtReg) (n : ℕ) (T : ToomCookTable)
    (h : P.choose (phaseInputSize x z) = some T)
    (hs : shaveable T x.width z.width = false) :
    cSignedPlanExtOf P β ctrl phi x z n (some T) h = PhaseLoweringPlan.cSignedBase ctrl phi x z := by
  rw [cSignedPlanExtOf]; simp [hs]

theorem sf_cSignedPlanExtOf_shave (P : ShorLoweringPolicy) (β : ExtBorrow) (ctrl : ℕ)
    (phi : Angle) (x z : ExtReg) (n : ℕ) (T : ToomCookTable)
    (h : P.choose (phaseInputSize x z) = some T)
    (hs : shaveable T x.width z.width = true) :
    cSignedPlanExtOf P β ctrl phi x z n (some T) h =
      PhaseLoweringPlan.cSignedBy ctrl phi x z (opsGate (cExtOps T β ctrl phi x z))
        (opsPlan P n (phaseInputSize x z)
          (fun _l θ X Z _ => PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
          (fun _l c θ X Z _hlt => cSignedPlanExtOf P β c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
          (cExtOps T β ctrl phi x z)) := by
  rw [cSignedPlanExtOf]; simp [hs]

/-! ## Runs -/

theorem sf_ext_run (T : ToomCookTable) (β : ExtBorrow) (phi : Angle) (x z : ExtReg)
    (hT : T.Admissible) (hxz : ExtReg.OwnedDisjoint x z) (hs : Shaveable T x.width z.width)
    (s : ℕ → Bool) :
    run (opsGate (extOps T β phi x z)) s = (s, phi * (sval x s : ℚ) * (sval z s : ℚ)) := by
  unfold extOps
  split
  · rename_i g hg
    exact sf_thm_body.1 T g phi x z hT hxz hs (extWire_outside hg).1 (extWire_outside hg).2 s
  · exact AF.body_run T phi x z hT.1 hs (AFP3.activeDisjoint_of_owned x z hxz) s

theorem sf_cext_run (T : ToomCookTable) (β : ExtBorrow) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (hT : T.Admissible) (hxz : ExtReg.OwnedDisjoint x z) (hc : ExtReg.CtrlDisjoint ctrl x z)
    (hs : Shaveable T x.width z.width) (s : ℕ → Bool) :
    run (opsGate (cExtOps T β ctrl phi x z)) s =
      (s, if s ctrl then phi * (sval x s : ℚ) * (sval z s : ℚ) else 0) := by
  unfold cExtOps
  split
  · rename_i g hg
    have hne : g ≠ ctrl := fun e => extWire_ne_ctrl β ctrl x z (e ▸ hg)
    exact sf_thm_body.2 T g ctrl phi x z hT hxz hc hs (extWire_outside hg).1 (extWire_outside hg).2 hne s
  · exact AF.cbody_run T ctrl phi x z hT.1 hs (AFP3.activeDisjoint_of_owned x z hxz)
      (fun h' => hc.1 (List.mem_append_left _ h')) (fun h' => hc.2 (List.mem_append_left _ h')) s

/-! ## Readiness -/

theorem sf_ready_core (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (β : ExtBorrow) (hP : P.Admissible) :
    ∀ (N : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ) (o : Option ToomCookTable)
      (h : P.choose (phaseInputSize x z) = o), phaseInputSize x z = N →
      ExtReg.OwnedDisjoint x z → ∀ ψ : qs.State,
      PhaseLoweringOffersReady qs (signedPlanExtOf P β phi x z n o h) ψ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro phi x z n o h hN hxz ψ
  cases o with
  | none => rw [sf_signedPlanExtOf_none P β phi x z n h]; trivial
  | some T =>
    by_cases hs : shaveable T x.width z.width = true
    · rw [sf_signedPlanExtOf_shave P β phi x z n T h hs]
      refine ⟨?_, ?_⟩
      · refine AFP3.n5_opsPlan_ready qs P n (phaseInputSize x z) _ _ (extOps T β phi x z) ?_ ?_ ψ
        · intro l θ X Z hm hlt ψ'
          obtain ⟨hR, hS⟩ := sf_extOps_children T β phi x z hs l θ X Z hm
          exact ih _ (hN ▸ hlt) θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl rfl
            (AFP3.ofReg_ownedDisjoint x z X Z hxz hR hS) ψ'
        · intro l c θ X Z hm hlt ψ'
          trivial
      · exact eval_eq_SPP_of_run qs (opsGate (extOps T β phi x z)) (AFP3.n4_frag_opsGate _)
          phi x z (fun s => sf_ext_run T β phi x z (hP.of_choose h) hxz hs s) ψ
    · rw [sf_signedPlanExtOf_noshave P β phi x z n T h (by simpa using hs)]; trivial

theorem sf_cready_core (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (β : ExtBorrow) (hP : P.Admissible) :
    ∀ (N : ℕ) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ) (o : Option ToomCookTable)
      (h : P.choose (phaseInputSize x z) = o), phaseInputSize x z = N →
      ExtReg.OwnedDisjoint x z → ExtReg.CtrlDisjoint ctrl x z → ∀ ψ : qs.State,
      PhaseLoweringOffersReady qs (cSignedPlanExtOf P β ctrl phi x z n o h) ψ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro ctrl phi x z n o h hN hxz hc ψ
  cases o with
  | none => rw [sf_cSignedPlanExtOf_none P β ctrl phi x z n h]; trivial
  | some T =>
    by_cases hs : shaveable T x.width z.width = true
    · rw [sf_cSignedPlanExtOf_shave P β ctrl phi x z n T h hs]
      refine ⟨?_, ?_⟩
      · refine AFP3.n5_opsPlan_ready qs P n (phaseInputSize x z) _ _ (cExtOps T β ctrl phi x z) ?_ ?_ ψ
        · intro l θ X Z hm hlt ψ'
          trivial
        · intro l c' θ X Z hm hlt ψ'
          obtain ⟨hcc, hR, hS⟩ := sf_cextOps_children T β ctrl phi x z hs l c' θ X Z hm
          subst hcc
          exact ih _ (hN ▸ hlt) c' θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl rfl
            (AFP3.ofReg_ownedDisjoint x z X Z hxz hR hS)
            (AFP3.ofReg_ctrlDisjoint c' x z X Z hc hR hS) ψ'
      · exact eval_eq_CSPP_of_run qs (opsGate (cExtOps T β ctrl phi x z))
          (AFP3.n4_frag_opsGate _) ctrl phi x z
          (fun s => sf_cext_run T β ctrl phi x z (hP.of_choose h) hxz hc hs s) ψ
    · rw [sf_cSignedPlanExtOf_noshave P β ctrl phi x z n T h (by simpa using hs)]; trivial

theorem sf_thm_ready : ∀ (P : ShorLoweringPolicy) (β : AF.ExtBorrow),
    AF.ExtPlanReadyStmt P β ∧ AF.ExtCPlanReadyStmt P β := by
  intro P β
  refine ⟨?_, ?_⟩
  · intro qs _ _ _ hP phi x z ψ hws _
    exact sf_ready_core qs P β hP _ phi x z _ _ rfl rfl hws.owned_disjoint ψ
  · intro qs _ _ _ hP ctrl phi x z ψ hws _
    exact sf_cready_core qs P β hP _ ctrl phi x z _ _ rfl rfl hws.owned_disjoint hws.control_disjoint ψ

theorem sf_thm_ket : ∀ (P : ShorLoweringPolicy) (β : AF.ExtBorrow), AF.ExtKetExactStmt P β := by
  intro P β qs _ _ _ hP
  refine ⟨?_, ?_⟩
  · intro phi x z hws b
    exact evalL_lowerGateRec_correct_offers (qs := qs) hP (signedPlanExt P β phi x z) (qs.ket b)
      (sf_ready_core qs P β hP _ phi x z _ _ rfl rfl hws.owned_disjoint _)
  · intro ctrl phi x z hws b
    exact evalL_lowerGateRec_correct_offers (qs := qs) hP (cSignedPlanExt P β ctrl phi x z) (qs.ket b)
      (sf_cready_core qs P β hP _ ctrl phi x z _ _ rfl rfl hws.owned_disjoint hws.control_disjoint _)

end SfReady

section SfShape
open AF
/-! ## Footprint of primitive-only gates -/

theorem sf_foot_of_primOnly : ∀ g : LowGate, g.primOnly = true →
    g.ownedFoot = g.usedQubits ∧ g.lowFootprint = g.usedQubits := by
  intro g
  induction g with
  | seq U V ihU ihV =>
      intro h
      simp only [LowGate.primOnly, Bool.and_eq_true] at h
      simp only [LowGate.ownedFoot, LowGate.lowFootprint, LowGate.usedQubits,
        (ihU h.1).1, (ihV h.2).1, (ihU h.1).2, (ihV h.2).2]
      exact ⟨trivial, trivial⟩
  | adj U ih =>
      intro h
      simp only [LowGate.primOnly] at h
      simp only [LowGate.ownedFoot, LowGate.lowFootprint, LowGate.usedQubits]
      exact ih h
  | _ => intro h; first | (simp [LowGate.primOnly] at h; done) | exact ⟨rfl, rfl⟩

/-! ## Shape (without `StepsOK`/`ViaOK`) -/

def sf_Shape {P : ShorLoweringPolicy} {n : ℕ} {U : Gate} (S : Finset ℕ)
    (plan : PhaseLoweringPlan P n U) : Prop :=
  (lowerGateRec plan).primOnly = true ∧ (lowerGateRec plan).usedQubits ⊆ S

theorem sf_shape_id {P : ShorLoweringPolicy} (n : ℕ) (S : Finset ℕ) :
    sf_Shape S (PhaseLoweringPlan.id (P := P) n) := by
  refine ⟨?_, ?_⟩
  · simp [lowerGateRec, LowGate.primOnly]
  · simp [lowerGateRec, LowGate.usedQubits]

theorem sf_shape_seq {P : ShorLoweringPolicy} {n : ℕ} {U V : Gate} (S : Finset ℕ)
    {l : PhaseLoweringPlan P n U} {r : PhaseLoweringPlan P n V}
    (hl : sf_Shape S l) (hr : sf_Shape S r) : sf_Shape S (PhaseLoweringPlan.seq l r) := by
  refine ⟨?_, ?_⟩
  · simp only [lowerGateRec, LowGate.primOnly, Bool.and_eq_true]
    exact ⟨hl.1, hr.1⟩
  · simp only [lowerGateRec, LowGate.usedQubits]
    exact Finset.union_subset hl.2 hr.2

theorem sf_shape_CNOT {P : ShorLoweringPolicy} (n : ℕ) (S : Finset ℕ) {c t : ℕ}
    (hc : c ∈ S) (ht : t ∈ S) : sf_Shape S (PhaseLoweringPlan.CNOT (P := P) n c t) := by
  refine ⟨?_, ?_⟩
  · simp [lowerGateRec, LowGate.primOnly]
  · simp [lowerGateRec, LowGate.usedQubits, Finset.insert_subset_iff, hc, ht]

theorem sf_shape_Toffoli {P : ShorLoweringPolicy} (n : ℕ) (S : Finset ℕ) {a b t : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (ht : t ∈ S) :
    sf_Shape S (PhaseLoweringPlan.Toffoli (P := P) n a b t) := by
  refine ⟨?_, ?_⟩
  · simp [lowerGateRec, LowGate.primOnly]
  · simp [lowerGateRec, LowGate.usedQubits, Finset.insert_subset_iff, ha, hb, ht]

theorem sf_shape_signedBase {P : ShorLoweringPolicy} {n : ℕ} (S : Finset ℕ) (phi : Angle)
    (x z : ExtReg) (hx : regQubitSet x.active ⊆ S) (hz : regQubitSet z.active ⊆ S) :
    sf_Shape S (PhaseLoweringPlan.signedBase (P := P) (initSize := n) phi x z) :=
  ⟨AFP3.primOnly_naive phi x z, AFP3.used_of_touchIn S _ (QubitCount.touchIn_naive phi hx hz)⟩

theorem sf_shape_cSignedBase {P : ShorLoweringPolicy} {n : ℕ} (S : Finset ℕ) (ctrl : ℕ)
    (phi : Angle) (x z : ExtReg) (hc : ctrl ∈ S) (hx : regQubitSet x.active ⊆ S)
    (hz : regQubitSet z.active ⊆ S) :
    sf_Shape S (PhaseLoweringPlan.cSignedBase (P := P) (initSize := n) ctrl phi x z) :=
  ⟨AFP3.primOnly_cnaive ctrl phi x z,
    AFP3.used_of_touchIn S _ (QubitCount.touchIn_cnaive phi hc hx hz)⟩

theorem sf_opsPlan_shape (P : ShorLoweringPolicy) (n bound : ℕ)
    (rec : ∀ (_l : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.SignedPhaseProd θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (crec : ∀ (_l c : ℕ) (θ : Angle) (X Z : Reg),
      phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound →
        PhaseLoweringPlan P n (Gate.CSignedPhaseProd c θ (ExtReg.ofReg X) (ExtReg.ofReg Z)))
    (S : Finset ℕ) (ops : List Op) (hops : ∀ o ∈ ops, AFP3.OpInS S o)
    (hrec : ∀ l θ X Z, Op.child l θ X Z ∈ ops →
      ∀ (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound), sf_Shape S (rec l θ X Z h))
    (hcrec : ∀ l c θ X Z, Op.cchild l c θ X Z ∈ ops →
      ∀ (h : phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z) < bound), sf_Shape S (crec l c θ X Z h)) :
    sf_Shape S (opsPlan P n bound rec crec ops) := by
  induction ops with
  | nil => exact sf_shape_id n S
  | cons o os ih =>
      have hos := ih (fun o' ho' => hops o' (List.mem_cons_of_mem _ ho'))
        (fun l θ X Z hm h => hrec l θ X Z (List.mem_cons_of_mem _ hm) h)
        (fun l c θ X Z hm h => hcrec l c θ X Z (List.mem_cons_of_mem _ hm) h)
      have ho := hops o (List.mem_cons_self ..)
      show sf_Shape S (PhaseLoweringPlan.seq (opPlan P n bound rec crec o) (opsPlan P n bound rec crec os))
      refine sf_shape_seq S ?_ hos
      cases o with
      | cnot c t => exact sf_shape_CNOT n S ho.1 ho.2
      | tof a b t => exact sf_shape_Toffoli n S ho.1 ho.2.1 ho.2.2
      | tap θ a b =>
          refine sf_shape_signedBase S θ _ _ ?_ ?_
          · rw [AFP3.regQubitSet_subset_iff]; intro q hq
            simp [bitReg, ExtReg.ofReg, Reg.singleton] at hq; subst hq; exact ho.1
          · rw [AFP3.regQubitSet_subset_iff]; intro q hq
            simp [bitReg, ExtReg.ofReg, Reg.singleton] at hq; subst hq; exact ho.2
      | ctap θ c a b =>
          refine sf_shape_cSignedBase S c θ _ _ ho.1 ?_ ?_
          · rw [AFP3.regQubitSet_subset_iff]; intro q hq
            simp [bitReg, ExtReg.ofReg, Reg.singleton] at hq; subst hq; exact ho.2.1
          · rw [AFP3.regQubitSet_subset_iff]; intro q hq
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
            exact sf_shape_signedBase S θ _ _ ((AFP3.regQubitSet_subset_iff _ _).mpr ho.1)
              ((AFP3.regQubitSet_subset_iff _ _).mpr ho.2)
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
            exact sf_shape_cSignedBase S c θ _ _ ho.1 ((AFP3.regQubitSet_subset_iff _ _).mpr ho.2.1)
              ((AFP3.regQubitSet_subset_iff _ _).mpr ho.2.2)

/-! ## N14 -/

theorem sf_active_sub_owned (x : ExtReg) : ∀ q ∈ x.active.qubits, q ∈ x.ownedQubits :=
  fun _q hq => List.mem_append_left _ hq

theorem sf_firstFresh_wire (J : List ℕ) (c : Option ℕ) (x z : ExtReg) (g : ℕ)
    (h : extWire (firstFresh J) c x z = some g) :
    g ∈ J ∧ g ∉ x.active.qubits ∧ g ∉ z.active.qubits ∧ c ≠ some g := by
  have hf := extWire_fresh h
  have hout := extWire_outside h
  refine ⟨?_, fun hm => hout.1 (sf_active_sub_owned x g hm), fun hm => hout.2 (sf_active_sub_owned z g hm), ?_⟩
  · unfold extWire firstFresh at h
    cases hb : J.find? (Fresh c x z) with
    | none => simp [hb] at h
    | some g' =>
        rw [hb] at h
        by_cases hf' : Fresh c x z g' = true
        · simp [Option.filter, hf'] at h
          subst h; exact List.mem_of_find?_eq_some hb
        · simp [Option.filter, hf'] at h
  · intro hc; simp [Fresh, hc] at hf

theorem sf_n14_shape_ext (P : ShorLoweringPolicy) (J : List ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ)
    (o : Option ToomCookTable) (h : P.choose (phaseInputSize x z) = o) :
    (lowerGateRec (signedPlanExtOf P (firstFresh J) phi x z n o h)).primOnly = true ∧
      ∀ S : Finset ℕ, regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
        (∀ q ∈ J, q ∉ x.active.qubits → q ∉ z.active.qubits → q ∈ S) →
        ∀ p ∈ (lowerGateRec (signedPlanExtOf P (firstFresh J) phi x z n o h)).usedQubits, p ∈ S := by
  suffices key : ∀ (N : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ) (o : Option ToomCookTable)
      (h : P.choose (phaseInputSize x z) = o), phaseInputSize x z = N →
      (lowerGateRec (signedPlanExtOf P (firstFresh J) phi x z n o h)).primOnly = true ∧
      ∀ S : Finset ℕ, regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
        (∀ q ∈ J, q ∉ x.active.qubits → q ∉ z.active.qubits → q ∈ S) →
        (lowerGateRec (signedPlanExtOf P (firstFresh J) phi x z n o h)).usedQubits ⊆ S from
    let k := key _ phi x z n o h rfl
    ⟨k.1, fun S hx hz hJ => k.2 S hx hz hJ⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro phi x z n o h hN
    have base : ∀ (hq : signedPlanExtOf P (firstFresh J) phi x z n o h =
          PhaseLoweringPlan.signedBase phi x z),
        (lowerGateRec (signedPlanExtOf P (firstFresh J) phi x z n o h)).primOnly = true ∧
        ∀ S : Finset ℕ, regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
          (∀ q ∈ J, q ∉ x.active.qubits → q ∉ z.active.qubits → q ∈ S) →
          (lowerGateRec (signedPlanExtOf P (firstFresh J) phi x z n o h)).usedQubits ⊆ S := by
      intro hq
      rw [hq]
      exact ⟨AFP3.primOnly_naive phi x z, fun S hx hz _ =>
        AFP3.used_of_touchIn S _ (QubitCount.touchIn_naive phi hx hz)⟩
    cases o with
    | none => exact base (sf_signedPlanExtOf_none P _ phi x z n h)
    | some T =>
      by_cases hs : shaveable T x.width z.width = true
      · rw [sf_signedPlanExtOf_shave P _ phi x z n T h hs]
        have hmain : ∀ S : Finset ℕ, regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
            (∀ q ∈ J, q ∉ x.active.qubits → q ∉ z.active.qubits → q ∈ S) →
            sf_Shape S (opsPlan P n (phaseInputSize x z)
              (fun _l θ X Z _hlt => signedPlanExtOf P (firstFresh J) θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
              (fun _l c θ X Z _ => PhaseLoweringPlan.cSignedBase c θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
              (extOps T (firstFresh J) phi x z)) := by
          intro S hx hz hJ
          rw [AFP3.regQubitSet_subset_iff] at hx hz
          have hops := sf_extOps_inS T (firstFresh J) phi x z hs S hx hz (by
            intro g hg
            obtain ⟨hgJ, hgx, hgz, _⟩ := sf_firstFresh_wire J none x z g hg
            exact hJ g hgJ hgx hgz)
          have hch := sf_extOps_children T (firstFresh J) phi x z hs
          refine sf_opsPlan_shape P n _ _ _ S _ hops ?_ ?_
          · intro l θ X Z hm hlt
            have hX := hops _ hm
            have hXa := hch l θ X Z hm
            have := ih (phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z)) (hN ▸ hlt) θ
              (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl rfl
            refine ⟨this.1, this.2 S ((AFP3.regQubitSet_subset_iff _ _).mpr hX.1)
              ((AFP3.regQubitSet_subset_iff _ _).mpr hX.2) ?_⟩
            intro q hqJ hqX hqZ
            by_cases hqx : q ∈ x.active.qubits
            · exact hx q hqx
            by_cases hqz : q ∈ z.active.qubits
            · exact hz q hqz
            exact hJ q hqJ hqx hqz
          · intro l c θ X Z hm hlt
            have hX := hops _ hm
            exact sf_shape_cSignedBase S c θ _ _ hX.1 ((AFP3.regQubitSet_subset_iff _ _).mpr hX.2.1)
              ((AFP3.regQubitSet_subset_iff _ _).mpr hX.2.2)
        have hS0 := hmain (regQubitSet x.active ∪ regQubitSet z.active ∪ (J.filter fun q => q ∉ x.active.qubits ∧ q ∉ z.active.qubits).toFinset)
          (Finset.subset_union_left.trans Finset.subset_union_left)
          (Finset.subset_union_right.trans Finset.subset_union_left) (by
            intro q hq hx hz
            simp [hq, hx, hz])
        exact ⟨hS0.1, fun S hx hz hJ => (hmain S hx hz hJ).2⟩
      · have hs' : shaveable T x.width z.width = false := by simpa using hs
        exact base (sf_signedPlanExtOf_noshave P _ phi x z n T h hs')

theorem sf_n14_cshape_ext (P : ShorLoweringPolicy) (J : List ℕ) (ctrl : ℕ) (phi : Angle)
    (x z : ExtReg) (n : ℕ) (o : Option ToomCookTable) (h : P.choose (phaseInputSize x z) = o) :
    (lowerGateRec (cSignedPlanExtOf P (firstFresh J) ctrl phi x z n o h)).primOnly = true ∧
      ∀ S : Finset ℕ, ctrl ∈ S → regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
        (∀ q ∈ J, q ∉ x.active.qubits → q ∉ z.active.qubits → q ≠ ctrl → q ∈ S) →
        ∀ p ∈ (lowerGateRec (cSignedPlanExtOf P (firstFresh J) ctrl phi x z n o h)).usedQubits,
          p ∈ S := by
  suffices key : ∀ (N : ℕ) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) (n : ℕ) (o : Option ToomCookTable)
      (h : P.choose (phaseInputSize x z) = o), phaseInputSize x z = N →
      (lowerGateRec (cSignedPlanExtOf P (firstFresh J) ctrl phi x z n o h)).primOnly = true ∧
      ∀ S : Finset ℕ, ctrl ∈ S → regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
        (∀ q ∈ J, q ∉ x.active.qubits → q ∉ z.active.qubits → q ≠ ctrl → q ∈ S) →
        (lowerGateRec (cSignedPlanExtOf P (firstFresh J) ctrl phi x z n o h)).usedQubits ⊆ S from
    let k := key _ ctrl phi x z n o h rfl
    ⟨k.1, fun S hc hx hz hJ => k.2 S hc hx hz hJ⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro ctrl phi x z n o h hN
    have base : ∀ (hq : cSignedPlanExtOf P (firstFresh J) ctrl phi x z n o h =
          PhaseLoweringPlan.cSignedBase ctrl phi x z),
        (lowerGateRec (cSignedPlanExtOf P (firstFresh J) ctrl phi x z n o h)).primOnly = true ∧
        ∀ S : Finset ℕ, ctrl ∈ S → regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
          (∀ q ∈ J, q ∉ x.active.qubits → q ∉ z.active.qubits → q ≠ ctrl → q ∈ S) →
          (lowerGateRec (cSignedPlanExtOf P (firstFresh J) ctrl phi x z n o h)).usedQubits ⊆ S := by
      intro hq
      rw [hq]
      exact ⟨AFP3.primOnly_cnaive ctrl phi x z, fun S hc hx hz _ =>
        AFP3.used_of_touchIn S _ (QubitCount.touchIn_cnaive phi hc hx hz)⟩
    cases o with
    | none => exact base (sf_cSignedPlanExtOf_none P _ ctrl phi x z n h)
    | some T =>
      by_cases hs : shaveable T x.width z.width = true
      · rw [sf_cSignedPlanExtOf_shave P _ ctrl phi x z n T h hs]
        have hmain : ∀ S : Finset ℕ, ctrl ∈ S → regQubitSet x.active ⊆ S → regQubitSet z.active ⊆ S →
            (∀ q ∈ J, q ∉ x.active.qubits → q ∉ z.active.qubits → q ≠ ctrl → q ∈ S) →
            sf_Shape S (opsPlan P n (phaseInputSize x z)
              (fun _l θ X Z _ => PhaseLoweringPlan.signedBase θ (ExtReg.ofReg X) (ExtReg.ofReg Z))
              (fun _l c θ X Z _hlt => cSignedPlanExtOf P (firstFresh J) c θ (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl)
              (cExtOps T (firstFresh J) ctrl phi x z)) := by
          intro S hc hx hz hJ
          rw [AFP3.regQubitSet_subset_iff] at hx hz
          have hops := sf_cextOps_inS T (firstFresh J) ctrl phi x z hs S hc hx hz (by
            intro g hg
            obtain ⟨hgJ, hgx, hgz, hgc⟩ := sf_firstFresh_wire J (some ctrl) x z g hg
            exact hJ g hgJ hgx hgz (fun e => hgc (by rw [e])))
          have hch := sf_cextOps_children T (firstFresh J) ctrl phi x z hs
          refine sf_opsPlan_shape P n _ _ _ S _ hops ?_ ?_
          · intro l θ X Z hm hlt
            have hX := hops _ hm
            exact sf_shape_signedBase S θ _ _ ((AFP3.regQubitSet_subset_iff _ _).mpr hX.1)
              ((AFP3.regQubitSet_subset_iff _ _).mpr hX.2)
          · intro l c θ X Z hm hlt
            have hX := hops _ hm
            obtain ⟨hce, hXa, hZa⟩ := hch l c θ X Z hm
            subst hce
            have := ih (phaseInputSize (ExtReg.ofReg X) (ExtReg.ofReg Z)) (hN ▸ hlt) c θ
              (ExtReg.ofReg X) (ExtReg.ofReg Z) n _ rfl rfl
            refine ⟨this.1, this.2 S hX.1 ((AFP3.regQubitSet_subset_iff _ _).mpr hX.2.1)
              ((AFP3.regQubitSet_subset_iff _ _).mpr hX.2.2) ?_⟩
            intro q hqJ hqX hqZ hqc
            by_cases hqx : q ∈ x.active.qubits
            · exact hx q hqx
            by_cases hqz : q ∈ z.active.qubits
            · exact hz q hqz
            exact hJ q hqJ hqx hqz hqc
        have hS0 := hmain (insert ctrl (regQubitSet x.active ∪ regQubitSet z.active ∪ J.toFinset))
          (Finset.mem_insert_self _ _)
          (Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _)))
          (Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))) (by
            intro q hq _ _ _
            simp [hq])
        exact ⟨hS0.1, fun S hc hx hz hJ => (hmain S hc hx hz hJ).2⟩
      · have hs' : shaveable T x.width z.width = false := by simpa using hs
        exact base (sf_cSignedPlanExtOf_noshave P _ ctrl phi x z n T h hs')

/-! ## N15, N16 -/

theorem sf_foot_used (P : ShorLoweringPolicy) (J : List ℕ) (phi : Angle) (x z : ExtReg) :
    ∀ p ∈ (lowerGateRec (signedPlanExt P (firstFresh J) phi x z)).usedQubits,
      p ∈ (Gate.SignedPhaseProd phi x z).qubitSupport ∨ p ∈ freshLent J none x z := by
  intro p hp
  have hs := sf_n14_shape_ext P J phi x z (phaseInputSize x z) _ rfl
  have key := hs.2 ((x.ownedQubits ++ z.ownedQubits ++ J.filter (Fresh none x z)).toFinset)
    (by
      intro q hq
      rw [regQubitSet, List.mem_toFinset] at hq
      simp only [List.mem_toFinset, List.mem_append]
      exact Or.inl (Or.inl (sf_active_sub_owned x q hq)))
    (by
      intro q hq
      rw [regQubitSet, List.mem_toFinset] at hq
      simp only [List.mem_toFinset, List.mem_append]
      exact Or.inl (Or.inr (sf_active_sub_owned z q hq)))
    (by
      intro q hqJ hqx hqz
      simp only [List.mem_toFinset, List.mem_append, List.mem_filter]
      by_cases h1 : q ∈ x.ownedQubits
      · exact Or.inl (Or.inl h1)
      by_cases h2 : q ∈ z.ownedQubits
      · exact Or.inl (Or.inr h2)
      exact Or.inr ⟨hqJ, by simp [Fresh, h1, h2]⟩) p hp
  simp only [List.mem_toFinset, List.mem_append, List.mem_filter] at key
  rcases key with (h | h) | ⟨hJ, hF⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨hJ, hF⟩

theorem sf_cfoot_used (P : ShorLoweringPolicy) (J : List ℕ) (ctrl : ℕ) (phi : Angle) (x z : ExtReg) :
    ∀ p ∈ (lowerGateRec (cSignedPlanExt P (firstFresh J) ctrl phi x z)).usedQubits,
      p ∈ (Gate.CSignedPhaseProd ctrl phi x z).qubitSupport ∨ p ∈ freshLent J (some ctrl) x z := by
  intro p hp
  have hs := sf_n14_cshape_ext P J ctrl phi x z (phaseInputSize x z) _ rfl
  have key := hs.2 (insert ctrl (x.ownedQubits ++ z.ownedQubits ++ J.filter (Fresh (some ctrl) x z)).toFinset)
    (Finset.mem_insert_self _ _)
    (by
      intro q hq
      rw [regQubitSet, List.mem_toFinset] at hq
      simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append]
      exact Or.inr (Or.inl (Or.inl (sf_active_sub_owned x q hq))))
    (by
      intro q hq
      rw [regQubitSet, List.mem_toFinset] at hq
      simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append]
      exact Or.inr (Or.inl (Or.inr (sf_active_sub_owned z q hq))))
    (by
      intro q hqJ hqx hqz hqc
      simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_filter]
      by_cases h1 : q ∈ x.ownedQubits
      · exact Or.inr (Or.inl (Or.inl h1))
      by_cases h2 : q ∈ z.ownedQubits
      · exact Or.inr (Or.inl (Or.inr h2))
      exact Or.inr (Or.inr ⟨hqJ, by simp [Fresh, h1, h2, Ne.symm hqc]⟩)) p hp
  simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_filter] at key
  rcases key with h | (h | h) | ⟨hJ, hF⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr h))
  · exact Or.inr ⟨hJ, hF⟩

theorem sf_thm_foot : ∀ (P : ShorLoweringPolicy) (J : List ℕ), AF.ExtFootprintStmt P J := by
  intro P J hr hc
  have hp : ∀ phi x z, (lowerGateRec (signedPlanExt P (firstFresh J) phi x z)).primOnly = true :=
    fun phi x z => (sf_n14_shape_ext P J phi x z (phaseInputSize x z) _ rfl).1
  have hcp : ∀ ctrl phi x z,
      (lowerGateRec (cSignedPlanExt P (firstFresh J) ctrl phi x z)).primOnly = true :=
    fun ctrl phi x z => (sf_n14_cshape_ext P J ctrl phi x z (phaseInputSize x z) _ rfl).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro phi x z _ p hq
    have hq' : p ∈ (lowerGateRec (signedPlanExt P (firstFresh J) phi x z)).lowFootprint := hq
    rw [(sf_foot_of_primOnly _ (hp phi x z)).2] at hq'
    exact sf_foot_used P J phi x z p hq'
  · intro ctrl phi x z _ p hq
    have hq' : p ∈ (lowerGateRec (cSignedPlanExt P (firstFresh J) ctrl phi x z)).lowFootprint := hq
    rw [(sf_foot_of_primOnly _ (hcp ctrl phi x z)).2] at hq'
    exact sf_cfoot_used P J ctrl phi x z p hq'
  · intro phi x z _ p hq
    have hq' : p ∈ (lowerGateRec (signedPlanExt P (firstFresh J) phi x z)).ownedFoot := hq
    rw [(sf_foot_of_primOnly _ (hp phi x z)).1] at hq'
    exact sf_foot_used P J phi x z p hq'
  · intro ctrl phi x z _ p hq
    have hq' : p ∈ (lowerGateRec (cSignedPlanExt P (firstFresh J) ctrl phi x z)).ownedFoot := hq
    rw [(sf_foot_of_primOnly _ (hcp ctrl phi x z)).1] at hq'
    exact sf_cfoot_used P J ctrl phi x z p hq'
  · intro c x z p hp'
    exact freshLent_outside J c x z p hp'
  · intro ctrl x z
    exact freshLent_controls_not_lent J ctrl x z

theorem sf_thm_walk : ∀ (P : ShorLoweringPolicy) (J : List ℕ),
    AF.ExtWalkStmt P J ∧ AF.ExtCWalkStmt P J := by
  intro P J
  refine ⟨?_, ?_⟩
  · intro _ phi x z _ Ls hx hz hJ _
    have hs := sf_n14_shape_ext P J phi x z (phaseInputSize x z) _ rfl
    exact AFP3.walk_of_shape _ _ hs.1 Ls
      (fun p hp => hs.2 Ls hx hz (fun q hq _ _ => hJ q hq) p hp)
  · intro _ ctrl phi x z _ Ls hc hx hz hJ _
    have hs := sf_n14_cshape_ext P J ctrl phi x z (phaseInputSize x z) _ rfl
    exact AFP3.walk_of_shape _ _ hs.1 Ls
      (fun p hp => hs.2 Ls hc hx hz (fun q hq _ _ _ => hJ q hq) p hp)

end SfShape

theorem sf_cor_flag (P : ShorLoweringPolicy) (hP : P.Admissible) (flag : ℕ)
    (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    {η : ℝ} {a N : ℕ} {x y work scratch : ExtReg} {b0 : qs.Basis}
    (h : PhaseProductLowerer.LoweredShorReady qs
      (PhaseProductLowerer.ofPolicyShavedExtOf P (AF.flagBorrow flag)
        (sf_thm_ready P _).1 (sf_thm_ready P _).2) η a N x y work scratch flag b0)
    (hws : (PhaseProductLowerer.ofPolicyShavedExtOf P (AF.flagBorrow flag)
        (sf_thm_ready P _).1 (sf_thm_ready P _).2).GateWorkspaceOK h.circuit) :
    LowerGateClass.evalL (qs := qs)
        ((PhaseProductLowerer.ofPolicyShavedExtOf P (AF.flagBorrow flag)
          (sf_thm_ready P _).1 (sf_thm_ready P _).2).lowerGate h.circuit hws) (qs.ket b0) =
      qs.eval h.circuit (qs.ket b0) :=
  PhaseProductLowerer.orderFinding_flagBorrow P hP _ _ h hws

theorem sf_lem_nv :
    AF.extWire (AF.flagBorrow 8) none (ExtReg.ofReg (Reg.interval 0 4))
        (ExtReg.ofReg (Reg.interval 4 4)) = some 8 ∧
    AF.shavedAt PolicySubmission.Policies.AfPp2048.policy.policy 2048 2048 = true :=
  ⟨by decide, by decide⟩

end AFP8

end Shor

/-! ## Reference-name aliases (P-AF8 `_judge/Reference.lean`) -/

namespace Shor
namespace AF

theorem extBody_run : ExtBodyRunStmt := AFP8.sf_thm_body.1
theorem extCBody_run : ExtCBodyRunStmt := AFP8.sf_thm_body.2

theorem extPlan_ready (P : ShorLoweringPolicy) (β : ExtBorrow) :
    ExtPlanReadyStmt P β ∧ ExtCPlanReadyStmt P β := AFP8.sf_thm_ready P β

theorem extKetExact (P : ShorLoweringPolicy) (β : ExtBorrow) : ExtKetExactStmt P β := AFP8.sf_thm_ket P β

theorem extFootprint (P : ShorLoweringPolicy) (J : List ℕ) : ExtFootprintStmt P J := AFP8.sf_thm_foot P J

theorem extWalk (P : ShorLoweringPolicy) (J : List ℕ) : ExtWalkStmt P J ∧ ExtCWalkStmt P J :=
  AFP8.sf_thm_walk P J

theorem orderFinding_flagBorrow_closed (P : ShorLoweringPolicy) (hP : P.Admissible)
    {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    {η : ℝ} {a N : ℕ} {x y work scratch : ExtReg} {flag : ℕ} {b0 : qs.Basis}
    (h : PhaseProductLowerer.LoweredShorReady qs (PhaseProductLowerer.ofPolicyShavedExtOf P (flagBorrow flag)
      (extPlan_ready P (flagBorrow flag)).1 (extPlan_ready P (flagBorrow flag)).2) η a N x y work
      scratch flag b0)
    (hws : (PhaseProductLowerer.ofPolicyShavedExtOf P (flagBorrow flag)
      (extPlan_ready P (flagBorrow flag)).1 (extPlan_ready P (flagBorrow flag)).2).GateWorkspaceOK
      h.circuit) :
    LowerGateClass.evalL (qs := qs)
        ((PhaseProductLowerer.ofPolicyShavedExtOf P (flagBorrow flag)
          (extPlan_ready P (flagBorrow flag)).1 (extPlan_ready P (flagBorrow flag)).2).lowerGate
          h.circuit hws) (qs.ket b0) =
      qs.eval h.circuit (qs.ket b0) :=
  AFP8.sf_cor_flag P hP flag qs h hws

theorem ext_nonvacuous :
    extWire (flagBorrow 8) none (ExtReg.ofReg (Reg.interval 0 4)) (ExtReg.ofReg (Reg.interval 4 4)) =
      some 8 ∧
    shavedAt PolicySubmission.Policies.AfPp2048.policy.policy 2048 2048 = true := AFP8.sf_lem_nv

end AF
end Shor
