import ForShor.ShorVerification.Implementation.AF.Body
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.Compiler.Interpolation
import ForShor.ShorVerification.Implementation.AF.Proofs.Adder
import ForShor.ShorVerification.Submission.Policies.BoardPP.Row6f036362302e
import ForShor.ShorVerification.Submission.Policies.RefPp2048

/-!
# Ancilla-free phase products: point program, shaved node, controlled node (package P-AF2b, claims A4–A8)

Promoted 2026-12-10 from the sketch-first run `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF2b/run1`
(`lean/Final.lean`; CHECK 5/5, FIDELITY faithful, reference judge 5/5 faithful, no toy definitions). The run's
declarations are kept verbatim; the last section adds the reference names of
`build_scope/packages/P-AF2b/_judge/Reference.lean` (`Λ` is `AF.Lam`, `[ctrl]` is `AF.sdCtrl`, both from `AF.Proofs.Adder`).

| claim | run's name | reference name |
|---|---|---|
| `lem:point` | `point_run` | `evalPP_point_run` |
| `lem:tcid` | `tcid` (`Finset.range` sum) | `sval_mul_eq_weighted_points` (`List.range` sum) |
| `thm:body` | `body_run` | same name |
| `thm:cbody` | `cbody_run` | `cBody_run` |
| `lem:nv` | `nv_shipped` | `body_nonvacuous` |

The two policy imports are needed by `nv_shipped` / `body_nonvacuous` only.
-/

namespace Shor
namespace AF

open Operations
open scoped BigOperators

/-! N7 point_run (self-contained: N1, N2, N3, N4, N5, N6 pasted). -/

private theorem n1_succ (x : Reg) (k W : ℕ) (hk : 1 ≤ k) :
    limbs x (k+1) W = x.take W :: limbs (x.drop W) k W := by
  unfold limbs
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  have h1 : ¬ (0 + 1 = k + 1) := by omega
  simp only [h1, ite_false, Nat.zero_mul]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, Nat.add_right_cancel_iff]
  simp only [Reg.drop, Reg.take]
  split_ifs <;> simp [List.drop_drop, Nat.add_mul, Nat.add_comm]

private theorem n1_flat (k W : ℕ) (hk : 1 ≤ k) : ∀ (x : Reg), 
    (limbs x k W).flatMap Reg.qubits = x.qubits := by
  induction k, hk using Nat.le_induction with
  | base => intro x; simp [limbs, Reg.drop]
  | succ k hk ih =>
    intro x
    rw [n1_succ x k W hk, List.flatMap_cons, ih]
    simp [Reg.take, Reg.drop]

theorem limbs_struct (x : Reg) (k W : ℕ) (hk : 1 ≤ k) (hW : 0 < W) (hkW : k * W ≤ x.width) :
    (limbs x k W).length = k ∧
    (limbs x k W).flatMap Reg.qubits = x.qubits ∧
    ((limbs x k W).flatMap Reg.qubits).Nodup ∧
    (∀ R ∈ limbs x k W, 0 < R.width) ∧
    (∀ j (hj : j < k), j + 1 < k → ((limbs x k W)[j]'(by
        have : (limbs x k W).length = k := by simp [limbs]
        omega)).width = W) := by
  have hflat := n1_flat k W hk x
  refine ⟨by simp [limbs], hflat, hflat ▸ x.nodup, ?_, ?_⟩
  · intro R hR
    simp only [limbs, List.mem_map, List.mem_range] at hR
    obtain ⟨j, hj, rfl⟩ := hR
    have e1 : (j+1) * W = j * W + W := by ring
    have e2 : (j+1) * W ≤ k * W := Nat.mul_le_mul_right _ hj
    unfold Reg.width at hkW
    split_ifs with h
    · simp only [Reg.width, Reg.drop, List.length_drop]
      omega
    · simp only [Reg.width, Reg.drop, Reg.take, List.length_take, List.length_drop]
      omega
  · intro j hj hj1
    simp only [limbs, List.getElem_map, List.getElem_range]
    have h : ¬ (j + 1 = k) := by omega
    have e1 : (j+1) * W = j * W + W := by ring
    have e2 : (j+1) * W ≤ k * W := Nat.mul_le_mul_right _ hj1.le
    unfold Reg.width at hkW
    simp only [h, ite_false, Reg.width, Reg.drop, Reg.take, List.length_take, List.length_drop]
    omega


private theorem n2_svalAux_idx (s : ℕ → Bool) (w : ℕ) (l : List ℕ) (k : ℕ) :
    svalAux s w k l = ((List.range l.length).map fun i =>
      if s (qAt l i) then bitWeight w (k + i) else 0).sum := by
  induction l generalizing k with
  | nil => simp [svalAux]
  | cons q l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [svalAux, ih (k + 1)]
    congr 2
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, qAt, List.getD_cons_succ]
    have : k + (i + 1) = k + 1 + i := by omega
    simp only [this]
    try rfl

private theorem n2_wt (qs : List ℕ) (sg : Bool) (s : ℕ → Bool) :
    Lam (qs.zip (wts qs.length sg)) s =
      if sg then svalAux s qs.length 0 qs else uvalAux s 0 qs := by
  have hlen : (wts qs.length sg).length = qs.length := by simp [wts]
  rw [pl_Lam_eq, pl_Wt_zip s qs _ hlen]
  cases sg
  · rw [pl_uvalAux_idx]
    simp only [Bool.false_eq_true, ite_false, zero_add]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [pl_wts_getD _ _ _ (List.mem_range.1 hi)]
    simp
  · rw [n2_svalAux_idx]
    simp only [ite_true, zero_add]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [pl_wts_getD _ _ _ (List.mem_range.1 hi)]
    simp [bitWeight]

theorem lin_facts_wt (qs : List ℕ) (sg : Bool) (s : ℕ → Bool) :
    Lam (qs.zip (wts qs.length sg)) s =
      if sg then svalAux s qs.length 0 qs else uvalAux s 0 qs := n2_wt qs sg s

private theorem n2_range_sum (n : ℕ) (g : ℕ → ℤ) :
    ∑ j ∈ Finset.range n, g j = ((List.range n).map g).sum := by
  simp [Finset.sum, Multiset.range]

private theorem n2_Lam_flatMap {α : Type} (l : List α) (F : α → List (ℕ × ℤ)) (s : ℕ → Bool) :
    Lam (l.flatMap F) s = (l.map fun a => Lam (F a) s).sum := by
  induction l with
  | nil => simp [Lam]
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp [Lam, List.map_append, List.sum_append]

theorem lin_facts :
    (∀ (R : Reg) (s : ℕ → Bool), Lam (lin (.reg R false)) s = uval R s) ∧
    (∀ (R : Reg) (s : ℕ → Bool), Lam (lin (.reg R true)) s = sval (ExtReg.ofReg R) s) ∧
    (∀ (r : List ℤ) (L : List Reg) (f : List Bool) (s : ℕ → Bool),
      Lam (lin (.row r L f)) s =
        ∑ j ∈ Finset.range r.length,
          r.getD j 0 * Lam (lin (.reg (L.getD j Reg.empty) (f.getD j false))) s) ∧
    (∀ (R : Reg) (sg : Bool) (pw : ℕ × ℤ), pw ∈ lin (.reg R sg) → pw.1 ∈ R.qubits) ∧
    (∀ (r : List ℤ) (L : List Reg) (f : List Bool) (pw : ℕ × ℤ),
      pw ∈ lin (.row r L f) → pw.1 ∈ L.flatMap Reg.qubits) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R s
    have := n2_wt R.qubits false s
    simpa [lin, Reg.width, uval] using this
  · intro R s
    have := n2_wt R.qubits true s
    simpa [lin, Reg.width, sval, ExtReg.ofReg, ExtReg.width, regSize] using this
  · intro r L f s
    rw [n2_range_sum]
    simp only [lin]
    rw [n2_Lam_flatMap]
    congr 1
    apply List.map_congr_left
    intro j hj
    by_cases h0 : r.getD j 0 = 0
    · simp only [h0, ite_true, Lam, List.map_nil, List.sum_nil, zero_mul]
    · simp only [h0, ite_false, Lam, List.map_map]
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro qw _
      simp only [Function.comp_apply]
      split_ifs <;> simp
  · intro R sg pw h
    simp only [lin] at h
    exact (List.of_mem_zip h).1
  · intro r L f pw h
    simp only [lin, List.mem_flatMap, List.mem_range] at h
    obtain ⟨j, hj, hm⟩ := h
    by_cases h0 : r.getD j 0 = 0
    · simp only [h0, ite_true, List.not_mem_nil] at hm
    · simp only [h0, ite_false, List.mem_map] at hm
      obtain ⟨qw, hqw, rfl⟩ := hm
      have hq := (List.of_mem_zip hqw).1
      rw [List.mem_flatMap]
      by_cases hjL : j < L.length
      · exact ⟨L.getD j Reg.empty, by rw [List.getD_eq_getElem _ _ hjL]; exact List.getElem_mem hjL, hq⟩
      · rw [List.getD_eq_default _ _ (by omega)] at hq
        simp [Reg.empty] at hq


private theorem n3_cast_sum (l : List ℕ) (g : ℕ → ℤ) (c : ℚ) (h : ℕ → ℚ) (hg : ∀ j, h j = c * (g j : ℚ)) :
    (l.map h).sum = c * (((l.map g).sum : ℤ) : ℚ) := by
  induction l with
  | nil => simp
  | cons j l ih => simp only [List.map_cons, List.sum_cons, ih, hg]; push_cast; ring

private theorem n3_unsigned (s : ℕ → Bool) (qs : List ℕ) (n : ℕ) (hn : n ≤ qs.length) (c : ℚ) :
    (((List.range n).map fun j => (qAt qs j, c * (2:ℚ)^j)).map
        fun pθ => pθ.2 * (if s pθ.1 then (1:ℚ) else 0)).sum
      = c * ((uvalAux s 0 (qs.take n) : ℤ) : ℚ) := by
  rw [pl_uval_take s qs n hn, List.map_map]
  apply n3_cast_sum
  intro j
  simp only [Function.comp_apply]
  split_ifs <;> simp

private theorem n3_signed (s : ℕ → Bool) (qs : List ℕ) (c : ℚ) :
    (((List.range qs.length).map fun j => (qAt qs j, c * (((wts qs.length true).getD j 0 : ℤ) : ℚ))).map
        fun pθ => pθ.2 * (if s pθ.1 then (1:ℚ) else 0)).sum
      = c * ((Wt s (qs.zip (wts qs.length true)) : ℤ) : ℚ) := by
  have hlen : (wts qs.length true).length = qs.length := by simp [wts]
  rw [pl_Wt_zip s qs _ hlen, List.map_map]
  apply n3_cast_sum
  intro j
  simp only [Function.comp_apply]
  split_ifs <;> simp

private theorem n3_svalAux_idx (s : ℕ → Bool) (w : ℕ) (l : List ℕ) (k : ℕ) :
    svalAux s w k l = ((List.range l.length).map fun i =>
      if s (qAt l i) then bitWeight w (k + i) else 0).sum := by
  induction l generalizing k with
  | nil => simp [svalAux]
  | cons q l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [svalAux, ih (k + 1)]
    congr 2
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, qAt, List.getD_cons_succ]
    have : k + (i + 1) = k + 1 + i := by omega
    simp only [this]
    try rfl

private theorem n3_sval (R : Reg) (s : ℕ → Bool) :
    sval (ExtReg.ofReg R) s = Wt s (R.qubits.zip (wts R.qubits.length true)) := by
  have hlen : (wts R.qubits.length true).length = R.qubits.length := by simp [wts]
  rw [pl_Wt_zip s _ _ hlen]
  simp only [sval, ExtReg.ofReg, ExtReg.width, regSize, Reg.width]
  rw [n3_svalAux_idx]
  simp only [zero_add]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [pl_wts_getD _ _ _ (List.mem_range.1 hi)]
  simp [bitWeight]


private theorem n3_fix_comp (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    AlgFix (compOps ctrl a X Z sx sz) := by
  unfold compOps
  split_ifs
  · exact alg_fix_append (alg_diag_fix (alg_tapBlock_diag _ _ _)) (alg_diag_fix (alg_tapBlock_diag _ _ _))
  · exact alg_diag_fix (alg_tapBlock_diag _ _ _)
  · exact alg_diag_fix (alg_tapBlock_diag _ _ _)
  · exact alg_fix_nil

private theorem n3_child (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (s : ℕ → Bool) :
    run (opsGate [match ctrl with
        | none => Op.child l a X Z
        | some c => Op.cchild l c a X Z]) s =
      (s, sdCtrl ctrl s * a * (sval (ExtReg.ofReg X) s : ℚ) * (sval (ExtReg.ofReg Z) s : ℚ)) := by
  cases ctrl with
  | none => simp [opsGate, Op.gate, run, sdCtrl]
  | some c =>
    by_cases h : s c <;> simp [opsGate, Op.gate, run, sdCtrl, h]

theorem call_child (l : ℕ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    AlgFix (callChild l ctrl a X Z sx sz) ∧
    ∀ s, (run (opsGate (callChild l ctrl a X Z sx sz)) s).2 =
      sdCtrl ctrl s * a * (Lam (lin (.reg X sx)) s : ℚ) * (Lam (lin (.reg Z sz)) s : ℚ) := by
  by_cases h0 : X.width = 0 ∨ Z.width = 0
  · have hl : ∀ R : Reg, R.width = 0 → ∀ b s, Lam (lin (.reg R b)) s = 0 := by
      intro R hR b s
      have : R.qubits = [] := List.length_eq_zero_iff.1 hR
      simp [lin, this, Lam]
    refine ⟨?_, ?_⟩
    · simp [callChild, h0, alg_fix_nil]
    · intro s
      rcases h0 with h0 | h0
      · simp [callChild, h0, opsGate, run, hl X h0]
      · simp [callChild, h0, opsGate, run, hl Z h0]
  · push Not at h0
    obtain ⟨hx, hz⟩ := h0
    have hx' : 0 < X.qubits.length := Nat.pos_of_ne_zero hx
    have hz' : 0 < Z.qubits.length := Nat.pos_of_ne_zero hz
    have hc : callChild l ctrl a X Z sx sz = compOps ctrl a X Z sx sz ++
        [match ctrl with
        | none => Op.child l a X Z
        | some c => Op.cchild l c a X Z] := by
      unfold callChild; rw [ite_eq_right (by omega)]; try rfl
    rw [hc]
    have hfix : AlgFix (callChild l ctrl a X Z sx sz) := by
      rw [hc]
      refine alg_fix_append (n3_fix_comp _ _ _ _ _ _) ?_
      intro s
      rw [n3_child]
    refine ⟨?_, ?_⟩
    · rw [← hc]; exact hfix
    · intro s
      rw [alg_run_append, n3_fix_comp _ _ _ _ _ _ s, n3_child]
      simp only [lin, pl_Lam_eq]
      rw [n3_sval X, n3_sval Z]
      unfold compOps
      have ex : X.width = X.qubits.length := rfl
      have ez : Z.width = Z.qubits.length := rfl
      have px : (2:ℚ) ^ X.qubits.length = 2 * 2 ^ (X.qubits.length - 1) := by
        rw [← pow_succ']; congr 1; omega
      have pz : (2:ℚ) ^ Z.qubits.length = 2 * 2 ^ (Z.qubits.length - 1) := by
        rw [← pow_succ']; congr 1; omega
      simp only [lastQ]
      rw [ex, ez]
      cases sx <;> cases sz <;> simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, ite_true, ite_false, Bool.false_eq_true]
      · rw [alg_run_append, (alg_diag_fix (alg_tapBlock_diag ctrl _ _)) s,
          sd_tapBlock_phase, (alg_diag_fix (alg_tapBlock_diag ctrl _ _)) s, sd_tapBlock_phase,
          n3_unsigned _ _ _ (by omega), n3_unsigned _ _ _ (by omega)]
        dsimp only
        simp only [pl_val_split s X.qubits false hx', pl_val_split s Z.qubits false hz',
          pl_val_split s X.qubits true hx', pl_val_split s Z.qubits true hz']
        push_cast
        simp only [px, pz]
        try ring
      · rw [sd_tapBlock_phase, n3_signed]
        simp only [pl_val_split s X.qubits false hx', 
          pl_val_split s X.qubits true hx', pl_val_split s Z.qubits true hz']
        push_cast
        simp only [px]
        try ring
      · rw [sd_tapBlock_phase, n3_signed]
        simp only [pl_val_split s Z.qubits false hz',
          pl_val_split s X.qubits true hx', pl_val_split s Z.qubits true hz']
        push_cast
        simp only [pz]
        try ring
      · simp only [opsGate, run, zero_add]
/-! ## N4 sandwich -/

theorem sandwich (D M Ret : List Op) (hM : AlgFix M)
    (hDR : ∀ s, run (opsGate (D ++ Ret)) s = (s, (run (opsGate D) s).2)) :
    (∀ s, run (opsGate (D ++ M ++ Ret)) s =
      (s, (run (opsGate D) s).2 + (run (opsGate M) (run (opsGate D) s).1).2)) ∧
    AlgFix (D ++ M ++ Ret) := by
  have key : ∀ s, run (opsGate (D ++ M ++ Ret)) s =
      (s, (run (opsGate D) s).2 + (run (opsGate M) (run (opsGate D) s).1).2) := by
    intro s
    have h := hDR s
    rw [alg_run_append] at h
    have h1 : (run (opsGate Ret) (run (opsGate D) s).1).1 = s := congrArg Prod.fst h
    have h2 : (run (opsGate D) s).2 + (run (opsGate Ret) (run (opsGate D) s).1).2
        = (run (opsGate D) s).2 := congrArg Prod.snd h
    have h3 : (run (opsGate Ret) (run (opsGate D) s).1).2 = 0 := by linarith
    rw [alg_run_append, alg_run_append, hM]
    refine Prod.ext ?_ ?_
    · simpa [hM] using h1
    · simp [h3]
  refine ⟨key, fun s => ?_⟩
  rw [key s]

/-! ## N6 point_A -/

private theorem n6_norm (r : List ℤ) (L : List Reg) (f : List Bool) (a : Angle)
    (hsupp : ∀ j, support r ≠ [j]) : norm (.row r L f) a = (.row r L f, a) := by
  simp only [norm]

private theorem n6_evalPP_eq (l : ℕ) (ctrl : Option ℕ) (a : Angle) (r : List ℤ) (f : List Bool)
    (Lx Lz : List Reg) (rp : RowPlan) (hp : planRow r f = some rp)
    (hsupp : ∀ j, support r ≠ [j]) :
    evalPP l ctrl a (.row r Lx f) (.row r Lz f) =
      departWith id (sidePlan Lx f rp)
          (tapsAgainst ctrl (a * (rp.sigma : ℚ)) (lin (.row r Lz f))) ++
        (departWith id (sidePlan Lz f rp)
            (tapsAgainst ctrl (a * (rp.sigma : ℚ) * (rp.sigma : ℚ))
              (lin (.reg (sidePlan Lx f rp).R false))) ++
          callChild l ctrl (a * (rp.sigma : ℚ) * (rp.sigma : ℚ))
            (sidePlan Lx f rp).R (sidePlan Lz f rp).R false false ++
          retOps (sidePlan Lz f rp)) ++
        retOps (sidePlan Lx f rp) := by
  simp only [evalPP, n6_norm r Lx f a hsupp, n6_norm r Lz f a hsupp, hp, evalPPz]

private theorem n6_R_mem (L : List Reg) (f : List Bool) (r : List ℤ) (rp : RowPlan)
    (hp : planRow r f = some rp) (hlen : L.length = r.length) :
    ∀ q ∈ (sidePlan L f rp).R.qubits, q ∈ L.flatMap Reg.qubits := by
  intro q hq
  exact sd_mem_flat L _ (pl_dest_mem L r f rp hp hlen) q (List.mem_of_mem_take hq)

private theorem n6_ctrl (ctrl : Option ℕ) (s s' : ℕ → Bool) (h : ∀ c, ctrl = some c → s' c = s c) :
    sdCtrl ctrl s' = sdCtrl ctrl s := by
  cases ctrl with
  | none => rfl
  | some c => simp only [sdCtrl, h c rfl]

theorem point_A (l : ℕ) (ctrl : Option ℕ) (a : Angle) (r : List ℤ) (f : List Bool)
    (Lx Lz : List Reg) (rp : RowPlan) (hp : planRow r f = some rp)
    (hsupp : ∀ j, support r ≠ [j])
    (hLx : Lx.length = r.length) (hLz : Lz.length = r.length)
    (hndx : (Lx.flatMap Reg.qubits).Nodup) (hndz : (Lz.flatMap Reg.qubits).Nodup)
    (hwx : ∀ R ∈ Lx, 0 < R.width) (hwz : ∀ R ∈ Lz, 0 < R.width)
    (hdisj : List.Disjoint (Lx.flatMap Reg.qubits) (Lz.flatMap Reg.qubits))
    (hc : ∀ c, ctrl = some c → c ∉ Lx.flatMap Reg.qubits ∧ c ∉ Lz.flatMap Reg.qubits)
    (s : ℕ → Bool) :
    run (opsGate (evalPP l ctrl a (.row r Lx f) (.row r Lz f))) s =
      (s, sdCtrl ctrl s * a * (Lam (lin (.row r Lx f)) s : ℚ) * (Lam (lin (.row r Lz f)) s : ℚ)) := by
  rw [n6_evalPP_eq l ctrl a r f Lx Lz rp hp hsupp]
  obtain ⟨-, -, -, hsig, -⟩ := pl_planRow r f rp hp
  obtain ⟨hlin_u, -, -, hlin_reg, hlin_row⟩ := lin_facts
  have hRx := n6_R_mem Lx f r rp hp hLx
  have hRz := n6_R_mem Lz f r rp hp hLz
  have hPZ : ∀ pw ∈ lin (.row r Lz f), pw.1 ∉ Lx.flatMap Reg.qubits :=
    fun pw h hx => hdisj hx (hlin_row r Lz f pw h)
  have hPX : ∀ pw ∈ lin (.reg (sidePlan Lx f rp).R false), pw.1 ∉ Lz.flatMap Reg.qubits :=
    fun pw h hz => hdisj (hRx _ (hlin_reg _ _ pw h)) hz
  have hcx : ∀ c, ctrl = some c → c ∉ Lx.flatMap Reg.qubits := fun c h => (hc c h).1
  have hcz : ∀ c, ctrl = some c → c ∉ Lz.flatMap Reg.qubits := fun c h => (hc c h).2
  have hDRx := departRet_run Lx f r rp hp hLx hndx hwx _ hPZ ctrl hcx (a * (rp.sigma : ℚ))
  have hDRz := departRet_run Lz f r rp hp hLz hndz hwz _ hPX ctrl hcz
    (a * (rp.sigma : ℚ) * (rp.sigma : ℚ))
  have hC := call_child l ctrl (a * (rp.sigma : ℚ) * (rp.sigma : ℚ))
    (sidePlan Lx f rp).R (sidePlan Lz f rp).R false false
  obtain ⟨hzin, hzfix⟩ := sandwich _ _ _ hC.1 hDRz
  obtain ⟨hout, -⟩ := sandwich _ _ _ hzfix hDRx
  rw [hout s, hzin]
  have gx := side_gen Lx f r rp hp hLx hndx hwx _ hPZ (a * (rp.sigma : ℚ)) ctrl hcx s
  dsimp only at gx
  obtain ⟨hx1, hx2⟩ := gx
  generalize hs1 : (run (opsGate (departWith id (sidePlan Lx f rp)
    (tapsAgainst ctrl (a * (rp.sigma : ℚ)) (lin (.row r Lz f))))) s).1 = s1 at hx1 hx2 ⊢
  have gz := side_gen Lz f r rp hp hLz hndz hwz _ hPX (a * (rp.sigma : ℚ) * (rp.sigma : ℚ))
    ctrl hcz s1
  dsimp only at gz
  obtain ⟨hz1, hz2⟩ := gz
  generalize hs2 : (run (opsGate (departWith id (sidePlan Lz f rp)
    (tapsAgainst ctrl (a * (rp.sigma : ℚ) * (rp.sigma : ℚ))
      (lin (.reg (sidePlan Lx f rp).R false))))) s1).1 = s2 at hz1 hz2 ⊢
  rw [hx2, hz2, hC.2 s2]
  -- frame facts
  have hs1x : ∀ q, q ∉ Lx.flatMap Reg.qubits → s1 q = s q :=
    fun q hq => hx1 q (fun h => hq (hRx q h))
  have hs2z : ∀ q, q ∉ Lz.flatMap Reg.qubits → s2 q = s1 q :=
    fun q hq => hz1 q (fun h => hq (hRz q h))
  have hc1 : sdCtrl ctrl s1 = sdCtrl ctrl s := n6_ctrl ctrl s s1 (fun c h => hs1x c (hcx c h))
  have hc2 : sdCtrl ctrl s2 = sdCtrl ctrl s := by
    rw [n6_ctrl ctrl s1 s2 (fun c h => hs2z c (hcz c h)), hc1]
  have hLZ : Lam (lin (.row r Lz f)) s1 = Lam (lin (.row r Lz f)) s :=
    sd_lam_congr _ _ _ (fun pw h => hs1x _ (hPZ pw h))
  have hX2 : Lam (lin (.reg (sidePlan Lx f rp).R false)) s2 =
      Lam (lin (.reg (sidePlan Lx f rp).R false)) s1 :=
    sd_lam_congr _ _ _ (fun pw h => hs2z _ (hPX pw h))
  rw [hc1, hc2, hLZ, hX2, hlin_u (sidePlan Lx f rp).R s1, hlin_u (sidePlan Lz f rp).R s2]
  have hsigQ : (rp.sigma : ℚ) * (rp.sigma : ℚ) = 1 := by exact_mod_cast hsig
  refine Prod.ext rfl ?_
  dsimp only
  push_cast
  linear_combination (sdCtrl ctrl s * a * (Lam (lin (.row r Lx f)) s : ℚ) *
      (Lam (lin (.row r Lz f)) s : ℚ) +
    sdCtrl ctrl s * a * (rp.sigma : ℚ) * (uval (sidePlan Lx f rp).R s1 : ℚ) *
      (Lam (lin (.row r Lz f)) s : ℚ)) * hsigQ


private theorem n5_row_lam (r : List ℤ) (L : List Reg) (f : List Bool) (j : ℕ)
    (hj : support r = [j]) (s : ℕ → Bool) :
    Lam (lin (.row r L f)) s = r.getD j 0 * Lam (lin (.reg (L.getD j Reg.empty) (f.getD j false))) s := by
  rw [(lin_facts).2.2.1]
  have hjm : j ∈ support r := by rw [hj]; simp
  have hjl : j < r.length := by
    simp only [support, List.mem_filter, List.mem_range] at hjm; exact hjm.1
  apply Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hjl)
  intro k hk hkj
  have : r.getD k 0 = 0 := by
    by_contra hne
    have : k ∈ support r := by
      simp only [support, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨Finset.mem_range.1 hk, hne⟩
    rw [hj] at this
    simp at this
    exact hkj this
  rw [this]; simp

theorem point_B (l : ℕ) (ctrl : Option ℕ) (a : Angle) (r : List ℤ) (f : List Bool)
    (Lx Lz : List Reg) (rp : RowPlan) (hp : planRow r f = some rp) (j : ℕ)
    (hj : support r = [j]) (_hLx : Lx.length = r.length) (_hLz : Lz.length = r.length)
    (s : ℕ → Bool) :
    run (opsGate (evalPP l ctrl a (.row r Lx f) (.row r Lz f))) s =
      (s, sdCtrl ctrl s * a * (Lam (lin (.row r Lx f)) s : ℚ) * (Lam (lin (.row r Lz f)) s : ℚ)) := by
  obtain ⟨hd, hsig, habs, -, -⟩ := pl_planRow r f rp hp
  rw [hj] at hd
  have hdj : rp.d = j := by simpa using hd
  rw [hdj] at hsig
  rw [hsig] at habs
  have hev : evalPP l ctrl a (.row r Lx f) (.row r Lz f) =
      callChild l ctrl (a * ((r.getD j 0 : ℤ) : ℚ) * ((r.getD j 0 : ℤ) : ℚ))
        (Lx.getD j Reg.empty) (Lz.getD j Reg.empty) (f.getD j false) (f.getD j false) := by
    simp only [evalPP, evalPPz, norm, hj, habs, ite_true]
  rw [hev]
  obtain ⟨hfix, hph⟩ := call_child l ctrl (a * ((r.getD j 0 : ℤ) : ℚ) * ((r.getD j 0 : ℤ) : ℚ))
    (Lx.getD j Reg.empty) (Lz.getD j Reg.empty) (f.getD j false) (f.getD j false)
  refine Prod.ext (hfix s) ?_
  rw [hph s, n5_row_lam r Lx f j hj, n5_row_lam r Lz f j hj]
  push_cast
  ring

theorem point_run (k W : ℕ) (hk : 2 ≤ k) (hW : 1 ≤ W) (x z : Reg)
    (hx : k * W ≤ x.width) (hz : k * W ≤ z.width) (hdisj : List.Disjoint x.qubits z.qubits)
    (pt : Point) (hplan : (planRow (row k pt) (limbFlags k true)).isSome)
    (ctrl : Option ℕ) (hcx : ∀ c, ctrl = some c → c ∉ x.qubits)
    (hcz : ∀ c, ctrl = some c → c ∉ z.qubits) (l : ℕ) (α : Angle) (s : ℕ → Bool) :
    run (opsGate (evalPP l ctrl α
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
    exact point_B l ctrl α (row k pt) (limbFlags k true) (limbs x k W) (limbs z k W) rp hp j hj
      (by rw [hx1, hrl]) (by rw [hz1, hrl]) s
  · have hsupp : ∀ j, support (row k pt) ≠ [j] := fun j hj => h ⟨j, hj⟩
    refine point_A l ctrl α (row k pt) (limbFlags k true) (limbs x k W) (limbs z k W) rp hp hsupp
      (by rw [hx1, hrl]) (by rw [hz1, hrl]) hx3 hz3
      hx4 hz4 (by rw [hx2, hz2]; exact hdisj) ?_ s
    intro c hc
    rw [hx2, hz2]
    exact ⟨hcx c hc, hcz c hc⟩



private theorem n8_append (s : ℕ → Bool) (w : ℕ) (A B : List ℕ) (i : ℕ) :
    svalAux s w i (A ++ B) = svalAux s w i A + svalAux s w (i + A.length) B := by
  induction A generalizing i with
  | nil => simp [svalAux]
  | cons a A ih =>
    simp only [List.cons_append, svalAux, ih (i+1), List.length_cons]
    have : i + 1 + A.length = i + (A.length + 1) := by omega
    rw [this]; ring

private theorem n8_shift (s : ℕ → Bool) (w m : ℕ) (hm : m ≤ w) (l : List ℕ) (i : ℕ) :
    svalAux s w (m + i) l = 2 ^ m * svalAux s (w - m) i l := by
  induction l generalizing i with
  | nil => simp [svalAux]
  | cons a l ih =>
    simp only [svalAux]
    have e : m + i + 1 = m + (i + 1) := by omega
    rw [e, ih (i+1), mul_add]
    congr 1
    unfold bitWeight
    by_cases h : i + 1 = w - m
    · have h' : m + i + 1 = w := by omega
      simp only [h, h', ite_true]
      split_ifs <;> simp [pow_add]
    · have h' : ¬ (m + i + 1 = w) := by omega
      simp only [h, h', ite_false]
      split_ifs <;> simp [pow_add]

private theorem n8_unsigned (s : ℕ → Bool) (w : ℕ) (l : List ℕ) (i : ℕ) (h : i + l.length < w) :
    svalAux s w i l = uvalAux s i l := by
  induction l generalizing i with
  | nil => simp [svalAux, uvalAux]
  | cons a l ih =>
    simp only [List.length_cons] at h
    simp only [svalAux, uvalAux, ih (i+1) (by omega)]
    have : ¬ (i + 1 = w) := by omega
    simp [bitWeight, this]

private theorem n8_unshift (s : ℕ → Bool) (m : ℕ) (l : List ℕ) (i : ℕ) :
    uvalAux s (m + i) l = 2 ^ m * uvalAux s i l := by
  induction l generalizing i with
  | nil => simp [uvalAux]
  | cons a l ih =>
    simp only [uvalAux]
    have e : m + i + 1 = m + (i + 1) := by omega
    rw [e, ih (i+1), mul_add]
    split_ifs <;> simp [pow_add]

private theorem n8_lam (R : Reg) (sg : Bool) (s : ℕ → Bool) :
    Lam (lin (.reg R sg)) s =
      if sg then svalAux s R.qubits.length 0 R.qubits else uvalAux s 0 R.qubits := by
  have := lin_facts_wt R.qubits sg s
  simpa [lin, Reg.width] using this

private theorem n8_flags (k j : ℕ) (_hk : 1 ≤ k) :
    (limbFlags (k+1) true).getD (j+1) false = (limbFlags k true).getD j false := by
  by_cases hj : j < k
  · have h1 : j + 1 < k + 1 := by omega
    rw [List.getD_eq_getElem _ _ (by simp [limbFlags]; omega),
      List.getD_eq_getElem _ _ (by simp [limbFlags]; omega)]
    simp [limbFlags]
  · rw [List.getD_eq_default _ _ (by simp [limbFlags]; omega),
      List.getD_eq_default _ _ (by simp [limbFlags]; omega)]

private theorem n8_core (s : ℕ → Bool) (W : ℕ) (hW : 0 < W) : ∀ (k : ℕ), 1 ≤ k → ∀ (x : Reg),
    k * W ≤ x.width →
    svalAux s x.width 0 x.qubits = ∑ j ∈ Finset.range k, (2 : ℤ) ^ (j * W) *
      Lam (lin (.reg ((limbs x k W).getD j Reg.empty)
        ((limbFlags k true).getD j false))) s := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro x _
    simp [limbs, limbFlags, n8_lam, Reg.drop, Reg.width]
  | succ k hk ih =>
    intro x hx
    have hxw : (k+1) * W ≤ x.qubits.length := hx
    have hkW : k * W + W ≤ x.qubits.length := by nlinarith
    have hW1 : W ≤ k * W := by nlinarith
    rw [Finset.sum_range_succ']
    have hrec : ∀ j, (limbs x (k+1) W).getD (j+1) Reg.empty = (limbs (x.drop W) k W).getD j Reg.empty := by
      intro j; rw [n1_succ x k W hk]; simp
    have h0 : (limbs x (k+1) W).getD 0 Reg.empty = x.take W := by
      rw [n1_succ x k W hk]; simp
    have hf0 : (limbFlags (k+1) true).getD 0 false = false := by
      have : ¬ (0 = k) := by omega
      simp [limbFlags, this]
    simp only [hrec, n8_flags k _ hk, h0, hf0]
    have hdw : (x.drop W).width = x.width - W := by simp [Reg.width, Reg.drop]
    have hk1 : (k+1)*W = k*W + W := by ring
    have ih' := ih (x.drop W) (by rw [hdw]; omega)
    have e : ∀ j : ℕ, (2:ℤ) ^ ((j + 1) * W) = 2 ^ W * 2 ^ (j * W) := by
      intro j; rw [← pow_add]; congr 1; ring
    simp only [e, mul_assoc, ← Finset.mul_sum]
    rw [← ih', n8_lam (x.take W) false s]
    have hq : x.qubits = x.qubits.take W ++ x.qubits.drop W := (List.take_append_drop W _).symm
    have hlen : (x.qubits.take W).length = W := by simp; omega
    have hdw' : (x.drop W).qubits.length = x.qubits.length - W := by simp [Reg.drop]
    have hxwid : x.width = x.qubits.length := rfl
    have hs := n8_shift s x.width W (by omega) (x.qubits.drop W) 0
    rw [add_zero] at hs
    have hu := n8_unsigned s x.width (x.qubits.take W) 0 (by omega)
    have hsplit : svalAux s x.width 0 x.qubits =
        svalAux s x.width 0 (x.qubits.take W) + svalAux s x.width (0 + (x.qubits.take W).length)
          (x.qubits.drop W) := by
      conv_lhs => rw [hq]
      rw [n8_append]
    rw [hsplit, hu, hlen, zero_add, hs, hdw]
    simp [Reg.take, Reg.drop, Reg.width]
    ring

theorem sval_limbs (x : ExtReg) (k W : ℕ) (hk : 1 ≤ k) (hW : 0 < W) (hkW : k * W ≤ x.width)
    (s : ℕ → Bool) :
    sval x s = ∑ j ∈ Finset.range k, (2 : ℤ) ^ (j * W) *
      Lam (lin (.reg ((limbs x.active k W).getD j Reg.empty)
        ((limbFlags k true).getD j false))) s := by
  exact n8_core s W hW k hk x.active hkW

theorem tc_pure (k : ℕ) (hk : 2 ≤ k) (pts : List Point) (hpts : pts.length = q k)
    (hgood : GoodToomCookPoints k pts hpts) (A Bv : Fin k → ℤ) (B : ℚ) :
    ∑ i : Fin (q k),
      ToomCookMath.interpCoeff (interpEntry k) (ToomCookMath.listToFin pts hpts) B i *
        ((∑ a : Fin k, (((expectedRow (k := k) (ToomCookMath.listToFin pts hpts i) a * A a : ℤ)) : ℚ)) *
         (∑ b : Fin k, (((expectedRow (k := k) (ToomCookMath.listToFin pts hpts i) b * Bv b : ℤ)) : ℚ)))
      = (∑ a : Fin k, (A a : ℚ) * B ^ (a : ℕ)) * (∑ b : Fin k, (Bv b : ℚ) * B ^ (b : ℕ)) := by
  classical
  have hk1 : 1 < k := hk
  let polyCoeff : Fin (q k) → ℚ := fun l =>
    ∑ ij : Fin k × Fin k,
      if _h : ij.1.1 + ij.2.1 = l.1 then ((A ij.1 * Bv ij.2 : ℤ) : ℚ) else 0
  have hprod : ∀ (r : Fin k → ℚ) (X Z : Fin k → ℚ),
      (∑ a : Fin k, r a * X a) * (∑ b : Fin k, r b * Z b)
        = ∑ ij : Fin k × Fin k, (X ij.1 * Z ij.2) * (r ij.1 * r ij.2) := by
    intro r X Z
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl (fun ij _ => ?_)
    ring
  have hpoint : ∀ pt : Point,
      (∑ a : Fin k, (((expectedRow (k := k) pt a * A a : ℤ)) : ℚ)) *
        (∑ b : Fin k, (((expectedRow (k := k) pt b * Bv b : ℤ)) : ℚ))
      = ToomCookMath.evalAtPoint (q k) (interpEntry k) polyCoeff pt := by
    intro pt
    unfold ToomCookMath.evalAtPoint
    have h1 := hprod (fun a => ((expectedRow (k := k) pt a : ℤ) : ℚ))
      (fun a => (A a : ℚ)) (fun a => (Bv a : ℚ))
    have e1 : ∀ (X : Fin k → ℤ), (∑ a : Fin k, (((expectedRow (k := k) pt a * X a : ℤ)) : ℚ))
        = ∑ a : Fin k, ((expectedRow (k := k) pt a : ℤ) : ℚ) * (X a : ℚ) := by
      intro X; push_cast; rfl
    rw [e1 A, e1 Bv, h1]
    have h2 := sum_degree_group (k := k) hk1 (fun ij => ((A ij.1 * Bv ij.2 : ℤ) : ℚ))
      (fun l => interpEntry k pt l)
    simp only [polyCoeff]
    rw [h2]
    refine Finset.sum_congr rfl (fun ij _ => ?_)
    have h3 := expectedRow_mul_expectedRow_eq_interpEntry (k := k) hk1 pt ij.1 ij.2
    push_cast at h3 ⊢
    rw [← h3]
  have hrad : ToomCookMath.evalAtRadix (q k) polyCoeff B
      = (∑ a : Fin k, (A a : ℚ) * B ^ (a : ℕ)) * (∑ b : Fin k, (Bv b : ℚ) * B ^ (b : ℕ)) := by
    unfold ToomCookMath.evalAtRadix
    have h2 := sum_degree_group (k := k) hk1 (fun ij => ((A ij.1 * Bv ij.2 : ℤ) : ℚ))
      (fun l => B ^ (l : ℕ))
    simp only [polyCoeff]
    rw [h2, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl (fun ij _ => ?_)
    push_cast
    rw [pow_add]; ring
  rw [← hrad, ← ToomCookMath.interpCoeff_correct (row := interpEntry k)
    (pts := ToomCookMath.listToFin pts hpts) (B := B) (polyCoeff := polyCoeff)
    (GoodToomCookPoints.to_GoodInterpolationPoints (hpts := hpts) hgood)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hpoint]

private theorem n10_row_sum (k : ℕ) (pt : Point) (L : List Reg) (_hL : L.length = k) (s : ℕ → Bool) :
    (Lam (lin (.row (row k pt) L (limbFlags k true))) s : ℚ) =
      ∑ a : Fin k, (((expectedRow (k := k) pt a *
        Lam (lin (.reg (L.getD a Reg.empty) ((limbFlags k true).getD a false))) s : ℤ)) : ℚ) := by
  rw [(lin_facts).2.2.1]
  have hlen : (row k pt).length = k := by simp [row]
  rw [hlen]
  push_cast
  rw [Finset.sum_range (fun j => (((row k pt).getD j 0 : ℤ) : ℚ) *
    ((Lam (lin (.reg (L.getD j Reg.empty) ((limbFlags k true).getD j false))) s : ℤ) : ℚ))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 2
  have : a.1 < (row k pt).length := by simp [row]
  rw [List.getD_eq_getElem _ _ this]
  simp [row]

theorem tcid (T : ToomCookTable) (hgood : GoodToomCookPoints T.k T.pts T.hpts) (x z : ExtReg)
    (hW : 1 ≤ phaseLimbWidth x z T.k) (s : ℕ → Bool) :
    (sval x s : ℚ) * (sval z s : ℚ) =
      ∑ l ∈ Finset.range (q T.k), weight T x z l *
        (Lam (lin (.row (row T.k (T.pts.getD l (.int 0)))
          (limbs x.active T.k (phaseLimbWidth x z T.k)) (limbFlags T.k true))) s : ℚ) *
        (Lam (lin (.row (row T.k (T.pts.getD l (.int 0)))
          (limbs z.active T.k (phaseLimbWidth x z T.k)) (limbFlags T.k true))) s : ℚ) := by
  have hk2 : 2 ≤ T.k := T.hk
  have hk0 : 0 < T.k := by omega
  set W := phaseLimbWidth x z T.k with hWdef
  have hxW : T.k * W ≤ x.width := by
    calc T.k * W ≤ T.k * (x.width / T.k) :=
          Nat.mul_le_mul_left _ (le_trans (min_le_left _ _) le_rfl)
      _ ≤ x.width := Nat.mul_div_le _ _
  have hzW : T.k * W ≤ z.width := by
    calc T.k * W ≤ T.k * (z.width / T.k) :=
          Nat.mul_le_mul_left _ (min_le_right _ _)
      _ ≤ z.width := Nat.mul_div_le _ _
  have hxl := limbs_struct x.active T.k W (by omega) (by omega) hxW
  have hzl := limbs_struct z.active T.k W (by omega) (by omega) hzW
  let A : Fin T.k → ℤ := fun j =>
    Lam (lin (.reg ((limbs x.active T.k W).getD j Reg.empty) ((limbFlags T.k true).getD j false))) s
  let Bv : Fin T.k → ℤ := fun j =>
    Lam (lin (.reg ((limbs z.active T.k W).getD j Reg.empty) ((limbFlags T.k true).getD j false))) s
  have hsx : (sval x s : ℚ) = ∑ a : Fin T.k, (A a : ℚ) * ((2:ℚ)^W) ^ (a : ℕ) := by
    rw [sval_limbs x T.k W (by omega) (by omega) hxW s]
    push_cast
    rw [Finset.sum_range (fun j => ((2:ℚ) ^ (j * W)) *
      ((Lam (lin (.reg ((limbs x.active T.k W).getD j Reg.empty)
        ((limbFlags T.k true).getD j false))) s : ℤ) : ℚ))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp [A, pow_mul]
    ring
  have hsz : (sval z s : ℚ) = ∑ a : Fin T.k, (Bv a : ℚ) * ((2:ℚ)^W) ^ (a : ℕ) := by
    rw [sval_limbs z T.k W (by omega) (by omega) hzW s]
    push_cast
    rw [Finset.sum_range (fun j => ((2:ℚ) ^ (j * W)) *
      ((Lam (lin (.reg ((limbs z.active T.k W).getD j Reg.empty)
        ((limbFlags T.k true).getD j false))) s : ℤ) : ℚ))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp [Bv, pow_mul]
    ring
  rw [hsx, hsz, ← tc_pure T.k hk2 T.pts T.hpts hgood A Bv ((2:ℚ)^W)]
  rw [Finset.sum_range (fun l => weight T x z l *
        (Lam (lin (.row (row T.k (T.pts.getD l (.int 0)))
          (limbs x.active T.k W) (limbFlags T.k true))) s : ℚ) *
        (Lam (lin (.row (row T.k (T.pts.getD l (.int 0)))
          (limbs z.active T.k W) (limbFlags T.k true))) s : ℚ))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hw : weight T x z i = ToomCookMath.interpCoeff (interpEntry T.k)
      (ToomCookMath.listToFin T.pts T.hpts) ((2:ℚ)^W) i := by
    unfold weight
    rw [dite_eq_left i.2, cramerCoeffFromPtsWidth_eq_phaseCoeffFromPtsWidth T.pts T.hpts hgood,
      phaseCoeffFromPtsWidth_eq_interpCoeff T.pts T.hpts]
  have hpt : T.pts.getD i (.int 0) = ToomCookMath.listToFin T.pts T.hpts i := by
    have : (i : ℕ) < T.pts.length := by rw [T.hpts]; exact i.2
    rw [List.getD_eq_getElem _ _ this]
    simp [ToomCookMath.listToFin]
  rw [hw, hpt, n10_row_sum T.k _ _ hxl.1 s, n10_row_sum T.k _ _ hzl.1 s, mul_assoc]


theorem nodeOps_fold {N : Type} (g : N → List Op) (p : N → (ℕ → Bool) → ℚ) (ls : List N)
    (h : ∀ l ∈ ls, ∀ s, run (opsGate (g l)) s = (s, p l s)) (s : ℕ → Bool) :
    run (opsGate (ls.flatMap g)) s = (s, (ls.map fun l => p l s).sum) := by
  induction ls with
  | nil => simpa using alg_run_nil s
  | cons a t ih =>
    have ha := h a (by simp) s
    have ht := ih (fun l hl => h l (by simp [hl]))
    rw [List.flatMap_cons, alg_run_append, ha]
    simp only [ht, List.map_cons, List.sum_cons]


private theorem n12_core (T : ToomCookTable) (ctrl : Option ℕ) (φ : Angle) (x z : ExtReg)
    (hgood : GoodToomCookPoints T.k T.pts T.hpts) (hsh : Shaveable T x.width z.width)
    (hdisj : ExtReg.ActiveDisjoint x z)
    (hcx : ∀ c, ctrl = some c → c ∉ x.active.qubits)
    (hcz : ∀ c, ctrl = some c → c ∉ z.active.qubits) (s : ℕ → Bool) :
    run (opsGate (nodeOps T.k T.pts (weight T x z) ctrl φ x.active z.active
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
  unfold nodeOps
  simp only []
  rw [nodeOps_fold (fun l => evalPP l ctrl (φ * weight T x z l)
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
    exact point_run T.k (phaseLimbWidth x z T.k) hk2 hW x.active z.active hkx hkz hdq _ hpl
      ctrl hcx hcz l _ s'

theorem body_run (T : ToomCookTable) (φ : Angle) (x z : ExtReg)
    (hgood : GoodToomCookPoints T.k T.pts T.hpts) (hsh : Shaveable T x.width z.width)
    (hdisj : ExtReg.ActiveDisjoint x z) (s : ℕ → Bool) :
    run (body T φ x z) s = (s, φ * (sval x s : ℚ) * (sval z s : ℚ)) := by
  have h := n12_core T none φ x z hgood hsh hdisj (by simp) (by simp) s
  simpa [body, bodyOps, sdCtrl] using h

theorem cbody_run (T : ToomCookTable) (ctrl : ℕ) (φ : Angle) (x z : ExtReg)
    (hgood : GoodToomCookPoints T.k T.pts T.hpts) (hsh : Shaveable T x.width z.width)
    (hdisj : ExtReg.ActiveDisjoint x z) (hcx : ctrl ∉ x.active.qubits)
    (hcz : ctrl ∉ z.active.qubits) (s : ℕ → Bool) :
    run (cBody T ctrl φ x z) s =
      (s, if s ctrl then φ * (sval x s : ℚ) * (sval z s : ℚ) else 0) := by
  have h := n12_core T (some ctrl) φ x z hgood hsh hdisj (by simpa using hcx) (by simpa using hcz) s
  simp only [cBody, cBodyOps]
  rw [h]
  by_cases hs : s ctrl <;> simp [sdCtrl, hs]


/-! ## N14 lem:nv -/

open PolicySubmission.Policies in
theorem nv_shipped :
    (Shaveable BoardPP.Row6f036362302e.t0.table 8 8 ∧ Shaveable RefPp2048.t1.table 6 6) ∧
    (GoodToomCookPoints BoardPP.Row6f036362302e.t0.table.k BoardPP.Row6f036362302e.t0.table.pts
        BoardPP.Row6f036362302e.t0.table.hpts ∧
      GoodToomCookPoints RefPp2048.t1.table.k RefPp2048.t1.table.pts RefPp2048.t1.table.hpts) ∧
    (ExtReg.ActiveDisjoint (ExtReg.ofReg (Reg.interval 0 8)) (ExtReg.ofReg (Reg.interval 8 8)) ∧
      (∃ o ∈ bodyOps BoardPP.Row6f036362302e.t0.table 1
          (ExtReg.ofReg (Reg.interval 0 8)) (ExtReg.ofReg (Reg.interval 8 8)),
        (match o with | .child .. => true | _ => false) = true) ∧
      (∃ o ∈ bodyOps BoardPP.Row6f036362302e.t0.table 1
          (ExtReg.ofReg (Reg.interval 0 8)) (ExtReg.ofReg (Reg.interval 8 8)),
        (match o with | .tof .. => true | _ => false) = true)) := by
  refine ⟨⟨by decide +kernel, by decide +kernel⟩,
    ⟨BoardPP.Row6f036362302e.t0.good, RefPp2048.t1.good⟩, ?_, by decide +kernel, by decide +kernel⟩
  unfold ExtReg.ActiveDisjoint Disjoint
  rw [List.disjoint_left]
  show ∀ a, a ∈ (Reg.interval 0 8).qubits → a ∉ (Reg.interval 8 8).qubits
  decide +kernel


end AF
end Shor

/-! ## Reference-name aliases (P-AF2b `_judge/Reference.lean`) -/

namespace Shor
namespace AF

open Operations

/-- `lem:point`. -/
theorem evalPP_point_run (k W : ℕ) (hk : 2 ≤ k) (hW : 1 ≤ W) (x z : Reg)
    (hx : k * W ≤ x.width) (hz : k * W ≤ z.width) (hxz : x.qubits.Disjoint z.qubits)
    (pt : Point) (hpt : (AF.planRow (AF.row k pt) (AF.limbFlags k true)).isSome)
    (ctrl : Option ℕ) (hc : ∀ c, ctrl = some c → c ∉ x.qubits ∧ c ∉ z.qubits)
    (l : ℕ) (α : Angle) (s : ℕ → Bool) :
    AF.run (AF.opsGate (AF.evalPP l ctrl α
        (.row (AF.row k pt) (AF.limbs x k W) (AF.limbFlags k true))
        (.row (AF.row k pt) (AF.limbs z k W) (AF.limbFlags k true)))) s =
      (s, sdCtrl ctrl s * α *
        (Lam (AF.lin (.row (AF.row k pt) (AF.limbs x k W) (AF.limbFlags k true))) s : ℚ) *
        (Lam (AF.lin (.row (AF.row k pt) (AF.limbs z k W) (AF.limbFlags k true))) s : ℚ)) :=
  point_run k W hk hW x z hx hz hxz pt hpt ctrl (fun c h => (hc c h).1) (fun c h => (hc c h).2) l α s

/-- `lem:tcid`, as a `List.range` sum. -/
theorem sval_mul_eq_weighted_points (T : ToomCookTable) (hgood : GoodToomCookPoints T.k T.pts T.hpts)
    (x z : ExtReg) (hW : 1 ≤ phaseLimbWidth x z T.k) (s : ℕ → Bool) :
    (AF.sval x s : ℚ) * (AF.sval z s : ℚ) =
      ((List.range (q T.k)).map fun l =>
        AF.weight T x z l *
          (Lam (AF.lin (.row (AF.row T.k (T.pts.getD l (.int 0)))
            (AF.limbs x.active T.k (phaseLimbWidth x z T.k)) (AF.limbFlags T.k true))) s : ℚ) *
          (Lam (AF.lin (.row (AF.row T.k (T.pts.getD l (.int 0)))
            (AF.limbs z.active T.k (phaseLimbWidth x z T.k)) (AF.limbFlags T.k true))) s : ℚ)).sum := by
  rw [tcid T hgood x z hW s, Finset.sum_range, ← List.sum_ofFn, List.ofFn_eq_map, List.finRange_eq_pmap_range]
  simp [List.map_pmap]

/-- `thm:cbody`. -/
theorem cBody_run (T : ToomCookTable) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (hgood : GoodToomCookPoints T.k T.pts T.hpts) (hsh : AF.Shaveable T x.width z.width)
    (hxz : ExtReg.ActiveDisjoint x z) (hcx : ctrl ∉ x.active.qubits) (hcz : ctrl ∉ z.active.qubits)
    (s : ℕ → Bool) :
    AF.run (AF.cBody T ctrl phi x z) s =
      (s, if s ctrl then phi * (AF.sval x s : ℚ) * (AF.sval z s : ℚ) else 0) :=
  cbody_run T ctrl phi x z hgood hsh hxz hcx hcz s

/-- `lem:nv` (registers on qubits 0..7 and 8..15). -/
theorem body_nonvacuous :
    AF.Shaveable PolicySubmission.Policies.BoardPP.Row6f036362302e.t0.table 8 8 ∧
    AF.Shaveable PolicySubmission.Policies.RefPp2048.t1.table 6 6 ∧
    GoodToomCookPoints PolicySubmission.Policies.BoardPP.Row6f036362302e.t0.table.k
      PolicySubmission.Policies.BoardPP.Row6f036362302e.t0.table.pts
      PolicySubmission.Policies.BoardPP.Row6f036362302e.t0.table.hpts ∧
    GoodToomCookPoints PolicySubmission.Policies.RefPp2048.t1.table.k
      PolicySubmission.Policies.RefPp2048.t1.table.pts
      PolicySubmission.Policies.RefPp2048.t1.table.hpts ∧
    ExtReg.ActiveDisjoint (ExtReg.ofReg (Reg.interval 0 8)) (ExtReg.ofReg (Reg.interval 8 8)) ∧
    (AF.bodyOps PolicySubmission.Policies.BoardPP.Row6f036362302e.t0.table 1
        (ExtReg.ofReg (Reg.interval 0 8)) (ExtReg.ofReg (Reg.interval 8 8))).any
        (fun o => match o with | .child .. => true | _ => false) = true ∧
    (AF.bodyOps PolicySubmission.Policies.BoardPP.Row6f036362302e.t0.table 1
        (ExtReg.ofReg (Reg.interval 0 8)) (ExtReg.ofReg (Reg.interval 8 8))).any
        (fun o => match o with | .tof .. => true | _ => false) = true :=
  ⟨by decide, by decide, PolicySubmission.Policies.BoardPP.Row6f036362302e.t0.good,
    PolicySubmission.Policies.RefPp2048.t1.good,
    by simp only [ExtReg.ActiveDisjoint, Disjoint, ExtReg.ofReg]; rw [List.disjoint_left]; decide,
    by decide, by decide⟩

end AF
end Shor
