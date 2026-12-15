/-
Provenance (VE-2 Q1 composition, lane VE-Q1, D8; by hand). The two measurement-bearing step lemmas of the window:
IF's measured U4 reset (guarded body, U4 `DERIVATION.md`) and the blocked measured erase.
-/
import ForShor.Extensions.VE2.LoweredBridge

/-!
# Simulation steps for the guarded U4 body and the erase

* `Sim.guard`: after the flag slot (pattern ending in `false`), the native `When (slot o) q` against lane ve's
  `ffLow (if last then G else id)`. Where the flag is 1 the AND slots carry `(1/√2)^{#AND}` and `q`'s coherent
  run must agree with `G`. Where it is 0 the skipped AND-adjoints still measure, which is IF's convention
  (`LoweredU4:8–10`), and only the all-zero outcome survives, with amplitude 1.
* `eraseX_branch`: lane ve's measured erase, branch by branch, is `(1/√2)^{|bank|}` times `†qroam` (VE-P19).
* `Sim.erase`: the native erase against lane ve's `eraseX`. The bank slots are shared and the AND slots are aux.
-/

open Shor Shor.W1

namespace Shor.VE2.Native

section

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

theorem proj_last {K : ℕ} {π : List Bool} {x : Record} (hx : x.length = K + (π ++ [false]).length) :
    (proj K (π ++ [false]) x).getLastD false = x.getD (K + π.length) false := by
  obtain ⟨x0, b, rfl⟩ : ∃ x0 b, x = x0 ++ [b] := by
    rcases List.eq_nil_or_concat x with h0 | ⟨x0, b, h1⟩
    · rw [h0] at hx; simp at hx
    · exact ⟨x0, b, by rw [h1, List.concat_eq_append]⟩
  have hl : x0.length = K + π.length := by
    rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton] at hx; omega
  rw [proj_append hl, show keepMain [false] [b] = [b] from rfl, ← hl]
  simp

/-- **The guarded step** (measured U4's conditional block). -/
theorem Sim.guard {K : ℕ} {π : List Bool} {amp : Record → ℂ} {Ψ Φ : MState qs}
    (h : Sim K (π ++ [false]) amp Ψ Φ) (q : NProg) (hq : NProg.Pure q) (G : LowGate)
    (hT : ∀ y : Record, y.getLastD false = true →
      LowerGateClass.evalL (NProg.coh q) (Φ y) = LowerGateClass.evalL G (Φ y) ∧ AndOK q (Φ y))
    (hF : ∀ y : Record, y.getLastD false = false → ∀ t ∈ adjTargets q,
      CleanClosure (fun b => RegEncoding.bit t b = false) (Φ y)) :
    Sim K (π ++ [false] ++ List.replicate (NProg.numMeas q) true)
      (fun x => amp (x.take (K + π.length + 1)) *
        (if x.getD (K + π.length) false then ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ NProg.numMeas q
          else if x.drop (K + π.length + 1) = List.replicate (NProg.numMeas q) false then 1 else 0))
      ((NProg.when (fun r => r.getD (K + π.length) false) q).toX.eval Ψ)
      ((MGateX.ffLow fun r => if r.getLastD false then G else LowGate.id).eval Φ) := by
  set o := K + π.length
  have hn0 : K + (π ++ [false]).length = o + 1 := by simp [o]; omega
  have hf : ReadsSlot (fun r : Record => r.getD o false) o := fun x w hx => by
    simp only; rw [List.getD_append _ _ _ _ hx]
  have hT' : ∀ x : Record, x.length = o + 1 → x.getD o false = true → AndOK q (Ψ x) := by
    intro x hx hfx
    rw [h.rel x (by rw [hn0]; exact hx)]
    exact andOK_smul q _ (hT _ (by rw [proj_last (by rw [hn0]; exact hx)]; exact hfx)).2
  have hF' : ∀ x : Record, x.length = o + 1 → x.getD o false = false → ∀ t ∈ adjTargets q,
      CleanClosure (fun b => RegEncoding.bit t b = false) (Ψ x) := by
    intro x hx hfx t ht
    rw [h.rel x (by rw [hn0]; exact hx)]
    exact CleanClosure.smul _ (hF _ (by rw [proj_last (by rw [hn0]; exact hx)]; exact hfx) t ht)
  obtain ⟨gA, gB⟩ := guardedAnd (qs := qs) (fun r => r.getD o false) o hf q hq (o + 1) Ψ (by omega)
    (fun x hx => h.low x (by rw [hn0]; exact hx)) hT' hF'
  have eM : ∀ y, (MGateX.ffLow fun r => if r.getLastD false then G else LowGate.id).eval Φ y =
      LowerGateClass.evalL (if y.getLastD false then G else LowGate.id) (Φ y) := fun _ => rfl
  refine ⟨fun x hx => gB x (by rw [List.length_append, List.length_replicate, ← Nat.add_assoc, hn0] at hx; exact hx),
    fun y hy => ?_, fun x hx => ?_⟩
  · rw [eM, h.main y (by rwa [nMain_append, nMain_replicate_true, Nat.add_zero] at hy),
      MGate.lowGate_evalL_zero_state]
  · rw [List.length_append, List.length_replicate, ← Nat.add_assoc, hn0] at hx
    obtain ⟨x0, z, rfl, hx0, hz⟩ : ∃ x0 z : Record, x = x0 ++ z ∧ x0.length = o + 1 ∧ z.length = NProg.numMeas q :=
      ⟨x.take (o + 1), x.drop (o + 1), (List.take_append_drop _ x).symm, by simp; omega, by simp; omega⟩
    have hl : x0.length = K + (π ++ [false]).length := by rw [hn0]; exact hx0
    rw [gA x0 z hx0 hz, proj_append hl, keepMain_replicate_true, List.append_nil, eM, proj_last hl,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.getD_append _ _ _ _ (by omega), List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append, h.rel x0 hl]
    cases hfx : x0.getD o false
    · simp only [Bool.false_eq_true, ite_false, LowerGateClass.evalL_id]
      split_ifs <;> simp
    · simp only [ite_true]
      rw [LowerGateClass.evalL_smul, (hT _ (by rw [proj_last hl]; exact hfx)).1, smul_smul, mul_comm]

/-- **Lane ve's measured erase, branch by branch** (VE-P19). -/
theorem eraseX_branch {η : ℝ} (s : Setup η) (k : ℕ) (φ : MState qs) (hsupp : ∀ r : Record, r.length ≠ k → φ r = 0)
    (hP : ∀ r, CleanClosure (s.sf_P qs) (φ r)) (r z : Record) (hz : z.length = s.bank.width) :
    (eraseX s.L s.bank s.fix (classical_fixGate _ _ _ _)).eval φ (r ++ z) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ s.bank.width • qs.eval (Gate.adj s.qroamG) (φ r) := by
  have hz' : z.length = s.bank.qubits.length := hz
  have hR := Shor.VE2.sf_eval_measureList (qs := qs) s.bank.qubits
    ((MGateX.unitary (H_reg s.bank)).eval ((MGateX.unitary (Gate.adj s.qroamG)).eval φ)) r z hz'
  try simp only [MGateX.eval] at hR
  rw [Shor.VE2.Reference.ve_p19_main s qs k φ hsupp hP]
  simp only [Shor.VE2.auxBank, MGateX.eval]
  rw [hR, (Shor.VE2.Setup.sf_N5_closure s qs z hz (φ r) (hP r)).2]
  rfl

/-- **The erase step.** -/
theorem Sim.erase (hE : NativeEraseBlock qs) {η : ℝ} (s : Setup η) (oh anc : Reg)
    (hA2 : 2 ≤ s.w.A.width) (hoh : oh.width = 2 ^ (s.w.A.width / 2 + 1) - 2)
    (hanc : anc.width + 1 = s.w.A.width - s.w.A.width / 2)
    (d1 : s.w.A.qubits.Disjoint s.bank.qubits) (d2 : s.w.A.qubits.Disjoint oh.qubits)
    (d3 : s.w.A.qubits.Disjoint anc.qubits) (d4 : s.bank.qubits.Disjoint oh.qubits)
    (d5 : s.bank.qubits.Disjoint anc.qubits) (d6 : oh.qubits.Disjoint anc.qubits)
    (hB : ∀ v, s.B v < 2 ^ s.bank.width) {K : ℕ} {π : List Bool} {amp : Record → ℂ} {Ψ Φ : MState qs}
    (h : Sim K π amp Ψ Φ)
    (hcl : ∀ y, CleanClosure (fun b => s.sf_P qs b ∧ RegEncoding.toNat oh b = 0 ∧ RegEncoding.toNat anc b = 0)
      (Φ y)) :
    Sim K (π ++ List.replicate s.bank.width false ++ List.replicate (eraseAndSlots s.w.A.width) true)
      (fun x => amp (x.take (K + π.length)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ eraseAndSlots s.w.A.width)
      ((NProg.toX (eraseN s.w.A s.bank oh anc s.B (K + π.length))).eval Ψ)
      ((eraseX s.L s.bank s.fix (classical_fixGate _ _ _ _)).eval Φ) := by
  have hclΨ : ∀ r, CleanClosure (fun b => s.sf_P qs b ∧ RegEncoding.toNat oh b = 0 ∧ RegEncoding.toNat anc b = 0)
      (Ψ r) := by
    intro r
    by_cases hr : r.length = K + π.length
    · rw [h.rel r hr]; exact CleanClosure.smul _ (hcl _)
    · rw [h.low r hr]; exact CleanClosure.zero
  obtain ⟨eA, eB⟩ := erase_branch hE s oh anc hA2 hoh hanc d1 d2 d3 d4 d5 d6 hB (K + π.length) Ψ h.low hclΨ
  have hPΨ : ∀ r, CleanClosure (s.sf_P qs) (Ψ r) := fun r => cc_mono (fun b hb => hb.1) (hclΨ r)
  have hPΦ : ∀ y, CleanClosure (s.sf_P qs) (Φ y) := fun y => cc_mono (fun b hb => hb.1) (hcl y)
  refine ⟨fun x hx => eB x (by simpa [Nat.add_assoc] using hx), fun y hy => ?_, fun x hx => ?_⟩
  · refine Shor.VE2.eval_support _ h.main y ?_
    have e := Shor.VE2.numMeas_eraseX s.L s.bank s.fix (Shor.VE2.classical_fixGate _ _ _ _)
    rw [e]
    rw [nMain_append, nMain_append, nMain_replicate_false, nMain_replicate_true] at hy; omega
  · simp only [List.length_append, List.length_replicate] at hx
    obtain ⟨r, z, y, rfl, hr, hz, hy⟩ : ∃ r z y : Record, x = r ++ z ++ y ∧ r.length = K + π.length ∧
        z.length = s.bank.width ∧ y.length = eraseAndSlots s.w.A.width :=
      ⟨x.take (K + π.length), (x.drop (K + π.length)).take s.bank.width,
        (x.drop (K + π.length)).drop s.bank.width,
        by rw [List.append_assoc, List.take_append_drop, List.take_append_drop], by simp; omega,
        by simp; omega, by simp; omega⟩
    have hrz : (r ++ z).length = K + (π ++ List.replicate s.bank.width false).length := by simp; omega
    rw [eA r z y hr hz hy, proj_append hrz, keepMain_replicate_true, List.append_nil, proj_append hr,
      show keepMain (List.replicate s.bank.width false) z = z by rw [← hz]; exact keepMain_replicate_false z,
      eraseX_branch s _ Ψ h.low hPΨ r z hz,
      eraseX_branch s (K + nMain π) Φ h.main hPΦ _ z hz, h.rel r hr,
      List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      QSemantics.eval_smul, smul_smul, smul_smul, smul_smul]
    congr 1; ring

end

end Shor.VE2.Native
