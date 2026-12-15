import ForShor.Extensions.VE2.NativeErase
import ForShor.Extensions.VE2.LoweredSimSteps
import ForShor.Extensions.VE2.LoweredFibers
import ForShor.Extensions.VE2.RevGate

/-!
# M1: erase with a different physical bank encoding

`B` is the physical bank word at the full address; the compact reference still uses `s.B`.
`retag` is a comparison map on states, not an extra operation in the native program. The
input relation compares amplitudes *before* taking probabilities, including branch phases.
-/

set_option warningAsError true

open Shor Shor.W1

namespace Shor.VE2.Native.PhysicalErase

variable {η : ℝ} (s : Setup η) (B : ℕ → ℕ)

/-- XOR lookup is a witness to the patched clearing premise, not an implementation charge. -/
def xorBank : Gate := Lookup.lookupGate s.w.A s.bank s.w.anc B

/-- Replace only the reference junk with the physical junk on the loaded span. -/
def retag : Gate := Gate.adj s.qroamG ;; xorBank s B

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

private theorem xorKet (hB : ∀ v, B v < 2 ^ s.bank.width) (b : qs.Basis)
    (hc : RegEncoding.toNat s.w.anc b = 0) :
    qs.eval (xorBank s B) (qs.ket b) = qs.ket (Lookup.xorWrite s.bank (B (RegEncoding.toNat s.w.A b)) b) :=
  Lookup.eval_lookupGate_ket _ _ _ _ s.bank_A.symm s.w.A_anc s.bank_anc s.w.anc_width (fun v _ => hB v) b hc

theorem clearKet (hB : ∀ v, B v < 2 ^ s.bank.width) (b : qs.Basis)
    (hc : RegEncoding.toNat s.w.anc b = 0) (hb : RegEncoding.toNat s.bank b = B (RegEncoding.toNat s.w.A b)) :
    qs.eval (xorBank s B) (qs.ket b) = qs.ket (RegEncoding.writeNat s.bank 0 b) := by
  rw [xorKet s B hB b hc, Lookup.xorWrite, hb, Nat.xor_self]

variable [LowerGateClass qs] [MeasureClass qs]

theorem retagKet (hB : ∀ v, B v < 2 ^ s.bank.width) (b : qs.Basis) (hp : s.sf_P qs b) :
    qs.eval (retag s B) (qs.ket b) = qs.ket (RegEncoding.writeNat s.bank (B (RegEncoding.toNat s.w.A b)) b) := by
  obtain ⟨hq, ha⟩ := s.sf_N3_clean qs b hp
  rw [retag, QSemantics.eval_seq, s.sf_N3_adj qs b hp, xorKet s B hB _ hq.1, Lookup.xorWrite,
    RegEncoding.toNat_writeNat_of_lt _ _ _ (by simp [ASize]), ha, Nat.zero_xor, writeNat_same qs]

/-- On a coherent sum, retagging gives the physical erase domain and both clears agree.
The address, workspace and both erase leases remain unchanged by a bank write. -/
theorem loaded (hB : ∀ v, B v < 2 ^ s.bank.width) (oh anc : Reg)
    (d4 : s.bank.qubits.Disjoint oh.qubits) (d5 : s.bank.qubits.Disjoint anc.qubits)
    {φ : qs.State} (h : CleanClosure (fun b => s.sf_P qs b ∧ RegEncoding.toNat oh b = 0 ∧
      RegEncoding.toNat anc b = 0) φ) :
    CleanClosure (fun b => RegEncoding.toNat s.bank b = B (RegEncoding.toNat s.w.A b) ∧
      RegEncoding.toNat oh b = 0 ∧ RegEncoding.toNat anc b = 0 ∧ RegEncoding.toNat s.w.anc b = 0)
        (qs.eval (retag s B) φ) ∧
    qs.eval (xorBank s B) (qs.eval (retag s B) φ) = qs.eval (Gate.adj s.qroamG) φ := by
  induction h with
  | zero => simp only [QSemantics.eval_zero]; exact ⟨.zero, trivial⟩
  | ket b hb =>
    rw [retagKet s B hB b hb.1]
    have hbank : RegEncoding.toNat s.bank (RegEncoding.writeNat s.bank (B (RegEncoding.toNat s.w.A b)) b) =
        B (RegEncoding.toNat s.w.A (RegEncoding.writeNat s.bank (B (RegEncoding.toNat s.w.A b)) b)) := by
      rw [Lookup.toNat_writeNat_disjoint s.bank_A.symm, RegEncoding.toNat_writeNat_of_lt _ _ _ (hB _)]
    have hc : RegEncoding.toNat s.w.anc (RegEncoding.writeNat s.bank (B (RegEncoding.toNat s.w.A b)) b) = 0 := by
      rw [Lookup.toNat_writeNat_disjoint s.bank_anc.symm]; exact hb.1.2.1
    refine ⟨.ket _ ⟨hbank, ?_, ?_, hc⟩, ?_⟩
    · rw [Lookup.toNat_writeNat_disjoint d4.symm]; exact hb.2.1
    · rw [Lookup.toNat_writeNat_disjoint d5.symm]; exact hb.2.2
    · rw [clearKet s B hB _ hc hbank, writeNat_same qs, s.sf_N3_adj qs b hb.1]
  | add _ _ hx hy =>
    simp only [QSemantics.eval_add, hx.2, hy.2]
    exact ⟨.add hx.1 hy.1, trivial⟩
  | smul a _ hx =>
    simp only [QSemantics.eval_smul, hx.2]
    exact ⟨.smul a hx.1, trivial⟩

/-- Physical erase uses the parity of `B` for each measured `z`, while the compact
erase uses the parity of `s.B`. The only new amplitude factor is for AND slots. -/
theorem sim (oh anc : Reg) (hA2 : 2 ≤ s.w.A.width) (hoh : oh.width = 2 ^ (s.w.A.width / 2 + 1) - 2)
    (hanc : anc.width + 1 = s.w.A.width - s.w.A.width / 2)
    (d2 : s.w.A.qubits.Disjoint oh.qubits) (d3 : s.w.A.qubits.Disjoint anc.qubits)
    (d4 : s.bank.qubits.Disjoint oh.qubits) (d5 : s.bank.qubits.Disjoint anc.qubits)
    (d6 : oh.qubits.Disjoint anc.qubits) (hB : ∀ v, B v < 2 ^ s.bank.width)
    {K : ℕ} {π : List Bool} {amp : Record → ℂ} {Ψ Φ : MState qs}
    (hlow : ∀ x : Record, x.length ≠ K + π.length → Ψ x = 0)
    (hmain : ∀ y : Record, y.length ≠ K + nMain π → Φ y = 0)
    (hrel : ∀ x : Record, x.length = K + π.length → Ψ x = amp x • qs.eval (retag s B) (Φ (proj K π x)))
    (hcl : ∀ y, CleanClosure (fun b => s.sf_P qs b ∧ RegEncoding.toNat oh b = 0 ∧ RegEncoding.toNat anc b = 0)
      (Φ y)) :
    Sim K (π ++ List.replicate s.bank.width false ++ List.replicate (eraseAndSlots s.w.A.width) true)
      (fun x => amp (x.take (K + π.length)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ eraseAndSlots s.w.A.width)
      ((NProg.toX (eraseN s.w.A s.bank oh anc B (K + π.length))).eval Ψ)
      ((eraseX s.L s.bank s.fix (classical_fixGate _ _ _ _)).eval Φ) := by
  have pair := fun y => loaded s B hB oh anc d4 d5 (hcl y)
  obtain ⟨eA, eB⟩ := nativeEraseBlock_proof qs s.w.A s.bank oh anc B
    (fun b => RegEncoding.toNat s.w.anc b = 0) (xorBank s B) hA2 hoh hanc s.bank_A.symm d2 d3 d4 d5 d6
    hB (clearKet s B hB) (K + π.length) Ψ hlow (by
      intro x
      by_cases hx : x.length = K + π.length
      · rw [hrel x hx]; exact .smul _ (pair _).1
      · rw [hlow x hx]; exact .zero)
  have hP : ∀ y, CleanClosure (s.sf_P qs) (Φ y) := fun y => cc_mono (fun _ hb => hb.1) (hcl y)
  refine ⟨fun x hx => eB x (by simpa [Nat.add_assoc] using hx), fun y hy => ?_, fun x hx => ?_⟩
  · refine Shor.VE2.eval_support _ hmain y ?_
    rw [numMeas_eraseX s.L s.bank s.fix (classical_fixGate _ _ _ _)]
    rw [nMain_append, nMain_append, nMain_replicate_false, nMain_replicate_true] at hy
    omega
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
      eraseX_branch s _ Φ hmain hP _ z hz, hrel r hr, QSemantics.eval_smul, (pair _).2,
      List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      inv_sqrt_two_pow, smul_smul, smul_smul]
    congr 1; ring

omit [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs] in
/-- Sum every auxiliary continuation; no restriction to a chosen bank outcome. -/
theorem projectedLaw {K : ℕ} {π : List Bool} {amp : Record → ℂ} {Ξ Χ : MState qs}
    (hn : FiberNorm K π amp)
    (hs : Sim K (π ++ List.replicate s.bank.width false ++ List.replicate (eraseAndSlots s.w.A.width) true)
      (fun x => amp (x.take (K + π.length)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ eraseAndSlots s.w.A.width) Ξ Χ)
    (sel : Record → ℕ) :
    lawSel (sel ∘ proj K (π ++ List.replicate s.bank.width false ++
      List.replicate (eraseAndSlots s.w.A.width) true)) Ξ = lawSel sel Χ :=
  hs.projected_law (hn.erase _ _) sel

end Shor.VE2.Native.PhysicalErase

#print axioms Shor.VE2.Native.PhysicalErase.retagKet
#print axioms Shor.VE2.Native.PhysicalErase.loaded
#print axioms Shor.VE2.Native.PhysicalErase.sim
#print axioms Shor.VE2.Native.PhysicalErase.projectedLaw
