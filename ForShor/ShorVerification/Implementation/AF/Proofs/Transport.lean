import ForShor.ShorVerification.Implementation.AF.Bits
import ForShor.ShorVerification.Implementation.AF.Adder
import ForShor.ShorVerification.Implementation.PhaseProduct.Proofs.NaiveLeaf

/-!
# Ancilla-free phase products: bit-level transport (package P-AF1, claims T1.1–T1.3)

Promoted 2026-12-10 from the sketch-first run `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF1/run1`
(`lean/Final.lean`; CHECK 6/6, FIDELITY faithful, reference judge 6/6 faithful). The run's declarations are kept
verbatim; the section at the end adds the package's reference names (`build_scope/packages/P-AF1/_judge/Reference.lean`)
as aliases, so later packages cite stable names.

| claim | run's name | reference name |
|---|---|---|
| `lem:sval` | `sval_eq_extToInt` | `sval_bits_eq_extToInt` |
| `lem:uval` | `uval_eq_toNat` | `uval_bits_eq_toNat` |
| `thm:frag-ket` | `eval_frag_ket` (`qs` implicit) | same name |
| `thm:frag-spp` | `eval_frag_spp` | `eval_eq_SPP_of_run` (`qs` explicit) |
| `thm:frag-cspp` | `eval_frag_cspp` | `eval_eq_CSPP_of_run` (`qs` explicit) |
| `lem:nv` | `nv` | `frag_spp_witness` (+ `frag_spp_witness_eval`) |
-/

namespace Shor
namespace AF

theorem svalAux_eq {Basis : Type*} [RegEncoding Basis] (b : Basis) (w : ℕ) :
    ∀ (qs : List ℕ) (i : ℕ),
      svalAux (fun q => RegEncoding.bit q b) w i qs
        = ((signedTermsAux w i qs).map (LowerGateClass.signedTermValue b)).sum := by
  intro qs
  induction qs with
  | nil => intro i; simp [svalAux, signedTermsAux]
  | cons q qs ih =>
      intro i
      simp only [svalAux, signedTermsAux, List.map_cons, List.sum_cons, ih]
      by_cases hb : RegEncoding.bit q b = true <;>
        simp [LowerGateClass.signedTermValue, LowerGateClass.basisBitInt, hb, bitWeight, signedBitWeight]

theorem sval_eq_extToInt {Basis : Type*} [RegEncoding Basis] (x : ExtReg) (b : Basis) :
    sval x (fun q => RegEncoding.bit q b) = extToInt x b := by
  rw [LowerGateClass.extToInt_eq_signedTerms_sum]
  exact svalAux_eq b x.width x.active.qubits 0

theorem uvalAux_shift (s : ℕ → Bool) :
    ∀ (qs : List ℕ) (i : ℕ), uvalAux s (i + 1) qs = 2 * uvalAux s i qs := by
  intro qs
  induction qs with
  | nil => intro i; simp [uvalAux]
  | cons q qs ih =>
      intro i
      simp only [uvalAux, ih]
      by_cases h : s q = true <;> simp [h, pow_succ]; ring

theorem uval_eq_toNat_aux {Basis : Type*} [RegEncoding Basis] (b : Basis) :
    ∀ (qs : List ℕ) (hnd : qs.Nodup),
      uvalAux (fun q => RegEncoding.bit q b) 0 qs
        = (RegEncoding.toNat (⟨qs, hnd⟩ : Reg) b : ℤ) := by
  intro qs
  induction qs with
  | nil =>
      intro hnd
      have hlt : RegEncoding.toNat (⟨[], hnd⟩ : Reg) b < 1 := by
        simpa [ASize, regSize, Reg.width] using
          RegEncoding.toNat_lt_ASize (r := (⟨[], hnd⟩ : Reg)) (b := b)
      have hz : RegEncoding.toNat (⟨[], hnd⟩ : Reg) b = 0 := by omega
      simp [uvalAux, hz]
  | cons q qs ih =>
      intro hnd
      have hnd' := List.nodup_cons.mp hnd
      have hqs : qs.Nodup := hnd'.2
      let tail : Reg := ⟨qs, hqs⟩
      have hdisj : Disjoint (qubitReg q) tail := by
        rw [Disjoint, List.disjoint_left]
        intro a ha hat
        have haq : a = q := by simpa [qubitReg, Reg.singleton] using ha
        subst a
        exact hnd'.1 hat
      have happ : Reg.append (qubitReg q) tail hdisj = (⟨q :: qs, hnd⟩ : Reg) := by
        simp [Reg.append, qubitReg, Reg.singleton, tail]
      have hread := RegEncoding.toNat_append (qubitReg q) tail hdisj b
      rw [happ] at hread
      have hread' :
          RegEncoding.toNat (⟨q :: qs, hnd⟩ : Reg) b
            = (RegEncoding.bit q b).toNat + 2 * RegEncoding.toNat tail b := by
        rw [hread, LowerGateClass.toNat_qubitReg_eq_bit]
        simp [ASize]
      rw [hread']
      simp only [uvalAux, uvalAux_shift, ih hqs]
      have ht : (↑(RegEncoding.toNat tail b) : ℤ) = ↑(RegEncoding.toNat (⟨qs, hqs⟩ : Reg) b) := rfl
      by_cases hb : RegEncoding.bit q b = true <;> simp [hb, ht]

theorem uval_eq_toNat {Basis : Type*} [RegEncoding Basis] (r : Reg) (b : Basis) :
    uval r (fun q => RegEncoding.bit q b) = (RegEncoding.toNat r b : ℤ) := by
  unfold uval
  exact uval_eq_toNat_aux b r.qubits r.nodup

end AF
end Shor

namespace Shor
namespace AF

section transport
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

private theorem bits_eq_of_forall {Basis : Type*} [RegEncoding Basis] (b : Basis) (s : ℕ → Bool)
    (h : ∀ q, RegEncoding.bit q b = s q) : s = fun q => RegEncoding.bit q b :=
  funext fun q => (h q).symm

theorem eval_frag_ket :
    ∀ (G : Gate), Frag G → ∀ b : qs.Basis, ∃ b' : qs.Basis,
      (∀ q, RegEncoding.bit q b' = (run G (fun q => RegEncoding.bit q b)).1 q) ∧
      qs.eval G (qs.ket b) =
        Complex.exp (((Angle.toReal (run G (fun q => RegEncoding.bit q b)).2 : ℝ) : ℂ) * Complex.I)
          • qs.ket b' := by
  intro G
  induction G with
  | id =>
      intro _ b
      refine ⟨b, fun q => rfl, ?_⟩
      simp [run, GateSemanticsCore.eval_id]
  | seq U V ihU ihV =>
      intro hF b
      obtain ⟨b1, hb1, he1⟩ := ihU hF.1 b
      obtain ⟨b2, hb2, he2⟩ := ihV hF.2 b1
      refine ⟨b2, ?_, ?_⟩
      · intro q
        have := hb2 q
        have e : (fun q => RegEncoding.bit q b1) = (run U (fun q => RegEncoding.bit q b)).1 :=
          funext hb1
        rw [e] at this
        simpa [run] using this
      · have e : (fun q => RegEncoding.bit q b1) = (run U (fun q => RegEncoding.bit q b)).1 :=
          funext hb1
        rw [e] at he2
        rw [show qs.eval (U ;; V) (qs.ket b) = qs.eval V (qs.eval U (qs.ket b)) from
          GateSemanticsCore.eval_seq U V _]
        rw [he1, show ∀ (a : ℂ) (ψ : qs.State), qs.eval V (a • ψ) = a • qs.eval V ψ from
          fun a ψ => GateSemanticsCore.eval_smul V a ψ, he2, smul_smul, ← Complex.exp_add]
        simp only [run, Angle.toReal_add]
        congr 2
        push_cast
        ring
  | X q =>
      intro _ b
      refine ⟨RegEncoding.writeNat (qubitReg q) (if RegEncoding.bit q b then 0 else 1) b, ?_, ?_⟩
      · intro p
        by_cases hp : p = q
        · subst hp
          rw [bit_writeNat_qubitReg _ _ _ (by split <;> simp)]
          by_cases hb : RegEncoding.bit p b = true <;> simp [run, flip, hb]
        · rw [RegEncoding.bit_writeNat_out _ _ _ _ (by simpa [qubitReg, Reg.singleton] using hp)]
          simp [run, flip, Function.update_of_ne hp]
      · rw [PauliXSemantics.eval_X_ket]
        simp [run]
  | CNOT c t =>
      intro _ b
      refine ⟨cnotBasis c t b, ?_, ?_⟩
      · intro p
        by_cases hpt : p = t
        · subst hpt
          by_cases hct : c = p
          · subst hct; simp [run, cnotBasis]
          · rw [LowerGateClass.bit_cnotBasis_target_of_ne c p b hct]
            by_cases hc : RegEncoding.bit c b = true <;> simp [run, hct, hc, flip]
        · rw [LowerGateClass.bit_cnotBasis_of_ne_target c t p b hpt]
          by_cases hct : c = t
          · simp [run, hct]
          · by_cases hc : RegEncoding.bit c b = true <;> simp [run, hct, hc, flip, Function.update_of_ne hpt]
      · rw [ClassicalReversibleSemantics.eval_CNOT_ket]
        simp only [run]
        split_ifs <;> simp
  | Toffoli a c t =>
      intro _ b
      refine ⟨toffoliBasis a c t b, ?_, ?_⟩
      · intro p
        by_cases hpt : p = t
        · subst hpt
          by_cases hbad : a = c ∨ a = p ∨ c = p
          · have : toffoliBasis a c p b = b := by simp [toffoliBasis, hbad]
            rw [this]; simp [run, hbad]
          · push Not at hbad
            rw [LowerGateClass.bit_toffoliBasis_target_of_distinct a c p b hbad.1 hbad.2.1 hbad.2.2]
            by_cases h : RegEncoding.bit a b = true ∧ RegEncoding.bit c b = true <;>
              simp [run, hbad, h, flip]
        · rw [LowerGateClass.bit_toffoliBasis_of_ne_target a c t p b hpt]
          by_cases hbad : a = c ∨ a = t ∨ c = t
          · simp [run, hbad]
          · by_cases h : RegEncoding.bit a b = true ∧ RegEncoding.bit c b = true <;>
              simp [run, hbad, h, flip, Function.update_of_ne hpt]
      · rw [ClassicalReversibleSemantics.eval_Toffoli_ket]
        simp only [run]
        split_ifs <;> simp
  | SignedPhaseProd phi x z =>
      intro _ b
      refine ⟨b, fun q => rfl, ?_⟩
      rw [PhaseSemantics.eval_SignedPhaseProd_ket]
      simp only [run, sval_eq_extToInt, Angle.toReal]
      congr 2
      push_cast
      ring
  | CSignedPhaseProd c phi x z =>
      intro _ b
      refine ⟨b, fun q => rfl, ?_⟩
      rw [PhaseSemantics.eval_CSignedPhaseProd_ket]
      by_cases hc : RegEncoding.bit c b = true
      · simp only [run, hc, ite_true, sval_eq_extToInt, Angle.toReal]
        congr 2
        push_cast
        ring
      · simp [run, hc]
  | _ => intro h; exact absurd h (by simp [Frag])

end transport
end AF
end Shor

namespace Shor
namespace AF

section transport2
variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem eval_eq_of_ket (G H : Gate)
    (h : ∀ b : qs.Basis, qs.eval G (qs.ket b) = qs.eval H (qs.ket b)) (ψ : qs.State) :
    qs.eval G ψ = qs.eval H ψ := by
  have e0 : ∀ K : Gate, qs.eval K (0 : qs.State) = 0 := by
    intro K
    have := GateSemanticsCore.eval_smul (qs := qs) K (0 : ℂ) (0 : qs.State)
    simpa using this
  refine QSemantics.state_induction (fun ψ => qs.eval G ψ = qs.eval H ψ) ?_ ?_ ?_ h ψ
  · simp only [e0]
  · intro ψ φ h1 h2
    simp only [GateSemanticsCore.eval_add, h1, h2]
  · intro a ψ h1
    simp only [GateSemanticsCore.eval_smul, h1]

theorem eval_frag_spp (G : Gate) (hF : Frag G) (phi : Angle) (x z : ExtReg)
    (h : ∀ s : ℕ → Bool, run G s = (s, phi * (sval x s : ℚ) * (sval z s : ℚ))) (ψ : qs.State) :
    qs.eval G ψ = qs.eval (Gate.SignedPhaseProd phi x z) ψ := by
  refine eval_eq_of_ket G _ ?_ ψ
  intro b
  obtain ⟨b', hb', he⟩ := eval_frag_ket (qs := qs) G hF b
  have hr := h (fun q => RegEncoding.bit q b)
  have hbb : b' = b := RegEncoding.basis_ext _ _ (fun q => by rw [hb' q, hr])
  subst hbb
  rw [he, hr, PhaseSemantics.eval_SignedPhaseProd_ket]
  simp only [sval_eq_extToInt, Angle.toReal]
  congr 2
  push_cast
  ring

theorem eval_frag_cspp (G : Gate) (hF : Frag G) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (h : ∀ s : ℕ → Bool, run G s =
      (s, if s ctrl then phi * (sval x s : ℚ) * (sval z s : ℚ) else 0)) (ψ : qs.State) :
    qs.eval G ψ = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ := by
  refine eval_eq_of_ket G _ ?_ ψ
  intro b
  obtain ⟨b', hb', he⟩ := eval_frag_ket (qs := qs) G hF b
  have hr := h (fun q => RegEncoding.bit q b)
  have hbb : b' = b := RegEncoding.basis_ext _ _ (fun q => by rw [hb' q, hr])
  subst hbb
  rw [he, hr, PhaseSemantics.eval_CSignedPhaseProd_ket]
  by_cases hc : RegEncoding.bit ctrl b' = true
  · simp only [hc, ite_true, sval_eq_extToInt, Angle.toReal]
    congr 2
    push_cast
    ring
  · simp [hc]

end transport2

theorem nv (phi : Angle) :
    Frag (opsGate [.cnot 0 2, .tap phi 0 1, .cnot 0 2]) ∧
    ∀ s : ℕ → Bool, run (opsGate [.cnot 0 2, .tap phi 0 1, .cnot 0 2]) s =
      (s, phi * (sval (bitReg 0) s : ℚ) * (sval (bitReg 1) s : ℚ)) := by
  refine ⟨by simp [opsGate, Op.gate, Frag], ?_⟩
  intro s
  have k : ∀ (r : ℕ) (u : ℕ → Bool) (v : Bool), r ≠ 2 →
      sval (bitReg r) (Function.update u 2 v) = sval (bitReg r) u := by
    intro r u v hr
    simp [sval, bitReg, svalAux, ExtReg.ofReg, Reg.singleton, ExtReg.width, regSize, Reg.width,
      Function.update_of_ne hr]
  by_cases h0 : s 0 = true
  · simp [opsGate, Op.gate, run, h0, flip, k 0 s _ (by decide), k 1 s _ (by decide)]
  · simp [opsGate, Op.gate, run, h0]

end AF
end Shor

/-! ## Reference-name aliases (P-AF1 `_judge/Reference.lean`) -/

namespace Shor
namespace AF

universe u

/-- `lem:sval`. -/
theorem sval_bits_eq_extToInt {Basis : Type u} [RegEncoding Basis] (x : ExtReg) (b : Basis) :
    AF.sval x (fun q => RegEncoding.bit q b) = extToInt x b :=
  sval_eq_extToInt x b

/-- `lem:uval`. -/
theorem uval_bits_eq_toNat {Basis : Type u} [RegEncoding Basis] (r : Reg) (b : Basis) :
    AF.uval r (fun q => RegEncoding.bit q b) = (RegEncoding.toNat r b : ℤ) :=
  uval_eq_toNat r b

/-- `thm:frag-spp`. -/
theorem eval_eq_SPP_of_run (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    (G : Gate) (hG : AF.Frag G) (phi : Angle) (x z : ExtReg)
    (hrun : ∀ s : ℕ → Bool, AF.run G s = (s, phi * (AF.sval x s : ℚ) * (AF.sval z s : ℚ)))
    (ψ : qs.State) :
    qs.eval G ψ = qs.eval (Gate.SignedPhaseProd phi x z) ψ :=
  eval_frag_spp (qs := qs) G hG phi x z hrun ψ

/-- `thm:frag-cspp`. -/
theorem eval_eq_CSPP_of_run (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    (G : Gate) (hG : AF.Frag G) (ctrl : ℕ) (phi : Angle) (x z : ExtReg)
    (hrun : ∀ s : ℕ → Bool,
      AF.run G s = (s, if s ctrl then phi * (AF.sval x s : ℚ) * (AF.sval z s : ℚ) else 0))
    (ψ : qs.State) :
    qs.eval G ψ = qs.eval (Gate.CSignedPhaseProd ctrl phi x z) ψ :=
  eval_frag_cspp (qs := qs) G hG ctrl phi x z hrun ψ

/-- `lem:nv`. -/
theorem frag_spp_witness (phi : Angle) :
    AF.Frag (AF.opsGate [.cnot 0 2, .tap phi 0 1, .cnot 0 2]) ∧
      ∀ s : ℕ → Bool, AF.run (AF.opsGate [.cnot 0 2, .tap phi 0 1, .cnot 0 2]) s =
        (s, phi * (AF.sval (AF.bitReg 0) s : ℚ) * (AF.sval (AF.bitReg 1) s : ℚ)) :=
  nv phi

/-- `thm:frag-spp` at the witness (reference milestone M6b). -/
theorem frag_spp_witness_eval (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    (phi : Angle) (ψ : qs.State) :
    qs.eval (AF.opsGate [.cnot 0 2, .tap phi 0 1, .cnot 0 2]) ψ
      = qs.eval (Gate.SignedPhaseProd phi (AF.bitReg 0) (AF.bitReg 1)) ψ :=
  eval_eq_SPP_of_run qs _ (frag_spp_witness phi).1 phi _ _ (frag_spp_witness phi).2 ψ

end AF
end Shor
