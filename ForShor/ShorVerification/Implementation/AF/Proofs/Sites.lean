import ForShor.ShorVerification.Implementation.AF.Sites
import ForShor.ShorVerification.Implementation.QFT.Proofs.MacroSemantics
import ForShor.ShorVerification.Implementation.Lowerer.QFT
import ForShor.ShorVerification.Implementation.Lowerer.AFClosed
import ForShor.ShorVerification.Implementation.AF.Proofs.Transport
import ForShor.ShorVerification.Implementation.AF.Proofs.Node

/-!
# Ancilla-free consumer sites: proofs (package P-AF7a, A11, A12, J5)

Promoted 2026-12-10 from `campaigns/2026-12_ancilla-free-pp/sf_runs/P-AF7a/run1` (`lean/Final.lean`; CHECK 10/10,
FIDELITY faithful, reference judge 7/7 faithful). Run declarations verbatim, except that the run's top-level helpers
(`V`, `Good`, `blk`, `A11`, `A12_*`, `lowerQFTAF_correct`, …, declared directly in `Shor`) are wrapped in
`namespace Shor.AF7aH` (generic names must not sit in `Shor`); the claims stay in `Shor.AF7a`. The last section adds the
reference names of `build_scope/packages/P-AF7a/_judge/Reference.lean` in `Shor.AF`.
-/

namespace Shor
open AF

namespace AF7aH


theorem um : AF.UnextendMacroStmt := by
  intro rho ctrl phi x z ws
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [AF.unextend, AF.fullBoardAF, AF.unextendBy, AF.macroSite?, Gate.PhaseProdUsing, Gate.CPhaseProdUsing, Gate.PhaseProdWorkspace.xExt, Gate.PhaseProdWorkspace.zExt, ExtReg.withReserve, AF.stripUsingGate, AF.cStripUsingGate]

/-- generic: a Frag gate with run = (s, phase) acts diagonally on every ket -/
theorem ket_of_run (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    (G : Gate) (hG : Frag G) (e : (ℕ → Bool) → ℚ)
    (hrun : ∀ s, run G s = (s, e s)) (b : qs.Basis) :
    qs.eval G (qs.ket b) = Complex.exp (((Angle.toReal (e (fun q => RegEncoding.bit q b)) : ℝ) : ℂ) * Complex.I) • qs.ket b := by
  obtain ⟨b', hb', he⟩ := eval_frag_ket (qs := qs) G hG b
  have hr := hrun (fun q => RegEncoding.bit q b)
  have hbb : b' = b := RegEncoding.basis_ext _ _ (fun q => by rw [hb' q, hr])
  subst hbb
  rw [he, hr]

theorem A11 (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] :
    PhaseProdUsingAFKetStmt qs := by
  intro phi x z _ b
  have hc := call_child 0 none phi x z false false
  have hrun : ∀ s, run (opsGate (callChild 0 none phi x z false false)) s =
      (s, phi * (uval x s : ℚ) * (uval z s : ℚ)) := by
    intro s
    obtain ⟨hf, hp⟩ := hc
    refine Prod.ext (hf s) ?_
    rw [hp s]
    simp [sdCtrl, lin_facts.1]
  have := ket_of_run qs (Gate.PhaseProdUsingAF phi x z) (AFP3.n4_frag_opsGate _) _ hrun b
  rw [this]
  simp only [Angle.toReal]
  rw [uval_bits_eq_toNat, uval_bits_eq_toNat]
  congr 2
  push_cast
  ring

theorem A11c (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] :
    CPhaseProdUsingAFKetStmt qs := by
  intro ctrl phi x z _ _ _ b
  have hc := call_child 0 (some ctrl) phi x z false false
  have hrun : ∀ s, run (opsGate (callChild 0 (some ctrl) phi x z false false)) s =
      (s, if s ctrl then phi * (uval x s : ℚ) * (uval z s : ℚ) else 0) := by
    intro s
    obtain ⟨hf, hp⟩ := hc
    refine Prod.ext (hf s) ?_
    rw [hp s]
    by_cases h : s ctrl <;> simp [sdCtrl, lin_facts.1, h]
  have := ket_of_run qs (Gate.CPhaseProdUsingAF ctrl phi x z) (AFP3.n4_frag_opsGate _) _ hrun b
  rw [this]
  by_cases h : RegEncoding.bit ctrl b <;> simp [h, Angle.toReal, uval_bits_eq_toNat]
; (try (congr 2; ring))


theorem A11_ket (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (phi : Angle) (x z : Reg) (h : Disjoint x z) (b : qs.Basis) :
    qs.eval (Gate.PhaseProdUsingAF phi x z) (qs.ket b) =
      Complex.exp (((Angle.toReal phi : ℝ) : ℂ) * Complex.I *
        ((RegEncoding.toNat x b : ℂ) * (RegEncoding.toNat z b : ℂ))) • qs.ket b := A11 qs phi x z h b

section Strip
theorem uA_append (s : ℕ → Bool) (A B : List ℕ) (i : ℕ) :
    uvalAux s i (A ++ B) = uvalAux s i A + uvalAux s (i + A.length) B := by
  induction A generalizing i with
  | nil => simp [uvalAux]
  | cons a A ih =>
    simp only [List.cons_append, uvalAux, ih (i+1), List.length_cons]
    have : i + 1 + A.length = i + (A.length + 1) := by omega
    rw [this]; ring

theorem uA_shift (s : ℕ → Bool) (m : ℕ) (l : List ℕ) (i : ℕ) :
    uvalAux s (m + i) l = 2 ^ m * uvalAux s i l := by
  induction l generalizing i with
  | nil => simp [uvalAux]
  | cons a l ih =>
    simp only [uvalAux]
    have e : m + i + 1 = m + (i + 1) := by omega
    rw [e, ih (i+1), mul_add]
    split_ifs <;> simp [pow_add]

theorem sA_append (s : ℕ → Bool) (w : ℕ) (A B : List ℕ) (i : ℕ) :
    svalAux s w i (A ++ B) = svalAux s w i A + svalAux s w (i + A.length) B := by
  induction A generalizing i with
  | nil => simp [svalAux]
  | cons a A ih =>
    simp only [List.cons_append, svalAux, ih (i+1), List.length_cons]
    have : i + 1 + A.length = i + (A.length + 1) := by omega
    rw [this]; ring

theorem sA_shift (s : ℕ → Bool) (w m : ℕ) (hm : m ≤ w) (l : List ℕ) (i : ℕ) :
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

theorem sA_unsigned (s : ℕ → Bool) (w : ℕ) (l : List ℕ) (i : ℕ) (h : i + l.length < w) :
    svalAux s w i l = uvalAux s i l := by
  induction l generalizing i with
  | nil => simp [svalAux, uvalAux]
  | cons a l ih =>
    simp only [List.length_cons] at h
    simp only [svalAux, uvalAux, ih (i+1) (by omega)]
    have : ¬ (i + 1 = w) := by omega
    simp [bitWeight, this]

/-- value of a register: unsigned or signed -/
def V (R : Reg) (sg : Bool) (s : ℕ → Bool) : ℤ := Lam (lin (.reg R sg)) s

theorem V_eq (R : Reg) (sg : Bool) (s : ℕ → Bool) :
    V R sg s = if sg then svalAux s R.width 0 R.qubits else uvalAux s 0 R.qubits := by
  unfold V
  cases sg
  · simp [lin_facts.1, uval]
  · simp [lin_facts.2.1, sval, ExtReg.ofReg, ExtReg.width, regSize]

theorem V_split (R : Reg) (sg : Bool) (w : ℕ) (hw : w < R.width) (s : ℕ → Bool) :
    V R sg s = V (R.take w) false s + 2 ^ w * V (R.drop w) sg s := by
  have hq : R.qubits = R.qubits.take w ++ R.qubits.drop w := (List.take_append_drop w _).symm
  have hlen : (R.qubits.take w).length = w := by
    have : w ≤ R.qubits.length := le_of_lt hw
    simp; omega
  have hW : R.width = R.qubits.length := rfl
  have hdw : (R.drop w).width = R.width - w := by simp [Reg.width, Reg.drop]
  rw [V_eq, V_eq (R.take w), V_eq (R.drop w)]
  cases sg
  · simp only [Bool.false_eq_true, ite_false, Reg.take, Reg.drop]
    conv_lhs => rw [hq]
    rw [uA_append, hlen, zero_add]
    have := uA_shift s w (R.qubits.drop w) 0
    rw [add_zero] at this
    rw [this]
  · simp only [ite_true, Reg.take, Reg.drop] 
    conv_lhs => rw [hq]
    rw [sA_append, hlen, zero_add]
    have h1 := sA_shift s R.width w (le_of_lt hw) (R.qubits.drop w) 0
    rw [add_zero] at h1
    have h2 := sA_unsigned s R.width (R.qubits.take w) 0 (by rw [hlen]; omega)
    rw [h1, h2]
    simp [Reg.width]

theorem Reg_ext' {R S : Reg} (h : R.qubits = S.qubits) : R = S := by
  cases R; cases S; simp at h; subst h; rfl

theorem drop_drop' (X : Reg) (a b : ℕ) : (X.drop a).drop b = X.drop (a + b) :=
  Reg_ext' (by simp [Reg.drop, List.drop_drop])

theorem drop_zero' (X : Reg) : X.drop 0 = X := Reg_ext' (by simp [Reg.drop])

def blk (w k : ℕ) (X : Reg) (b : ℕ) : Reg :=
  if b + 1 < k then (X.drop (b * w)).take w else X.drop ((k - 1) * w)

theorem V_blocks (w : ℕ) (_hw : 0 < w) : ∀ k, 1 ≤ k → ∀ (X : Reg) (sg : Bool) (s : ℕ → Bool),
    (k - 1) * w < X.width →
    V X sg s = ∑ b ∈ Finset.range k, (2 : ℤ) ^ (b * w) * V (blk w k X b) (sg && decide (b + 1 = k)) s := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro X sg s _
    simp [blk, drop_zero']
  | succ k hk ih =>
    intro X sg s hX
    have hwX : w < X.width := by
      have : w ≤ k * w := Nat.le_mul_of_pos_left w hk
      simpa using lt_of_le_of_lt (by simpa using this) hX
    rw [V_split X sg w hwX s, Finset.sum_range_succ']
    have hdw : (X.drop w).width = X.width - w := by simp [Reg.width, Reg.drop]
    have ih' := ih (X.drop w) sg s (by
      rw [hdw]
      have : (k + 1 - 1) * w = (k - 1) * w + w := by
        cases k with
        | zero => omega
        | succ k => simp [Nat.succ_mul]
      omega)
    rw [ih', Finset.mul_sum]
    have e0 : blk w (k + 1) X 0 = X.take w := by
      simp [blk, Nat.succ_lt_succ_iff.2 (show 0 < k from hk), Reg.drop, Reg.take]
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro b hb
      have eb : blk w (k + 1) X (b + 1) = blk w k (X.drop w) b := by
        unfold blk
        by_cases h : b + 1 < k
        · have h' : b + 1 + 1 < k + 1 := by omega
          rw [ite_eq_left h, ite_eq_left h', drop_drop']
          congr 2; ring
        · have h' : ¬ (b + 1 + 1 < k + 1) := by omega
          rw [ite_eq_right h, ite_eq_right h', drop_drop']
          congr 2
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simp [Nat.succ_mul]
          try ring
      have ef : decide (b + 1 + 1 = k + 1) = decide (b + 1 = k) := by simp
      rw [eb, ef, show (b + 1) * w = w + b * w by ring, pow_add]
      ring
    · have hk0 : k ≠ 0 := by omega
      rw [e0]; simp [hk0]

theorem V_zero (R : Reg) (h : R.width = 0) (sg : Bool) (s : ℕ → Bool) : V R sg s = 0 := by
  have : R.qubits = [] := List.length_eq_zero_iff.1 h
  simp [V, lin, this, Lam]

theorem ceil_blocks (wx w : ℕ) (hw : 0 < w) (h : w < wx) :
    1 ≤ (wx + w - 1) / w ∧ ((wx + w - 1) / w - 1) * w < wx := by
  have hdm := Nat.div_add_mod (wx + w - 1) w
  have hmod := Nat.mod_lt (wx + w - 1) hw
  generalize (wx + w - 1) / w = B at *
  generalize (wx + w - 1) % w = r at *
  have hc : w * B = B * w := Nat.mul_comm _ _
  constructor
  · by_contra hcon
    have : B = 0 := by omega
    subst this
    omega
  · rw [Nat.sub_one_mul]
    omega

def StripPost (ρ : ℚ) (ctrl : Option ℕ) (fuel : ℕ) : Prop :=
  ∀ (a : Angle) (X Z : Reg) (sx sz : Bool),
    AlgFix (stripOpsFuel ρ ctrl fuel a X Z sx sz) ∧
    ∀ s, (run (opsGate (stripOpsFuel ρ ctrl fuel a X Z sx sz)) s).2 =
      sdCtrl ctrl s * a * (V X sx s : ℚ) * (V Z sz s : ℚ)

theorem strip_core (ρ : ℚ) (ctrl : Option ℕ) (fuel : ℕ) (hρ : 1 ≤ ρ) (ih : StripPost ρ ctrl fuel)
    (a : Angle) (X Z : Reg) (sx sz : Bool) :
    let ops := if Z.width = 0 then [] else if (X.width : ℚ) ≤ ρ * (Z.width : ℚ) then callChild 0 ctrl a X Z sx sz
      else (List.range ((X.width + Z.width - 1) / Z.width)).flatMap fun b =>
          let w := Z.width
          let B := (X.width + w - 1) / w
          let blk := if b + 1 < B then (X.drop (b * w)).take w else X.drop ((B - 1) * w)
          stripOpsFuel ρ ctrl fuel (a * (2 : ℚ) ^ (b * w)) blk Z (sx && decide (b + 1 = B)) sz
    AlgFix ops ∧ ∀ s, (run (opsGate ops) s).2 = sdCtrl ctrl s * a * (V X sx s : ℚ) * (V Z sz s : ℚ) := by
  intro ops
  by_cases hz : Z.width = 0
  · have : ops = [] := by simp [ops, hz]
    rw [this]
    refine ⟨alg_fix_nil, fun s => ?_⟩
    simp [alg_run_nil, V_zero Z hz]
  · by_cases hr : (X.width : ℚ) ≤ ρ * (Z.width : ℚ)
    · have : ops = callChild 0 ctrl a X Z sx sz := by simp [ops, hz, hr]
      rw [this]
      obtain ⟨hf, hp⟩ := call_child 0 ctrl a X Z sx sz
      exact ⟨hf, fun s => by rw [hp s]; rfl⟩
    · have : ops = (List.range ((X.width + Z.width - 1) / Z.width)).flatMap fun b =>
          let w := Z.width
          let B := (X.width + w - 1) / w
          let blk := if b + 1 < B then (X.drop (b * w)).take w else X.drop ((B - 1) * w)
          stripOpsFuel ρ ctrl fuel (a * (2 : ℚ) ^ (b * w)) blk Z (sx && decide (b + 1 = B)) sz := by
        simp [ops, hz, hr]
      rw [this]
      refine ⟨alg_fix_flatMap _ _ (fun b => (ih _ _ _ _ _).1), fun s => ?_⟩
      have hzpos : 0 < Z.width := Nat.pos_of_ne_zero hz
      have hXZ : Z.width < X.width := by
        have : (Z.width : ℚ) < X.width := by
          have : (Z.width : ℚ) ≤ ρ * Z.width := by nlinarith [(Nat.cast_pos.2 hzpos : (0:ℚ) < Z.width)]
          linarith
        exact_mod_cast this
      obtain ⟨hB1, hcond⟩ := ceil_blocks X.width Z.width hzpos hXZ
      have hrun : ∀ b ∈ List.range ((X.width + Z.width - 1) / Z.width), ∀ s,
          run (opsGate ((fun b : ℕ =>
            let w := Z.width
            let B := (X.width + w - 1) / w
            let blk := if b + 1 < B then (X.drop (b * w)).take w else X.drop ((B - 1) * w)
            stripOpsFuel ρ ctrl fuel (a * (2 : ℚ) ^ (b * w)) blk Z (sx && decide (b + 1 = B)) sz) b)) s =
          (s, sdCtrl ctrl s * (a * (2 : ℚ) ^ (b * Z.width)) *
            (V (blk Z.width ((X.width + Z.width - 1) / Z.width) X b)
              (sx && decide (b + 1 = (X.width + Z.width - 1) / Z.width)) s : ℚ) * (V Z sz s : ℚ)) := by
        intro b hb s
        obtain ⟨hf, hp⟩ := ih (a * (2 : ℚ) ^ (b * Z.width)) (blk Z.width ((X.width + Z.width - 1) / Z.width) X b) Z
          (sx && decide (b + 1 = (X.width + Z.width - 1) / Z.width)) sz
        exact Prod.ext (hf s) (hp s)
      rw [nodeOps_fold _ _ _ hrun s]
      dsimp only
      have hV := V_blocks Z.width hzpos _ hB1 X sx s hcond
      have hVq : (V X sx s : ℚ) = ∑ b ∈ Finset.range ((X.width + Z.width - 1) / Z.width),
          (2 : ℚ) ^ (b * Z.width) * (V (blk Z.width ((X.width + Z.width - 1) / Z.width) X b)
            (sx && decide (b + 1 = (X.width + Z.width - 1) / Z.width)) s : ℚ) := by
        rw [hV]; push_cast; rfl
      have e : ∀ (n : ℕ) (g : ℕ → ℚ), ((List.range n).map g).sum = ∑ j ∈ Finset.range n, g j := by
        intro n g; simp [Finset.sum, Multiset.range]
      rw [e, hVq, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun b _ => by ring)

theorem strip_post (ρ : ℚ) (hρ : 1 ≤ ρ) (ctrl : Option ℕ) : ∀ fuel, StripPost ρ ctrl fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro a X Z sx sz
    obtain ⟨hf, hp⟩ := call_child 0 ctrl a X Z sx sz
    exact ⟨hf, fun s => by simp only [stripOpsFuel]; rw [hp s]; rfl⟩
  | succ f ih =>
    intro a X₀ Z₀ sx₀ sz₀
    by_cases hsw : X₀.width < Z₀.width
    · have := strip_core ρ ctrl f hρ ih a Z₀ X₀ sz₀ sx₀
      simp only [stripOpsFuel, hsw, decide_true, ite_true]
      refine ⟨this.1, fun s => ?_⟩
      rw [this.2 s]; ring
    · have := strip_core ρ ctrl f hρ ih a X₀ Z₀ sx₀ sz₀
      simp only [stripOpsFuel, hsw, decide_false, ite_false, Bool.false_eq_true]
      exact this

variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]

theorem eval_eq_of_run (G H : Gate) (hG : Frag G) (hH : Frag H) (h : ∀ s, run G s = run H s) (ψ : qs.State) :
    qs.eval G ψ = qs.eval H ψ := by
  refine eval_eq_of_ket G H (fun b => ?_) ψ
  obtain ⟨b1, hb1, e1⟩ := eval_frag_ket (qs := qs) G hG b
  obtain ⟨b2, hb2, e2⟩ := eval_frag_ket (qs := qs) H hH b
  have hb : b1 = b2 := RegEncoding.basis_ext _ _ (fun q => by rw [hb1 q, hb2 q, h])
  subst hb
  rw [e1, e2, h]

theorem stripOps_run (ρ : ℚ) (hρ : 1 ≤ ρ) (ctrl : Option ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool) :
    AlgFix (stripOps ρ ctrl a X Z sx sz) ∧ ∀ s, (run (opsGate (stripOps ρ ctrl a X Z sx sz)) s) =
      (s, sdCtrl ctrl s * a * (V X sx s : ℚ) * (V Z sz s : ℚ)) := by
  obtain ⟨hf, hp⟩ := strip_post ρ hρ ctrl (X.width + Z.width + 1) a X Z sx sz
  exact ⟨hf, fun s => Prod.ext (hf s) (hp s)⟩

theorem V_true (R : Reg) (s : ℕ → Bool) : (V R true s : ℤ) = sval (ExtReg.ofReg R) s := lin_facts.2.1 R s
theorem V_false (R : Reg) (s : ℕ → Bool) : (V R false s : ℤ) = uval R s := lin_facts.1 R s

theorem A12_strip (ρ : ℚ) : StripStmt qs ρ := by
  intro hρ φ x z _ ψ
  refine eval_eq_SPP_of_run qs _ (AFP3.n4_frag_opsGate _) φ x z (fun s => ?_) ψ
  have hp := (stripOps_run ρ hρ none φ x.active z.active true true).2 s
  show run (opsGate (stripOps ρ none φ x.active z.active true true)) s = _
  rw [hp, V_true, V_true]
  simp only [sdCtrl, one_mul]
  rfl

theorem A12_cstrip (ρ : ℚ) : CStripStmt qs ρ := by
  intro hρ c φ x z _ _ ψ
  refine eval_eq_CSPP_of_run qs _ (AFP3.n4_frag_opsGate _) c φ x z (fun s => ?_) ψ
  have hp := (stripOps_run ρ hρ (some c) φ x.active z.active true true).2 s
  show run (opsGate (stripOps ρ (some c) φ x.active z.active true true)) s = _
  rw [hp, V_true, V_true]
  by_cases h : s c <;> simp [sdCtrl, h]; rfl

theorem A12_using (ρ : ℚ) : StripUsingStmt qs ρ := by
  intro hρ φ x z _ ψ
  refine eval_eq_of_run qs _ _ (AFP3.n4_frag_opsGate _) (AFP3.n4_frag_opsGate _) (fun s => ?_) ψ
  show run (opsGate (stripOps ρ none φ x z false false)) s = run (opsGate (callChild 0 none φ x z false false)) s
  rw [(stripOps_run ρ hρ none φ x z false false).2 s]
  obtain ⟨hf, hp⟩ := call_child 0 none φ x z false false
  exact (Prod.ext (hf s) (by simp [hp s, V])).symm

theorem A12_cusing (ρ : ℚ) : CStripUsingStmt qs ρ := by
  intro hρ c φ x z _ _ _ ψ
  refine eval_eq_of_run qs _ _ (AFP3.n4_frag_opsGate _) (AFP3.n4_frag_opsGate _) (fun s => ?_) ψ
  show run (opsGate (stripOps ρ (some c) φ x z false false)) s = run (opsGate (callChild 0 (some c) φ x z false false)) s
  rw [(stripOps_run ρ hρ (some c) φ x z false false).2 s]
  obtain ⟨hf, hp⟩ := call_child 0 (some c) φ x z false false
  exact (Prod.ext (hf s) (by simp [hp s, V])).symm

theorem balance_AF (ρ : ℚ) : BalanceAFCorrectStmt qs ρ := by
  intro hρ G
  induction G with
  | seq U W ihU ihW =>
    intro hd ψ
    show qs.eval (balanceAF ρ U ;; balanceAF ρ W) ψ = qs.eval (U ;; W) ψ
    rw [QSemantics.eval_seq, QSemantics.eval_seq, ihU hd.1, ihW hd.2]
  | adj U ih =>
    intro hd ψ
    have e : ∀ φ, qs.eval (balanceAF ρ U) φ = qs.eval U φ := ih hd
    have hfwd : qs.eval (balanceAF ρ U) (qs.eval (Gate.adj U) ψ) = ψ := by
      rw [e, QSemantics.eval_apply_adj]
    show qs.eval (Gate.adj (balanceAF ρ U)) ψ = qs.eval (Gate.adj U) ψ
    conv_lhs => rw [← hfwd]
    rw [QSemantics.eval_adj_apply]
  | SignedPhaseProd φ x z => intro hd ψ; exact A12_strip qs ρ hρ φ x z hd ψ
  | CSignedPhaseProd q φ x z => intro hd ψ; exact A12_cstrip qs ρ hρ q φ x z hd.1 hd.2 ψ
  | _ => intros; rfl
end Strip

section QFTB
open Gate
universe u
variable (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
local macro "A11_ket'" : term => `(A11_ket qs)
lemma step2_PhaseProdUsing_after_QFT_right_AF
  (r : Reg) (b : qs.Basis) :
  let left  : Reg := leftReg r
  let right : Reg := rightReg r
  let A     : ℕ  := ASize left
  let B     : ℕ  := ASize right
  let phi   : Angle := 2 / ((A * B : ℕ) : ℚ)
  qs.eval
    (Gate.PhaseProdUsingAF
      phi
      left right)
    (qs.eval (Gate.QFT (ExtReg.ofReg right)) (qs.ket b)) = ((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) •
    ∑ kH : Fin B,
      ((qftPhase B (RegEncoding.toNat right b) kH.1)
        *
        (qftPhase (A*B) (RegEncoding.toNat left b) kH.1))
        • qs.ket (RegEncoding.writeNat right kH.1 b) := by
  dsimp only
  classical
  let left  : Reg := leftReg r
  let right : Reg := rightReg r
  let A : ℕ := ASize left
  let B : ℕ := ASize right
  let phi   : Angle := 2 / ((A * B : ℕ) : ℚ)
  have hAngle : Angle.toReal phi = (2 * Real.pi) / ((A * B : ℕ) : ℝ) := by
    simp only [phi, Angle.toReal]; push_cast; ring

  have hdisjLR : Disjoint left right := splitLeft_splitRight_disjoint (r := r) (m := halfSplitPoint r)

  have hQFTright :
      qs.eval (Gate.QFT (ExtReg.ofReg right)) (qs.ket b) = ((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) •
        ∑ kH : Fin B,
          (qftPhase B (RegEncoding.toNat right b) kH.1) •
            qs.ket (RegEncoding.writeNat right kH.1 b) := by
    simpa [ASize, B, right, -regSize_rightReg, -regSize_leftReg] using!
      (QFTSemantics.eval_QFT_ket (qs := qs) (r := ExtReg.ofReg right) (b := b))

  have phase_scalar_eq (kH : Fin B) :
      Complex.exp
        (((2 * Real.pi) / (A * B : ℝ)) * Complex.I *
          ((RegEncoding.toNat left (RegEncoding.writeNat right kH.1 b) : ℂ) *
            (RegEncoding.toNat right (RegEncoding.writeNat right kH.1 b) : ℂ)))
        =
      qftPhase (A*B) (RegEncoding.toNat left b) kH.1 := by
    have hdisj : Disjoint left right := splitLeft_splitRight_disjoint (r := r) (m := halfSplitPoint r)

    have hL :
        RegEncoding.toNat left (RegEncoding.writeNat right kH.1 b) = RegEncoding.toNat left b := by
      simpa using
        (RegEncoding.toNat_left_write_right
          (Basis := qs.Basis) (left := left) (right := right)
          hdisj (b := b) (yR := kH.1))

    have hR :
        RegEncoding.toNat right (RegEncoding.writeNat right kH.1 b) = kH.1 := by
      simpa using
        (RegEncoding.toNat_writeNat_of_lt
          (r := right) (v := kH.1) (b := b)
          (by
            subst B
            simpa [ASize] using! kH.isLt))

    have hmain :=
      exp_phaseProd_eq_qftPhase_of_casts
        (A := A) (B := B) (k1 := RegEncoding.toNat left b) (jR := kH.1)

    simpa [hL, hR, mul_assoc, mul_left_comm, mul_comm] using hmain

  calc
    qs.eval (Gate.PhaseProdUsingAF phi left right)
        (qs.eval (Gate.QFT (ExtReg.ofReg right)) (qs.ket b)) = qs.eval (Gate.PhaseProdUsingAF phi left right)
        (((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) •
          ∑ kH : Fin B,
            (qftPhase B (RegEncoding.toNat right b) kH.1) •
              qs.ket (RegEncoding.writeNat right kH.1 b)) := by
        simp [hQFTright]
    _ =
      ((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) •
        qs.eval (Gate.PhaseProdUsingAF phi left right)
          (∑ kH : Fin B,
            (qftPhase B (RegEncoding.toNat right b) kH.1) •
              qs.ket (RegEncoding.writeNat right kH.1 b)) := by
        simp [qs.eval_smul]
    _ =
      ((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) •
        ∑ kH : Fin B,
          qs.eval (Gate.PhaseProdUsingAF phi left right)
            ((qftPhase B (RegEncoding.toNat right b) kH.1) •
              qs.ket (RegEncoding.writeNat right kH.1 b)) := by
        simp [eval_sum_univ_qs]
    _ =
      ((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) •
        ∑ kH : Fin B,
          (qftPhase B (RegEncoding.toNat right b) kH.1) •
            qs.eval (Gate.PhaseProdUsingAF phi left right)
              (qs.ket (RegEncoding.writeNat right kH.1 b)) := by
        simp [qs.eval_smul]
    _ =
      ((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) •
        ∑ kH : Fin B,
          (qftPhase B (RegEncoding.toNat right b) kH.1) •
            (Complex.exp
              ((2 * Real.pi / (↑A * ↑B)) * Complex.I *
                ((RegEncoding.toNat left (RegEncoding.writeNat right kH.1 b) : ℂ) *
                  (RegEncoding.toNat right (RegEncoding.writeNat right kH.1 b) : ℂ))))
              • qs.ket (RegEncoding.writeNat right kH.1 b) := by
        congr
        funext kH
        rw [A11_ket qs phi left right hdisjLR (RegEncoding.writeNat right kH.1 b), hAngle]
        simp
    _ =
      ((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) •
        ∑ kH : Fin B,
          ((qftPhase B (RegEncoding.toNat right b) kH.1)
            *
            (qftPhase (A * B) (RegEncoding.toNat left b) kH.1))
            • qs.ket (RegEncoding.writeNat right kH.1 b) := by
        refine congrArg (fun t => ((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ) • t)) ?_
        refine Finset.sum_congr rfl ?_
        intro kH hkH
        have h := phase_scalar_eq kH
        simp [smul_smul, mul_assoc]
        have h' :
            Complex.exp
              (2 * ↑Real.pi / (↑A * ↑B) *
                (Complex.I *
                  (↑(RegEncoding.toNat left (RegEncoding.writeNat right (↑kH) b)) *
                    ↑(RegEncoding.toNat right (RegEncoding.writeNat right (↑kH) b)))))
              =
            qftPhase (A * B) (RegEncoding.toNat left b) ↑kH := by
          simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using h

        simp [h']


lemma step3_QFT_left_after_step2_AF
  (r : Reg) (b : qs.Basis) :
  let left  : Reg := leftReg r
  let right : Reg := rightReg r
  let A     : ℕ  := ASize left
  let B     : ℕ  := ASize right
  let phi   : Angle := 2 / ((A * B : ℕ) : ℚ)
  qs.eval (Gate.QFT (ExtReg.ofReg left))
    (qs.eval
      (Gate.PhaseProdUsingAF
        phi
        left right)
      (qs.eval (Gate.QFT (ExtReg.ofReg right)) (qs.ket b))) = (((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) *
   ((1 / Real.sqrt ((A : ℕ) : ℝ) : ℂ))) •
    ∑ kH : Fin B,
      ∑ kL : Fin A,
        ((qftPhase B (RegEncoding.toNat right b) kH.1)
          *
          (qftPhase (A*B) (RegEncoding.toNat left b) kH.1)
          *
          (qftPhase A (RegEncoding.toNat left b) kL.1))
          • qs.ket
              (RegEncoding.writeNat left kL.1
                (RegEncoding.writeNat right kH.1 b)) := by
  dsimp only
  classical
  let left  : Reg := leftReg r
  let right : Reg := rightReg r
  let A : ℕ := ASize left
  let B : ℕ := ASize right
  let phi   : Angle := 2 / ((A * B : ℕ) : ℚ)

  have eval_sum_univ_qs {α : Type} [Fintype α] (U : Gate) (f : α → qs.State) :
      qs.eval U (∑ a : α, f a) = ∑ a : α, qs.eval U (f a) := by
    classical
    simpa using (by
      refine Finset.induction_on (s := (Finset.univ : Finset α)) ?h0 ?hs
      · simp [qs.eval_zero]
      · intro a s ha hs
        simp [Finset.sum_insert ha, qs.eval_add, hs])

  have hstep2 :
      qs.eval
        (Gate.PhaseProdUsingAF
          phi
          left right)
          (qs.eval (Gate.QFT (ExtReg.ofReg right)) (qs.ket b)) = ((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) •
        ∑ kH : Fin B,
          ((qftPhase B (RegEncoding.toNat right b) kH.1)
            *
            (qftPhase (A*B) (RegEncoding.toNat left b) kH.1))
            • qs.ket (RegEncoding.writeNat right kH.1 b) := by
    simpa [left, right, A, B, phi] using
      (step2_PhaseProdUsing_after_QFT_right_AF
        (qs := qs) (r := r) (b := b))

  calc
    qs.eval (Gate.QFT (ExtReg.ofReg left))
        (qs.eval
          (Gate.PhaseProdUsingAF
            phi
            left right)
          (qs.eval (Gate.QFT (ExtReg.ofReg right)) (qs.ket b))) = qs.eval (Gate.QFT (ExtReg.ofReg left))
        (((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) •
          ∑ kH : Fin B,
            ((qftPhase B (RegEncoding.toNat right b) kH.1)
              *
              (qftPhase (A*B) (RegEncoding.toNat left b) kH.1))
              • qs.ket (RegEncoding.writeNat right kH.1 b)) := by
        simp [hstep2]
    _ =
      ((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) •
        qs.eval (Gate.QFT (ExtReg.ofReg left))
          (∑ kH : Fin B,
            ((qftPhase B (RegEncoding.toNat right b) kH.1)
              *
              (qftPhase (A*B) (RegEncoding.toNat left b) kH.1))
              • qs.ket (RegEncoding.writeNat right kH.1 b)) := by
        simp [qs.eval_smul]
    _ =
      ((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) •
        ∑ kH : Fin B,
          qs.eval (Gate.QFT (ExtReg.ofReg left))
            (((qftPhase B (RegEncoding.toNat right b) kH.1)
              *
              (qftPhase (A*B) (RegEncoding.toNat left b) kH.1))
              • qs.ket (RegEncoding.writeNat right kH.1 b)) := by
        simp [eval_sum_univ_qs]
    _ =
      ((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) •
        ∑ kH : Fin B,
          ((qftPhase B (RegEncoding.toNat right b) kH.1)
            *
            (qftPhase (A*B) (RegEncoding.toNat left b) kH.1)) •
          (qs.eval (Gate.QFT (ExtReg.ofReg left))
            (qs.ket (RegEncoding.writeNat right kH.1 b))) := by
        simp [qs.eval_smul, mul_smul]
    _ =
      ((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) •
        ∑ kH : Fin B,
          ((qftPhase B (RegEncoding.toNat right b) kH.1)
            *
            (qftPhase (A*B) (RegEncoding.toNat left b) kH.1)) •
          (((1 / Real.sqrt ((A : ℕ) : ℝ) : ℂ)) •
            ∑ kL : Fin A,
              (qftPhase A
                (RegEncoding.toNat left
                  (RegEncoding.writeNat right kH.1 b))
                kL.1) •
              qs.ket
                (RegEncoding.writeNat left kL.1
                  (RegEncoding.writeNat right kH.1 b))) := by
        congr 2
        funext kH
        congr 1
        simpa [ASize, A] using!
          (QFTSemantics.eval_QFT_ket (qs := qs) (r := ExtReg.ofReg left)
            (b := RegEncoding.writeNat right kH.1 b))
    _ =
      (((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) *
       ((1 / Real.sqrt ((A : ℕ) : ℝ) : ℂ))) •
        ∑ kH : Fin B,
          ∑ kL : Fin A,
            ((qftPhase B (RegEncoding.toNat right b) kH.1)
              *
              (qftPhase (A*B) (RegEncoding.toNat left b) kH.1)
              *
              (qftPhase A (RegEncoding.toNat left b) kL.1))
              • qs.ket
                  (RegEncoding.writeNat left kL.1
                    (RegEncoding.writeNat right kH.1 b)) := by
        simp [Finset.smul_sum,
              toNat_left_after_write_right (qs := qs) (r := r) (b := b),
              left, right, A, B,
              smul_smul, mul_assoc, mul_left_comm, mul_comm]


lemma eval_QFT_split_lowLeft_digitRev_ket_AF
  (qs : QSemantics)
  [RegEncoding qs.Basis]

  [GateSemanticsFacts qs] :
  ∀ (r : Reg)
    (b : qs.Basis),
    regSize r ≥ 2 →
    let left  : Reg := leftReg r
    let right : Reg := rightReg r
    let A     : ℕ := ASize left
    let B     : ℕ := ASize right
    let phi   : Angle := 2 / ((A * B : ℕ) : ℚ)
    qs.eval ((Gate.QFT (ExtReg.ofReg right)) ;;
             (Gate.PhaseProdUsingAF phi left right) ;;
             (Gate.QFT (ExtReg.ofReg left))) (qs.ket b) = (((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) *
     ((1 / Real.sqrt ((A : ℕ) : ℝ) : ℂ))) •
      ∑ kH : Fin B,
        ∑ kL : Fin A,
          qftPhase (A * B)
            (RegEncoding.toNat left b + A * RegEncoding.toNat right b) (B * kL.1 + kH.1)
            • qs.ket
                (RegEncoding.writeNat left kL.1
                  (RegEncoding.writeNat right kH.1 b)) := by
  intro r b hr
  dsimp only
  classical

  let left  : Reg := leftReg r
  let right : Reg := rightReg r
  let A     : ℕ := ASize left
  let B     : ℕ := ASize right
  let phi   : Angle := 2 / ((A * B : ℕ) : ℚ)

  have hstep :=
    step3_QFT_left_after_step2_AF
      (qs := qs) (r := r) (b := b)

  calc
    qs.eval ((Gate.QFT (ExtReg.ofReg right)) ;;
             (Gate.PhaseProdUsingAF phi left right) ;;
             (Gate.QFT (ExtReg.ofReg left))) (qs.ket b) = qs.eval (Gate.QFT (ExtReg.ofReg left))
        (qs.eval (Gate.PhaseProdUsingAF phi left right)
          (qs.eval (Gate.QFT (ExtReg.ofReg right)) (qs.ket b))) := by
        simp [qs.eval_seq]
    _ =
      (((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) *
       ((1 / Real.sqrt ((A : ℕ) : ℝ) : ℂ))) •
        ∑ kH : Fin B,
          ∑ kL : Fin A,
            ((qftPhase B (RegEncoding.toNat right b) kH.1)
              *
              (qftPhase (A * B) (RegEncoding.toNat left b) kH.1)
              *
              (qftPhase A (RegEncoding.toNat left b) kL.1))
              • qs.ket
                  (RegEncoding.writeNat left kL.1
                    (RegEncoding.writeNat right kH.1 b)) := by
        simpa [A, B, phi, Nat.cast_mul] using hstep
    _ =
      (((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) *
       ((1 / Real.sqrt ((A : ℕ) : ℝ) : ℂ))) •
        ∑ kH : Fin B,
          ∑ kL : Fin A,
            qftPhase (A * B)
              (RegEncoding.toNat left b + A * RegEncoding.toNat right b) (B * kL.1 + kH.1)
              • qs.ket
                  (RegEncoding.writeNat left kL.1
                    (RegEncoding.writeNat right kH.1 b)) := by
        refine congrArg
          (fun t =>
            (((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) *
             ((1 / Real.sqrt ((A : ℕ) : ℝ) : ℂ))) • t) ?_
        refine Finset.sum_congr rfl ?_
        intro kH hkH
        refine Finset.sum_congr rfl ?_
        intro kL hkL
        have hphase :
            (qftPhase B (RegEncoding.toNat right b) kH.1)
              *
              (qftPhase (A * B) (RegEncoding.toNat left b) kH.1)
              *
              (qftPhase A (RegEncoding.toNat left b) kL.1) = qftPhase (A * B)
              (RegEncoding.toNat left b + A * RegEncoding.toNat right b) (B * kL.1 + kH.1) := by
          exact
            step4_phase_combine_lowLeft
              (A := A) (B := B) (jL := RegEncoding.toNat left b) (jH := RegEncoding.toNat right b) (kL := kL.1)
              (kH := kH.1)
              (by
                subst A
                simp [ASize])
              (by
                subst B
                simp [ASize])
        simp [hphase]


lemma eval_QFT_split_ket_ofReg_AF
    (qs : QSemantics)
    [RegEncoding qs.Basis]
    [GateSemanticsFacts qs] :
    ∀ (r : Reg)
      (b : qs.Basis),
      regSize r ≥ 2 →
      let nTot  : ℕ := regSize r
      let m     : ℕ := nTot / 2
      let left  : Reg := leftReg r
      let right : Reg := rightReg r
      let phi : Angle := qftPhi nTot
      qs.eval
          (Gate.QFT (ExtReg.ofReg r)) (qs.ket b) = qs.eval
        ((Gate.QFT (ExtReg.ofReg right)) ;;
         Gate.PhaseProdUsingAF phi left right ;;
         (Gate.QFT (ExtReg.ofReg left)) ;;
         Gate.RadixReverse r m)
        (qs.ket b) := by
  intro r b hsz
  dsimp only
  classical

  let nTot : ℕ := regSize r
  let m : ℕ := nTot / 2
  let left : Reg := leftReg r
  let right : Reg := rightReg r
  let A : ℕ := ASize left
  let B : ℕ := ASize right
  let phi : Angle := qftPhi nTot

  have hm : m ≤ regSize r := by
    unfold m nTot
    exact Nat.div_le_self _ _

  have hleft_split : left = splitLeft r ⟨m, hm⟩ := by simp [left, leftReg, halfSplitPoint, m, nTot]

  have hright_split : right = splitRight r ⟨m, hm⟩ := by simp [right, rightReg, halfSplitPoint, m, nTot]

  have hA : A = ASize left := rfl
  have hB : B = ASize right := rfl

  have hAB : A * B = ASize r := by
    calc
      A * B =
          ASize (splitLeft r ⟨m, hm⟩) *
            ASize (splitRight r ⟨m, hm⟩) := by
              rw [hA, hB, hleft_split, hright_split]
      _ = ASize r := Asize_eq_lr (r := r) (m := m) hm

  have hAB_pow : A * B = 2 ^ regSize r := by simpa [ASize] using hAB

  have hPhi :
      phi = (2 : ℚ) / ((A * B : ℕ) : ℚ) := by
    unfold phi qftPhi
    rw [hAB_pow]
    push_cast
    ring

  let C : ℂ :=
    (((1 / Real.sqrt ((B : ℕ) : ℝ) : ℂ)) *
     ((1 / Real.sqrt ((A : ℕ) : ℝ) : ℂ)))

  have hDigit :
    qs.eval
        ((Gate.QFT (ExtReg.ofReg right)) ;;
         (Gate.PhaseProdUsingAF phi left right) ;;
         (Gate.QFT (ExtReg.ofReg left)))
        (qs.ket b) = C •
        ∑ kH : Fin B,
          ∑ kL : Fin A,
            qftPhase (A * B)
              (RegEncoding.toNat left b + A * RegEncoding.toNat right b) (B * kL.1 + kH.1)
              • qs.ket
                  (RegEncoding.writeNat left kL.1
                    (RegEncoding.writeNat right kH.1 b)) := by
    have h :=
      eval_QFT_split_lowLeft_digitRev_ket_AF
        (qs := qs) (r := r) (b := b) hsz
    simpa [nTot, m, left, right, A, B, phi, hPhi, C] using h

  have hAfterRev :
      qs.eval (Gate.RadixReverse r m)
        (qs.eval
          ((Gate.QFT (ExtReg.ofReg right)) ;;
           (Gate.PhaseProdUsingAF phi left right) ;;
           (Gate.QFT (ExtReg.ofReg left)))
          (qs.ket b)) = C •
        ∑ kH : Fin B,
          ∑ kL : Fin A,
            qftPhase (A * B)
              (RegEncoding.toNat left b + A * RegEncoding.toNat right b) (B * kL.1 + kH.1)
              • qs.ket
                  (RegEncoding.writeNat r
                    (B * kL.1 + kH.1)
                    b) := by
    rw [hDigit]
    exact
      eval_RadixReverse_digitRev_sum
        (qs := qs) (r := r) (m := m) (b := b) (left := left) (right := right) (A := A) (B := B) (C := C)
        hm hleft_split hright_split hA hB

  have hReindex :
      (∑ kH : Fin B,
          ∑ kL : Fin A,
            qftPhase (A * B)
              (RegEncoding.toNat left b + A * RegEncoding.toNat right b) (B * kL.1 + kH.1)
              • qs.ket
                  (RegEncoding.writeNat r
                    (B * kL.1 + kH.1)
                    b)) = ∑ y : Fin (A * B),
        qftPhase (A * B)
          (RegEncoding.toNat left b + A * RegEncoding.toNat right b)
          y.1
          • qs.ket (RegEncoding.writeNat r y.1 b) := by
    exact
      radix_reverse_reindex_sum
        (α := qs.State) (A := A) (B := B)
        (by
          subst B
          simp [ASize])
        (fun y : ℕ =>
          qftPhase (A * B)
            (RegEncoding.toNat left b + A * RegEncoding.toNat right b)
            y
            • qs.ket (RegEncoding.writeNat r y b))

  have hStandard :
      qs.eval (Gate.QFT (ExtReg.ofReg r)) (qs.ket b) = C •
        ∑ y : Fin (A * B),
          qftPhase (A * B)
            (RegEncoding.toNat left b + A * RegEncoding.toNat right b)
            y.1
            • qs.ket (RegEncoding.writeNat r y.1 b) := by
    exact
      eval_QFT_ket_as_split_sum
        (qs := qs) (r := r) (b := b) (m := m) (left := left) (right := right) (A := A) (B := B)
        hm hleft_split hright_split hA hB

  calc
    qs.eval (Gate.QFT (ExtReg.ofReg r)) (qs.ket b) = C •
        ∑ y : Fin (A * B),
          qftPhase (A * B)
            (RegEncoding.toNat left b + A * RegEncoding.toNat right b)
            y.1
            • qs.ket (RegEncoding.writeNat r y.1 b) := hStandard
    _ =
      C •
        ∑ kH : Fin B,
          ∑ kL : Fin A,
            qftPhase (A * B)
              (RegEncoding.toNat left b + A * RegEncoding.toNat right b) (B * kL.1 + kH.1)
              • qs.ket
                  (RegEncoding.writeNat r
                    (B * kL.1 + kH.1)
                    b) := by
        rw [hReindex]
    _ =
      qs.eval (Gate.RadixReverse r m)
        (qs.eval
          ((Gate.QFT (ExtReg.ofReg right)) ;;
           (Gate.PhaseProdUsingAF phi left right) ;;
           (Gate.QFT (ExtReg.ofReg left)))
          (qs.ket b)) := by
        exact hAfterRev.symm
    _ =
      qs.eval
        ((Gate.QFT (ExtReg.ofReg right)) ;;
         (Gate.PhaseProdUsingAF phi left right) ;; (Gate.QFT (ExtReg.ofReg left)) ;;
         (Gate.RadixReverse r m))
        (qs.ket b) := by
        simp [qs.eval_seq]


theorem split_AF (r : Reg) (ψ : qs.State) (hsz : regSize r ≥ 2) :
    qs.eval (Gate.QFT (ExtReg.ofReg r)) ψ = qs.eval
        ((Gate.QFT (ExtReg.ofReg (rightReg r))) ;;
         Gate.PhaseProdUsingAF (qftPhi (regSize r)) (leftReg r) (rightReg r) ;;
         (Gate.QFT (ExtReg.ofReg (leftReg r))) ;;
         (Gate.RadixReverse r (regSize r / 2))) ψ := by
  refine eval_eq_of_ket _ _ (fun b => ?_) ψ
  exact eval_QFT_split_ket_ofReg_AF qs r b hsz

omit [GateSemanticsFacts qs] in
theorem clean_univ (x z : ExtReg) (ψ : qs.State)
   (h : ∀ b : qs.Basis, RecursiveWorkspaceCleanBasis x z b) : RecursiveWorkspaceCleanState qs x z ψ := by
  refine qs.state_induction (fun ψ => RecursiveWorkspaceCleanState qs x z ψ) ?_ ?_ ?_ ?_ ψ
  · exact CleanClosure.zero
  · intro a b ha hb; exact CleanClosure.add ha hb
  · intro a ψ h1; exact CleanClosure.smul a h1
  · intro b; exact CleanClosure.ket b (h b)

omit [GateSemanticsFacts qs] in
theorem fresh0 (x z : ExtReg) (hx : x.reserve = Reg.empty)(hz : z.reserve = Reg.empty) (b : qs.Basis) : RecursiveWorkspaceCleanBasis x z b := by
  have h0 := AF.uval_bits_eq_toNat Reg.empty b
  simp [uval, uvalAux, Reg.empty] at h0
  unfold RecursiveWorkspaceCleanBasis ExtReg.FreshFor FreshZero ExtReg.newBits ExtReg.capacity
  simp [hx, hz, Reg.take, Reg.empty]
  exact_mod_cast h0.symm

variable [LowerGateClass qs]

theorem lowerSPP_zero (L : PhaseProductLowerer) (hP : L.policy.Admissible) (hN : L.need = AF.zeroNeed)
    (θ : Angle) (x z : Reg) (h : Disjoint x z) (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) (L.lowerSignedPhaseProd θ (ExtReg.ofReg x) (ExtReg.ofReg z)) ψ
      = qs.eval (Gate.SignedPhaseProd θ (ExtReg.ofReg x) (ExtReg.ofReg z)) ψ := by
  refine PhaseProductLowerer.lowerSignedPhaseProd_correct qs L hP θ _ _ ψ ?_ ?_
  · refine ⟨?_, ?_, ?_⟩
    · simpa [ExtReg.OwnedDisjoint, ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty, Disjoint] using h
    · simp [hN, AF.zeroNeed]
    · simp [hN, AF.zeroNeed]
  · exact clean_univ qs _ _ ψ (fresh0 qs _ _ rfl rfl)

def Good : Op → Prop
  | .tap _ a b => a ≠ b
  | .child _ _ P Q => Disjoint P Q
  | _ => False

theorem evalL_lowerOps_good (L : PhaseProductLowerer) (hP : L.policy.Admissible) (hN : L.need = AF.zeroNeed) :
    ∀ (ops : List Op), (∀ o ∈ ops, Good o) → ∀ ψ : qs.State,
      LowerGateClass.evalL (qs := qs) (AF.lowerOps L ops) ψ = qs.eval (opsGate ops) ψ := by
  intro ops
  induction ops with
  | nil => intro _ ψ; simp [AF.lowerOps, LowGate.sequence, opsGate, LowerGateClass.evalL_id, qs.eval_id]
  | cons o os ih =>
    intro hg ψ
    have ho := hg o (by simp)
    have hos : ∀ o' ∈ os, Good o' := fun o' h => hg o' (by simp [h])
    have e1 : AF.lowerOps L (o :: os) = AF.opLow L o ;; AF.lowerOps L os := by
      simp [AF.lowerOps, LowGate.sequence]
    rw [e1, LowerGateClass.evalL_seq]
    have e2 : opsGate (o :: os) = o.gate ;; opsGate os := rfl
    rw [e2, qs.eval_seq]
    have h1 : LowerGateClass.evalL (qs := qs) (AF.opLow L o) ψ = qs.eval o.gate ψ := by
      cases o with
      | cnot c t => exact ho.elim
      | tof a b t => exact ho.elim
      | tap θ a b =>
        have hab : a ≠ b := by simpa [Good] using ho
        have hd : Disjoint (Reg.singleton a) (Reg.singleton b) := by
          unfold Disjoint; simpa [Reg.singleton, eq_comm] using hab
        exact lowerSPP_zero qs L hP hN θ _ _ hd ψ
      | ctap θ c a b => exact ho.elim
      | child l θ P Q => exact lowerSPP_zero qs L hP hN θ P Q (by simpa [Good] using ho) ψ
      | cchild l c θ P Q => exact ho.elim
    rw [h1, ih hos]

theorem lastQ_mem (R : Reg) (h : R.width ≠ 0) : AF.lastQ R ∈ R.qubits := by
  unfold AF.lastQ qAt
  have : R.width - 1 < R.qubits.length := by
    have : R.width = R.qubits.length := rfl
    omega
  rw [List.getD_eq_getElem _ _ this]
  exact List.getElem_mem _

theorem qAt_mem (R : Reg) (j : ℕ) (h : j < R.width) : qAt R.qubits j ∈ R.qubits := by
  unfold qAt
  have : j < R.qubits.length := h
  rw [List.getD_eq_getElem _ _ this]
  exact List.getElem_mem _

theorem callChild_good (a : Angle) (P Q : Reg) (h : Disjoint P Q) :
    ∀ o ∈ AF.callChild 0 none a P Q false false, Good o := by
  intro o ho
  unfold AF.callChild at ho
  split_ifs at ho with h0
  · simp at ho
  · have hP : P.width ≠ 0 := fun e => h0 (Or.inl e)
    have hQ : Q.width ≠ 0 := fun e => h0 (Or.inr e)
    simp only [AF.compOps, Bool.not_false, Bool.and_self, ite_true, AF.tapBlock, List.mem_append,
      List.mem_map, List.mem_range, List.mem_singleton] at ho
    rcases ho with (⟨_, ⟨j, hj, rfl⟩, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩) | rfl
    · simp only [Good]
      intro e
      exact (List.disjoint_left.1 h) (lastQ_mem P hP) (e ▸ qAt_mem Q j (by omega))
    · simp only [Good]
      intro e
      exact (List.disjoint_left.1 h) (qAt_mem P i (by omega)) (e ▸ lastQ_mem Q hQ)
    · exact h

theorem twiddle_AF (L : PhaseProductLowerer) (hP : L.policy.Admissible) (hN : L.need = AF.zeroNeed)
    (φ : Angle) (x z : Reg) (h : Disjoint x z) (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) (AF.lowerPhaseProdUsingAF L φ x z) ψ = qs.eval (Gate.PhaseProdUsingAF φ x z) ψ :=
  evalL_lowerOps_good qs L hP hN _ (callChild_good φ x z h) ψ

theorem leftRight_disj (r : Reg) : Disjoint (leftReg r) (rightReg r) :=
  splitLeft_splitRight_disjoint (r := r) (m := halfSplitPoint r)

theorem lowerQFTAF_correct (L : PhaseProductLowerer) (hP : L.policy.Admissible) (hN : L.need = AF.zeroNeed) :
    ∀ (n : ℕ) (r : Reg), regSize r = n → ∀ ψ : qs.State,
      LowerGateClass.evalL (qs := qs) (AF.lowerQFTAF L r) ψ = qs.eval (Gate.QFT (ExtReg.ofReg r)) ψ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r hn ψ
    rw [AF.lowerQFTAF]
    by_cases h0 : regSize r = 0
    · rw [dite_eq_left h0, LowerGateClass.evalL_id, QFTSemantics.eval_QFT_size0 (r := ExtReg.ofReg r) (ψ := ψ) h0, qs.eval_id]
    · by_cases h1 : regSize r = 1
      · rw [dite_eq_right h0, dite_eq_left h1, LowerGateClass.evalL_H, QFTSemantics.eval_QFT_size1 (r := ExtReg.ofReg r) (ψ := ψ) h1]
        rfl
      · have h2 : regSize r ≥ 2 := by omega
        rw [dite_eq_right h0, dite_eq_right h1]
        have hR : regSize (rightReg r) < n := by
          rw [regSize_rightReg]; have : 0 < regSize r / 2 := Nat.div_pos h2 (by decide); omega
        have hL : regSize (leftReg r) < n := by
          rw [regSize_leftReg]; omega
        rw [split_AF qs r ψ h2]
        simp only [LowerGateClass.evalL_seq, qs.eval_seq]
        rw [LowerGateClass.evalL_radixReverse]
        rw [ih _ hL (leftReg r) rfl, twiddle_AF qs L hP hN _ _ _ (leftRight_disj r), ih _ hR (rightReg r) rfl]

theorem lowerQFTAF_correct' (L : PhaseProductLowerer) (hP : L.policy.Admissible) (hN : L.need = AF.zeroNeed) (r : Reg) (ψ : qs.State) :
      LowerGateClass.evalL (qs := qs) (AF.lowerQFTAF L r) ψ = qs.eval (Gate.QFT (ExtReg.ofReg r)) ψ :=
  lowerQFTAF_correct qs L hP hN _ r rfl ψ

theorem LowerQFTAFCorrect_thm (L : PhaseProductLowerer) : AF.LowerQFTAFCorrectStmt qs L := by
  intro hN hP r ψ
  exact lowerQFTAF_correct' qs L hP hN r ψ

-- qubits
theorem shaved_used (P : ShorLoweringPolicy) (θ : Angle) (x z : Reg) :
    LowGate.usedQubits ((PhaseProductLowerer.ofPolicyShaved P).lowerSignedPhaseProd θ (ExtReg.ofReg x) (ExtReg.ofReg z))
      ⊆ (x.qubits ++ z.qubits).toFinset := by
  intro p hp
  have h1 := LowGate.usedQubits_subset_lowFootprint _ hp
  have h2 := Readout.lowerGateRec_lowFootprint_of (AF.signedPlan P θ (ExtReg.ofReg x) (ExtReg.ofReg z))
    (AFP3C.lem_shapeOf P θ _ _ _ _ rfl).1 (AFP3C.lem_shapeOf P θ _ _ _ _ rfl).2.1 p h1
  simp [Gate.qubitSupport, ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty] at h2
  simpa using h2

theorem shaved_cused (P : ShorLoweringPolicy) (c : ℕ) (θ : Angle) (x z : Reg) :
    LowGate.usedQubits ((PhaseProductLowerer.ofPolicyShaved P).lowerCSignedPhaseProd c θ (ExtReg.ofReg x) (ExtReg.ofReg z))
      ⊆ (c :: (x.qubits ++ z.qubits)).toFinset := by
  intro p hp
  have h1 := LowGate.usedQubits_subset_lowFootprint _ hp
  have h2 := Readout.lowerGateRec_lowFootprint_of (AF.cSignedPlan P c θ (ExtReg.ofReg x) (ExtReg.ofReg z))
    (AFP3C.lem_shapeOf_ctrl P c θ _ _ _ _ rfl).1 (AFP3C.lem_shapeOf_ctrl P c θ _ _ _ _ rfl).2.1 p h1
  simp [Gate.qubitSupport, ExtReg.ownedQubits, ExtReg.ofReg, Reg.empty] at h2
  simpa using h2
end QFTB

section UsedB
theorem used_sequence (l : List LowGate) (p : ℕ) :
    p ∈ LowGate.usedQubits (LowGate.sequence l) ↔ ∃ g ∈ l, p ∈ LowGate.usedQubits g := by
  induction l with
  | nil => simp [LowGate.sequence, LowGate.usedQubits]
  | cons g gs ih => simp [LowGate.sequence, LowGate.usedQubits, ih]

def cl : Option ℕ → List ℕ
  | none => []
  | some c => [c]


theorem used_lowerOps (L : PhaseProductLowerer) (ctrl : Option ℕ) (a : Angle) (P Q : Reg)
    (hU : ∀ θ (x z : Reg), LowGate.usedQubits (L.lowerSignedPhaseProd θ (ExtReg.ofReg x) (ExtReg.ofReg z)) ⊆ (x.qubits ++ z.qubits).toFinset)
    (hC : ∀ c, ctrl = some c → ∀ θ (x z : Reg), LowGate.usedQubits (L.lowerCSignedPhaseProd c θ (ExtReg.ofReg x) (ExtReg.ofReg z)) ⊆ (c :: (x.qubits ++ z.qubits)).toFinset) :
    LowGate.usedQubits (AF.lowerOps L (AF.callChild 0 ctrl a P Q false false)) ⊆ (cl ctrl ++ (P.qubits ++ Q.qubits)).toFinset := by
  intro p hp
  unfold AF.lowerOps at hp
  rw [used_sequence] at hp
  obtain ⟨g, hg, hpg⟩ := hp
  rw [List.mem_map] at hg
  obtain ⟨o, ho, rfl⟩ := hg
  unfold AF.callChild at ho
  split_ifs at ho with h0
  · simp at ho
  · have hP : P.width ≠ 0 := fun e => h0 (Or.inl e)
    have hQ : Q.width ≠ 0 := fun e => h0 (Or.inr e)
    have mP := lastQ_mem P hP
    have mQ := lastQ_mem Q hQ
    simp only [AF.compOps, Bool.not_false, Bool.and_self, ite_true, List.mem_append] at ho
    cases ctrl with
    | none =>
      simp only [AF.tapBlock, List.mem_map, List.mem_range, List.mem_singleton] at ho
      rcases ho with (⟨_, ⟨j, hj, rfl⟩, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩) | rfl
      · have h1 := hU _ (Reg.singleton (AF.lastQ P)) (Reg.singleton (qAt Q.qubits j)) (by simpa [AF.opLow, AF.bitReg] using hpg)
        have hq := qAt_mem Q j (by omega)
        simp [Reg.singleton] at h1
        simp [cl]
        rcases h1 with rfl | rfl <;> simp [*]
      · have h1 := hU _ (Reg.singleton (AF.lastQ Q)) (Reg.singleton (qAt P.qubits i)) (by simpa [AF.opLow, AF.bitReg] using hpg)
        have hq := qAt_mem P i (by omega)
        simp [Reg.singleton] at h1
        simp [cl]
        rcases h1 with rfl | rfl <;> simp [*]
      · have := hU _ P Q (by simpa [AF.opLow] using hpg)
        simpa [cl] using this
    | some c =>
      simp only [AF.tapBlock, List.mem_map, List.mem_range, List.mem_singleton] at ho
      rcases ho with (⟨_, ⟨j, hj, rfl⟩, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩) | rfl
      · have h1 := hC c rfl _ (Reg.singleton (AF.lastQ P)) (Reg.singleton (qAt Q.qubits j)) (by simpa [AF.opLow, AF.bitReg] using hpg)
        have hq := qAt_mem Q j (by omega)
        simp [Reg.singleton] at h1
        simp [cl]
        rcases h1 with rfl | rfl | rfl <;> simp [*]
      · have h1 := hC c rfl _ (Reg.singleton (AF.lastQ Q)) (Reg.singleton (qAt P.qubits i)) (by simpa [AF.opLow, AF.bitReg] using hpg)
        have hq := qAt_mem P i (by omega)
        simp [Reg.singleton] at h1
        simp [cl]
        rcases h1 with rfl | rfl | rfl <;> simp [*]
      · have := hC c rfl _ P Q (by simpa [AF.opLow] using hpg)
        simpa [cl] using this


theorem leftReg_sub (r : Reg) : ∀ p ∈ (leftReg r).qubits, p ∈ r.qubits := by
  intro p hp; simp [leftReg, splitLeft, Reg.take] at hp; exact List.mem_of_mem_take hp
theorem rightReg_sub (r : Reg) : ∀ p ∈ (rightReg r).qubits, p ∈ r.qubits := by
  intro p hp; simp [rightReg, splitRight, Reg.drop] at hp; exact List.mem_of_mem_drop hp

theorem lowerQFTAF_used (L : PhaseProductLowerer)
    (hU : ∀ θ (x z : Reg), LowGate.usedQubits (L.lowerSignedPhaseProd θ (ExtReg.ofReg x) (ExtReg.ofReg z)) ⊆ (x.qubits ++ z.qubits).toFinset) :
    ∀ (n : ℕ) (r : Reg), regSize r = n → LowGate.usedQubits (AF.lowerQFTAF L r) ⊆ r.qubits.toFinset := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r hn
    rw [AF.lowerQFTAF]
    by_cases h0 : regSize r = 0
    · rw [dite_eq_left h0]; simp [LowGate.usedQubits]
    · by_cases h1 : regSize r = 1
      · rw [dite_eq_right h0, dite_eq_left h1]
        intro p hp
        simp [LowGate.usedQubits] at hp
        subst hp
        simp
        unfold Reg.lowQubit
        exact List.get_mem _ _
      · have h2 : regSize r ≥ 2 := by omega
        rw [dite_eq_right h0, dite_eq_right h1]
        have hR : regSize (rightReg r) < n := by
          rw [regSize_rightReg]; have : 0 < regSize r / 2 := Nat.div_pos h2 (by decide); omega
        have hL : regSize (leftReg r) < n := by
          rw [regSize_leftReg]; omega
        intro p hp
        simp only [LowGate.usedQubits, Finset.mem_union] at hp
        rcases hp with hp | hp | hp | hp
        · exact List.mem_toFinset.2 (rightReg_sub r _ (List.mem_toFinset.1 (ih _ hR _ rfl hp)))
        · have := used_lowerOps L none (qftPhi (regSize r)) (leftReg r) (rightReg r) hU (fun c h => absurd h (by simp)) hp
          simp [cl] at this
          rcases this with h | h
          · exact List.mem_toFinset.2 (leftReg_sub r _ h)
          · exact List.mem_toFinset.2 (rightReg_sub r _ h)
        · exact List.mem_toFinset.2 (leftReg_sub r _ (List.mem_toFinset.1 (ih _ hL _ rfl hp)))
        · simpa [LowGate.usedQubits] using hp
end UsedB

end AF7aH

open AF7aH

namespace AF7a

theorem thm_usingKet (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] :
    AF.PhaseProdUsingAFKetStmt qs ∧ AF.CPhaseProdUsingAFKetStmt qs ∧ AF.PhaseProdUsingAFAgreesStmt qs := by
  refine ⟨A11 qs, A11c qs, ?_⟩
  intro phi x z ws b hc
  rw [A11 qs phi x z ws.xz_disjoint b, GateSemanticsFacts.eval_PhaseProdUsing_ket qs phi x z ws b hc]

theorem thm_strip (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (ρ : ℚ) :
    AF.StripStmt qs ρ ∧ AF.CStripStmt qs ρ ∧ AF.StripUsingStmt qs ρ ∧ AF.CStripUsingStmt qs ρ :=
  ⟨A12_strip qs ρ, A12_cstrip qs ρ, A12_using qs ρ, A12_cusing qs ρ⟩

theorem thm_passes (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (ρ : ℚ) :
    AF.BalanceAFCorrectStmt qs ρ := balance_AF qs ρ

theorem thm_unextend : AF.UnextendMacroStmt := um

theorem lem_nv : (AF.stripShape 1 2348 2049 false false).length = 26 ∧
    Disjoint (Reg.interval 0 9) (Reg.interval 9 9) := by
  refine ⟨by decide +kernel, ?_⟩
  unfold Disjoint Reg.interval
  simp only [List.disjoint_left, List.mem_map, List.mem_range]
  rintro a ⟨i, hi, rfl⟩ ⟨j, hj, h⟩
  omega

end AF7a

namespace AF7a

theorem thm_usingQubits (P : ShorLoweringPolicy) (φ : Angle) (x z : Reg) :
    LowGate.usedQubits (AF.lowerPhaseProdUsingAF (PhaseProductLowerer.ofPolicyShaved P) φ x z)
      ⊆ (x.qubits ++ z.qubits).toFinset := by
  have := used_lowerOps (PhaseProductLowerer.ofPolicyShaved P) none φ x z (shaved_used P)
    (fun c h => absurd h (by simp))
  unfold AF.lowerPhaseProdUsingAF
  simpa [cl] using this

theorem thm_usingQubits_ctrl (P : ShorLoweringPolicy) (ctrl : ℕ) (φ : Angle) (x z : Reg) :
    LowGate.usedQubits (AF.lowerCPhaseProdUsingAF (PhaseProductLowerer.ofPolicyShaved P) ctrl φ x z)
      ⊆ (ctrl :: (x.qubits ++ z.qubits)).toFinset := by
  have := used_lowerOps (PhaseProductLowerer.ofPolicyShaved P) (some ctrl) φ x z (shaved_used P)
    (fun c h => by cases h; exact shaved_cused P _)
  unfold AF.lowerCPhaseProdUsingAF
  simpa [cl] using this

theorem thm_qftAF (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (L : PhaseProductLowerer) : AF.LowerQFTAFCorrectStmt qs L := LowerQFTAFCorrect_thm qs L

theorem thm_qftAF_qubits (L : PhaseProductLowerer) : AF.QFTAFQubitsStmt L := by
  intro h r
  exact lowerQFTAF_used L (fun θ x z => by
    exact h θ (ExtReg.ofReg x) (ExtReg.ofReg z)) _ r rfl

theorem cor_qftShaved (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs]
    (P : ShorLoweringPolicy) (hP : P.Admissible) (r : Reg) (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) (AF.lowerQFTAF (PhaseProductLowerer.ofPolicyShaved P) r) ψ
        = qs.eval (Gate.QFT (ExtReg.ofReg r)) ψ ∧
      LowGate.usedQubits (AF.lowerQFTAF (PhaseProductLowerer.ofPolicyShaved P) r) ⊆ r.qubits.toFinset :=
  ⟨LowerQFTAFCorrect_thm qs (PhaseProductLowerer.ofPolicyShaved P)
      (PhaseProductLowerer.ofPolicyShaved_need P) hP r ψ,
   lowerQFTAF_used (PhaseProductLowerer.ofPolicyShaved P) (shaved_used P) _ r rfl⟩

end AF7a

end Shor

/-! ## Reference-name aliases (P-AF7a `_judge/Reference.lean`) -/

namespace Shor
namespace AF

theorem phaseProdUsingAF_ket (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] :
    AF.PhaseProdUsingAFKetStmt qs := (AF7a.thm_usingKet qs).1

theorem cPhaseProdUsingAF_ket (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] :
    AF.CPhaseProdUsingAFKetStmt qs := (AF7a.thm_usingKet qs).2.1

theorem phaseProdUsingAF_agrees (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] :
    AF.PhaseProdUsingAFAgreesStmt qs := (AF7a.thm_usingKet qs).2.2

theorem phaseProdUsingAF_qubits (P : ShorLoweringPolicy) (phi : Angle) (x z : Reg) :
    LowGate.usedQubits (AF.lowerPhaseProdUsingAF (PhaseProductLowerer.ofPolicyShaved P) phi x z) ⊆
        (x.qubits ++ z.qubits).toFinset ∧
      ∀ ctrl : ℕ, LowGate.usedQubits
          (AF.lowerCPhaseProdUsingAF (PhaseProductLowerer.ofPolicyShaved P) ctrl phi x z) ⊆
        (ctrl :: (x.qubits ++ z.qubits)).toFinset :=
  ⟨AF7a.thm_usingQubits P phi x z, fun ctrl => AF7a.thm_usingQubits_ctrl P ctrl phi x z⟩

theorem strip_correct (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (rho : ℚ) :
    AF.StripStmt qs rho ∧ AF.CStripStmt qs rho :=
  ⟨(AF7a.thm_strip qs rho).1, (AF7a.thm_strip qs rho).2.1⟩

theorem stripUsing_correct (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (rho : ℚ) :
    AF.StripUsingStmt qs rho ∧ AF.CStripUsingStmt qs rho :=
  ⟨(AF7a.thm_strip qs rho).2.2.1, (AF7a.thm_strip qs rho).2.2.2⟩

theorem balanceAF_correct (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs] (rho : ℚ) :
    AF.BalanceAFCorrectStmt qs rho := AF7a.thm_passes qs rho

theorem unextend_macro : AF.UnextendMacroStmt := AF7a.thm_unextend

theorem lowerQFTAF_correct (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (L : PhaseProductLowerer) : AF.LowerQFTAFCorrectStmt qs L := AF7a.thm_qftAF qs L

theorem lowerQFTAF_qubits (L : PhaseProductLowerer) : AF.QFTAFQubitsStmt L := AF7a.thm_qftAF_qubits L

theorem lowerQFTAF_shaved (qs : QSemantics) [RegEncoding qs.Basis] [GateSemanticsFacts qs]
    [LowerGateClass qs] (P : ShorLoweringPolicy) (hP : P.Admissible) (r : Reg) (ψ : qs.State) :
    LowerGateClass.evalL (qs := qs) (AF.lowerQFTAF (PhaseProductLowerer.ofPolicyShaved P) r) ψ =
        qs.eval (Gate.QFT (ExtReg.ofReg r)) ψ ∧
      LowGate.usedQubits (AF.lowerQFTAF (PhaseProductLowerer.ofPolicyShaved P) r) ⊆ r.qubits.toFinset :=
  AF7a.cor_qftShaved qs P hP r ψ

theorem sites_nonvacuous :
    (AF.stripShape 1 2348 2049 false false).length = 26 ∧
    Disjoint (Reg.interval 0 9) (Reg.interval 9 9) := AF7a.lem_nv

end AF
end Shor
