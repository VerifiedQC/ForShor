import ForShor.Extensions.VE2.BorrowedSelected
import ForShor.Extensions.VE2.BorrowedControl
import ForShor.Extensions.W1.Lowered

namespace Shor.VE2.Native.Borrowed
open D4 Grad GradFrame LowerGateClass

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]
  {α : Type} {read : qs.Basis → α}

/-- The prepared preimage and the physical register frame at an actual row exit. -/
theorem RowKick.return_frame {cat hel out : Reg} {v : ℕ} {n : LowGate} {c : Row α}
    {Q : qs.Basis → Prop} {ψ : qs.State}
    (step : RowKick qs cat Q read n c)
    (hs : hel.qubits.Disjoint cat.qubits) (ho : out.qubits.Disjoint cat.qubits)
    (entry : Prepared cat (fun b => Q b ∧ RegEncoding.toNat hel b = 0 ∧
      RegEncoding.toNat out b = v) ψ) :
    Prepared cat (fun b => Q b ∧ RegEncoding.toNat hel b = 0 ∧
      RegEncoding.toNat out b = v) (evalL n ψ) ∧
    CleanClosure (fun b => RegEncoding.toNat hel b = 0 ∧ RegEncoding.toNat out b = v)
      (evalL n ψ) := by
  have action : OnGrad qs cat Q n n := by
    intro b hb hq
    exact ⟨_, step b hb hq, step b hb hq⟩
  have exit := (action.transport (P := fun b => Q b ∧ RegEncoding.toNat hel b = 0 ∧
    RegEncoding.toNat out b = v) (fun _ h => h.1) entry).2
  refine ⟨exit, prepared_frame exit ?_⟩
  intro b h j _
  exact ⟨(W1.Lookup.toNat_writeNat_disjoint hs j b).trans h.2.1,
    (W1.Lookup.toNat_writeNat_disjoint ho j b).trans h.2.2⟩

/-- Both applications use the same prepared preimage predicate. Only the first
application takes an external state witness. -/
private theorem handoff {cat hel out : Reg} {v : ℕ} {n₁ n₂ : LowGate} {c₁ c₂ : Row α}
    {ψ : qs.State}
    (first : RowKick qs cat (fun b => RegEncoding.toNat hel b = 0) read n₁ c₁)
    (second : RowKick qs cat (fun b => RegEncoding.toNat hel b = 0) read n₂ c₂)
    (hs : hel.qubits.Disjoint cat.qubits) (ho : out.qubits.Disjoint cat.qubits)
    (entry : Prepared cat (fun b => RegEncoding.toNat hel b = 0 ∧
      RegEncoding.toNat out b = v) ψ) :
    let P := fun b : qs.Basis => RegEncoding.toNat hel b = 0 ∧ RegEncoding.toNat out b = v
    Prepared cat P (evalL n₁ ψ) ∧ CleanClosure P (evalL n₁ ψ) ∧
    Prepared cat P (evalL n₂ (evalL n₁ ψ)) ∧ CleanClosure P (evalL n₂ (evalL n₁ ψ)) := by
  intro P
  have dup : (fun b : qs.Basis => RegEncoding.toNat hel b = 0 ∧
      RegEncoding.toNat hel b = 0 ∧ RegEncoding.toNat out b = v) = P := by
    funext b
    exact propext ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have start : Prepared cat (fun b => RegEncoding.toNat hel b = 0 ∧
      RegEncoding.toNat hel b = 0 ∧ RegEncoding.toNat out b = v) ψ := by
    rw [dup]
    exact entry
  obtain ⟨p₁, frame₁⟩ := first.return_frame hs ho start
  obtain ⟨p₂, frame₂⟩ := second.return_frame hs ho p₁
  rw [dup] at p₁ p₂
  exact ⟨p₁, frame₁, p₂, frame₂⟩

variable [GateSemanticsFacts qs]

/-- The first two occurrences in arithmetic execution order. Both signed sources
are literally the same nonempty helper prefix. The second input is the first exit. -/
theorem reuse_first_two {target : qs.Basis → ℚ} {role : ℕ}
    (a : Arithmetic read target role) (c₁ c₂ : Row α) (tail : List (Row α))
    (order : a.rows = c₁ :: c₂ :: tail)
    (cat hp out : Reg) (k v : ℕ) (hw : cat.width = 33) (hk : 0 < k) (hfit : k ≤ hp.width)
    (hs : (hp.take k).qubits.Disjoint cat.qubits) (ho : out.qubits.Disjoint cat.qubits)
    (hsep : out.qubits.Disjoint (hp.take k).qubits)
    (u₁ u₂ : LowGate) (xs₁ xs₂ : List (ℕ × Bool)) (f₁ f₂ : qs.Basis → qs.Basis)
    (ψ : qs.State) :
    let hel := hp.take k
    let src := ExtReg.ofReg hel
    let Q := fun b : qs.Basis => RegEncoding.toNat hel b = 0
    let P := fun b : qs.Basis => Q b ∧ RegEncoding.toNat out b = v
    let n₁ := u₁ ;; additions (ExtReg.ofReg cat) src xs₁ ;; LowGate.adj u₁
    let n₂ := u₂ ;; additions (ExtReg.ofReg cat) src xs₂ ;; LowGate.adj u₂
    let z := fun (c : Row α) (b : qs.Basis) =>
      Complex.exp (2 * Real.pi * Complex.I * ((realized c (read b) : ℝ) : ℂ))
    (∀ b, RegEncoding.toNat cat b = 0 → Q b → ∀ j < 2 ^ cat.width,
      evalL u₁ (qs.ket (RegEncoding.writeNat cat j b)) =
        qs.ket (RegEncoding.writeNat cat j (f₁ b))) →
    (∀ b, RegEncoding.toNat cat b = 0 → Q b →
      rowsWeight xs₁ * extToInt src (f₁ b) ≡ word cat.width (realized c₁ (read b))
        [ZMOD (2 : ℤ)^cat.width]) →
    (∀ b, RegEncoding.toNat cat b = 0 → Q b → ∀ j < 2 ^ cat.width,
      evalL u₂ (qs.ket (RegEncoding.writeNat cat j b)) =
        qs.ket (RegEncoding.writeNat cat j (f₂ b))) →
    (∀ b, RegEncoding.toNat cat b = 0 → Q b →
      rowsWeight xs₂ * extToInt src (f₂ b) ≡ word cat.width (realized c₂ (read b))
        [ZMOD (2 : ℤ)^cat.width]) →
    Prepared cat P ψ →
    List.Forall₂ (RowKick qs cat Q read) [n₁, n₂] (a.rows.take 2) ∧
    Prepared cat P (evalL n₁ ψ) ∧ CleanClosure P (evalL n₁ ψ) ∧
    evalL (n₁ ;; n₂) ψ = evalL n₂ (evalL n₁ ψ) ∧
    Prepared cat P (evalL n₂ (evalL n₁ ψ)) ∧ CleanClosure P (evalL n₂ (evalL n₁ ψ)) ∧
    ∀ b, RegEncoding.toNat cat b = 0 → Q b →
      evalL (n₁ ;; n₂) (gradState cat b) = (z c₁ b * z c₂ b) • gradState cat b := by
  intro hel src Q P n₁ n₂ z compute₁ value₁ compute₂ value₂ entry
  -- The permutation gives precision only. The list equation fixes chronology.
  have precision (c : Row α) (hc : c ∈ a.rows) : cat.width = c.r.b + 1 := by
    have hm := a.ledger.mem_iff.mp (List.mem_map_of_mem (f := Row.r) hc)
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hm
    have eq : c.r = r := (List.mem_replicate.mp hm).2
    rw [hw, eq, selected_precision r (List.mem_filter.mp hr).1]
  have enc₁ : Encoded qs cat Q read n₁ c₁ :=
    ⟨src, xs₁, u₁, f₁, rfl, List.Disjoint.symm hs, compute₁, value₁⟩
  have enc₂ : Encoded qs cat Q read n₂ c₂ :=
    ⟨src, xs₂, u₂, f₂, rfl, List.Disjoint.symm hs, compute₂, value₂⟩
  have first := enc₁.kick (precision c₁ (by rw [order]; exact List.mem_cons_self))
  have second := enc₂.kick (precision c₂ (by
    rw [order]
    exact List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨p₁, frame₁, p₂, frame₂⟩ := handoff (v := v) first second hs ho entry
  refine ⟨?_, p₁, frame₁, evalL_seq _ _ _, p₂, frame₂, ?_⟩
  · rw [order]
    exact .cons first (.cons second .nil)
  · intro b hb hq
    have e₁ : evalL n₁ (gradState cat b) = z c₁ b • gradState cat b := first b hb hq
    have e₂ : evalL n₂ (gradState cat b) = z c₂ b • gradState cat b := second b hb hq
    rw [evalL_seq, e₁, evalL_smul, e₂, smul_smul]

-- This particular leaf fits a two-bit gradient: its signed words are 0 and -3.
private theorem copy_phase (d : Bool) :
    scalar (Reg.interval 0 2) d = Complex.exp (2 * Real.pi * Complex.I *
      ((Leaf.leafTurn (1 / 4) 1 1 2 2 (fun _ => d) (fun _ => true) : ℝ) : ℂ)) := by
  have turn : Leaf.leafTurn (1 / 4) 1 1 2 2 (fun _ => d) (fun _ => true) =
      if d then -(3 / 4 : ℚ) else 0 := by
    cases d <;> decide +kernel
  rw [turn]
  change kick 2 (if d then 1 else 0) = _
  apply kick_word
  · cases d
    · exact ⟨0, by decide +kernel⟩
    · exact ⟨-3, by decide +kernel⟩
  · rw [Int.modEq_iff_dvd]
    cases d <;> decide +kernel

/-- Small physical instance: two distinct one-bit D4 operands, one reused CNOT
target, and two nontrivial quarter-turn kicks when both retained bits are set. -/
theorem reuse_two_copies (b : qs.Basis) :
    let cat := Reg.interval 0 2
    let out := Reg.interval 2 2
    let hel := (qubitReg 4).take 1
    let rd := fun x : qs.Basis => (RegEncoding.bit 2 x, RegEncoding.bit 3 x)
    let c₁ : Row (Bool × Bool) :=
      ⟨⟨2, 1, 1, 2, 2, 1 / 4, 1⟩, Nat.le_refl 1, fun p _ => p.1, fun _ _ => true⟩
    let c₂ : Row (Bool × Bool) := { c₁ with x := fun p _ => p.2 }
    let Q := fun x : qs.Basis => RegEncoding.toNat hel x = 0
    let P := fun x : qs.Basis => Q x ∧ RegEncoding.toNat out x = RegEncoding.toNat out b
    let n₁ := viaHelper cat 2 4
    let n₂ := viaHelper cat 3 4
    let ψ := gradState cat b
    RegEncoding.toNat cat b = 0 → Q b →
    List.Forall₂ (RowKick qs cat Q rd) [n₁, n₂] [c₁, c₂] ∧
    Prepared cat P (evalL n₁ ψ) ∧ CleanClosure P (evalL n₁ ψ) ∧
    evalL n₁ ψ = scalar cat (rd b).1 • ψ ∧
    evalL n₂ (evalL n₁ ψ) = (scalar cat (rd b).1 * scalar cat (rd b).2) • ψ ∧
    Prepared cat P (evalL (n₁ ;; n₂) ψ) ∧ CleanClosure P (evalL (n₁ ;; n₂) ψ) := by
  intro cat out hel rd c₁ c₂ Q P n₁ n₂ ψ hb hq
  have hs : hel.qubits.Disjoint cat.qubits := by
    change List.Disjoint [4] [0, 1]
    intro q hq hc
    simp at hq hc
    omega
  have ho : out.qubits.Disjoint cat.qubits := by
    change List.Disjoint [2, 3] [0, 1]
    intro q hq hc
    simp at hq hc
    omega
  have ht : 4 ∉ cat.qubits := by change 4 ∉ ([0, 1] : List ℕ); decide
  have act (q : ℕ) (hc : q ∉ cat.qubits) (hne : q ≠ 4) (x : qs.Basis)
      (hx : RegEncoding.toNat cat x = 0) (hh : Q x) :
      evalL (viaHelper cat q 4) (gradState cat x) =
        scalar cat (RegEncoding.bit q x) • gradState cat x := by
    obtain ⟨_, physical, compact⟩ := copied (qs := qs) hc ht hne x hx hh
    exact physical.trans (compact.symm.trans (rotation_grad hc x))
  have act₁ := act 2 (by change 2 ∉ ([0, 1] : List ℕ); decide) (by decide)
  have act₂ := act 3 (by change 3 ∉ ([0, 1] : List ℕ); decide) (by decide)
  have first : RowKick qs cat Q rd n₁ c₁ := by
    intro x hx hh
    exact (act₁ x hx hh).trans (congrArg (fun z : ℂ => z • gradState cat x)
      (copy_phase (RegEncoding.bit 2 x)))
  have second : RowKick qs cat Q rd n₂ c₂ := by
    intro x hx hh
    exact (act₂ x hx hh).trans (congrArg (fun z : ℂ => z • gradState cat x)
      (copy_phase (RegEncoding.bit 3 x)))
  have entry : Prepared cat P ψ :=
    ⟨qs.ket b, .ket b ⟨hb, hq, rfl⟩, (Reference.ve_p8_prep qs cat b hb).symm⟩
  obtain ⟨p₁, frame₁, p₂, frame₂⟩ :=
    handoff (v := RegEncoding.toNat out b) first second hs ho entry
  have e₁ : evalL n₁ ψ = scalar cat (rd b).1 • ψ := act₁ b hb hq
  have e₂ : evalL n₂ ψ = scalar cat (rd b).2 • ψ := act₂ b hb hq
  refine ⟨.cons first (.cons second .nil), p₁, frame₁, e₁, ?_, ?_⟩
  · rw [e₁, evalL_smul, e₂, smul_smul]
  · rw [evalL_seq]
    exact ⟨p₂, frame₂⟩

/-- With both controls set the shared helper drives two active kicks. With only
the first set, the intermediate phase distinguishes the order of the blocks. -/
theorem reuse_active (both : Bool) :
    let cat := Reg.interval 0 2
    let out := Reg.interval 2 2
    let hel := (qubitReg 4).take 1
    let v : ℕ := if both then 3 else 1
    let b := RegEncoding.writeNat out v (RegEncoding.zero : qs.Basis)
    let ψ := gradState cat b
    let P := fun x : qs.Basis => RegEncoding.toNat hel x = 0 ∧ RegEncoding.toNat out x = v
    let n₁ := viaHelper cat 2 4
    let n₂ := viaHelper cat 3 4
    RegEncoding.toNat cat b = 0 ∧ P b ∧ RegEncoding.bit 2 b = true ∧
    RegEncoding.bit 3 b = both ∧ ψ ≠ 0 ∧
    Prepared cat P (evalL n₁ ψ) ∧ CleanClosure P (evalL n₁ ψ) ∧
    evalL n₁ ψ = Complex.I • ψ ∧
    evalL n₂ (evalL n₁ ψ) = (if both then -ψ else Complex.I • ψ) ∧
    Prepared cat P (evalL (n₁ ;; n₂) ψ) ∧ CleanClosure P (evalL (n₁ ;; n₂) ψ) := by
  intro cat out hel v b ψ P n₁ n₂
  have clean (r : Reg) (hd : r.qubits.Disjoint out.qubits) : RegEncoding.toNat r b = 0 := by
    refine (W1.Lookup.toNat_writeNat_disjoint hd v (RegEncoding.zero : qs.Basis)).trans ?_
    exact W1.Setup.toNat_zero_of_bits r (fun q _ => RegEncoding.bit_zero q)
  have hc := clean cat (by
    change List.Disjoint [0, 1] [2, 3]
    intro q hq hout
    simp at hq hout
    omega)
  have hh := clean hel (by
    change List.Disjoint [4] [2, 3]
    intro q hq hout
    simp at hq hout
    omega)
  have hv : RegEncoding.toNat out b = v := by
    apply RegEncoding.toNat_writeNat_of_lt
    change (if both then 3 else 1 : ℕ) < 4
    cases both <;> decide
  have h₂ : RegEncoding.bit 2 b = true := by
    have h := RegEncoding.bit_eq_testBit_toNat out b ⟨0, by change 0 < 2; decide⟩
    rw [hv] at h
    refine h.trans ?_
    change Nat.testBit (if both then 3 else 1) 0 = true
    cases both <;> decide
  have h₃ : RegEncoding.bit 3 b = both := by
    have h := RegEncoding.bit_eq_testBit_toNat out b ⟨1, by change 1 < 2; decide⟩
    rw [hv] at h
    refine h.trans ?_
    change Nat.testBit (if both then 3 else 1) 1 = both
    cases both <;> decide
  have nz : ψ ≠ 0 := by
    intro hz
    apply qs.ket_ne_zero b
    have cancel := evalL_adj_apply (qs := qs) (prepGrad cat) (qs.ket b)
    rw [Reference.ve_p8_prep qs cat b hc] at cancel
    change gradState cat b = 0 at hz
    rw [hz, MGate.lowGate_evalL_zero_state] at cancel
    exact cancel.symm
  have quarter : scalar cat true = Complex.I := by
    change kick 2 1 = _
    unfold kick
    have angle : 2 * Real.pi * ((1 : ℤ) : ℝ) / 2 ^ 2 = Real.pi / 2 := by
      push_cast
      ring
    rw [angle, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have idle : scalar cat false = 1 := by simp [scalar, kick]
  obtain ⟨_, p₁, frame₁, e₁, e₂, p₂, frame₂⟩ := reuse_two_copies (qs := qs) b hc hh
  change evalL n₁ ψ = scalar cat (RegEncoding.bit 2 b) • ψ at e₁
  change evalL n₂ (evalL n₁ ψ) =
    (scalar cat (RegEncoding.bit 2 b) * scalar cat (RegEncoding.bit 3 b)) • ψ at e₂
  rw [h₂, quarter] at e₁
  rw [h₂, h₃, quarter] at e₂
  have frameEq : (fun x : qs.Basis => RegEncoding.toNat hel x = 0 ∧
      RegEncoding.toNat out x = RegEncoding.toNat out b) = P :=
    congrArg (fun w : ℕ => fun x : qs.Basis => RegEncoding.toNat hel x = 0 ∧
      RegEncoding.toNat out x = w) hv
  rw [frameEq] at p₁ frame₁ p₂ frame₂
  refine ⟨hc, ⟨hh, hv⟩, h₂, h₃, nz, p₁, frame₁, e₁, e₂.trans ?_, p₂, frame₂⟩
  cases both <;> simp [quarter, idle, Complex.I_mul_I]

end Shor.VE2.Native.Borrowed
