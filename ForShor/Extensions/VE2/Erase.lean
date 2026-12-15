/-
Provenance (VE-2, the measured bank erase as `MGateX`; by hand). IF source: JD ("Why one erase is valid"), FR:12,
SPEC §2 step 12 (X-measure the whole bank, apply the address phase (−1)^{z·B(v)}, reset).
-/
import ForShor.Extensions.VE2.MGateXLaws

/-!
# The measured bank erase

A bank register `Bk` (`ℓ` qubits) holds `B v` for the address value `v` of `A`, as left by a lookup. IF's
measured erase is:
- Hadamards on the bank (`H_reg Bk`);
- measure-and-reset every bank qubit, in register order (`measureList Bk.qubits`, `ℓ` record slots);
- the record-controlled address phase `fix z` with `z` the `ℓ` outcomes (`ffLow (lowC (fix (lastBits ℓ r)))`),
  `fix z` acting as `(−1)^{z·B(v)}` (`FixSpec`).

The coherent counterpart is the uncompute `U` (bank `^= B(A)`, `UncomputeSpec`).

* `EraseBlock`: **(the VE-P6 target)** from a branching state on records of length `k` whose branches hold
  `B(A)` in the bank, the erase's branch at `r ++ z` is `2^{-ℓ/2} • U (ψ r)`.
* `erase_emb` (proved, from `EraseBlock`): the erase embeds the unitary `U`, with aux weight `2^{-ℓ/2}`.
* `erase_law_eq` (proved, from `EraseBlock`): **measured erase = coherent uncompute** for the readout law. For
  every continuation `C` oblivious to the erase slots (`Obliv k ℓ C C'`) and every selector ignoring them, the
  law of `erase ;; C` is the law of `U ;; C'`.
-/

open Shor Shor.W1.Lowered Shor.W1.Low

namespace Shor.VE2

/-- Measure-and-reset every qubit of the list, in order. -/
def measureList : List ℕ → MGateX
  | [] => .unitary Gate.id
  | q :: l => .seq (.measureReset q) (measureList l)

theorem numMeas_measureList : ∀ l : List ℕ, (measureList l).numMeas = l.length
  | [] => rfl
  | q :: l => by simp [measureList, MGateX.numMeas, numMeas_measureList l, Nat.add_comm]

/-- The last `ℓ` record slots, oldest first. -/
def lastBits (ℓ : ℕ) (r : Record) : Record := r.drop (r.length - ℓ)

/-- The parity of `z · n`: `⊕_i (z_i ∧ bit_i n)`. -/
def dotParity (z : Record) (n : ℕ) : Bool :=
  ((List.range z.length).filter fun i => z.getD i false && n.testBit i).length % 2 == 1

/-- The sign `(−1)^{z·n}`. -/
def dotSign (z : Record) (n : ℕ) : ℂ := if dotParity z n then -1 else 1

section Spec

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsCore qs]

/-- `U` is the coherent uncompute: bank `^= B(A)`. -/
def UncomputeSpec (A Bk : Reg) (B : ℕ → ℕ) (U : Gate) : Prop :=
  ∀ b : qs.Basis, qs.eval U (qs.ket b) =
    qs.ket (RegEncoding.writeNat Bk (Nat.xor (RegEncoding.toNat Bk b) (B (RegEncoding.toNat A b))) b)

/-- `fix z` is the address phase `(−1)^{z·B(v)}`. -/
def FixSpec (A : Reg) (B : ℕ → ℕ) (fix : Record → Gate) : Prop :=
  ∀ (z : Record) (b : qs.Basis), qs.eval (fix z) (qs.ket b) = dotSign z (B (RegEncoding.toNat A b)) • qs.ket b

end Spec

/-- **IF's measured bank erase**, as `MGateX`. -/
def eraseX (L : PhaseProductLowerer) (Bk : Reg) (fix : Record → Gate) (hc : ∀ z, Classical (fix z)) : MGateX :=
  .seq (.unitary (H_reg Bk))
    (.seq (measureList Bk.qubits) (.ffLow fun r => lowC L (fix (lastBits Bk.width r)) (hc _)))

theorem numMeas_eraseX (L : PhaseProductLowerer) (Bk : Reg) (fix : Record → Gate) (hc : ∀ z, Classical (fix z)) :
    (eraseX L Bk fix hc).numMeas = Bk.width := by
  simp [eraseX, MGateX.numMeas, numMeas_measureList, Reg.width]

variable {qs : QSemantics} [RegEncoding qs.Basis] [GateSemanticsFacts qs] [LowerGateClass qs] [MeasureClass qs]

variable (qs) in
/-- **The erase block (VE-P6 target).** For an admissible lowerer, disjoint `A` and `Bk`, `B` fitting the bank,
`U` the uncompute and `fix` the address phase: from every branching state on records of length `k` whose branches
hold `B(A)` in the bank, the erase's branch at `r ++ z` (`|r| = k`, `|z| = ℓ = |Bk|`) is `2^{-ℓ/2} • U (ψ r)`. -/
def EraseBlock : Prop :=
  ∀ (L : PhaseProductLowerer), L.policy.Admissible →
  ∀ (A Bk : Reg) (B : ℕ → ℕ) (U : Gate) (fix : Record → Gate) (hc : ∀ z, Classical (fix z)),
    A.qubits.Disjoint Bk.qubits → (∀ v, B v < 2 ^ Bk.width) →
    UncomputeSpec (qs := qs) A Bk B U → FixSpec (qs := qs) A B fix →
    ∀ (k : ℕ) (ψ : MState qs), (∀ r : Record, r.length ≠ k → ψ r = 0) →
      (∀ r, CleanClosure (fun b => RegEncoding.toNat Bk b = B (RegEncoding.toNat A b)) (ψ r)) →
      ∀ r z : Record, r.length = k → z.length = Bk.width →
        (eraseX L Bk fix hc).eval ψ (r ++ z) = ((1 / Real.sqrt (2 ^ Bk.width) : ℝ) : ℂ) • qs.eval U (ψ r)

theorem weight_sum (ℓ : ℕ) :
    ∑ _z : Fin ℓ → Bool, ‖((1 / Real.sqrt (2 ^ ℓ) : ℝ) : ℂ)‖ ^ 2 = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    Real.sq_sqrt (by positivity)]
  push_cast
  field_simp

/-- **The erase embeds the coherent uncompute** (from `EraseBlock`). -/
theorem erase_emb (hE : EraseBlock qs) {L : PhaseProductLowerer} (hL : L.policy.Admissible) {A Bk : Reg}
    {B : ℕ → ℕ} {U : Gate} {fix : Record → Gate} (hc : ∀ z, Classical (fix z)) (hAB : A.qubits.Disjoint Bk.qubits)
    (hB : ∀ v, B v < 2 ^ Bk.width) (hU : UncomputeSpec (qs := qs) A Bk B U) (hfix : FixSpec (qs := qs) A B fix)
    {k : ℕ} {ψ : MState qs} (hψ : ∀ r : Record, r.length ≠ k → ψ r = 0)
    (hbank : ∀ r, CleanClosure (fun b => RegEncoding.toNat Bk b = B (RegEncoding.toNat A b)) (ψ r)) :
    Emb k Bk.width (fun _ => ((1 / Real.sqrt (2 ^ Bk.width) : ℝ) : ℂ)) ((eraseX L Bk fix hc).eval ψ)
      ((MGateX.unitary U).eval ψ) :=
  emb_of_block U hψ
    (fun x hx => eval_support _ hψ x (by rw [numMeas_eraseX]; exact hx))
    (fun r z hr hz => hE L hL A Bk B U fix hc hAB hB hU hfix k ψ hψ hbank r z hr hz)

/-- **Measured erase = coherent uncompute, for the readout law** (from `EraseBlock`). -/
theorem erase_law_eq (hE : EraseBlock qs) {L : PhaseProductLowerer} (hL : L.policy.Admissible) {A Bk : Reg}
    {B : ℕ → ℕ} {U : Gate} {fix : Record → Gate} (hc : ∀ z, Classical (fix z)) (hAB : A.qubits.Disjoint Bk.qubits)
    (hB : ∀ v, B v < 2 ^ Bk.width) (hU : UncomputeSpec (qs := qs) A Bk B U) (hfix : FixSpec (qs := qs) A B fix)
    {k : ℕ} {ψ : MState qs} (hψ : ∀ r : Record, r.length ≠ k → ψ r = 0)
    (hbank : ∀ r, CleanClosure (fun b => RegEncoding.toNat Bk b = B (RegEncoding.toNat A b)) (ψ r))
    {C C' : MGateX} (hC : Obliv k Bk.width C C') (hsum : Summable (recordProb (C'.eval ((MGateX.unitary U).eval ψ))))
    (sel sel' : Record → ℕ)
    (hsel : ∀ r z, z.length = Bk.width → k ≤ r.length → sel (ins k z r) = sel' r) (o : ℕ) :
    lawSel sel (C.eval ((eraseX L Bk fix hc).eval ψ)) o = lawSel sel' (C'.eval ((MGateX.unitary U).eval ψ)) o :=
  lawSel_eq_of_emb (hC.emb (erase_emb hE hL hc hAB hB hU hfix hψ hbank)) (weight_sum _) hsum sel sel' hsel o

end Shor.VE2

/-! ## Axioms (pinned) -/

/-- info: 'Shor.VE2.erase_law_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shor.VE2.erase_law_eq
