import ForShor.Lowering.Construct.Basic
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.PrimOnly
import ForShor.ShorVerification.Implementation.AF.KickForm
import Mathlib.Data.Nat.Size

/-!
# Constructions: the phase-product leaf forms `hwp`, `load_free`, `cma`, `uniform`

The four non-default `Shor.PhaseLeaf` forms realise the same leaf phase
`exp(i π φ · val(x) · val(z))` as the naive signed leaf `LowGate.Naive_SignedPhaseProd`
(`Implementation/PhaseProduct/Proofs/NaiveLeaf.lean`, `evalL_naive_signedPhaseProd_ket`) by four
different circuits. This file builds the parts of those circuits that are gate lists of `Phase`
gates, proves their exact semantics and exact cost, and proves the two bridge lemmas the measured
and controlled forms need.

* **A phase row** (`phaseRow`): a list of `Phase q θ` gates. Its ket law (`evalL_phaseRow_ket`) is
  diagonal with the exact rational phase `rowPhase`; its Toffoli count is `0`, its rotation
  multiset is its angles, its peak is the live union and its walk is well formed. Packaged as
  `phaseRowContract` with the validator obligation `honours_phaseRowContract`.
* **`hwp`** — Hamming-weight phasing (Gidney, arXiv:1709.06648; Kivlichan et al.,
  arXiv:1902.10673): the `m` equal-angle sites of one chunk are replaced by a weight register and
  `Nat.size m` graded rotations. `hwp_measured_sum` (`Σ_j θ = θ · |x|`) and `hwp_graded_sum`
  (`Σ_j 2^j θ = θ · val`) give `hwp_rows_agree`: on a state whose weight register holds the
  Hamming weight of the sites, the graded row and the equal-angle row are the same unitary. The
  weight circuit's cost law is `hwpChunk*` (`m - popCount m` Toffolis, `Nat.size m` rotations,
  `m + (m - popCount m)` scratch).
* **`load_free`** — the catalyst is kicked without loading it, and the controlled form acquires a
  global `-i` on the fired branch. `ctrl_minus_i_then_s_eq_ctrl` shows `S = Phase c (1/2)`
  cancels it exactly, and `ctrl_minus_i_then_sdag_ne_ctrl` shows `S† = Phase c (-1/2)` does not
  (it leaves `-1`): the mandatory negative control.
* **`cma`** — the constant-multiply-accumulate (register) kick `Shor.AF.Kick.regKickOps`, selected
  by `KickForm.kreg'` when a partner register is at least `mstar = maxLeafBits` wide. Its row law
  is `cmaRows`, proved equal to the library's `Kick.andsStar` for every width `w ≥ 4`.
* **`uniform`** — one method at every leaf site: `KickForm.formOf .rossSelinger .uniform = .b2u`,
  the bit-by-bit site kick at every width (`kreg'_uniform`), i.e. the legacy
  `submittedPrimitive := .catalyticB2`.

Nothing here assumes `∀ g, E.errSound [] g`: exactness is a property of the gate list
(`QuarterAngles`), and the ledger hypothesis is taken for the construction at hand.
-/

namespace ForShor.Lowering.Construct.LeafForm

open Shor ForShor.Lowering.Tree

/-! ## Phase rows -/

/-- A phase row: `Phase q θ` for each entry, first gate first. -/
def phaseRow : List (ℕ × ℚ) → LowGate
  | [] => .id
  | p :: r => .seq (.Phase p.1 p.2) (phaseRow r)

/-- The exact phase a row applies to the basis state with bits `s`, in units of `π`. -/
def rowPhase (r : List (ℕ × ℚ)) (s : ℕ → Bool) : ℚ :=
  (r.map fun p => if s p.1 then p.2 else 0).sum

/-- The wires of a row. -/
def rowWires (r : List (ℕ × ℚ)) : Finset ℕ := (r.map Prod.fst).toFinset

@[simp] theorem rowPhase_nil (s : ℕ → Bool) : rowPhase [] s = 0 := rfl

@[simp] theorem rowPhase_cons (p : ℕ × ℚ) (r : List (ℕ × ℚ)) (s : ℕ → Bool) :
    rowPhase (p :: r) s = (if s p.1 then p.2 else 0) + rowPhase r s := by
  simp [rowPhase]

theorem rowPhase_append (r₁ r₂ : List (ℕ × ℚ)) (s : ℕ → Bool) :
    rowPhase (r₁ ++ r₂) s = rowPhase r₁ s + rowPhase r₂ s := by
  simp [rowPhase]

/-! ### Semantics -/

section Semantics

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- **The construction link.** A phase row is diagonal, with the exact rational phase
`rowPhase`: this is the shape of `evalL_naive_signedPhaseProd_ket`, so a leaf form whose row
phase is `φ · val(x) · val(z)` applies the leaf's unitary on every basis state. -/
theorem evalL_phaseRow_ket (r : List (ℕ × ℚ)) (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (phaseRow r) (qs.ket b)
      = Complex.exp (((Angle.toReal (rowPhase r (fun q => RegEncoding.bit q b)) : ℝ) : ℂ)
          * Complex.I) • qs.ket b := by
  induction r with
  | nil => simp [phaseRow, rowPhase, LowerGateClass.evalL_id, Angle.toReal]
  | cons p r ih =>
      rw [show phaseRow (p :: r) = .seq (.Phase p.1 p.2) (phaseRow r) from rfl,
        LowerGateClass.evalL_seq, LowerGateClass.evalL_Phase_ket]
      by_cases hb : RegEncoding.bit p.1 b
      · rw [if_pos hb, LowerGateClass.evalL_smul, ih]
        rw [rowPhase_cons, if_pos hb]
        rw [smul_smul, ← Complex.exp_add]
        congr 2
        simp only [Angle.toReal]
        push_cast
        ring
      · rw [if_neg hb, ih, rowPhase_cons, if_neg hb, zero_add]

end Semantics

/-! ### Exact cost -/

theorem primOnly_phaseRow (r : List (ℕ × ℚ)) : (phaseRow r).primOnly = true := by
  induction r with
  | nil => rfl
  | cons p r ih => simpa [phaseRow, LowGate.primOnly] using ih

/-- A phase row has no Toffoli. -/
theorem toffoliCount_phaseRow (m : NegationMethod) (r : List (ℕ × ℚ)) :
    toffoliCount m (.unitary (phaseRow r)) = 0 := by
  induction r with
  | nil => rfl
  | cons p r ih =>
      simp only [toffoliCount, resourcesM] at ih ⊢
      show (GateResources.seq (LowGate.resources _ (LowGate.Phase p.1 p.2))
        (LowGate.resources _ (phaseRow r))).toffoli = 0
      simpa [LowGate.resources, GateResources.seq] using ih

/-- **Exact rotation multiset**: one entry per row angle, in order. -/
theorem rotationAngles_phaseRow (r : List (ℕ × ℚ)) :
    rotationAngles (phaseRow r) = ((r.map Prod.snd : List ℚ) : Multiset ℚ) := by
  induction r with
  | nil => rfl
  | cons p r ih =>
      show rotationAngles (LowGate.Phase p.1 p.2) + rotationAngles (phaseRow r) = _
      rw [ih]
      rfl

theorem rotationAnglesM_phaseRow (r : List (ℕ × ℚ)) :
    rotationAnglesM (.unitary (phaseRow r)) = ((r.map Prod.snd : List ℚ) : Multiset ℚ) :=
  rotationAngles_phaseRow r

theorem usedQubits_phaseRow (r : List (ℕ × ℚ)) : (phaseRow r).usedQubits = rowWires r := by
  induction r with
  | nil => simp [phaseRow, LowGate.usedQubits, rowWires]
  | cons p r ih =>
      show LowGate.usedQubits (LowGate.Phase p.1 p.2) ∪ LowGate.usedQubits (phaseRow r) = _
      rw [ih]
      simp [LowGate.usedQubits, rowWires]

/-- **Exact peak**: the live union; `|L|` when the row's wires are live. -/
theorem peakQubitsFor_phaseRow (m : NegationMethod) (r : List (ℕ × ℚ)) (L : Finset ℕ) :
    (phaseRow r).peakQubitsFor m L = (L ∪ rowWires r).card := by
  rw [LowGate.peakQubitsFor_primOnly m _ (primOnly_phaseRow r), usedQubits_phaseRow]

theorem peakQubitsFor_phaseRow_of_subset (m : NegationMethod) (r : List (ℕ × ℚ)) (L : Finset ℕ)
    (h : rowWires r ⊆ L) : (phaseRow r).peakQubitsFor m L = L.card := by
  rw [peakQubitsFor_phaseRow, Finset.union_eq_left.mpr h]

theorem after_phaseRow (r : List (ℕ × ℚ)) (L : Finset ℕ) :
    QubitCount.after (phaseRow r) true L = L ∪ rowWires r := by
  rw [QubitCount.after_primOnly _ (primOnly_phaseRow r), usedQubits_phaseRow]

theorem after_phaseRow_of_subset (r : List (ℕ × ℚ)) (L : Finset ℕ) (h : rowWires r ⊆ L) :
    QubitCount.after (phaseRow r) true L = L := by
  rw [after_phaseRow, Finset.union_eq_left.mpr h]

theorem rowWires_cons (p : ℕ × ℚ) (r : List (ℕ × ℚ)) :
    rowWires (p :: r) = insert p.1 (rowWires r) := by
  simp [rowWires]

theorem wellFormed_phaseRow (r : List (ℕ × ℚ)) (L : Finset ℕ) (h : rowWires r ⊆ L) :
    QubitCount.WellFormed (phaseRow r) true L := by
  induction r generalizing L with
  | nil => trivial
  | cons p r ih =>
      rw [rowWires_cons, Finset.insert_subset_iff] at h
      have hp : ({p.1} : Finset ℕ) ⊆ L := by
        simpa using h.1
      refine ⟨hp, ?_⟩
      rw [show QubitCount.after (LowGate.Phase p.1 p.2) true L = L ∪ {p.1} from rfl,
        Finset.union_eq_left.mpr hp]
      exact ih L h.2

/-! ### Exactness of the angle set -/

/-- Every angle of the multiset is a multiple of `1/4`: the gate list is then exactly a
Clifford+T word (no synthesis error), whatever the environment's `tOfAngle`. `T` is `1/4`,
`S` is `1/2`, `Z` is `1`. -/
def QuarterAngles (m : Multiset ℚ) : Prop := ∀ a ∈ m, ∃ k : ℤ, a = (k : ℚ) / 4

theorem quarterAngles_phaseRow (r : List (ℕ × ℚ)) (h : ∀ p ∈ r, ∃ k : ℤ, p.2 = (k : ℚ) / 4) :
    QuarterAngles (rotationAngles (phaseRow r)) := by
  intro a ha
  rw [rotationAngles_phaseRow] at ha
  simp only [Multiset.mem_coe, List.mem_map] at ha
  obtain ⟨p, hp, rfl⟩ := ha
  exact h p hp

/-! ### The contract of a phase row -/

/-- The `CoreContract` of a phase row run from the live set `L`: the construction is the row, it
allocates nothing, has no Toffoli, charges exactly its own angles, and is clean, coherent and
adjointable. -/
def phaseRowContract (E : CostEnv) (r : List (ℕ × ℚ)) (L : Finset ℕ) : CoreContract where
  den := .unitary (phaseRow r)
  inLive := L
  outLive := L
  peak := fun L' => MLowGate.peakQubitsFor E.negation (.unitary (phaseRow r)) L'
  toffoli := 0
  rotations := ((r.map Prod.snd : List ℚ) : Multiset ℚ)
  tExact := ((((r.map Prod.snd : List ℚ) : Multiset ℚ)).map E.tOfAngle).sum
  err := []

/-- **The validator obligation of a phase row.** -/
theorem honours_phaseRowContract (E : CostEnv) (r : List (ℕ × ℚ)) (L : Finset ℕ)
    (hw : rowWires r ⊆ L) (hE : E.errSound [] (.unitary (phaseRow r))) :
    Honours E (phaseRowContract E r L) where
  cost_exact :=
    { peak_eq := rfl
      toffoli_eq := (toffoliCount_phaseRow _ _).symm
      texact_eq := by
        simp [phaseRowContract, CoreContract.cost, rotationAnglesM_phaseRow]
      err_sound := hE }
  peak_def := fun _ => rfl
  live_out := after_phaseRow_of_subset r L hw
  coherent_spec := fun _ => rfl
  adjointable_spec := fun _ => ⟨rfl, rfl⟩
  clean_spec := fun _ => rfl
  wf_den := wellFormed_phaseRow r L hw

/-- The peak a phase-row contract claims is the size of its live set. -/
theorem phaseRowContract_peak (E : CostEnv) (r : List (ℕ × ℚ)) (L : Finset ℕ)
    (hw : rowWires r ⊆ L) : (phaseRowContract E r L).cost.peakQubits = L.card :=
  peakQubitsFor_phaseRow_of_subset _ r L hw

/-! ## `hwp`: Hamming-weight phasing -/

/-- The equal-angle row of one chunk: `θ` on every site. -/
def hwpRow (Q : List ℕ) (θ : ℚ) : List (ℕ × ℚ) := Q.map fun q => (q, θ)

/-- The graded row on a weight register: `2^j · θ` on weight bit `j`. -/
def hwpWeightRow (W : List ℕ) (θ : ℚ) : List (ℕ × ℚ) :=
  (List.range W.length).map fun j => (W.getD j 0, 2 ^ j * θ)

/-- The Hamming weight of the sites on the bits `s`. -/
def hammingWeight (Q : List ℕ) (s : ℕ → Bool) : ℕ := Q.countP s

/-- The unsigned value of the weight register on the bits `s`. -/
def regValue (W : List ℕ) (s : ℕ → Bool) : ℕ :=
  ((List.range W.length).map fun j => if s (W.getD j 0) then 2 ^ j else 0).sum

/-- **`hwp_measured_sum`**: the equal-angle row's exact phase is
`θ · |x|`, the Hamming weight of the sites. -/
theorem hwp_measured_sum (Q : List ℕ) (θ : ℚ) (s : ℕ → Bool) :
    rowPhase (hwpRow Q θ) s = θ * (hammingWeight Q s : ℚ) := by
  induction Q with
  | nil => simp [hwpRow, hammingWeight]
  | cons q Q ih =>
      simp only [hwpRow, List.map_cons, rowPhase_cons, hammingWeight, List.countP_cons] at ih ⊢
      by_cases hq : s q
      · simp [hq, ih, hammingWeight]; push_cast; ring
      · simp [hq, ih, hammingWeight]

/-- A graded sum over any index list: `Σ_j 2^j θ · x_j = θ · val`. -/
theorem graded_sum (idx : List ℕ) (f : ℕ → ℕ) (θ : ℚ) (s : ℕ → Bool) :
    (idx.map fun j => if s (f j) then (2 : ℚ) ^ j * θ else 0).sum
      = θ * (((idx.map fun j => if s (f j) then (2 : ℕ) ^ j else 0).sum : ℕ) : ℚ) := by
  induction idx with
  | nil => simp
  | cons j js ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases hj : s (f j) <;> simp [hj] <;> push_cast <;> ring

/-- The graded row's exact phase is `θ · val(W)`. -/
theorem hwp_graded_sum (W : List ℕ) (θ : ℚ) (s : ℕ → Bool) :
    rowPhase (hwpWeightRow W θ) s = θ * (regValue W s : ℚ) := by
  unfold hwpWeightRow regValue rowPhase
  rw [List.map_map]
  exact graded_sum _ (fun j => W.getD j 0) θ s

/-- **The `hwp` construction link.** On a basis state whose weight register holds the Hamming
weight of the sites, the graded row and the equal-angle row apply the same phase, hence (by
`evalL_phaseRow_ket`) the same unitary on that state. -/
theorem hwp_rows_agree (Q W : List ℕ) (θ : ℚ) (s : ℕ → Bool)
    (h : regValue W s = hammingWeight Q s) :
    rowPhase (hwpWeightRow W θ) s = rowPhase (hwpRow Q θ) s := by
  rw [hwp_graded_sum, hwp_measured_sum, h]

/-- The equal-angle row charges `|Q|` rotations, the graded row `|W|`. -/
theorem rotations_hwpRow (Q : List ℕ) (θ : ℚ) :
    rotationAngles (phaseRow (hwpRow Q θ)) = Multiset.replicate Q.length θ := by
  rw [rotationAngles_phaseRow]
  induction Q with
  | nil => rfl
  | cons q Q ih =>
      simp only [hwpRow, List.map_cons, List.length_cons, Multiset.replicate_succ] at ih ⊢
      rw [← ih]
      rfl

theorem rotations_hwpWeightRow_card (W : List ℕ) (θ : ℚ) :
    Multiset.card (rotationAngles (phaseRow (hwpWeightRow W θ))) = W.length := by
  rw [rotationAngles_phaseRow]
  simp [hwpWeightRow]

/-! ### The `hwp` chunk cost law

The weight-reduction tree of Gidney (arXiv:1709.06648) and Kivlichan et al.
(arXiv:1902.10673), as the pricing kernel states it: a chunk of `m` equal-angle sites costs
`m - popCount m` Toffolis, `Nat.size m` rotations (the bit length of `m`), and
`m + (m - popCount m)` scratch qubits (`1` for a single site). -/

/-- Binary digit sum. -/
def popCount (n : ℕ) : ℕ :=
  if n = 0 then 0 else n % 2 + popCount (n / 2)
decreasing_by omega

/-- Toffolis of one `m`-site chunk. -/
def hwpChunkToffoli (m : ℕ) : ℕ := m - popCount m

/-- Rotations of one `m`-site chunk: the bit length of `m`. -/
def hwpChunkRot (m : ℕ) : ℕ := Nat.size m

/-- Scratch qubits of one `m`-site chunk. -/
def hwpChunkScratch (m : ℕ) : ℕ := if m ≤ 1 then 1 else m + hwpChunkToffoli m

@[simp] theorem popCount_zero : popCount 0 = 0 := by rw [popCount]; simp

theorem popCount_two_pow (k : ℕ) : popCount (2 ^ k) = 1 := by
  induction k with
  | zero => rw [popCount]; norm_num [popCount]
  | succ k ih =>
      rw [popCount]
      have h0 : (2 : ℕ) ^ (k + 1) ≠ 0 := by positivity
      rw [if_neg h0]
      have h1 : (2 : ℕ) ^ (k + 1) % 2 = 0 := by
        rw [pow_succ]; omega
      have h2 : (2 : ℕ) ^ (k + 1) / 2 = 2 ^ k := by
        rw [pow_succ]; omega
      rw [h1, h2, ih]

/-- A power-of-two chunk: `2^k - 1` Toffolis and `k + 1` rotations — one site needs no Toffoli
and one rotation, which is the uncompressed price, so the law is non-vacuous at `m = 1`. -/
theorem hwpChunk_two_pow (k : ℕ) :
    hwpChunkToffoli (2 ^ k) = 2 ^ k - 1 ∧ hwpChunkRot (2 ^ k) = k + 1 := by
  refine ⟨by rw [hwpChunkToffoli, popCount_two_pow], ?_⟩
  rw [hwpChunkRot, Nat.size_pow]

theorem hwpChunk_one : hwpChunkToffoli 1 = 0 ∧ hwpChunkRot 1 = 1 ∧ hwpChunkScratch 1 = 1 := by
  refine ⟨?_, ?_, rfl⟩
  · simpa using (hwpChunk_two_pow 0).1
  · simpa using (hwpChunk_two_pow 0).2

/-! ## `load_free`: the `-i` fixup

The controlled load-free leaf fires a kickback that carries the global phase `e^{-iπ/2} = -i` on
the branch where the control is `1`. `S = Phase c (1/2) = diag(1, i)` cancels it exactly, at no
Toffoli and no qubit. `S† = Phase c (-1/2)` does not: it leaves `-1` on that branch. -/

section LoadFree

variable {qs : QSemantics} [RegEncoding qs.Basis] [LowerGateClass qs]

/-- `S` on the control (`diag(1, i)`), the load-free fixup gate. -/
def sFix (c : ℕ) : LowGate := .Phase c (1 / 2)

/-- `S†` on the control (`diag(1, -i)`), the fixup that does **not** work. -/
def sFixAdj (c : ℕ) : LowGate := .Phase c (-1 / 2)

theorem evalL_sFix_ket (c : ℕ) (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (sFix c) (qs.ket b)
      = (if RegEncoding.bit c b then Complex.I • qs.ket b else qs.ket b) := by
  rw [sFix, LowerGateClass.evalL_Phase_ket]
  have h : ((Angle.toReal (1 / 2 : ℚ) : ℝ) : ℂ) * Complex.I
      = ((Real.pi : ℂ) / 2) * Complex.I := by
    simp [Angle.toReal]
    push_cast
    ring
  rw [h, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

theorem evalL_sFixAdj_ket (c : ℕ) (b : qs.Basis) :
    LowerGateClass.evalL (qs := qs) (sFixAdj c) (qs.ket b)
      = (if RegEncoding.bit c b then (-Complex.I) • qs.ket b else qs.ket b) := by
  rw [sFixAdj, LowerGateClass.evalL_Phase_ket]
  have h : ((Angle.toReal ((-1 : ℚ) / 2) : ℝ) : ℂ) * Complex.I
      = (-((Real.pi : ℂ) / 2)) * Complex.I := by
    simp [Angle.toReal]
    push_cast
    ring
  rw [h, Complex.exp_mul_I]
  simp [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]

/-- **`ctrl_minus_i_then_s_eq_ctrl`**. A controlled construction `U` that is diagonal
on the basis state and carries the extra factor `-i` on the fired branch becomes, after `S` on the
control, exactly the intended controlled construction. -/
theorem ctrl_minus_i_then_s_eq_ctrl {U : LowGate} (c : ℕ) (b : qs.Basis) (z : ℂ)
    (hU : LowerGateClass.evalL (qs := qs) U (qs.ket b)
      = (if RegEncoding.bit c b then (-Complex.I) * z else z) • qs.ket b) :
    LowerGateClass.evalL (qs := qs) (U ;; sFix c) (qs.ket b) = z • qs.ket b := by
  rw [LowerGateClass.evalL_seq, hU, LowerGateClass.evalL_smul, evalL_sFix_ket]
  cases hb : RegEncoding.bit c b
  · simp [hb]
  · simp only [hb, if_true, smul_smul]
    congr 1
    rw [mul_comm]
    simp [← mul_assoc, Complex.I_mul_I]

/-- **The mandatory negative control.** `S†` does not cancel the `-i`: it leaves `-z` on the fired
branch, so the fixed-up construction is not the intended one whenever the control is `1` and the
phase is nonzero. -/
theorem ctrl_minus_i_then_sdag_ne_ctrl {U : LowGate} (c : ℕ) (b : qs.Basis) (z : ℂ)
    (hU : LowerGateClass.evalL (qs := qs) U (qs.ket b)
      = (if RegEncoding.bit c b then (-Complex.I) * z else z) • qs.ket b)
    (hb : RegEncoding.bit c b = true) :
    LowerGateClass.evalL (qs := qs) (U ;; sFixAdj c) (qs.ket b) = (-z) • qs.ket b := by
  rw [LowerGateClass.evalL_seq, hU, LowerGateClass.evalL_smul, evalL_sFixAdj_ket,
    if_pos hb, if_pos hb, smul_smul]
  congr 1
  rw [mul_comm]
  simp [← mul_assoc, Complex.I_mul_I]

/-- The fixup is a Clifford: one angle, `1/2`, a multiple of `1/4`; no Toffoli, no qubit beyond
the control. -/
theorem sFix_cost (m : NegationMethod) (c : ℕ) :
    rotationAngles (sFix c) = {(1 / 2 : ℚ)} ∧ toffoliCount m (.unitary (sFix c)) = 0 ∧
      (sFix c).usedQubits = {c} ∧ QuarterAngles (rotationAngles (sFix c)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro a ha
  rw [show rotationAngles (sFix c) = ({(1 / 2 : ℚ)} : Multiset ℚ) from rfl,
    Multiset.mem_singleton] at ha
  exact ⟨2, by rw [ha]; norm_num⟩

end LoadFree

/-! ## `cma` and `uniform`: the two kick forms

`Shor.AF.KickForm.kreg'` is the one place the leaf form is chosen: a partner register at least
`cfg.mstar` wide is kicked **whole** by the CMA-row register kick (`Shor.AF.Kick.regKickOps`),
and a narrower one **bit by bit** by the site kick. `uniform` (`catalyticB2`, AF-B2u) puts
`mstar` above every width, so every site is kicked bit by bit; `cma` (AF-B2r) sets
`mstar = maxLeafBits`. -/

open Shor.AF Shor.AF.KickForm

/-- `uniform`'s selection: every register narrower than `mstar` is kicked bit by bit, with the
two's-complement weights. -/
theorem kreg'_uniform (cfg : Cfg) (Q : List ℕ) (sg : Bool) (coef : ℚ) (h : Q.length < cfg.mstar) :
    kreg' cfg Q sg coef
      = (Q.zip (wts Q.length sg)).map fun qw => KOp.kick qw.1 (coef * (qw.2 : ℚ)) := by
  rw [kreg', if_neg (by omega)]

/-- `cma`'s selection: a register at least `mstar` wide is one CMA-row register kick. -/
theorem kreg'_cma (cfg : Cfg) (Q : List ℕ) (sg : Bool) (coef : ℚ) (h : cfg.mstar ≤ Q.length) :
    kreg' cfg Q sg coef = [KOp.kreg Q sg coef] := by
  rw [kreg', if_pos h]

/-- The `uniform` leaf is the legacy `submittedPrimitive := .catalyticB2`, and selects AF-B2u. -/
theorem formOf_uniform : formOf .rossSelinger .uniform = some .b2u := rfl

/-- `uniform`'s configuration puts the batching threshold above every width: one method at every
leaf site. -/
theorem cfg_b2u (t big : ℕ) : (Form.cfg .b2u t big).mstar = big := rfl

/-- A `cma` leaf selects AF-B2r at its `maxLeafBits` threshold. -/
theorem formOf_cma (e : ErrorCeiling) (k : ℕ) (r : RotationBackend) :
    formOf .rossSelinger (.cma e (some k) r) = some (.b2r k) := rfl

theorem cfg_b2r (k t big : ℕ) : (Form.cfg (.b2r k) t big).mstar = k := rfl

/-- The exact phase of a list of site kicks, as the kick form's own exact semantics runs it: the
bits are untouched and the phase is the sum of the fired kicks. -/
theorem run_kicks_aux (l : List (ℕ × ℚ)) (s : ℕ → Bool) (ph : ℚ) :
    (l.map fun p => KOp.kick p.1 p.2).foldl
        (KickForm.stepOn id Shor.AF.flip id (fun _ _ coef v => coef * (v : ℚ))) (s, ph)
      = (s, ph + rowPhase l s) := by
  induction l generalizing ph with
  | nil => simp [rowPhase]
  | cons p l ih =>
      simp only [List.map_cons, List.foldl_cons, KickForm.stepOn, rowPhase_cons]
      rw [ih]
      by_cases hp : s p.1 <;> simp [hp] <;> ring

theorem run_kicks (l : List (ℕ × ℚ)) (s : ℕ → Bool) :
    KickForm.run (l.map fun p => KOp.kick p.1 p.2) s = (s, rowPhase l s) := by
  unfold KickForm.run KickForm.runOn
  rw [run_kicks_aux]
  simp

/-! ### The `cma` row law

`Kick.andsStar W G` is the library's worst-case AND count of one register kick. The pricing
kernel's `cma_rows(w, g)` is the same law; they agree at every width `w ≥ 4` (at `w = 3` the
kernel's `w - 4` is out of range). -/

/-- The pricing kernel's `cma_rows(w, g)`. -/
def cmaRows (w g : ℕ) : ℕ :=
  (g / 2 + 1) * (w - 2)
    + ((w - 4 + g % 2 + 1) / 2) * (w - 4 + g % 2 + 1 - (w - 4 + g % 2 + 1) / 2)

/-- **One pricer per concept**: the kernel's `cma_rows` is the library's `Kick.andsStar`, for
every operand width `w ≥ 4` and every guard `g`. (At `w = 3` the kernel's `w - 4` is out of
range, so the equality is stated from `w = 4`.) -/
theorem cmaRows_eq_andsStar (w g : ℕ) (hw : 4 ≤ w) : cmaRows w g = Kick.andsStar w g := by
  simp only [cmaRows, Kick.andsStar]
  rw [if_neg (show ¬ w < 3 by omega)]
  congr 1
  set v := w - 4 + g % 2 with hv
  rcases Nat.eq_zero_or_pos v with h0 | h0
  · simp [h0]
  · rw [if_neg (by omega)]
    have e : v + 1 - (v + 1) / 2 = v - ((v + 1) / 2 - 1) := by omega
    rw [e, Nat.mul_sub]

end ForShor.Lowering.Construct.LeafForm
