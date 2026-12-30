import ForShor.Lowering.Construct.Basic
import ForShor.Lowering.Construct.MeasuredX

/-!
# Constructions: the `AdderSlot` adders

Gate-level constructions of the three adders a submission may put in the adder slot, with their
exact gate counts:

* `cuccaroAdd`: the Cuccaro–Draper–Kutin–Moulton ripple-carry adder modulo `2^w`
  (quant-ph/0410184, the optimized circuit of Fig. 5 specialised by §4.1), one clean ancilla,
  `2w - 3` Toffoli, `5w - 7` CNOT, `2w - 6` X for `w ≥ 3` — the library's
  `cuccaroModAddResources`;
* `gidneyAdd` / `gidneyAddX`: Gidney's adder (arXiv:1709.06648), `w - 1` temporary logical ANDs
  on `w - 1` clean ancillas, in the coherent form (`2 (w - 1)` Toffoli) and in the measured form
  (`w - 1` Toffoli, `w - 1` measurements, a `CZ` fixup controlled by the last outcome);
* `slicedAdd`: the same adder run at the surviving width `w - shift` of a shifted add
  (`LowGate.AddScaled dst src negSrc shift`), with the width `1` (one CNOT) and width `0`
  (nothing) cases.

Subtraction is the reversed list (`Shor.AF.Quotient.inv`); every gate is self-inverse, so the
counts are unchanged.
-/

namespace ForShor.Lowering.Construct.Adders

open Shor Shor.AF.Quotient ForShor.Lowering.Tree

/-! ## Counting helpers

Every block of a construction below is a `List.range` map of one gate shape, so its `countP` is
either the block's length or zero.
-/

section CountHelpers

variable {α : Type*} (l : List α) (f g h : α → ℕ)

@[simp] theorem countP_comp_cnot_isCnot :
    List.countP (QOp.isCnot ∘ fun i => QOp.cnot (f i) (g i)) l = l.length :=
  List.countP_eq_length.mpr (fun _ _ => rfl)

@[simp] theorem countP_comp_cnot_isTof :
    List.countP (QOp.isTof ∘ fun i => QOp.cnot (f i) (g i)) l = 0 :=
  List.countP_eq_zero.mpr (fun _ _ => by simp [Function.comp, QOp.isTof])

@[simp] theorem countP_comp_cnot_isX :
    List.countP (QOp.isX ∘ fun i => QOp.cnot (f i) (g i)) l = 0 :=
  List.countP_eq_zero.mpr (fun _ _ => by simp [Function.comp, QOp.isX])

@[simp] theorem countP_comp_tof_isTof :
    List.countP (QOp.isTof ∘ fun i => QOp.tof (f i) (g i) (h i)) l = l.length :=
  List.countP_eq_length.mpr (fun _ _ => rfl)

@[simp] theorem countP_comp_tof_isCnot :
    List.countP (QOp.isCnot ∘ fun i => QOp.tof (f i) (g i) (h i)) l = 0 :=
  List.countP_eq_zero.mpr (fun _ _ => by simp [Function.comp, QOp.isCnot])

@[simp] theorem countP_comp_tof_isX :
    List.countP (QOp.isX ∘ fun i => QOp.tof (f i) (g i) (h i)) l = 0 :=
  List.countP_eq_zero.mpr (fun _ _ => by simp [Function.comp, QOp.isX])

@[simp] theorem countP_comp_x_isX :
    List.countP (QOp.isX ∘ fun i => QOp.x (f i)) l = l.length :=
  List.countP_eq_length.mpr (fun _ _ => rfl)

@[simp] theorem countP_comp_x_isCnot :
    List.countP (QOp.isCnot ∘ fun i => QOp.x (f i)) l = 0 :=
  List.countP_eq_zero.mpr (fun _ _ => by simp [Function.comp, QOp.isCnot])

@[simp] theorem countP_comp_x_isTof :
    List.countP (QOp.isTof ∘ fun i => QOp.x (f i)) l = 0 :=
  List.countP_eq_zero.mpr (fun _ _ => by simp [Function.comp, QOp.isTof])

end CountHelpers
/-! ## The Cuccaro adder modulo `2 ^ w` -/

/-- The optimized CDKM circuit (quant-ph/0410184, Fig. 5) on the low `m = k + 3` bits with the
carry written into the top bit `B (k + 3)`, plus the top sum bit (§4.1): `b ← a + b mod 2^(k+4)`.
`A i` and `B i` are the qubits of the two `k + 4`-bit registers and `x` is a clean ancilla,
restored. The gates of one time slice are grouped (they act on disjoint wires), so every block is
a `List.range` map. -/
def cucBig (k : ℕ) (A B : ℕ → ℕ) (x : ℕ) : List QOp :=
  (List.range (k + 2)).map (fun i => QOp.cnot (A (i + 1)) (B (i + 1)))
  ++ [QOp.cnot (A 1) x]
  ++ (List.range (k + 1)).map (fun i => QOp.cnot (A (i + 2)) (A (i + 1)))
  ++ [QOp.tof (A 0) (B 0) x, QOp.tof x (B 1) (A 1)]
  ++ (List.range k).map (fun i => QOp.tof (A (i + 1)) (B (i + 2)) (A (i + 2)))
  ++ [QOp.cnot (A (k + 2)) (B (k + 3)), QOp.tof (A (k + 1)) (B (k + 2)) (B (k + 3))]
  ++ (List.range (k + 1)).map (fun i => QOp.x (B (i + 1)))
  ++ [QOp.cnot x (B 1)]
  ++ (List.range (k + 1)).map (fun i => QOp.cnot (A (i + 1)) (B (i + 2)))
  ++ ((List.range k).map (fun i => QOp.tof (A (i + 1)) (B (i + 2)) (A (i + 2)))).reverse
  ++ [QOp.tof x (B 1) (A 1), QOp.tof (A 0) (B 0) x]
  ++ ((List.range (k + 1)).map (fun i => QOp.cnot (A (i + 2)) (A (i + 1)))).reverse
  ++ (List.range (k + 1)).map (fun i => QOp.x (B (i + 1)))
  ++ [QOp.cnot (A 1) x]
  ++ (List.range (k + 3)).map (fun i => QOp.cnot (A i) (B i))
  ++ [QOp.cnot (A (k + 3)) (B (k + 3))]

/-- Width 3: the circuit above degenerates (its carry chain is empty and the ancilla itself
carries `a₁ ⊕ c₁`), so the three-bit case is written out. Counts: 3 Toffoli, 8 CNOT, no X —
`cuccaroModAddResources 3`. -/
def cuc3 (A B : ℕ → ℕ) (x : ℕ) : List QOp :=
  [QOp.cnot (A 1) (B 1), QOp.cnot (A 1) x, QOp.tof (A 0) (B 0) x,
   QOp.cnot (A 1) (B 2), QOp.tof x (B 1) (B 2), QOp.cnot x (B 1),
   QOp.tof (A 0) (B 0) x, QOp.cnot (A 1) x,
   QOp.cnot (A 0) (B 0), QOp.cnot (A 1) (B 1), QOp.cnot (A 2) (B 2)]

/-- Width 2: one Toffoli, no ancilla. -/
def cuc2 (A B : ℕ → ℕ) : List QOp :=
  [QOp.tof (A 0) (B 0) (B 1), QOp.cnot (A 0) (B 0), QOp.cnot (A 1) (B 1)]

/-- **`b ← a + b mod 2 ^ w`**, `a` restored, with one clean ancilla `x` (used only for `w ≥ 3`).
Width 1 is one CNOT and width 0 is nothing, the two degenerate cases of the adder tariff. -/
def cuccaroAdd (w : ℕ) (A B : ℕ → ℕ) (x : ℕ) : List QOp :=
  match w with
  | 0 => []
  | 1 => [QOp.cnot (A 0) (B 0)]
  | 2 => cuc2 A B
  | 3 => cuc3 A B x
  | (k + 4) => cucBig k A B x

/-- Subtraction is the reversed list: every gate is self-inverse (`inv_run`). -/
def cuccaroSub (w : ℕ) (A B : ℕ → ℕ) (x : ℕ) : List QOp := inv (cuccaroAdd w A B x)

/-! ### Exact counts -/

section Counts

variable (k : ℕ) (A B : ℕ → ℕ) (x : ℕ)

@[simp] theorem toffoli_cucBig : (cucBig k A B x).countP QOp.isTof = 2 * k + 5 := by
  simp [cucBig, List.countP_append, List.countP_cons, QOp.isTof, QOp.isCnot, QOp.isX]
  omega

@[simp] theorem cnot_cucBig : (cucBig k A B x).countP QOp.isCnot = 5 * k + 13 := by
  simp [cucBig, List.countP_append, List.countP_cons, QOp.isTof, QOp.isCnot, QOp.isX]
  omega

@[simp] theorem x_cucBig : (cucBig k A B x).countP QOp.isX = 2 * k + 2 := by
  simp [cucBig, List.countP_append, List.countP_cons, QOp.isTof, QOp.isCnot, QOp.isX]
  omega

end Counts

/-! ### Exact counts at every width -/

section WidthCounts

variable (w : ℕ) (A B : ℕ → ℕ) (x : ℕ)

/-- **Exact Toffoli count of the Cuccaro adder**: `2w - 3` at every width `w ≥ 2`
(quant-ph/0410184, §4.1). -/
theorem toffoli_cuccaroAdd (h : 2 ≤ w) :
    (cuccaroAdd w A B x).countP QOp.isTof = 2 * w - 3 := by
  match w, h with
  | 2, _ => rfl
  | 3, _ => rfl
  | (k + 4), _ => simp [cuccaroAdd, toffoli_cucBig]; omega

/-- **Exact CNOT count**: `5w - 7` at every width `w ≥ 3`. -/
theorem cnot_cuccaroAdd (h : 3 ≤ w) :
    (cuccaroAdd w A B x).countP QOp.isCnot = 5 * w - 7 := by
  match w, h with
  | 3, _ => rfl
  | (k + 4), _ => simp [cuccaroAdd, cnot_cucBig]; omega

/-- **Exact negation count**: `2w - 6` at every width `w ≥ 3`. -/
theorem x_cuccaroAdd (h : 3 ≤ w) :
    (cuccaroAdd w A B x).countP QOp.isX = 2 * w - 6 := by
  match w, h with
  | 3, _ => rfl
  | (k + 4), _ => simp [cuccaroAdd, x_cucBig]; omega

/-- Width 1 is one CNOT and no Toffoli; width 0 is nothing (the two degenerate rows of the
adder tariff). -/
@[simp] theorem cuccaroAdd_zero : cuccaroAdd 0 A B x = [] := rfl

@[simp] theorem cuccaroAdd_one : cuccaroAdd 1 A B x = [QOp.cnot (A 0) (B 0)] := rfl

/-- Subtraction is the reversed list, so every count is unchanged. -/
@[simp] theorem countP_cuccaroSub (p : QOp → Bool) :
    (cuccaroSub w A B x).countP p = (cuccaroAdd w A B x).countP p := by
  simp [cuccaroSub, inv, List.countP_reverse]

/-- **The gate counts of the construction are the library's `cuccaroModAddResources`**, under
every resource model. The clean ancilla of the library's count is not allocated by the gate list:
it is held in the live set, where the peak counts it (`peak_cuccaroContract`). -/
theorem resources_cuccaroAdd (M : LowGateResourceModel) (h : 3 ≤ w) :
    LowGate.resources M (toLow (cuccaroAdd w A B x)) =
      { cuccaroModAddResources w with cleanAnc := 0 } := by
  rw [resources_toLow, toffoli_cuccaroAdd _ _ _ _ (by omega), cnot_cuccaroAdd _ _ _ _ h,
    x_cuccaroAdd _ _ _ _ h]
  rfl

/-- The lowered construction carries no rotation: its expected T is exactly the Toffoli charge. -/
theorem rotationAngles_cuccaroAdd : rotationAngles (toLow (cuccaroAdd w A B x)) = 0 :=
  rotationAngles_toLow _

end WidthCounts

/-! ### Wires, live set and the validator contract -/

/-- The live set of the Cuccaro adder: the two `w`-bit registers and the clean ancilla. -/
def cucLive (w : ℕ) (A B : ℕ → ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.range w).image A ∪ (Finset.range w).image B ∪ {x}

section Live

variable {w : ℕ} {A B : ℕ → ℕ} {x : ℕ}

theorem memA {i : ℕ} (h : i < w) : A i ∈ cucLive w A B x := by
  simp only [cucLive, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
  exact Or.inl (Or.inl ⟨i, h, rfl⟩)

theorem memB {i : ℕ} (h : i < w) : B i ∈ cucLive w A B x := by
  simp only [cucLive, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
  exact Or.inl (Or.inr ⟨i, h, rfl⟩)

theorem memx : x ∈ cucLive w A B x := by
  simp [cucLive]

end Live

/-- Every wire of the width-`k + 4` construction is a register qubit or the ancilla. -/
theorem wires_cucBig (k : ℕ) (A B : ℕ → ℕ) (x : ℕ) :
    wiresOf (cucBig k A B x) ⊆ cucLive (k + 4) A B x := by
  intro q hq
  simp only [wiresOf, List.mem_toFinset, List.mem_flatMap] at hq
  obtain ⟨o, ho, hq⟩ := hq
  simp only [cucBig, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.mem_reverse, List.not_mem_nil, or_false] at ho
  try casesm* _ ∨ _, ∃ _, _, _ ∧ _
  all_goals try subst_vars
  all_goals simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
  all_goals try casesm* _ ∨ _
  all_goals try subst_vars
  all_goals first
    | exact memx
    | (apply memA; omega)
    | (apply memB; omega)

/-- **The wires of the Cuccaro adder are its live set**, at every width. -/
theorem wires_cuccaroAdd (w : ℕ) (A B : ℕ → ℕ) (x : ℕ) :
    wiresOf (cuccaroAdd w A B x) ⊆ cucLive w A B x := by
  match w with
  | 0 => simp [cuccaroAdd, wiresOf]
  | 1 =>
    intro q hq
    simp only [cuccaroAdd, wiresOf, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, QOp.wires] at hq
    obtain ⟨o, ho, hq⟩ := hq
    subst ho
    simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
    try casesm* _ ∨ _
    all_goals try subst_vars
    all_goals first | (apply memA; omega) | (apply memB; omega)
  | 2 =>
    intro q hq
    simp only [cuccaroAdd, cuc2, wiresOf, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    obtain ⟨o, ho, hq⟩ := hq
    try casesm* _ ∨ _
    all_goals try subst_vars
    all_goals simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
    all_goals try casesm* _ ∨ _
    all_goals try subst_vars
    all_goals first | exact memx | (apply memA; omega) | (apply memB; omega)
  | 3 =>
    intro q hq
    simp only [cuccaroAdd, cuc3, wiresOf, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    obtain ⟨o, ho, hq⟩ := hq
    try casesm* _ ∨ _
    all_goals try subst_vars
    all_goals simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
    all_goals try casesm* _ ∨ _
    all_goals try subst_vars
    all_goals first | exact memx | (apply memA; omega) | (apply memB; omega)
  | (k + 4) => exact wires_cucBig k A B x

/-- Reversing a list does not change its wires. -/
theorem wiresOf_inv (ops : List QOp) : wiresOf (inv ops) = wiresOf ops := by
  ext q
  simp [wiresOf, inv, List.mem_flatMap]

/-- The wires of the subtraction are the same. -/
theorem wires_cuccaroSub (w : ℕ) (A B : ℕ → ℕ) (x : ℕ) :
    wiresOf (cuccaroSub w A B x) ⊆ cucLive w A B x := by
  rw [cuccaroSub, wiresOf_inv]
  exact wires_cuccaroAdd w A B x

/-- **The validator obligation of the Cuccaro adder**: with its wires live and the empty ledger
accepted for it, its classical contract is honoured — exact Toffoli count, exact T (no rotation),
exact peak, clean, coherent, adjointable, well formed. -/
theorem honours_cuccaroAdd (E : CostEnv) (w : ℕ) (A B : ℕ → ℕ) (x : ℕ) (L : Finset ℕ)
    (hL : cucLive w A B x ⊆ L)
    (hE : E.errSound [] (.unitary (toLow (cuccaroAdd w A B x)))) :
    Honours E (classicalContract E (cuccaroAdd w A B x) L) :=
  honours_classicalContract E _ L ((wires_cuccaroAdd w A B x).trans hL) hE

theorem honours_cuccaroSub (E : CostEnv) (w : ℕ) (A B : ℕ → ℕ) (x : ℕ) (L : Finset ℕ)
    (hL : cucLive w A B x ⊆ L)
    (hE : E.errSound [] (.unitary (toLow (cuccaroSub w A B x)))) :
    Honours E (classicalContract E (cuccaroSub w A B x) L) :=
  honours_classicalContract E _ L ((wires_cuccaroSub w A B x).trans hL) hE

/-- **The exact peak**: the construction allocates nothing, so its peak is the size of the live
set it is run from. -/
theorem peak_cuccaroContract (E : CostEnv) (w : ℕ) (A B : ℕ → ℕ) (x : ℕ) (L : Finset ℕ)
    (hL : cucLive w A B x ⊆ L) :
    (classicalContract E (cuccaroAdd w A B x) L).cost.peakQubits = L.card :=
  classicalContract_peak E _ L ((wires_cuccaroAdd w A B x).trans hL)

/-- On the canonical layout (`a` the first `w` qubits, `b` the next `w`, the ancilla last) the
live set is `2w + 1` qubits, so that is the peak. -/
theorem cucLive_canonical (w : ℕ) :
    cucLive w id (fun i => w + i) (2 * w) = Finset.range (2 * w + 1) := by
  ext q
  simp only [cucLive, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton,
    id_eq]
  constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | rfl) <;> omega
  · intro hq
    rcases lt_or_ge q w with h | h
    · exact Or.inl (Or.inl ⟨q, h, rfl⟩)
    · rcases lt_or_ge q (2 * w) with h2 | h2
      · exact Or.inl (Or.inr ⟨q - w, by omega, by omega⟩)
      · exact Or.inr (by omega)

theorem card_cucLive_canonical (w : ℕ) : (cucLive w id (fun i => w + i) (2 * w)).card = 2 * w + 1 := by
  rw [cucLive_canonical, Finset.card_range]

/-! ## Gidney's adder

Gidney's adder (arXiv:1709.06648) computes the `w - 1` carries into `w - 1` clean ancillas with
temporary logical ANDs and uncomputes them on the way back. The coherent form below uncomputes
each AND with a second Toffoli (`2 (w - 1)` Toffoli); the measured form (`gidneyAddX`) uncomputes
it with an `X`-basis measurement and a `CZ` fixup, which is what the tariff prices: `w - 1`
AND/Toffoli units, four T each.
-/

/-- One forward round: the carry into bit `i + 2` is computed into a fresh ancilla. -/
def gidFwd (A B C : ℕ → ℕ) (i : ℕ) : List QOp :=
  [QOp.cnot (C (i + 1)) (A (i + 1)), QOp.cnot (C (i + 1)) (B (i + 1)),
   QOp.tof (A (i + 1)) (B (i + 1)) (C (i + 2)), QOp.cnot (C (i + 1)) (C (i + 2))]

/-- One backward round (coherent): the AND is uncomputed by a Toffoli and the sum bit written. -/
def gidBwd (A B C : ℕ → ℕ) (i : ℕ) : List QOp :=
  [QOp.cnot (C (i + 1)) (C (i + 2)), QOp.tof (A (i + 1)) (B (i + 1)) (C (i + 2)),
   QOp.cnot (C (i + 1)) (B (i + 1)), QOp.cnot (A (i + 1)) (B (i + 1)),
   QOp.cnot (C (i + 1)) (A (i + 1))]

/-- The head of the circuit: the first AND, the forward rounds, and the top sum bit. -/
def gidHead (k : ℕ) (A B C : ℕ → ℕ) : List QOp :=
  [QOp.tof (A 0) (B 0) (C 1)]
  ++ (List.range k).flatMap (gidFwd A B C)
  ++ [QOp.cnot (C (k + 1)) (B (k + 1)), QOp.cnot (A (k + 1)) (B (k + 1))]

/-- Gidney's adder at width `w = k + 2`, coherent form: `b ← a + b mod 2^w`, `a` restored, the
`k + 1` carry ancillas clean on both sides. -/
def gidBig (k : ℕ) (A B C : ℕ → ℕ) : List QOp :=
  gidHead k A B C
  ++ (List.range k).reverse.flatMap (gidBwd A B C)
  ++ [QOp.tof (A 0) (B 0) (C 1), QOp.cnot (A 0) (B 0)]

/-- **`b ← a + b mod 2 ^ w` by Gidney's adder**, coherent form. -/
def gidneyAdd (w : ℕ) (A B C : ℕ → ℕ) : List QOp :=
  match w with
  | 0 => []
  | 1 => [QOp.cnot (A 0) (B 0)]
  | (k + 2) => gidBig k A B C

/-- Subtraction is the reversed list. -/
def gidneySub (w : ℕ) (A B C : ℕ → ℕ) : List QOp := inv (gidneyAdd w A B C)

/-- `countP` of a `flatMap` whose blocks all have the same count. -/
theorem countP_flatMap_const {α : Type*} (p : QOp → Bool) (f : α → List QOp) (c : ℕ)
    (l : List α) (h : ∀ i, (f i).countP p = c) : (l.flatMap f).countP p = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.countP_append, h a, ih, List.length_cons]
    ring

section GidneyCounts

variable (k : ℕ) (A B C : ℕ → ℕ)

@[simp] theorem toffoli_gidBig : (gidBig k A B C).countP QOp.isTof = 2 * k + 2 := by
  have h1 : ((List.range k).flatMap (gidFwd A B C)).countP QOp.isTof = k * 1 := by
    rw [countP_flatMap_const QOp.isTof (gidFwd A B C) 1 _ (fun _ => rfl), List.length_range]
  have h2 : ((List.range k).reverse.flatMap (gidBwd A B C)).countP QOp.isTof = k * 1 := by
    rw [countP_flatMap_const QOp.isTof (gidBwd A B C) 1 _ (fun _ => rfl), List.length_reverse,
      List.length_range]
  simp [gidBig, gidHead, List.countP_append, List.countP_cons, h1, h2, QOp.isTof]
  omega

@[simp] theorem cnot_gidBig : (gidBig k A B C).countP QOp.isCnot = 7 * k + 3 := by
  have h1 : ((List.range k).flatMap (gidFwd A B C)).countP QOp.isCnot = k * 3 := by
    rw [countP_flatMap_const QOp.isCnot (gidFwd A B C) 3 _ (fun _ => rfl), List.length_range]
  have h2 : ((List.range k).reverse.flatMap (gidBwd A B C)).countP QOp.isCnot = k * 4 := by
    rw [countP_flatMap_const QOp.isCnot (gidBwd A B C) 4 _ (fun _ => rfl), List.length_reverse,
      List.length_range]
  simp [gidBig, gidHead, List.countP_append, List.countP_cons, h1, h2, QOp.isCnot]
  omega

@[simp] theorem x_gidBig : (gidBig k A B C).countP QOp.isX = 0 := by
  have h1 : ((List.range k).flatMap (gidFwd A B C)).countP QOp.isX = k * 0 := by
    rw [countP_flatMap_const QOp.isX (gidFwd A B C) 0 _ (fun _ => rfl), List.length_range]
  have h2 : ((List.range k).reverse.flatMap (gidBwd A B C)).countP QOp.isX = k * 0 := by
    rw [countP_flatMap_const QOp.isX (gidBwd A B C) 0 _ (fun _ => rfl), List.length_reverse,
      List.length_range]
  simp [gidBig, gidHead, List.countP_append, List.countP_cons, h1, h2, QOp.isX]

/-- **Exact Toffoli count of the coherent Gidney adder**: `2 (w - 1)` — the `w - 1` ANDs and
their `w - 1` coherent uncomputes. -/
theorem toffoli_gidneyAdd (w : ℕ) (h : 2 ≤ w) :
    (gidneyAdd w A B C).countP QOp.isTof = 2 * (w - 1) := by
  match w, h with
  | (k + 2), _ => simp [gidneyAdd]; omega

/-- **Exact CNOT count of the Gidney adder**: `7w - 11` for `w ≥ 2`. -/
theorem cnot_gidneyAdd (w : ℕ) (h : 2 ≤ w) :
    (gidneyAdd w A B C).countP QOp.isCnot = 7 * w - 11 := by
  match w, h with
  | (k + 2), _ => simp [gidneyAdd]; omega

/-- Gidney's adder has no negation. -/
theorem x_gidneyAdd (w : ℕ) : (gidneyAdd w A B C).countP QOp.isX = 0 := by
  match w with
  | 0 => rfl
  | 1 => rfl
  | (k + 2) => simp [gidneyAdd]

end GidneyCounts

/-- The live set of Gidney's adder: the two `w`-bit registers and the `w - 1` carry ancillas. -/
def gidLive (w : ℕ) (A B C : ℕ → ℕ) : Finset ℕ :=
  (Finset.range w).image A ∪ (Finset.range w).image B ∪
    (Finset.range (w - 1)).image (fun i => C (i + 1))

section GidLive

variable {w : ℕ} {A B C : ℕ → ℕ}

theorem gmemA {i : ℕ} (h : i < w) : A i ∈ gidLive w A B C := by
  simp only [gidLive, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  exact Or.inl (Or.inl ⟨i, h, rfl⟩)

theorem gmemB {i : ℕ} (h : i < w) : B i ∈ gidLive w A B C := by
  simp only [gidLive, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  exact Or.inl (Or.inr ⟨i, h, rfl⟩)

theorem gmemC {i : ℕ} (h : i < w - 1) : C (i + 1) ∈ gidLive w A B C := by
  simp only [gidLive, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  exact Or.inr ⟨i, h, rfl⟩

end GidLive

theorem wires_gidBig (k : ℕ) (A B C : ℕ → ℕ) :
    wiresOf (gidBig k A B C) ⊆ gidLive (k + 2) A B C := by
  intro q hq
  simp only [wiresOf, List.mem_toFinset, List.mem_flatMap] at hq
  obtain ⟨o, ho, hq⟩ := hq
  simp only [gidBig, gidHead, gidFwd, gidBwd, List.mem_append, List.mem_cons, List.mem_flatMap,
    List.mem_range, List.mem_reverse, List.not_mem_nil, or_false] at ho
  try casesm* _ ∨ _, ∃ _, _, _ ∧ _
  all_goals try subst_vars
  all_goals simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
  all_goals try casesm* _ ∨ _
  all_goals try subst_vars
  all_goals first
    | (apply gmemA; omega)
    | (apply gmemB; omega)
    | (apply gmemC; omega)

theorem wires_gidneyAdd (w : ℕ) (A B C : ℕ → ℕ) :
    wiresOf (gidneyAdd w A B C) ⊆ gidLive w A B C := by
  match w with
  | 0 => simp [gidneyAdd, wiresOf]
  | 1 =>
    intro q hq
    simp only [gidneyAdd, wiresOf, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    obtain ⟨o, ho, hq⟩ := hq
    subst ho
    simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
    try casesm* _ ∨ _
    all_goals try subst_vars
    all_goals first | (apply gmemA; omega) | (apply gmemB; omega)
  | (k + 2) => exact wires_gidBig k A B C

theorem wires_gidneySub (w : ℕ) (A B C : ℕ → ℕ) :
    wiresOf (gidneySub w A B C) ⊆ gidLive w A B C := by
  rw [gidneySub, wiresOf_inv]
  exact wires_gidneyAdd w A B C

/-- **The validator obligation of the coherent Gidney adder.** -/
theorem honours_gidneyAdd (E : CostEnv) (w : ℕ) (A B C : ℕ → ℕ) (L : Finset ℕ)
    (hL : gidLive w A B C ⊆ L)
    (hE : E.errSound [] (.unitary (toLow (gidneyAdd w A B C)))) :
    Honours E (classicalContract E (gidneyAdd w A B C) L) :=
  honours_classicalContract E _ L ((wires_gidneyAdd w A B C).trans hL) hE

/-- The peak of the coherent Gidney adder: the live set, which holds the `w - 1` carry
ancillas. -/
theorem peak_gidneyContract (E : CostEnv) (w : ℕ) (A B C : ℕ → ℕ) (L : Finset ℕ)
    (hL : gidLive w A B C ⊆ L) :
    (classicalContract E (gidneyAdd w A B C) L).cost.peakQubits = L.card :=
  classicalContract_peak E _ L ((wires_gidneyAdd w A B C).trans hL)

/-! ## Gidney's adder, measured form

The AND uncompute of arXiv:1709.06648 (Fig. 3): the AND qubit is measured in the `X` basis
(`H`, then `measureReset`), and a `CZ` on the two controls repairs the phase iff the outcome is
`1`. The AND itself stays a Toffoli here (four T in Clifford+T, the AND of the dirty-Toffoli
construction), so the measured form costs `w - 1` AND units — exactly what the adder tariff
charges — and `w - 1` measurements, against the `2 (w - 1)` Toffoli of the coherent form.
-/

open ForShor.Lowering.Construct.X in
/-- `CZ c t` as `H t ; CNOT c t ; H t`: Clifford, and not a `Phase`, so the construction carries
no rotation at all. -/
def czGate (c t : ℕ) : LowGate := .seq (.H t) (.seq (.CNOT c t) (.H t))

open ForShor.Lowering.Construct.X in
/-- The measured uncompute of the logical AND of `a` and `b` held on `t`. -/
def andUncomputeX (a b t : ℕ) : Shor.VE2.MLowGateX :=
  .seq (.unitary (.H t)) (.seq (.measureReset t) (condOnLast (czGate a b)))

open ForShor.Lowering.Construct.X in
/-- One backward round of the measured form. -/
def gidBwdRoundX (A B C : ℕ → ℕ) (j : ℕ) : Shor.VE2.MLowGateX :=
  .seq (.unitary (toLow [QOp.cnot (C (j + 1)) (C (j + 2))]))
    (.seq (andUncomputeX (A (j + 1)) (B (j + 1)) (C (j + 2)))
      (.unitary (toLow [QOp.cnot (C (j + 1)) (B (j + 1)), QOp.cnot (A (j + 1)) (B (j + 1)),
        QOp.cnot (C (j + 1)) (A (j + 1))])))

open ForShor.Lowering.Construct.X in
/-- The backward rounds `j - 1, …, 0` and the last AND uncompute. -/
def gidTailX (A B C : ℕ → ℕ) : ℕ → Shor.VE2.MLowGateX
  | 0 => .seq (andUncomputeX (A 0) (B 0) (C 1)) (.unitary (toLow [QOp.cnot (A 0) (B 0)]))
  | (j + 1) => .seq (gidBwdRoundX A B C j) (gidTailX A B C j)

open ForShor.Lowering.Construct.X in
/-- **Gidney's adder, measured form**: the forward half as one unitary part, then the measured
uncomputes. -/
def gidneyAddX (w : ℕ) (A B C : ℕ → ℕ) : Shor.VE2.MLowGateX :=
  match w with
  | 0 => .unitary .id
  | 1 => .unitary (toLow [QOp.cnot (A 0) (B 0)])
  | (k + 2) => .seq (.unitary (toLow (gidHead k A B C))) (gidTailX A B C k)

section MeasuredCounts

open ForShor.Lowering.Construct.X

variable (m : NegationMethod) (A B C : ℕ → ℕ)

@[simp] theorem measCount_seqX (a b : Shor.VE2.MLowGateX) :
    measCount (.seq a b) = measCount a + measCount b := rfl

@[simp] theorem measCount_unitaryX (g : LowGate) : measCount (.unitary g) = 0 := rfl

@[simp] theorem rotationAnglesX_seqX (a b : Shor.VE2.MLowGateX) :
    rotationAnglesX (.seq a b) = rotationAnglesX a + rotationAnglesX b := rfl

@[simp] theorem toffoliCountX_seq (a b : Shor.VE2.MLowGateX) :
    toffoliCountX m (.seq a b) = toffoliCountX m a + toffoliCountX m b := by
  simp [toffoliCountX, resourcesX, GateResources.seq]

@[simp] theorem toffoliCountX_unitary_toLow (ops : List QOp) :
    toffoliCountX m (.unitary (toLow ops)) = ops.countP QOp.isTof := by
  simp [toffoliCountX, resourcesX, resources_toLow]

@[simp] theorem rotationAnglesX_unitary_toLow (ops : List QOp) :
    rotationAnglesX (.unitary (toLow ops)) = 0 := rotationAngles_toLow ops

@[simp] theorem toffoliCountX_andUncomputeX (a b t : ℕ) :
    toffoliCountX m (andUncomputeX a b t) = 0 := by
  simp [andUncomputeX, czGate, toffoliCountX, resourcesX, condOnLast, GateResources.seq,
    LowGate.resources]

@[simp] theorem measCount_andUncomputeX (a b t : ℕ) : measCount (andUncomputeX a b t) = 1 := rfl

@[simp] theorem rotationAnglesX_andUncomputeX (a b t : ℕ) :
    rotationAnglesX (andUncomputeX a b t) = 0 := by
  simp [andUncomputeX, czGate, rotationAnglesX, condOnLast, rotationAngles]

theorem shapedX_andUncomputeX (a b t : ℕ) : ShapedX (andUncomputeX a b t) :=
  ⟨trivial, trivial, shapedX_condOnLast _⟩

/-- The head of the circuit holds all `w - 1` ANDs. -/
@[simp] theorem toffoli_gidHead (k : ℕ) : (gidHead k A B C).countP QOp.isTof = k + 1 := by
  have h1 : ((List.range k).flatMap (gidFwd A B C)).countP QOp.isTof = k * 1 := by
    rw [countP_flatMap_const QOp.isTof (gidFwd A B C) 1 _ (fun _ => rfl), List.length_range]
  simp [gidHead, List.countP_append, List.countP_cons, h1, QOp.isTof]

/-- The measured tail holds no Toffoli: its AND uncomputes are measurements. -/
@[simp] theorem toffoliCountX_gidTailX (j : ℕ) : toffoliCountX m (gidTailX A B C j) = 0 := by
  induction j with
  | zero => simp [gidTailX, QOp.isTof]
  | succ j ih => simp [gidTailX, gidBwdRoundX, ih, QOp.isTof]

/-- **The measured tail makes exactly `j + 1` measurements.** -/
@[simp] theorem measCount_gidTailX (j : ℕ) : measCount (gidTailX A B C j) = j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [gidTailX, gidBwdRoundX, ih]; omega

@[simp] theorem rotationAnglesX_gidTailX (j : ℕ) : rotationAnglesX (gidTailX A B C j) = 0 := by
  induction j with
  | zero => simp [gidTailX]
  | succ j ih => simp [gidTailX, gidBwdRoundX, ih]

theorem shapedX_gidTailX (j : ℕ) : ShapedX (gidTailX A B C j) := by
  induction j with
  | zero => exact ⟨shapedX_andUncomputeX _ _ _, trivial⟩
  | succ j ih =>
    exact ⟨⟨trivial, shapedX_andUncomputeX _ _ _, trivial⟩, ih⟩

/-- **Exact AND/Toffoli count of the measured Gidney adder**: `w - 1`, the tariff's unit count
(four T each). -/
theorem toffoliCountX_gidneyAddX (w : ℕ) (h : 2 ≤ w) :
    toffoliCountX m (gidneyAddX w A B C) = w - 1 := by
  match w, h with
  | (k + 2), _ => simp [gidneyAddX]

/-- **Exact measurement count of the measured Gidney adder**: `w - 1`. -/
theorem measCount_gidneyAddX (w : ℕ) (h : 2 ≤ w) :
    measCount (gidneyAddX w A B C) = w - 1 := by
  match w, h with
  | (k + 2), _ => simp [gidneyAddX]

/-- **The measured form carries no rotation**: its expected T is exactly the AND charge, and its
`CZ` fixups are Clifford. -/
theorem rotationAnglesX_gidneyAddX (w : ℕ) (A B C : ℕ → ℕ) :
    rotationAnglesX (gidneyAddX w A B C) = 0 := by
  match w with
  | 0 => rfl
  | 1 => simp [gidneyAddX]
  | (k + 2) => simp [gidneyAddX]

theorem shapedX_gidneyAddX (w : ℕ) : ShapedX (gidneyAddX w A B C) := by
  match w with
  | 0 => trivial
  | 1 => trivial
  | (k + 2) => exact ⟨trivial, shapedX_gidTailX A B C k⟩

end MeasuredCounts

/-! ### The walk of the measured form: live set, peak, well-formedness -/

section MeasuredWalk

open ForShor.Lowering.Construct.X

/-- A list whose gates act on live wires only. -/
theorem wiresOf_subset_of (ops : List QOp) (L : Finset ℕ)
    (h : ∀ o ∈ ops, ∀ q ∈ o.wires, q ∈ L) : wiresOf ops ⊆ L := by
  intro q hq
  simp only [wiresOf, List.mem_toFinset, List.mem_flatMap] at hq
  obtain ⟨o, ho, hq⟩ := hq
  exact h o ho q hq

theorem after_H_of_mem {t : ℕ} {L : Finset ℕ} (h : t ∈ L) :
    QubitCount.after (.H t) true L = L :=
  Finset.union_eq_left.mpr (by simp [LowGate.usedQubits, h])

theorem after_CNOT_of_mem {c t : ℕ} {L : Finset ℕ} (hc : c ∈ L) (ht : t ∈ L) :
    QubitCount.after (.CNOT c t) true L = L :=
  Finset.union_eq_left.mpr (by simp [LowGate.usedQubits, Finset.insert_subset_iff, hc, ht])

theorem after_czGate_of_mem {a b : ℕ} {L : Finset ℕ} (ha : a ∈ L) (hb : b ∈ L) :
    QubitCount.after (czGate a b) true L = L := by
  show QubitCount.after (.seq (.CNOT a b) (.H b)) true (QubitCount.after (.H b) true L) = L
  rw [after_H_of_mem hb]
  show QubitCount.after (.H b) true (QubitCount.after (.CNOT a b) true L) = L
  rw [after_CNOT_of_mem ha hb, after_H_of_mem hb]

theorem wf_czGate_of_mem {a b : ℕ} {L : Finset ℕ} (ha : a ∈ L) (hb : b ∈ L) :
    QubitCount.WellFormed (czGate a b) true L := by
  refine ⟨by simp [QubitCount.WellFormed, LowGate.usedQubits, hb], ?_⟩
  rw [after_H_of_mem hb]
  refine ⟨by simp [QubitCount.WellFormed, LowGate.usedQubits, Finset.insert_subset_iff, ha, hb],
    ?_⟩
  rw [after_CNOT_of_mem ha hb]
  simp [QubitCount.WellFormed, LowGate.usedQubits, hb]

theorem peak_czGate_of_mem (m : NegationMethod) {a b : ℕ} {L : Finset ℕ} (ha : a ∈ L)
    (hb : b ∈ L) : LowGate.peakQubitsFor m (czGate a b) L = L.card := by
  have hH : QubitCount.peak (QubitCount.scratchFor m) (.H b) true L = L.card := by
    show (L ∪ LowGate.usedQubits (.H b)).card + QubitCount.scratchFor m (.H b) = L.card
    rw [show L ∪ LowGate.usedQubits (.H b) = L from after_H_of_mem hb]
    simp
  have hC : QubitCount.peak (QubitCount.scratchFor m) (.CNOT a b) true L = L.card := by
    show (L ∪ LowGate.usedQubits (.CNOT a b)).card + QubitCount.scratchFor m (.CNOT a b) = L.card
    rw [show L ∪ LowGate.usedQubits (.CNOT a b) = L from after_CNOT_of_mem ha hb]
    simp
  show max (QubitCount.peak (QubitCount.scratchFor m) (.H b) true L)
      (QubitCount.peak (QubitCount.scratchFor m) (.seq (.CNOT a b) (.H b)) true
        (QubitCount.after (.H b) true L)) = L.card
  rw [after_H_of_mem hb, hH]
  show max L.card (max (QubitCount.peak (QubitCount.scratchFor m) (.CNOT a b) true L)
      (QubitCount.peak (QubitCount.scratchFor m) (.H b) true
        (QubitCount.after (.CNOT a b) true L))) = L.card
  rw [after_CNOT_of_mem ha hb, hH, hC]
  simp

variable {A B C : ℕ → ℕ}

theorem afterX_andUncomputeX {a b t : ℕ} {L : Finset ℕ} (ha : a ∈ L) (hb : b ∈ L) (ht : t ∈ L) :
    afterX (andUncomputeX a b t) L = L := by
  have e1 : afterX (Shor.VE2.MLowGateX.unitary (.H t)) L = L := after_H_of_mem ht
  have e2 : afterX (Shor.VE2.MLowGateX.measureReset t) L = L := Finset.insert_eq_self.mpr ht
  have e3 : afterX (condOnLast (czGate a b)) L = L := after_czGate_of_mem ha hb
  show afterX (condOnLast (czGate a b))
      (afterX (Shor.VE2.MLowGateX.measureReset t)
        (afterX (Shor.VE2.MLowGateX.unitary (.H t)) L)) = L
  rw [e1, e2, e3]

theorem peakX_andUncomputeX (m : NegationMethod) {a b t : ℕ} {L : Finset ℕ} (ha : a ∈ L)
    (hb : b ∈ L) (ht : t ∈ L) : peakX m (andUncomputeX a b t) L = L.card := by
  have e1 : afterX (Shor.VE2.MLowGateX.unitary (.H t)) L = L := after_H_of_mem ht
  have e2 : afterX (Shor.VE2.MLowGateX.measureReset t) L = L := Finset.insert_eq_self.mpr ht
  have p1 : peakX m (Shor.VE2.MLowGateX.unitary (.H t)) L = L.card := by
    show (L ∪ LowGate.usedQubits (.H t)).card + QubitCount.scratchFor m (.H t) = L.card
    rw [show L ∪ LowGate.usedQubits (.H t) = L from after_H_of_mem ht]
    simp
  have p2 : peakX m (Shor.VE2.MLowGateX.measureReset t) L = L.card := by
    show (insert t L).card = L.card
    rw [Finset.insert_eq_self.mpr ht]
  have p3 : peakX m (condOnLast (czGate a b)) L = L.card := peak_czGate_of_mem m ha hb
  show max (peakX m (Shor.VE2.MLowGateX.unitary (.H t)) L)
      (max (peakX m (Shor.VE2.MLowGateX.measureReset t)
          (afterX (Shor.VE2.MLowGateX.unitary (.H t)) L))
        (peakX m (condOnLast (czGate a b))
          (afterX (Shor.VE2.MLowGateX.measureReset t)
            (afterX (Shor.VE2.MLowGateX.unitary (.H t)) L)))) = L.card
  rw [e1, e2, p1, p2, p3]
  simp

theorem wfX_andUncomputeX {a b t : ℕ} {L : Finset ℕ} (ha : a ∈ L) (hb : b ∈ L) (ht : t ∈ L) :
    wfX (andUncomputeX a b t) L := by
  have e1 : afterX (Shor.VE2.MLowGateX.unitary (.H t)) L = L := after_H_of_mem ht
  have e2 : afterX (Shor.VE2.MLowGateX.measureReset t) L = L := Finset.insert_eq_self.mpr ht
  refine ⟨by simp [wfX, QubitCount.WellFormed, LowGate.usedQubits, ht], ?_⟩
  rw [e1]
  exact ⟨trivial, by rw [e2]; exact wf_czGate_of_mem ha hb⟩

end MeasuredWalk

section MeasuredRounds

open ForShor.Lowering.Construct.X

variable {A B C : ℕ → ℕ}

theorem gidLive_mono {w w' : ℕ} (A B C : ℕ → ℕ) (h : w ≤ w') :
    gidLive w A B C ⊆ gidLive w' A B C := by
  intro q hq
  simp only [gidLive, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hq ⊢
  rcases hq with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · exact Or.inl (Or.inl ⟨i, by omega, rfl⟩)
  · exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)
  · exact Or.inr ⟨i, by omega, rfl⟩

section Round

variable {j : ℕ} {L : Finset ℕ} (h1 : A (j + 1) ∈ L) (h2 : B (j + 1) ∈ L) (h3 : C (j + 1) ∈ L)
  (h4 : C (j + 2) ∈ L)

include h3 h4 in
theorem wires_roundHead : wiresOf [QOp.cnot (C (j + 1)) (C (j + 2))] ⊆ L := by
  refine wiresOf_subset_of _ _ ?_
  intro o ho q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho
  simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  exacts [h3, h4]

include h1 h2 h3 in
theorem wires_roundTail :
    wiresOf [QOp.cnot (C (j + 1)) (B (j + 1)), QOp.cnot (A (j + 1)) (B (j + 1)),
      QOp.cnot (C (j + 1)) (A (j + 1))] ⊆ L := by
  refine wiresOf_subset_of _ _ ?_
  intro o ho q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;>
    (simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq;
     rcases hq with rfl | rfl) <;> assumption

include h1 h2 h3 h4 in
theorem afterX_gidBwdRoundX : afterX (gidBwdRoundX A B C j) L = L := by
  have e1 : afterX (Shor.VE2.MLowGateX.unitary (toLow [QOp.cnot (C (j + 1)) (C (j + 2))])) L = L :=
    after_toLow_of_subset _ L (wires_roundHead h3 h4)
  have e2 : afterX (andUncomputeX (A (j + 1)) (B (j + 1)) (C (j + 2))) L = L :=
    afterX_andUncomputeX h1 h2 h4
  have e3 : afterX (Shor.VE2.MLowGateX.unitary (toLow
      [QOp.cnot (C (j + 1)) (B (j + 1)), QOp.cnot (A (j + 1)) (B (j + 1)),
       QOp.cnot (C (j + 1)) (A (j + 1))])) L = L :=
    after_toLow_of_subset _ L (wires_roundTail h1 h2 h3)
  show afterX _ (afterX _ (afterX _ L)) = L
  rw [e1, e2, e3]

include h1 h2 h3 h4 in
theorem peakX_gidBwdRoundX (m : NegationMethod) : peakX m (gidBwdRoundX A B C j) L = L.card := by
  have e1 : afterX (Shor.VE2.MLowGateX.unitary (toLow [QOp.cnot (C (j + 1)) (C (j + 2))])) L = L :=
    after_toLow_of_subset _ L (wires_roundHead h3 h4)
  have e2 : afterX (andUncomputeX (A (j + 1)) (B (j + 1)) (C (j + 2))) L = L :=
    afterX_andUncomputeX h1 h2 h4
  have p1 : peakX m (Shor.VE2.MLowGateX.unitary (toLow [QOp.cnot (C (j + 1)) (C (j + 2))])) L
      = L.card := peakQubitsFor_toLow_of_subset _ _ L (wires_roundHead h3 h4)
  have p2 : peakX m (andUncomputeX (A (j + 1)) (B (j + 1)) (C (j + 2))) L = L.card :=
    peakX_andUncomputeX m h1 h2 h4
  have p3 : peakX m (Shor.VE2.MLowGateX.unitary (toLow
      [QOp.cnot (C (j + 1)) (B (j + 1)), QOp.cnot (A (j + 1)) (B (j + 1)),
       QOp.cnot (C (j + 1)) (A (j + 1))])) L = L.card :=
    peakQubitsFor_toLow_of_subset _ _ L (wires_roundTail h1 h2 h3)
  show max (peakX m _ L) (max (peakX m _ (afterX _ L)) (peakX m _ (afterX _ (afterX _ L)))) = L.card
  rw [e1, e2, p1, p2, p3]
  simp

include h1 h2 h3 h4 in
theorem wfX_gidBwdRoundX : wfX (gidBwdRoundX A B C j) L := by
  have e1 : afterX (Shor.VE2.MLowGateX.unitary (toLow [QOp.cnot (C (j + 1)) (C (j + 2))])) L = L :=
    after_toLow_of_subset _ L (wires_roundHead h3 h4)
  have e2 : afterX (andUncomputeX (A (j + 1)) (B (j + 1)) (C (j + 2))) L = L :=
    afterX_andUncomputeX h1 h2 h4
  refine ⟨wellFormed_toLow _ L (wires_roundHead h3 h4), ?_⟩
  rw [e1]
  refine ⟨wfX_andUncomputeX h1 h2 h4, ?_⟩
  rw [e2]
  exact wellFormed_toLow _ L (wires_roundTail h1 h2 h3)

end Round

/-- The last AND uncompute and the last sum bit. -/
theorem wires_lastCnot {L : Finset ℕ} (h1 : A 0 ∈ L) (h2 : B 0 ∈ L) :
    wiresOf [QOp.cnot (A 0) (B 0)] ⊆ L := by
  refine wiresOf_subset_of _ _ ?_
  intro o ho q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho
  simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  exacts [h1, h2]

theorem afterX_gidTailX (j : ℕ) (L : Finset ℕ) (hL : gidLive (j + 2) A B C ⊆ L) :
    afterX (gidTailX A B C j) L = L := by
  induction j with
  | zero =>
    have hA : A 0 ∈ L := hL (gmemA (by omega))
    have hB : B 0 ∈ L := hL (gmemB (by omega))
    have hC : C 1 ∈ L := hL (gmemC (i := 0) (by omega))
    show afterX _ (afterX (andUncomputeX (A 0) (B 0) (C 1)) L) = L
    rw [afterX_andUncomputeX hA hB hC]
    exact after_toLow_of_subset _ L (wires_lastCnot hA hB)
  | succ j ih =>
    have h1 : A (j + 1) ∈ L := hL (gmemA (by omega))
    have h2 : B (j + 1) ∈ L := hL (gmemB (by omega))
    have h3 : C (j + 1) ∈ L := hL (gmemC (i := j) (by omega))
    have h4 : C (j + 2) ∈ L := hL (gmemC (i := j + 1) (by omega))
    show afterX (gidTailX A B C j) (afterX (gidBwdRoundX A B C j) L) = L
    rw [afterX_gidBwdRoundX h1 h2 h3 h4]
    exact ih ((gidLive_mono A B C (by omega)).trans hL)

theorem peakX_gidTailX (m : NegationMethod) (j : ℕ) (L : Finset ℕ)
    (hL : gidLive (j + 2) A B C ⊆ L) : peakX m (gidTailX A B C j) L = L.card := by
  induction j with
  | zero =>
    have hA : A 0 ∈ L := hL (gmemA (by omega))
    have hB : B 0 ∈ L := hL (gmemB (by omega))
    have hC : C 1 ∈ L := hL (gmemC (i := 0) (by omega))
    show max (peakX m (andUncomputeX (A 0) (B 0) (C 1)) L)
      (peakX m _ (afterX (andUncomputeX (A 0) (B 0) (C 1)) L)) = L.card
    have plast : peakX m (Shor.VE2.MLowGateX.unitary (toLow [QOp.cnot (A 0) (B 0)])) L = L.card :=
      peakQubitsFor_toLow_of_subset m _ L (wires_lastCnot hA hB)
    rw [afterX_andUncomputeX hA hB hC, peakX_andUncomputeX m hA hB hC, plast]
    simp
  | succ j ih =>
    have h1 : A (j + 1) ∈ L := hL (gmemA (by omega))
    have h2 : B (j + 1) ∈ L := hL (gmemB (by omega))
    have h3 : C (j + 1) ∈ L := hL (gmemC (i := j) (by omega))
    have h4 : C (j + 2) ∈ L := hL (gmemC (i := j + 1) (by omega))
    show max (peakX m (gidBwdRoundX A B C j) L)
      (peakX m (gidTailX A B C j) (afterX (gidBwdRoundX A B C j) L)) = L.card
    rw [afterX_gidBwdRoundX h1 h2 h3 h4, peakX_gidBwdRoundX h1 h2 h3 h4 m,
      ih ((gidLive_mono A B C (by omega)).trans hL)]
    simp

theorem wfX_gidTailX (j : ℕ) (L : Finset ℕ) (hL : gidLive (j + 2) A B C ⊆ L) :
    wfX (gidTailX A B C j) L := by
  induction j with
  | zero =>
    have hA : A 0 ∈ L := hL (gmemA (by omega))
    have hB : B 0 ∈ L := hL (gmemB (by omega))
    have hC : C 1 ∈ L := hL (gmemC (i := 0) (by omega))
    refine ⟨wfX_andUncomputeX hA hB hC, ?_⟩
    rw [afterX_andUncomputeX hA hB hC]
    exact wellFormed_toLow _ L (wires_lastCnot hA hB)
  | succ j ih =>
    have h1 : A (j + 1) ∈ L := hL (gmemA (by omega))
    have h2 : B (j + 1) ∈ L := hL (gmemB (by omega))
    have h3 : C (j + 1) ∈ L := hL (gmemC (i := j) (by omega))
    have h4 : C (j + 2) ∈ L := hL (gmemC (i := j + 1) (by omega))
    refine ⟨wfX_gidBwdRoundX h1 h2 h3 h4, ?_⟩
    rw [afterX_gidBwdRoundX h1 h2 h3 h4]
    exact ih ((gidLive_mono A B C (by omega)).trans hL)

end MeasuredRounds

/-! ### The measured adder's contract -/

section MeasuredContract

open ForShor.Lowering.Construct.X

variable {A B C : ℕ → ℕ}

theorem wires_gidHead (k : ℕ) (A B C : ℕ → ℕ) :
    wiresOf (gidHead k A B C) ⊆ gidLive (k + 2) A B C := by
  intro q hq
  simp only [wiresOf, List.mem_toFinset, List.mem_flatMap] at hq
  obtain ⟨o, ho, hq⟩ := hq
  simp only [gidHead, gidFwd, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at ho
  try casesm* _ ∨ _, ∃ _, _, _ ∧ _
  all_goals try subst_vars
  all_goals simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
  all_goals try casesm* _ ∨ _
  all_goals try subst_vars
  all_goals first
    | (apply gmemA; omega)
    | (apply gmemB; omega)
    | (apply gmemC; omega)

theorem afterX_gidneyAddX (w : ℕ) (L : Finset ℕ) (hL : gidLive w A B C ⊆ L) :
    afterX (gidneyAddX w A B C) L = L := by
  match w with
  | 0 => rfl
  | 1 =>
    refine after_toLow_of_subset _ L (wires_lastCnot (hL (gmemA (by omega)))
      (hL (gmemB (by omega))))
  | (k + 2) =>
    show afterX (gidTailX A B C k)
      (afterX (Shor.VE2.MLowGateX.unitary (toLow (gidHead k A B C))) L) = L
    rw [show afterX (Shor.VE2.MLowGateX.unitary (toLow (gidHead k A B C))) L = L from
      after_toLow_of_subset _ L ((wires_gidHead k A B C).trans hL)]
    exact afterX_gidTailX k L hL

/-- **The exact peak of the measured Gidney adder**: the live set, which holds the two registers
and the `w - 1` AND ancillas; the measured uncompute recycles each ancilla rather than
allocating. -/
theorem peakX_gidneyAddX (m : NegationMethod) (w : ℕ) (L : Finset ℕ)
    (hL : gidLive w A B C ⊆ L) : peakX m (gidneyAddX w A B C) L = L.card := by
  match w with
  | 0 => rfl
  | 1 =>
    exact peakQubitsFor_toLow_of_subset m _ L
      (wires_lastCnot (hL (gmemA (by omega))) (hL (gmemB (by omega))))
  | (k + 2) =>
    have e1 : afterX (Shor.VE2.MLowGateX.unitary (toLow (gidHead k A B C))) L = L :=
      after_toLow_of_subset _ L ((wires_gidHead k A B C).trans hL)
    have p1 : peakX m (Shor.VE2.MLowGateX.unitary (toLow (gidHead k A B C))) L = L.card :=
      peakQubitsFor_toLow_of_subset m _ L ((wires_gidHead k A B C).trans hL)
    show max (peakX m (Shor.VE2.MLowGateX.unitary (toLow (gidHead k A B C))) L)
      (peakX m (gidTailX A B C k)
        (afterX (Shor.VE2.MLowGateX.unitary (toLow (gidHead k A B C))) L)) = L.card
    rw [e1, p1, peakX_gidTailX m k L hL]
    simp

theorem wfX_gidneyAddX (w : ℕ) (L : Finset ℕ) (hL : gidLive w A B C ⊆ L) :
    wfX (gidneyAddX w A B C) L := by
  match w with
  | 0 => trivial
  | 1 =>
    exact wellFormed_toLow _ L (wires_lastCnot (hL (gmemA (by omega))) (hL (gmemB (by omega))))
  | (k + 2) =>
    refine ⟨wellFormed_toLow _ L ((wires_gidHead k A B C).trans hL), ?_⟩
    rw [show afterX (Shor.VE2.MLowGateX.unitary (toLow (gidHead k A B C))) L = L from
      after_toLow_of_subset _ L ((wires_gidHead k A B C).trans hL)]
    exact wfX_gidTailX k L hL

/-- The contract of a measured construction, with every field the walk's own value. -/
def contractX (E : CostEnvX) (g : Shor.VE2.MLowGateX) (L : Finset ℕ) : CoreContractX where
  den := g
  inLive := L
  outLive := afterX g L
  clean := false
  coherent := coherentX g
  peak := fun L' => peakX E.negation g L'
  toffoli := toffoliCountX E.negation g
  measurements := measCount g
  tExact := E.tOfToffoli * (toffoliCountX E.negation g : ℚ) +
    ((rotationAnglesX g).map E.tOfAngle).sum
  err := []

/-- **The validator obligation of a measured construction**: exact cost, exact peak, exact
measurement count, the live set the walk gives, the `condOnLast` shape. -/
theorem honoursX_contractX (E : CostEnvX) (g : Shor.VE2.MLowGateX) (L : Finset ℕ)
    (hwf : wfX g L) (hsh : ShapedX g) (hE : E.errSoundX [] g) :
    HonoursX E (contractX E g L) where
  cost_exact := { peak_eq := rfl, toffoli_eq := rfl, texact_eq := rfl, err_sound := hE }
  peak_def := fun _ => rfl
  meas_eq := rfl
  live_out := rfl
  coherent_spec := fun h => h
  clean_spec := fun h => by simp [contractX] at h
  wf_den := hwf
  shaped := hsh

/-- **The validator obligation of the measured Gidney adder.** -/
theorem honoursX_gidneyAddX (E : CostEnvX) (w : ℕ) (L : Finset ℕ) (hL : gidLive w A B C ⊆ L)
    (hE : E.errSoundX [] (gidneyAddX w A B C)) :
    HonoursX E (contractX E (gidneyAddX w A B C) L) :=
  honoursX_contractX E _ L (wfX_gidneyAddX w L hL) (shapedX_gidneyAddX A B C w) hE

end MeasuredContract

/-! ## The sliced adder

`LowGate.AddScaled dst src negSrc shift` is `dst := dst + 2 ^ shift * src mod 2 ^ w`, `w` the
width of `dst`. The shifted source is never formed: the low `w - shift` bits of `src` are added
into the high `w - shift` bits of `dst`, one adder of the surviving width
`shiftedAddWidth w shift = w - shift` — the library's `addScaledResources`, the engine's
`sliced_add_overlay` and the Rust tariff's `effective (width, shift, sliced)`. The width-1 case
is one CNOT and the width-0 case (the source shifted out of the register) is nothing.
-/

/-- `tariffs::add_units`: the Toffoli-class units of one adder of surviving width `e`. -/
def addUnits (e : ℕ) (gidney : Bool) : ℕ :=
  if e < 2 then 0 else if gidney then e - 1 else 2 * e - 3

/-- `tariffs::add_ancilla`: the clean ancillas the adder holds. -/
def addAncilla (e : ℕ) (gidney : Bool) : ℕ :=
  if e < 2 then 0 else if gidney then e - 1 else 1

/-- The tariff's T column: four T per Toffoli-class unit. -/
def tariffT (e : ℕ) (gidney : Bool) : ℕ := 4 * addUnits e gidney

/-- The Cuccaro sliced adder: `dst := dst + 2 ^ shift * src`, as one adder on the surviving
bits. `A` indexes the source and `B` the destination. -/
def slicedAdd (w shift : ℕ) (negSrc : Bool) (A B : ℕ → ℕ) (x : ℕ) : List QOp :=
  if negSrc then cuccaroSub (shiftedAddWidth w shift) A (fun i => B (i + shift)) x
  else cuccaroAdd (shiftedAddWidth w shift) A (fun i => B (i + shift)) x

/-- The same with Gidney's adder (coherent form). -/
def slicedAddG (w shift : ℕ) (negSrc : Bool) (A B C : ℕ → ℕ) : List QOp :=
  if negSrc then gidneySub (shiftedAddWidth w shift) A (fun i => B (i + shift)) C
  else gidneyAdd (shiftedAddWidth w shift) A (fun i => B (i + shift)) C

section Tariff

variable (A B C : ℕ → ℕ) (x : ℕ)

/-- The Cuccaro adder's unit count at every width, degenerate widths included. -/
theorem toffoli_cuccaroAdd_all (w : ℕ) :
    (cuccaroAdd w A B x).countP QOp.isTof = addUnits w false := by
  match w with
  | 0 => rfl
  | 1 => rfl
  | (k + 2) =>
    rw [toffoli_cuccaroAdd _ _ _ _ (by omega)]
    simp [addUnits]

/-- The coherent Gidney adder runs each unit twice. -/
theorem toffoli_gidneyAdd_all (w : ℕ) :
    (gidneyAdd w A B C).countP QOp.isTof = 2 * addUnits w true := by
  match w with
  | 0 => rfl
  | 1 => rfl
  | (k + 2) =>
    rw [toffoli_gidneyAdd _ _ _ _ (by omega)]
    simp [addUnits]

/-- The measured Gidney adder's unit count is the tariff's. -/
theorem toffoliCountX_gidneyAddX_all (m : NegationMethod) (w : ℕ) :
    ForShor.Lowering.Construct.X.toffoliCountX m (gidneyAddX w A B C) = addUnits w true := by
  match w with
  | 0 => rfl
  | 1 => simp [gidneyAddX, addUnits, QOp.isTof]
  | (k + 2) =>
    rw [toffoliCountX_gidneyAddX _ _ _ _ _ (by omega)]
    simp [addUnits]

/-- **The sliced Cuccaro adder matches the tariff's T column exactly** (four T per Toffoli). -/
theorem tariffT_slicedAdd (w shift : ℕ) (negSrc : Bool) :
    4 * (slicedAdd w shift negSrc A B x).countP QOp.isTof =
      tariffT (shiftedAddWidth w shift) false := by
  cases negSrc <;>
    simp [slicedAdd, cuccaroSub, inv, List.countP_reverse, toffoli_cuccaroAdd_all, tariffT]

/-- **The sliced Gidney adder, measured form, matches the tariff's T column exactly.** -/
theorem tariffT_slicedAddX (m : NegationMethod) (w shift : ℕ) :
    4 * ForShor.Lowering.Construct.X.toffoliCountX m
        (gidneyAddX (shiftedAddWidth w shift) A (fun i => B (i + shift)) C) =
      tariffT (shiftedAddWidth w shift) true := by
  rw [toffoliCountX_gidneyAddX_all, tariffT]

/-- **The sliced adder is charged exactly what the library charges `AddScaled`.** The clean
ancilla is the one the live set holds. -/
theorem resources_slicedAdd (M : LowGateResourceModel) (dst src : ExtReg) (shift : ℕ)
    (negSrc : Bool) (h : 3 ≤ shiftedAddWidth (ExtReg.width dst) shift) :
    LowGate.resources M (toLow (slicedAdd (ExtReg.width dst) shift negSrc A B x)) =
      { addScaledResources dst src negSrc shift with cleanAnc := 0 } := by
  have key : ∀ C' : ℕ → ℕ,
      LowGate.resources M (toLow (cuccaroAdd (shiftedAddWidth (ExtReg.width dst) shift) A C' x)) =
        { addScaledResources dst src negSrc shift with cleanAnc := 0 } := by
    intro C'
    rw [resources_cuccaroAdd _ _ _ _ _ h]
    rfl
  have keyS : ∀ C' : ℕ → ℕ,
      LowGate.resources M (toLow (cuccaroSub (shiftedAddWidth (ExtReg.width dst) shift) A C' x)) =
        { addScaledResources dst src negSrc shift with cleanAnc := 0 } := by
    intro C'
    have hk := key C'
    rw [resources_toLow] at hk
    rw [cuccaroSub, resources_toLow]
    simpa [inv, List.countP_reverse] using hk
  cases negSrc
  · simpa [slicedAdd] using key (fun i => B (i + shift))
  · simpa [slicedAdd] using keyS (fun i => B (i + shift))

end Tariff
