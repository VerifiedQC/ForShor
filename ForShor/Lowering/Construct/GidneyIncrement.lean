import ForShor.Lowering.Construct.Basic
import ForShor.ShorVerification.Implementation.AF.Quotient.Proofs.CensusSupport

/-!
# Gidney's increment with one borrowed ancilla, built gate for gate

The library charges a `w`-bit two's-complement negation (`ResourceModel.negateXGates`,
`negateCnotGates`, `negateToffoliGates`) by the gate counts of Gidney's increment gate with a
single borrowed ancilla, a circuit that was until now not built in Lean. This file builds it,
as an explicit `X`/`CNOT`/`Toffoli` list in `Shor.AF.Quotient.QOp`, and proves its exact counts,
so that the charge is a theorem about a circuit rather than a convention.

* Craig Gidney, "Constructing Large Increment Gates", 2015,
  `https://algassert.com/circuits/2015/06/12/Constructing-Large-Increment-Gates.html`
  (and Part 1, "Constructing Large Controlled Nots");
* Barenco, Bennett, Cleve, DiVincenzo, Margolus, Shor, Sleator, Smolin, Weinfurter,
  "Elementary gates for quantum computation", arXiv:quant-ph/9503016, Lemmas 7.2 and 7.3
  (the multi-controlled NOT with borrowed ancillae);
* Cuccaro, Draper, Kutin, Moulton, "A new quantum ripple-carry addition circuit",
  arXiv:quant-ph/0410184 (the ripple adder inside the borrowed increment).

The pieces, in the order the construction uses them:

* `mcxF` : `t ^= AND ctrls` with borrowed bits. With at least `k - 2` of them this is the
  library's own `Shor.AF.Quotient.mcx` (Barenco Lemma 7.2, `4 (k - 2)` Toffolis); with fewer it
  splits the controls in two around one borrowed bit (Lemma 7.3) and recurses.
* `cuccaroAdd` / `cuccaroSub` : the ripple adder `b ← b + a + c` and its reverse.
* `incBorrowed` : `v += 1` when at least `v.length` bits can be borrowed (subtract the borrowed
  garbage and the borrowed carry, complement the garbage, subtract again, restore, flip the top
  bit, conditionally complement before and after).
* `incF` : `v += 1` with any number of borrowed bits, by splitting `v` into a low and a high half.
* `increment` / `negate` : the `n`-bit increment on `v` with one borrowed ancilla, and
  `x ↦ -x` as `n` NOTs followed by it.

The counts are exact for every register of length at least 7 (`gc_increment`, `gc_negate`), and
`negate_link_*` states the library's charge as that circuit's count. Correctness
(`x ↦ x + 1 mod 2 ^ n`, the ancilla returned in whatever state it held) is stated in
`GidneyIncrementStatements.lean`; `Basic.bits_runQ` carries any such statement about the
classical `run` to every `LowerGateClass qs`.
-/

namespace ForShor.Lowering.Construct.GidneyIncrement

open Shor Shor.AF.Quotient ForShor.Lowering.Tree
open Shor.AF.Quotient.PQ3 (Sup Sup_nil Sup_append Sup_cons Sup_flatMap Sup_map Sup_mono Sup_mcx
  wires1 wires2 wires3 getD_mem getD_mem_of)

/-! ## The circuit -/

/-- `t ^= AND ctrls`, borrowing the dirty bits `borrow`, which are restored.

With `ctrls.length - 2` borrowed bits this is the library's `mcx` (Barenco Lemma 7.2); with
fewer, Lemma 7.3 splits the controls around one borrowed bit and recurses, twice each way.
`fuel` bounds the recursion depth; `mcxG` supplies enough of it. -/
def mcxF : ℕ → List ℕ → ℕ → List ℕ → List QOp
  | 0, _, _, _ => []
  | f + 1, ctrls, t, borrow =>
    if ctrls.length ≤ borrow.length + 2 then mcx ctrls t borrow
    else
      let a := borrow.headD 0
      let c1 := ctrls.take ((ctrls.length + 1) / 2)
      let c2 := ctrls.drop ((ctrls.length + 1) / 2)
      let half := mcxF f c1 a (c2 ++ t :: borrow.tail) ++ mcxF f (c2 ++ [a]) t (c1 ++ borrow.tail)
      half ++ half

/-- `t ^= AND ctrls` with borrowed bits: the split halves the control count, so the control
count is enough fuel. -/
def mcxG (ctrls : List ℕ) (t : ℕ) (borrow : List ℕ) : List QOp :=
  mcxF (ctrls.length + 1) ctrls t borrow

/-- One `MAJ` of the ripple adder at position `i`, on the carry chain `c :: a`. -/
def majGates (c : ℕ) (a b : List ℕ) (i : ℕ) : List QOp :=
  [QOp.cnot (a.getD i 0) (b.getD i 0), QOp.cnot (a.getD i 0) ((c :: a).getD i 0),
    QOp.tof ((c :: a).getD i 0) (b.getD i 0) (a.getD i 0)]

/-- One `UMA` of the ripple adder at position `i`. -/
def umaGates (c : ℕ) (a b : List ℕ) (i : ℕ) : List QOp :=
  [QOp.tof ((c :: a).getD i 0) (b.getD i 0) (a.getD i 0),
    QOp.cnot (a.getD i 0) ((c :: a).getD i 0), QOp.cnot ((c :: a).getD i 0) (b.getD i 0)]

/-- `b ← b + a + c (mod 2 ^ b.length)` for `a.length + 1 = b.length`, the ripple-carry adder of
arXiv:quant-ph/0410184: `MAJ` up the chain `c :: a`, the carry out into the top bit of `b`, then
`UMA` back down. `a` and `c` are returned unchanged. -/
def cuccaroAdd (c : ℕ) (a b : List ℕ) : List QOp :=
  (List.range a.length).flatMap (majGates c a b) ++
    QOp.cnot (a.getD (a.length - 1) 0) (b.getD a.length 0) ::
      (List.range a.length).reverse.flatMap (umaGates c a b)

/-- `b ← b - a - c`: every gate of the adder is self-inverse, so its reverse subtracts. -/
def cuccaroSub (c : ℕ) (a b : List ℕ) : List QOp := (cuccaroAdd c a b).reverse

/-- `v += 1` given at least `v.length` borrowed bits: `v.length - 1` of them hold a garbage value
`g` and one is the carry `c`. Subtract `g` and `c`, complement `g`, subtract again, restore `g`,
flip the top bit, with the whole register conditionally complemented on `c` before and after.
Both values of `c` give `v ↦ v + 1`, and `g` and `c` come back. -/
def incBorrowed (v borrow : List ℕ) : List QOp :=
  v.map (fun t => QOp.cnot (borrow.getD (v.length - 1) 0) t) ++
    cuccaroSub (borrow.getD (v.length - 1) 0) (borrow.take (v.length - 1)) v ++
    (borrow.take (v.length - 1)).map QOp.x ++
    cuccaroSub (borrow.getD (v.length - 1) 0) (borrow.take (v.length - 1)) v ++
    (borrow.take (v.length - 1)).map QOp.x ++
    [QOp.x (v.getD (v.length - 1) 0)] ++
    v.map (fun t => QOp.cnot (borrow.getD (v.length - 1) 0) t)

/-- `v += 1 (mod 2 ^ v.length)`, borrowing the dirty bits `borrow`.

Three or fewer bits: one multi-controlled NOT per bit, top bit first. At least `v.length`
borrowed bits: `incBorrowed`. Exactly `v.length - 1`: peel off the one multi-controlled NOT that
touches every bit, which frees the top bit for the rest. Otherwise split `v` into a low half `L`
and a high half `H`: controlled on the borrowed bit `a`, increment and decrement `H`, toggling
`a` and `H` whenever `L` is all ones in between, so that `H` is incremented exactly once iff `L`
is all ones, and then increment `L`. -/
def incF : ℕ → List ℕ → List ℕ → List QOp
  | 0, _, _ => []
  | f + 1, v, borrow =>
    if v.length ≤ 3 then
      (List.range v.length).reverse.flatMap (fun i => mcxG (v.take i) (v.getD i 0) borrow)
    else if v.length ≤ borrow.length then incBorrowed v borrow
    else if v.length - 1 ≤ borrow.length then
      mcxG (v.take (v.length - 1)) (v.getD (v.length - 1) 0) borrow ++
        incF f (v.take (v.length - 1)) (borrow ++ [v.getD (v.length - 1) 0])
    else
      let a := borrow.headD 0
      let rest := borrow.tail
      let low := v.take (v.length - (v.length - 1) / 2)
      let high := v.drop (v.length - (v.length - 1) / 2)
      let cinc := incF f (a :: high) (low ++ rest) ++ [QOp.x a]
      let tog := high.map (fun t => QOp.cnot a t) ++ mcxG low a (high ++ rest) ++
        high.map (fun t => QOp.cnot a t)
      cinc ++ tog ++ high.map QOp.x ++ cinc ++ high.map QOp.x ++ tog ++ incF f low (high ++ a :: rest)

/-- **The increment**: `v ↦ v + 1 (mod 2 ^ v.length)` on the register `v` (least significant bit
first) with the single borrowed ancilla `anc`, which may hold anything and is returned. -/
def increment (v : List ℕ) (anc : ℕ) : List QOp := incF (v.length + 1) v [anc]

/-- **The negation**: `x ↦ -x (mod 2 ^ v.length)`, the bitwise complement followed by the
increment. This is the circuit the library's `negateResources` charges for. -/
def negate (v : List ℕ) (anc : ℕ) : List QOp := v.map QOp.x ++ increment v anc

/-! ## Gate counts -/

/-- The gate census of a list: `X`, `CNOT`, `Toffoli`. -/
abbrev GC := ℕ × ℕ × ℕ

/-- The number of `X`, `CNOT` and `Toffoli` gates of a list. -/
def gc (l : List QOp) : GC := (l.countP QOp.isX, l.countP QOp.isCnot, l.countP QOp.isTof)

theorem countP_isX_eq (l : List QOp) : l.countP QOp.isX = (gc l).1 := rfl
theorem countP_isCnot_eq (l : List QOp) : l.countP QOp.isCnot = (gc l).2.1 := rfl
theorem countP_isTof_eq (l : List QOp) : l.countP QOp.isTof = (gc l).2.2 := rfl

@[simp] theorem gc_nil : gc [] = (0, 0, 0) := rfl
@[simp] theorem gc_single_x (q : ℕ) : gc [QOp.x q] = (1, 0, 0) := rfl
@[simp] theorem gc_single_cnot (c t : ℕ) : gc [QOp.cnot c t] = (0, 1, 0) := rfl
@[simp] theorem gc_single_tof (a b t : ℕ) : gc [QOp.tof a b t] = (0, 0, 1) := rfl

theorem gc_append (l₁ l₂ : List QOp) : gc (l₁ ++ l₂) = gc l₁ + gc l₂ := by
  simp [gc, List.countP_append]

theorem gc_cons (o : QOp) (l : List QOp) : gc (o :: l) = gc [o] + gc l := by
  simpa using gc_append [o] l

theorem gc_reverse (l : List QOp) : gc l.reverse = gc l := by
  simp [gc, List.countP_reverse]

theorem gc_map_x (l : List ℕ) : gc (l.map QOp.x) = (l.length, 0, 0) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.map_cons, gc, List.countP_cons, List.length_cons, QOp.isX, QOp.isCnot,
      QOp.isTof, Prod.mk.injEq, reduceIte, Bool.false_eq_true] at ih ⊢
    omega

theorem gc_map_cnot (c : ℕ) (l : List ℕ) :
    gc (l.map (fun t => QOp.cnot c t)) = (0, l.length, 0) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.map_cons, gc, List.countP_cons, List.length_cons, QOp.isX, QOp.isCnot,
      QOp.isTof, Prod.mk.injEq, reduceIte, Bool.false_eq_true] at ih ⊢
    omega

theorem gc_flatMap {α : Type} (l : List α) (f : α → List QOp) (x c t : ℕ)
    (h : ∀ y ∈ l, gc (f y) = (x, c, t)) :
    gc (l.flatMap f) = (l.length * x, l.length * c, l.length * t) := by
  induction l with
  | nil => simp [gc]
  | cons y l ih =>
    rw [List.flatMap_cons, gc_append, h y (by simp), ih (fun z hz => h z (by simp [hz]))]
    simp only [Prod.mk_add_mk, Prod.mk.injEq, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact ⟨Nat.add_comm _ _, Nat.add_comm _ _, Nat.add_comm _ _⟩

/-- Every gate of a multi-controlled NOT with at least three controls is a Toffoli. -/
theorem mcx_allTof (ctrls : List ℕ) (t : ℕ) (dirty : List ℕ) (h : 3 ≤ ctrls.length) :
    ∀ o ∈ mcx ctrls t dirty, o.isTof = true := by
  rcases ctrls with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, rest⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · intro o ho
    simp only [mcx, List.mem_append, List.mem_cons, List.mem_map] at ho
    rcases ho with (h' | h') | (h' | h') <;> rcases h' with rfl | ⟨s, hs, rfl⟩ <;> rfl

/-- The length of a multi-controlled NOT with at least three controls. -/
theorem length_mcx (ctrls : List ℕ) (t : ℕ) (dirty : List ℕ) (h : 3 ≤ ctrls.length) :
    (mcx ctrls t dirty).length = 4 * (ctrls.length - 2) := by
  rcases ctrls with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, rest⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp only [mcx, List.length_append, List.length_cons, List.length_map, List.length_range]
    omega

/-- A list of Toffolis has no `X`, no `CNOT`, and as many Toffolis as gates. -/
theorem gc_of_allTof (l : List QOp) (h : ∀ o ∈ l, o.isTof = true) : gc l = (0, 0, l.length) := by
  have hx : l.countP QOp.isX = 0 := by
    refine List.countP_eq_zero.2 (fun o ho => ?_)
    have h1 := h o ho
    cases o
    · simp [QOp.isTof] at h1
    · simp [QOp.isX]
    · simp [QOp.isX]
  have hc : l.countP QOp.isCnot = 0 := by
    refine List.countP_eq_zero.2 (fun o ho => ?_)
    have h1 := h o ho
    cases o
    · simp [QOp.isTof] at h1
    · simp [QOp.isTof] at h1
    · simp [QOp.isCnot]
  have ht : l.countP QOp.isTof = l.length := List.countP_eq_length.2 h
  simp [gc, hx, hc, ht]

theorem gc_mcx (ctrls : List ℕ) (t : ℕ) (dirty : List ℕ) (h : 3 ≤ ctrls.length) :
    gc (mcx ctrls t dirty) = (0, 0, 4 * (ctrls.length - 2)) := by
  rw [gc_of_allTof _ (mcx_allTof ctrls t dirty h), length_mcx ctrls t dirty h]

theorem mcxG_eq_mcx (ctrls : List ℕ) (t : ℕ) (borrow : List ℕ)
    (hb : ctrls.length ≤ borrow.length + 2) : mcxG ctrls t borrow = mcx ctrls t borrow := by
  simp only [mcxG, mcxF, if_pos hb]

theorem gc_mcxG (ctrls : List ℕ) (t : ℕ) (borrow : List ℕ) (h3 : 3 ≤ ctrls.length)
    (hb : ctrls.length ≤ borrow.length + 2) :
    gc (mcxG ctrls t borrow) = (0, 0, 4 * (ctrls.length - 2)) := by
  rw [mcxG_eq_mcx _ _ _ hb, gc_mcx _ _ _ h3]

theorem gc_cuccaroAdd (c : ℕ) (a b : List ℕ) :
    gc (cuccaroAdd c a b) = (0, 4 * a.length + 1, 2 * a.length) := by
  have h1 := gc_flatMap (List.range a.length) (majGates c a b) 0 2 1 (fun _ _ => rfl)
  have h2 := gc_flatMap (List.range a.length).reverse (umaGates c a b) 0 2 1 (fun _ _ => rfl)
  rw [cuccaroAdd, gc_append, gc_cons, h1, h2]
  simp only [gc_single_cnot, List.length_range, List.length_reverse, Prod.mk_add_mk,
    Prod.mk.injEq]
  omega

theorem gc_cuccaroSub (c : ℕ) (a b : List ℕ) :
    gc (cuccaroSub c a b) = (0, 4 * a.length + 1, 2 * a.length) := by
  rw [cuccaroSub, gc_reverse, gc_cuccaroAdd]

theorem gc_incBorrowed (v borrow : List ℕ) (h2 : 2 ≤ v.length) (hb : v.length ≤ borrow.length) :
    gc (incBorrowed v borrow) =
      (2 * v.length - 1, 10 * v.length - 6, 4 * v.length - 4) := by
  have hgg : (borrow.take (v.length - 1)).length = v.length - 1 := by
    rw [List.length_take]; omega
  rw [incBorrowed]
  simp only [gc_append, gc_map_cnot, gc_map_x, gc_single_x, gc_cuccaroSub, hgg, Prod.mk_add_mk,
    Prod.mk.injEq]
  omega

/-! ### The branch equations of `incF` -/

theorem incF_bor (f : ℕ) (v borrow : List ℕ) (h3 : ¬ v.length ≤ 3)
    (hb : v.length ≤ borrow.length) : incF (f + 1) v borrow = incBorrowed v borrow := by
  simp only [incF, if_neg h3, if_pos hb]

theorem incF_peel (f : ℕ) (v borrow : List ℕ) (h3 : ¬ v.length ≤ 3)
    (hb : ¬ v.length ≤ borrow.length) (hb1 : v.length - 1 ≤ borrow.length) :
    incF (f + 1) v borrow =
      mcxG (v.take (v.length - 1)) (v.getD (v.length - 1) 0) borrow ++
        incF f (v.take (v.length - 1)) (borrow ++ [v.getD (v.length - 1) 0]) := by
  simp only [incF, if_neg h3, if_neg hb, if_pos hb1]

/-- The split branch with exactly one borrowed bit, the shape `increment` runs in. -/
theorem incF_split_one (f : ℕ) (v : List ℕ) (anc : ℕ) (h4 : 4 ≤ v.length)
    (low high : List ℕ) (hlow : low = v.take (v.length - (v.length - 1) / 2))
    (hhigh : high = v.drop (v.length - (v.length - 1) / 2))
    (cinc tog : List QOp) (hcinc : cinc = incF f (anc :: high) low ++ [QOp.x anc])
    (htog : tog = high.map (fun t => QOp.cnot anc t) ++ mcxG low anc high ++
      high.map (fun t => QOp.cnot anc t)) :
    incF (f + 1) v [anc] =
      cinc ++ tog ++ high.map QOp.x ++ cinc ++ high.map QOp.x ++ tog ++
        incF f low (high ++ [anc]) := by
  subst hlow; subst hhigh; subst hcinc; subst htog
  simp only [incF, List.length_singleton, if_neg (show ¬ v.length ≤ 3 by omega),
    if_neg (show ¬ v.length ≤ 1 by omega), if_neg (show ¬ v.length - 1 ≤ 1 by omega),
    List.headD_cons, List.tail_cons, List.append_nil]

/-! ### The census of `incF` on the branches the increment takes -/

theorem gc_incF_bor (f : ℕ) (v borrow : List ℕ) (h4 : 4 ≤ v.length)
    (hb : v.length ≤ borrow.length) (hf : 1 ≤ f) :
    gc (incF f v borrow) = (2 * v.length - 1, 10 * v.length - 6, 4 * v.length - 4) := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [incF_bor _ _ _ (by omega) hb, gc_incBorrowed _ _ (by omega) hb]

theorem gc_incF_peel (f : ℕ) (v borrow : List ℕ) (h5 : 5 ≤ v.length)
    (hb : ¬ v.length ≤ borrow.length) (hb1 : v.length - 1 ≤ borrow.length) (hf : 2 ≤ f) :
    gc (incF f v borrow) = (2 * v.length - 3, 10 * v.length - 16, 8 * v.length - 20) := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 + 1 := ⟨f - 2, by omega⟩
  have hlen : (v.take (v.length - 1)).length = v.length - 1 := by rw [List.length_take]; omega
  rw [incF_peel _ _ _ (by omega) hb hb1, gc_append,
    gc_mcxG _ _ _ (by rw [hlen]; omega) (by rw [hlen]; omega),
    gc_incF_bor _ _ _ (by rw [hlen]; omega)
      (by rw [hlen, List.length_append, List.length_singleton]; omega) (by omega), hlen]
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  omega

/-- **The exact census of the increment**, for every register of length at least 7 and any
single borrowed ancilla: `X = 4n - 3`, `CNOT = 17n - 22`, `Toffoli = 12n - 28` at even `n`, and
`X = 4n + 1`, `CNOT = 17n - 5`, `Toffoli = 10n - 18` at odd `n`. -/
theorem gc_increment (v : List ℕ) (anc : ℕ) (h7 : 7 ≤ v.length) :
    gc (increment v anc) =
      if v.length % 2 = 0 then (4 * v.length - 3, 17 * v.length - 22, 12 * v.length - 28)
      else (4 * v.length + 1, 17 * v.length - 5, 10 * v.length - 18) := by
  rw [increment, incF_split_one v.length v anc (by omega) _ _ rfl rfl _ _ rfl rfl]
  set h := (v.length - 1) / 2 with hh
  have hh3 : 3 ≤ h := by omega
  have hlow : (v.take (v.length - h)).length = v.length - h := by rw [List.length_take]; omega
  have hhigh : (v.drop (v.length - h)).length = h := by rw [List.length_drop]; omega
  have hcinc : gc (incF v.length (anc :: v.drop (v.length - h)) (v.take (v.length - h)))
      = (2 * h + 1, 10 * h + 4, 4 * h) := by
    rw [gc_incF_bor _ _ _ (by rw [List.length_cons, hhigh]; omega)
      (by rw [List.length_cons, hhigh, hlow]; omega) (by omega)]
    simp only [List.length_cons, hhigh, Prod.mk.injEq]
    omega
  have hmcx : gc (mcxG (v.take (v.length - h)) anc (v.drop (v.length - h)))
      = (0, 0, 4 * (v.length - h - 2)) := by
    rw [gc_mcxG _ _ _ (by rw [hlow]; omega) (by rw [hlow, hhigh]; omega), hlow]
  have hpar : v.length = 2 * h + 1 ∨ v.length = 2 * h + 2 := by omega
  rcases hpar with hp | hp
  · have hlast : gc (incF v.length (v.take (v.length - h)) (v.drop (v.length - h) ++ [anc]))
        = (2 * h + 1, 10 * h + 4, 4 * h) := by
      rw [gc_incF_bor _ _ _ (by rw [hlow]; omega)
        (by rw [hlow, List.length_append, hhigh, List.length_singleton]; omega) (by omega), hlow]
      simp only [Prod.mk.injEq]; omega
    rw [if_neg (by omega)]
    simp only [gc_append, gc_map_x, gc_map_cnot, gc_single_x, hcinc, hmcx, hlast, hhigh,
      Prod.mk_add_mk, Prod.mk.injEq]
    omega
  · have hlast : gc (incF v.length (v.take (v.length - h)) (v.drop (v.length - h) ++ [anc]))
        = (2 * h + 1, 10 * h + 4, 8 * h - 4) := by
      rw [gc_incF_peel _ _ _ (by rw [hlow]; omega)
        (by rw [hlow, List.length_append, hhigh, List.length_singleton]; omega)
        (by rw [hlow, List.length_append, hhigh, List.length_singleton]; omega) (by omega), hlow]
      simp only [Prod.mk.injEq]; omega
    rw [if_pos (by omega)]
    simp only [gc_append, gc_map_x, gc_map_cnot, gc_single_x, hcinc, hmcx, hlast, hhigh,
      Prod.mk_add_mk, Prod.mk.injEq]
    omega

/-- **The exact census of the negation**: the increment's, plus the `n` complement NOTs. -/
theorem gc_negate (v : List ℕ) (anc : ℕ) (h7 : 7 ≤ v.length) :
    gc (negate v anc) =
      if v.length % 2 = 0 then (5 * v.length - 3, 17 * v.length - 22, 12 * v.length - 28)
      else (5 * v.length + 1, 17 * v.length - 5, 10 * v.length - 18) := by
  rw [negate, gc_append, gc_map_x, gc_increment _ _ h7]
  split_ifs with hp <;> simp only [Prod.mk_add_mk, Prod.mk.injEq] <;> omega

/-! ### The counts, one gate kind at a time -/

theorem x_increment (v : List ℕ) (anc : ℕ) (h7 : 7 ≤ v.length) :
    (increment v anc).countP QOp.isX =
      if v.length % 2 = 0 then 4 * v.length - 3 else 4 * v.length + 1 := by
  rw [countP_isX_eq, gc_increment _ _ h7]; split_ifs <;> rfl

theorem cnot_increment (v : List ℕ) (anc : ℕ) (h7 : 7 ≤ v.length) :
    (increment v anc).countP QOp.isCnot =
      if v.length % 2 = 0 then 17 * v.length - 22 else 17 * v.length - 5 := by
  rw [countP_isCnot_eq, gc_increment _ _ h7]; split_ifs <;> rfl

theorem toffoli_increment (v : List ℕ) (anc : ℕ) (h7 : 7 ≤ v.length) :
    (increment v anc).countP QOp.isTof =
      if v.length % 2 = 0 then 12 * v.length - 28 else 10 * v.length - 18 := by
  rw [countP_isTof_eq, gc_increment _ _ h7]; split_ifs <;> rfl

/-! ### The link to the library's charge

`ResourceModel.negateXGates`, `negateCnotGates` and `negateToffoliGates` are exactly the counts
of this circuit at every width at least 7, so the library's negation charge is now a theorem
about a built circuit. -/

theorem negate_link_x (v : List ℕ) (anc : ℕ) (h7 : 7 ≤ v.length) :
    Shor.negateXGates v.length = (negate v anc).countP QOp.isX := by
  rw [countP_isX_eq, gc_negate _ _ h7, Shor.negateXGates]
  split_ifs <;> rfl

theorem negate_link_cnot (v : List ℕ) (anc : ℕ) (h7 : 7 ≤ v.length) :
    Shor.negateCnotGates v.length = (negate v anc).countP QOp.isCnot := by
  rw [countP_isCnot_eq, gc_negate _ _ h7, Shor.negateCnotGates]
  split_ifs <;> rfl

theorem negate_link_toffoli (v : List ℕ) (anc : ℕ) (h7 : 7 ≤ v.length) :
    Shor.negateToffoliGates v.length = (negate v anc).countP QOp.isTof := by
  rw [countP_isTof_eq, gc_negate _ _ h7, Shor.negateToffoliGates]
  split_ifs <;> rfl

/-- The library's whole `negateResources` charge, gate for gate, as the counts of this circuit
(its one clean ancilla is the borrowed `anc`). -/
theorem negate_link_resources (r : ExtReg) (v : List ℕ) (anc : ℕ) (h7 : 7 ≤ v.length)
    (hw : v.length = ExtReg.width r) :
    Shor.negateResources r =
      { x := (negate v anc).countP QOp.isX, cnot := (negate v anc).countP QOp.isCnot,
        toffoli := (negate v anc).countP QOp.isTof, cleanAnc := 1 } := by
  simp only [Shor.negateResources, ← hw, negate_link_x v anc h7, negate_link_cnot v anc h7,
    negate_link_toffoli v anc h7]

/-! ### The same counts through the library's cost walk -/

theorem toffoliCount_increment (m : NegationMethod) (v : List ℕ) (anc : ℕ) (h7 : 7 ≤ v.length) :
    toffoliCount m (.unitary (toLow (increment v anc))) =
      if v.length % 2 = 0 then 12 * v.length - 28 else 10 * v.length - 18 := by
  rw [toffoliCount_toLow]; exact toffoli_increment v anc h7

theorem toffoliCount_negate (m : NegationMethod) (v : List ℕ) (anc : ℕ) (h7 : 7 ≤ v.length) :
    toffoliCount m (.unitary (toLow (negate v anc))) = Shor.negateToffoliGates v.length := by
  rw [toffoliCount_toLow]; exact (negate_link_toffoli v anc h7).symm

/-- The construction is exact: it carries no rotation at all, so its error ledger is empty and
its `T` price is the Toffoli charge. -/
theorem rotationAngles_increment (v : List ℕ) (anc : ℕ) :
    rotationAngles (toLow (increment v anc)) = 0 := rotationAngles_toLow _

theorem rotationAngles_negate (v : List ℕ) (anc : ℕ) :
    rotationAngles (toLow (negate v anc)) = 0 := rotationAngles_toLow _

/-! ## Wires: the circuit touches the register and the ancilla, and nothing else -/

theorem Sup_reverse {S : List ℕ} {l : List QOp} (h : Sup S l) : Sup S l.reverse :=
  fun o ho => h o (List.mem_reverse.1 ho)

theorem Sup_mcxF (f : ℕ) : ∀ (ctrls : List ℕ) (t : ℕ) (borrow : List ℕ), 1 ≤ borrow.length →
    Sup (ctrls ++ t :: borrow) (mcxF f ctrls t borrow) := by
  induction f with
  | zero => intro ctrls t borrow _; exact Sup_nil _
  | succ f ih =>
    intro ctrls t borrow hb
    have ha : borrow.headD 0 ∈ borrow := by
      cases borrow with
      | nil => simp at hb
      | cons x xs => simp
    have ha' : ∀ q, q = borrow.headD 0 → q ∈ borrow := fun q hq => hq ▸ ha
    have hrest : ∀ q ∈ borrow.tail, q ∈ borrow := fun q hq => List.mem_of_mem_tail hq
    have hc1 : ∀ q ∈ ctrls.take ((ctrls.length + 1) / 2), q ∈ ctrls :=
      fun q hq => List.mem_of_mem_take hq
    have hc2 : ∀ q ∈ ctrls.drop ((ctrls.length + 1) / 2), q ∈ ctrls :=
      fun q hq => List.mem_of_mem_drop hq
    simp only [mcxF]
    split
    · next hcond => exact Sup_mcx ctrls t borrow (by omega)
    · next hcond =>
      have h1 : Sup (ctrls ++ t :: borrow)
          (mcxF f (ctrls.take ((ctrls.length + 1) / 2)) (borrow.headD 0)
            (ctrls.drop ((ctrls.length + 1) / 2) ++ t :: borrow.tail)) := by
        refine Sup_mono ?_ (ih _ _ _ (by simp only [List.length_append, List.length_cons]; omega))
        intro q hq
        simp only [List.mem_append, List.mem_cons] at hq ⊢
        have := hc1 q; have := hc2 q; have := hrest q; have := ha' q
        tauto
      have h2 : Sup (ctrls ++ t :: borrow)
          (mcxF f (ctrls.drop ((ctrls.length + 1) / 2) ++ [borrow.headD 0]) t
            (ctrls.take ((ctrls.length + 1) / 2) ++ borrow.tail)) := by
        refine Sup_mono ?_ (ih _ _ _ ?_)
        · intro q hq
          simp only [List.mem_append, List.mem_cons] at hq ⊢
          have := hc1 q; have := hc2 q; have := hrest q; have := ha' q
          tauto
        · rw [List.length_append]
          have hc1len : 1 ≤ (ctrls.take ((ctrls.length + 1) / 2)).length := by
            rw [List.length_take]; omega
          omega
      exact Sup_append.2 ⟨Sup_append.2 ⟨h1, h2⟩, Sup_append.2 ⟨h1, h2⟩⟩

theorem Sup_mcxG (ctrls : List ℕ) (t : ℕ) (borrow : List ℕ) (hb : 1 ≤ borrow.length) :
    Sup (ctrls ++ t :: borrow) (mcxG ctrls t borrow) := Sup_mcxF _ ctrls t borrow hb

theorem Sup_cuccaroAdd {S : List ℕ} (c : ℕ) (a b : List ℕ) (hc : c ∈ S) (ha : ∀ q ∈ a, q ∈ S)
    (hbb : ∀ q ∈ b, q ∈ S) (h1 : 1 ≤ a.length) (hab : a.length < b.length) :
    Sup S (cuccaroAdd c a b) := by
  have hca : ∀ q ∈ c :: a, q ∈ S := by
    intro q hq; rcases List.mem_cons.1 hq with rfl | hq; exacts [hc, ha q hq]
  have hA : ∀ i, i < a.length → a.getD i 0 ∈ S := fun i hi => getD_mem_of hi ha
  have hB : ∀ i, i < b.length → b.getD i 0 ∈ S := fun i hi => getD_mem_of hi hbb
  have hCh : ∀ i, i < a.length + 1 → (c :: a).getD i 0 ∈ S := fun i hi =>
    getD_mem_of (by simpa using hi) hca
  refine Sup_append.2 ⟨Sup_flatMap.2 ?_, Sup_cons.2 ⟨?_, Sup_flatMap.2 ?_⟩⟩
  · intro i hi
    rw [List.mem_range] at hi
    simp only [majGates]
    exact Sup_cons.2 ⟨wires2 (hA i hi) (hB i (by omega)),
      Sup_cons.2 ⟨wires2 (hA i hi) (hCh i (by omega)),
        Sup_cons.2 ⟨wires3 (hCh i (by omega)) (hB i (by omega)) (hA i hi), Sup_nil _⟩⟩⟩
  · exact wires2 (hA (a.length - 1) (by omega)) (hB a.length (by omega))
  · intro i hi
    rw [List.mem_reverse, List.mem_range] at hi
    simp only [umaGates]
    exact Sup_cons.2 ⟨wires3 (hCh i (by omega)) (hB i (by omega)) (hA i hi),
      Sup_cons.2 ⟨wires2 (hA i hi) (hCh i (by omega)),
        Sup_cons.2 ⟨wires2 (hCh i (by omega)) (hB i (by omega)), Sup_nil _⟩⟩⟩

theorem Sup_incBorrowed (v borrow : List ℕ) (h2 : 2 ≤ v.length) (hb : v.length ≤ borrow.length) :
    Sup (v ++ borrow) (incBorrowed v borrow) := by
  have hv : ∀ q ∈ v, q ∈ v ++ borrow := fun q hq => List.mem_append_left _ hq
  have hbo : ∀ q ∈ borrow, q ∈ v ++ borrow := fun q hq => List.mem_append_right _ hq
  have hgg : ∀ q ∈ borrow.take (v.length - 1), q ∈ v ++ borrow :=
    fun q hq => hbo q (List.mem_of_mem_take hq)
  have hc : borrow.getD (v.length - 1) 0 ∈ v ++ borrow := hbo _ (getD_mem _ _ (by omega))
  have hlen : (borrow.take (v.length - 1)).length = v.length - 1 := by
    rw [List.length_take]; omega
  have hsub : Sup (v ++ borrow)
      (cuccaroSub (borrow.getD (v.length - 1) 0) (borrow.take (v.length - 1)) v) :=
    Sup_reverse (Sup_cuccaroAdd _ _ _ hc hgg hv (by omega) (by omega))
  have hmapc : Sup (v ++ borrow) (v.map (fun t => QOp.cnot (borrow.getD (v.length - 1) 0) t)) :=
    Sup_map.2 (fun y hy => wires2 hc (hv y hy))
  have hmapx : Sup (v ++ borrow) ((borrow.take (v.length - 1)).map QOp.x) :=
    Sup_map.2 (fun y hy => wires1 (hgg y hy))
  rw [incBorrowed]
  refine Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2
    ⟨Sup_append.2 ⟨hmapc, hsub⟩, hmapx⟩, hsub⟩, hmapx⟩, ?_⟩, hmapc⟩
  exact Sup_cons.2 ⟨wires1 (hv _ (getD_mem _ _ (by omega))), Sup_nil _⟩

theorem Sup_incF (f : ℕ) : ∀ (v borrow : List ℕ), 1 ≤ borrow.length →
    Sup (v ++ borrow) (incF f v borrow) := by
  induction f with
  | zero => intro v borrow _; exact Sup_nil _
  | succ f ih =>
    intro v borrow hb
    have hv : ∀ q ∈ v, q ∈ v ++ borrow := fun q hq => List.mem_append_left _ hq
    have hbo : ∀ q ∈ borrow, q ∈ v ++ borrow := fun q hq => List.mem_append_right _ hq
    have ha : borrow.headD 0 ∈ borrow := by
      cases borrow with
      | nil => simp at hb
      | cons x xs => simp
    have ha' : ∀ q, q = borrow.headD 0 → q ∈ borrow := fun q hq => hq ▸ ha
    have hrest : ∀ q ∈ borrow.tail, q ∈ borrow := fun q hq => List.mem_of_mem_tail hq
    simp only [incF]
    split
    · next hc =>
      refine Sup_flatMap.2 (fun i hi => ?_)
      rw [List.mem_reverse, List.mem_range] at hi
      refine Sup_mono ?_ (Sup_mcxG (v.take i) (v.getD i 0) borrow hb)
      intro q hq
      simp only [List.mem_append, List.mem_cons] at hq ⊢
      rcases hq with hq | hq | hq
      · exact Or.inl (List.mem_of_mem_take hq)
      · exact Or.inl (hq ▸ getD_mem v i hi)
      · exact Or.inr hq
    · split
      · next hc => exact Sup_incBorrowed v borrow (by omega) (by omega)
      · split
        · next hc =>
          have hlen : (v.take (v.length - 1)).length = v.length - 1 := by
            rw [List.length_take]; omega
          have htop : v.getD (v.length - 1) 0 ∈ v := getD_mem _ _ (by omega)
          refine Sup_append.2 ⟨?_, ?_⟩
          · refine Sup_mono ?_ (Sup_mcxG (v.take (v.length - 1)) (v.getD (v.length - 1) 0)
              borrow hb)
            intro q hq
            simp only [List.mem_append, List.mem_cons] at hq ⊢
            rcases hq with hq | hq | hq
            · exact Or.inl (List.mem_of_mem_take hq)
            · exact Or.inl (hq ▸ htop)
            · exact Or.inr hq
          · refine Sup_mono ?_ (ih (v.take (v.length - 1))
              (borrow ++ [v.getD (v.length - 1) 0]) (by simp))
            intro q hq
            simp only [List.mem_append, List.mem_singleton] at hq ⊢
            rcases hq with hq | hq | hq
            · exact Or.inl (List.mem_of_mem_take hq)
            · exact Or.inr hq
            · exact Or.inl (hq ▸ htop)
        · next hc =>
          have hlowm : ∀ q ∈ v.take (v.length - (v.length - 1) / 2), q ∈ v :=
            fun q hq => List.mem_of_mem_take hq
          have hhighm : ∀ q ∈ v.drop (v.length - (v.length - 1) / 2), q ∈ v :=
            fun q hq => List.mem_of_mem_drop hq
          have hlow1 : 1 ≤ (v.take (v.length - (v.length - 1) / 2) ++ borrow.tail).length := by
            rw [List.length_append, List.length_take]
            omega
          have hcinc : Sup (v ++ borrow)
              (incF f (borrow.headD 0 :: v.drop (v.length - (v.length - 1) / 2))
                (v.take (v.length - (v.length - 1) / 2) ++ borrow.tail) ++
                [QOp.x (borrow.headD 0)]) := by
            refine Sup_append.2 ⟨Sup_mono ?_ (ih _ _ hlow1), ?_⟩
            · intro q hq
              simp only [List.mem_append, List.mem_cons] at hq ⊢
              have := hlowm q; have := hhighm q; have := hrest q; have := ha' q
              tauto
            · exact Sup_cons.2 ⟨wires1 (hbo _ ha), Sup_nil _⟩
          have hmcx : Sup (v ++ borrow)
              (mcxG (v.take (v.length - (v.length - 1) / 2)) (borrow.headD 0)
                (v.drop (v.length - (v.length - 1) / 2) ++ borrow.tail)) := by
            refine Sup_mono ?_ (Sup_mcxG _ _ _ ?_)
            · intro q hq
              simp only [List.mem_append, List.mem_cons] at hq ⊢
              have := hlowm q; have := hhighm q; have := hrest q; have := ha' q
              tauto
            · have : 1 ≤ (v.drop (v.length - (v.length - 1) / 2)).length := by
                rw [List.length_drop]; omega
              rw [List.length_append]; omega
          have hmapc : Sup (v ++ borrow)
              ((v.drop (v.length - (v.length - 1) / 2)).map
                (fun t => QOp.cnot (borrow.headD 0) t)) :=
            Sup_map.2 (fun y hy => wires2 (hbo _ ha) (hv y (hhighm y hy)))
          have htog : Sup (v ++ borrow)
              ((v.drop (v.length - (v.length - 1) / 2)).map (fun t => QOp.cnot (borrow.headD 0) t)
                ++ mcxG (v.take (v.length - (v.length - 1) / 2)) (borrow.headD 0)
                  (v.drop (v.length - (v.length - 1) / 2) ++ borrow.tail)
                ++ (v.drop (v.length - (v.length - 1) / 2)).map
                  (fun t => QOp.cnot (borrow.headD 0) t)) :=
            Sup_append.2 ⟨Sup_append.2 ⟨hmapc, hmcx⟩, hmapc⟩
          have hmapx : Sup (v ++ borrow)
              ((v.drop (v.length - (v.length - 1) / 2)).map QOp.x) :=
            Sup_map.2 (fun y hy => wires1 (hv y (hhighm y hy)))
          have hlast : Sup (v ++ borrow)
              (incF f (v.take (v.length - (v.length - 1) / 2))
                (v.drop (v.length - (v.length - 1) / 2) ++ borrow.headD 0 :: borrow.tail)) := by
            refine Sup_mono ?_
              (ih _ _ (by simp only [List.length_append, List.length_cons]; omega))
            intro q hq
            simp only [List.mem_append, List.mem_cons] at hq ⊢
            have := hlowm q; have := hhighm q; have := hrest q; have := ha' q
            tauto
          exact Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2 ⟨Sup_append.2
            ⟨Sup_append.2 ⟨hcinc, htog⟩, hmapx⟩, hcinc⟩, hmapx⟩, htog⟩, hlast⟩

theorem wiresOf_subset_of_Sup {l : List QOp} {S : List ℕ} (h : Sup S l) :
    wiresOf l ⊆ S.toFinset := by
  intro q hq
  simp only [wiresOf, List.mem_toFinset, List.mem_flatMap] at hq ⊢
  obtain ⟨o, ho, hq⟩ := hq
  exact h o ho q hq

/-- The live set the construction needs: the register and the ancilla. -/
theorem toFinset_reg (v : List ℕ) (anc : ℕ) : (v ++ [anc]).toFinset = v.toFinset ∪ {anc} := by
  simp

/-- **Every wire of the increment is a register bit or the ancilla.** -/
theorem wires_increment (v : List ℕ) (anc : ℕ) :
    wiresOf (increment v anc) ⊆ (v ++ [anc]).toFinset :=
  wiresOf_subset_of_Sup (Sup_incF (v.length + 1) v [anc] (by simp))

/-- **Every wire of the negation is a register bit or the ancilla.** -/
theorem wires_negate (v : List ℕ) (anc : ℕ) :
    wiresOf (negate v anc) ⊆ (v ++ [anc]).toFinset :=
  wiresOf_subset_of_Sup (Sup_append.2
    ⟨Sup_map.2 (fun y hy => wires1 (List.mem_append_left _ hy)),
      Sup_incF (v.length + 1) v [anc] (by simp)⟩)

/-! ## Frame: the circuit changes nothing outside the register and the ancilla -/

/-- One gate leaves every qubit it does not touch alone. -/
theorem apply_frame (o : QOp) (q : ℕ) (b : Model.ModelBasis) (h : q ∉ o.wires) :
    o.apply b q = b q := by
  cases o with
  | x t =>
    have hq : q ≠ t := by simpa [QOp.wires] using h
    simp [QOp.apply, hq]
  | cnot c t =>
    have hq : q ≠ t := by simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at h
                          tauto
    by_cases hct : c = t
    · simp [QOp.apply, hct]
    · simp [QOp.apply, hct, hq]
  | tof a c t =>
    have hq : q ≠ t := by simp only [QOp.wires, List.mem_cons, List.not_mem_nil, or_false] at h
                          tauto
    by_cases hbad : a = c ∨ a = t ∨ c = t
    · simp [QOp.apply, hbad]
    · simp [QOp.apply, hbad, hq]

/-- A list leaves every qubit none of its gates touches alone. -/
theorem run_frame (ops : List QOp) (q : ℕ) (b : Model.ModelBasis)
    (h : ∀ o ∈ ops, q ∉ o.wires) : run ops b q = b q := by
  induction ops generalizing b with
  | nil => rfl
  | cons o os ih =>
    show run os (o.apply b) q = b q
    rw [ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      apply_frame o q b (h o (List.mem_cons_self ..))]

/-- **The increment changes no qubit outside the register and the ancilla.** -/
theorem increment_frame (v : List ℕ) (anc : ℕ) (b : Model.ModelBasis) (q : ℕ)
    (hq : q ∉ v) (hanc : q ≠ anc) : run (increment v anc) b q = b q := by
  refine run_frame _ _ _ (fun o ho hw => ?_)
  have h := Sup_incF (v.length + 1) v [anc] (by simp) o ho q hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  tauto

/-- **The negation changes no qubit outside the register and the ancilla.** -/
theorem negate_frame (v : List ℕ) (anc : ℕ) (b : Model.ModelBasis) (q : ℕ)
    (hq : q ∉ v) (hanc : q ≠ anc) : run (negate v anc) b q = b q := by
  refine run_frame _ _ _ (fun o ho hw => ?_)
  have h := (Sup_append.2
    ⟨Sup_map.2 (fun y hy => wires1 (List.mem_append_left _ hy)),
      Sup_incF (v.length + 1) v [anc] (by simp)⟩ : Sup (v ++ [anc]) (negate v anc)) o ho q hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  tauto

/-! ## Compatibility: the contract of the construction and its validator obligation -/

/-- **The increment honours its contract** whenever its wires are live and the environment
accepts the empty error ledger for it: exact cost, exact peak (`= L.card`), clean, coherent,
adjointable and well formed, which is what the connector lemmas need. -/
theorem honours_increment (E : CostEnv) (v : List ℕ) (anc : ℕ) (L : Finset ℕ)
    (hL : (v ++ [anc]).toFinset ⊆ L) (hE : E.errSound [] (.unitary (toLow (increment v anc)))) :
    Honours E (classicalContract E (increment v anc) L) :=
  honours_classicalContract E _ L ((wires_increment v anc).trans hL) hE

theorem honours_negate (E : CostEnv) (v : List ℕ) (anc : ℕ) (L : Finset ℕ)
    (hL : (v ++ [anc]).toFinset ⊆ L) (hE : E.errSound [] (.unitary (toLow (negate v anc)))) :
    Honours E (classicalContract E (negate v anc) L) :=
  honours_classicalContract E _ L ((wires_negate v anc).trans hL) hE

/-- The peak of the increment is the live set it runs in: it allocates nothing. -/
theorem peak_increment (E : CostEnv) (v : List ℕ) (anc : ℕ) (L : Finset ℕ)
    (hL : (v ++ [anc]).toFinset ⊆ L) :
    (classicalContract E (increment v anc) L).cost.peakQubits = L.card :=
  classicalContract_peak E _ L ((wires_increment v anc).trans hL)

theorem peak_negate (E : CostEnv) (v : List ℕ) (anc : ℕ) (L : Finset ℕ)
    (hL : (v ++ [anc]).toFinset ⊆ L) :
    (classicalContract E (negate v anc) L).cost.peakQubits = L.card :=
  classicalContract_peak E _ L ((wires_negate v anc).trans hL)

/-! ## Cross-checks against the generated circuit

The counts below are read off the reference gate list (the Python generator of the same
construction), not off the closed forms. -/

set_option maxRecDepth 100000 in
example : gc (increment (List.range 7) 7) = (29, 114, 52) := by decide
set_option maxRecDepth 100000 in
example : gc (increment (List.range 8) 8) = (29, 114, 68) := by decide
set_option maxRecDepth 100000 in
example : gc (increment (List.range 12) 12) = (45, 182, 116) := by decide
set_option maxRecDepth 100000 in
example : gc (increment (List.range 13) 13) = (53, 216, 112) := by decide
set_option maxRecDepth 100000 in
example : gc (negate (List.range 7) 7) = (36, 114, 52) := by decide

end ForShor.Lowering.Construct.GidneyIncrement
