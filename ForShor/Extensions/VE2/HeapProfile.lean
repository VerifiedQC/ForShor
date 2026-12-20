import ForShor.Extensions.VE2.LeafRecords

/- The receipt is input data; no native execution claim. -/
namespace Shor.VE2.Leaf.HeapProfile

/-- The low A NAF columns of the encoder words. The second component accumulates
    the positive magnitude of the correction to subtract, before reduction. -/
def digits : ℕ → List ℕ → List ℕ × ℕ
  | 0, _ => ([], 0)
  | a + 1, words =>
    let odd := words.filter fun w => w % 2 == 1
    let neg := words.filter fun w => w % 4 == 3
    let next := words.map fun w => (w + (if w % 4 = 3 then 1 else 0)) / 2
    let rest := digits a next
    (odd.length :: rest.1, neg.length + 2 * rest.2)

def columns (r : Rec) : List ℕ × ℕ :=
  let modulus := 2 ^ r.A
  let words := (List.range r.wz).map fun j => encC r.τ r.wz r.A j % modulus
  let d := digits r.A words
  (d.1, (modulus - d.2 % modulus) % modulus)

/-- U2 AUDITED_DAG.2026-10-09T104700Z.jsonl.gz line 74, definition 117,
    weighted_heap program 60, code[0].evidence_boundary.receipt.spec.
    Histogram of both signs in increasing column order, and K. -/
def receipt60 : List ℕ × ℕ :=
  ([34, 20, 28, 27, 27, 27, 27, 27, 26, 27,
    27, 27, 27, 27, 27, 26, 27, 27, 26, 26,
    26, 26, 26, 26, 26, 26, 26, 26, 25, 25,
    25, 26, 26, 25, 25, 24, 24, 24, 24, 25,
    25, 26, 26, 27, 26, 26, 25, 26, 26, 25,
    26, 26, 27, 27, 27, 28, 27, 27, 26, 26,
    26, 26, 26, 26, 26, 25, 25, 25, 25, 25,
    25, 24, 24, 23, 23, 22, 22, 22, 22, 21,
    21, 22, 22, 22, 22, 23, 22, 23, 22, 23,
    23, 23, 23, 23, 23, 24, 24, 24, 24, 24,
    24, 24, 25, 24, 25, 25, 25, 25, 25, 25,
    26, 26, 27, 27, 27, 27, 27], 58246480812802668779696766772493727)

/-- Count iterations of the full-adder loop and the terminal half-adder. -/
def reductions : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | h + 3 => reductions (h + 1) + 1

structure Column where
  height : ℕ
  ands : ℕ
  fresh : ℕ  -- after the initial entry copies
  deriving DecidableEq

/-- Both resource paths keep the ordered heights. There is no consumer of a top carry. -/
def scan (steps : ℕ → ℕ) : List ℕ → ℕ → ℕ → List Column
  | [], _, _ => []
  | e :: es, K, carry =>
    let h := e + carry
    let absorb := if K % 2 = 1 ∧ 0 < h then 1 else 0
    let pad := if h = 0 then 1 else 0
    let n := steps h
    if es.isEmpty then [⟨h, 0, n + absorb + pad⟩]
    else ⟨h, n, 2 * (n + absorb) + pad⟩ :: scan steps es (K / 2) (h / 2 + absorb)

def profile (e : List ℕ) (K : ℕ) : List Column := scan (fun h => h / 2) e K 0

def allocs (e : List ℕ) (K : ℕ) : ℕ := e.sum + ((profile e K).map Column.fresh).sum

def census (e : List ℕ) (K : ℕ) : ℕ × ℕ :=
  (((profile e K).map Column.ands).sum, allocs e K - e.length)

theorem reductions_exact (h : ℕ) : reductions h = h / 2 := by
  induction h using reductions.induct
  · rfl
  · rfl
  · rfl
  · rename_i t ih
    rw [reductions, ih]
    omega

private theorem scan_length (steps : ℕ → ℕ) (e : List ℕ) (K carry : ℕ) :
    (scan steps e K carry).length = e.length := by
  induction e generalizing K carry with
  | nil => rfl
  | cons x xs ih =>
    rw [scan]
    cases xs with
    | nil => rfl
    | cons y ys => simp [ih]

theorem profile_exact (e : List ℕ) (K : ℕ) :
    profile e K = scan reductions e K 0 ∧ (profile e K).length = e.length := by
  unfold profile
  constructor
  · have hsteps : reductions = fun h => h / 2 := funext reductions_exact
    rw [hsteps]
  · exact scan_length _ e K 0

/-- Incoming carries already occupy allocated wires. Together with the entry copies
    and the remaining fresh wires they cover one output per remaining column. -/
private theorem scan_budget (e : List ℕ) (K carry : ℕ) :
    e.length ≤ carry + e.sum + ((scan (fun h => h / 2) e K carry).map Column.fresh).sum := by
  induction e generalizing K carry with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    let h := x + carry
    let pad := if h = 0 then 1 else 0
    let b := h / 2 + (if K % 2 = 1 ∧ 0 < h then 1 else 0)
    have output : 1 ≤ x + carry + pad := by
      unfold pad
      unfold h
      split <;> omega
    rw [scan]
    cases xs with
    | nil =>
      change 1 ≤ carry + [x].sum + [b + pad].sum
      simp only [List.sum_cons, List.sum_nil]
      omega
    | cons y ys =>
      specialize ih (K / 2) b
      change (y :: ys).length + 1 ≤ carry + (x :: y :: ys).sum +
        ((2 * b + pad) :: ((scan (fun n => n / 2) (y :: ys) (K / 2) b).map Column.fresh)).sum
      simp only [List.sum_cons] at ih ⊢
      omega

theorem garbage_exact (e : List ℕ) (K : ℕ) :
    (census e K).2 + e.length = allocs e K := by
  change allocs e K - e.length + e.length = allocs e K
  apply Nat.sub_add_cancel
  simpa only [Nat.zero_add, allocs, profile] using scan_budget e K 0

end Shor.VE2.Leaf.HeapProfile
