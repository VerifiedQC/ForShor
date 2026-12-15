import ForShor.Shared.PhaseProduct.Core

/-! Exact integer semantics for a finite signed shift-add provider. -/
namespace PhaseProduct.ScaledAdd

structure Term where
  negative : Bool
  shift : ℕ
  deriving DecidableEq

def Term.value (t : Term) : ℤ := if t.negative then -(2 ^ t.shift) else 2 ^ t.shift

def Term.negate (t : Term) : Term := { t with negative := !t.negative }

theorem Term.value_negate (t : Term) : t.negate.value = -t.value := by
  cases t with | mk b s => cases b <;> simp [negate, value]

def coefficient : List Term → ℤ
  | [] => 0
  | t :: rest => t.value + coefficient rest

structure Provider (c : ℤ) where
  terms : List Term
  valid : coefficient terms = c

abbrev Registers (n : ℕ) := Fin n → ℤ

/-- Each microstep reads the current source and writes a single destination. -/
def run {n : ℕ} (dst src : Fin n) : List Term → Registers n → Registers n
  | [], r => r
  | t :: ts, r => run dst src ts (Function.update r dst (r dst + t.value * r src))

theorem run_eq {n : ℕ} {dst src : Fin n} (distinct : dst ≠ src)
    (ts : List Term) (r : Registers n) :
    run dst src ts r = Function.update r dst (r dst + coefficient ts * r src) := by
  induction ts generalizing r with
  | nil => simp [run, coefficient]
  | cons t ts ih =>
    simp only [run, ih, Function.update_self, Function.update_of_ne (Ne.symm distinct),
      Function.update_idem, coefficient, add_mul]
    congr 1
    ring

theorem realized {n : ℕ} {dst src : Fin n} (distinct : dst ≠ src)
    {c : ℤ} (p : Provider c) (r : Registers n) :
    run dst src p.terms r dst = r dst + c * r src := by
  rw [run_eq distinct, Function.update_self, p.valid]

theorem frame {n : ℕ} {dst src reg : Fin n} (distinct : dst ≠ src)
    (other : reg ≠ dst) (ts : List Term) (r : Registers n) :
    run dst src ts r reg = r reg := by
  rw [run_eq distinct, Function.update_of_ne other]

theorem source {n : ℕ} {dst src : Fin n} (distinct : dst ≠ src)
    (ts : List Term) (r : Registers n) : run dst src ts r src = r src :=
  frame distinct (Ne.symm distinct) ts r

private theorem coefficient_append (a b : List Term) :
    coefficient (a ++ b) = coefficient a + coefficient b := by
  induction a with
  | nil => simp [coefficient]
  | cons t ts ih => simp [coefficient, ih, add_assoc]

def inverse (ts : List Term) := ts.reverse.map Term.negate

theorem inverse_coefficient (ts : List Term) : coefficient (inverse ts) = -coefficient ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp [inverse, List.reverse_cons, coefficient_append, coefficient, Term.value_negate,
      ← ih, inverse]

private theorem cancel {n : ℕ} {dst src : Fin n} (distinct : dst ≠ src)
    (a b : List Term) (h : coefficient b = -coefficient a) (r : Registers n) :
    run dst src b (run dst src a r) = r := by
  rw [run_eq distinct b, run_eq distinct a, Function.update_self,
    Function.update_of_ne (Ne.symm distinct), Function.update_idem, h]
  simp

theorem inverse_restores {n : ℕ} {dst src : Fin n} (distinct : dst ≠ src)
    (ts : List Term) (r : Registers n) :
    run dst src (inverse ts) (run dst src ts r) = r ∧
    run dst src ts (run dst src (inverse ts) r) = r :=
  ⟨cancel distinct ts _ (inverse_coefficient ts) r,
   cancel distinct _ ts (by rw [inverse_coefficient, neg_neg]) r⟩

theorem invalid_provider : ¬ ∃ p : Provider 3, p.terms = [⟨false, 2⟩] := by
  rintro ⟨p, h⟩
  have hv := p.valid
  rw [h] at hv
  norm_num [coefficient, Term.value] at hv

inductive Op (n : ℕ) where
  | add (dst src : Fin n) (distinct : dst ≠ src) (c : ℤ) (p : Provider c)
  | save (reg : Fin n)

def execute {n : ℕ} : List (Op n) → Registers n → List ℤ × Registers n
  | [], r => ([], r)
  | .add dst src _ _ p :: ops, r => execute ops (run dst src p.terms r)
  | .save reg :: ops, r =>
    let out := execute ops r
    (r reg :: out.1, out.2)

end PhaseProduct.ScaledAdd
