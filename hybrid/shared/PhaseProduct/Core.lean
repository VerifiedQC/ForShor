import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Logical phase-strict semantics in pi units. The baseline checker
executes integer row programs and proves their ordered checkpoints and final
restoration. Allocated arithmetic circuits and ForShor lowerers require a
separate refinement theorem. -/

namespace PhaseProduct

structure Word where
  width : ℕ
  signed : Bool
  deriving DecidableEq

abbrev Bits (w : Word) := Fin w.width → Bool

def digit (b : Bool) : ℤ := if b then 1 else 0

def weight (w : Word) (i : Fin w.width) : ℤ :=
  if w.signed && decide (i.val + 1 = w.width) then -(2 ^ i.val) else 2 ^ i.val

def decode (w : Word) (x : Bits w) : ℤ := ∑ i, weight w i * digit (x i)

structure Slot where
  left : Word
  right : Word
  scale : ℚ
  controlled : Bool
  deriving DecidableEq

structure Input (s : Slot) where
  x : Bits s.left
  z : Bits s.right
  control : Bool

abbrev Action (s : Slot) := Input s → ℚ

def enabled (s : Slot) (v : Input s) : ℚ := if s.controlled && !v.control then 0 else 1

def spec (s : Slot) : Action s := fun v =>
  enabled s v * s.scale * (decode s.left v.x : ℚ) * (decode s.right v.z : ℚ)

def grid (s : Slot) : Action s := fun v =>
  ∑ i, ∑ j, enabled s v * s.scale *
    ((weight s.left i * digit (v.x i) : ℤ) : ℚ) *
    ((weight s.right j * digit (v.z j) : ℤ) : ℚ)

theorem grid_correct (s : Slot) : grid s = spec s := by
  funext v
  unfold grid spec decode
  push_cast
  conv_rhs => lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

theorem controlled_off (s : Slot) (v : Input s) (hc : s.controlled = true)
    (hv : v.control = false) : grid s v = 0 := by simp [grid_correct, spec, enabled, hc, hv]

/-- Diagonal action on arbitrary joint amplitudes, with reference and borrowed
    labels bundled in R. The clean embedding attaches a fixed clean label. -/
noncomputable def phase (phi : ℝ) (e : ℚ) : ℂ := Complex.exp (Complex.I * (Real.pi * phi * (e : ℝ)))

noncomputable def framed {s : Slot} {R : Type} (phi : ℝ) (a : Action s)
    (ψ : Input s × R → ℂ) (p : Input s × R) := phase phi (a p.1) * ψ p

theorem framed_correct {s : Slot} {R : Type} (phi : ℝ) {a : Action s} (h : a = spec s)
    (ψ : Input s × R → ℂ) : framed phi a ψ = framed phi (spec s) ψ := by rw [h]

theorem phase_norm (phi : ℝ) (e : ℚ) : ‖phase phi e‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

noncomputable def unframe {s : Slot} {R : Type} (phi : ℝ) (a : Action s)
    (ψ : Input s × R → ℂ) (p : Input s × R) := ψ p / phase phi (a p.1)

theorem framed_inverse {s : Slot} {R : Type} (phi : ℝ) (a : Action s)
    (ψ : Input s × R → ℂ) :
    unframe phi a (framed phi a ψ) = ψ ∧ framed phi a (unframe phi a ψ) = ψ := by
  constructor <;> funext p <;> unfold unframe framed <;> field_simp [phase]

def cleanEmbed {s : Slot} {R C : Type} (clean : C) (p : Input s × R) := (p, clean)

theorem cleanEmbed_injective {s : Slot} {R C : Type} (clean : C) :
    Function.Injective (cleanEmbed (s := s) (R := R) clean) :=
  fun _ _ h => congrArg Prod.fst h

structure Family (s : Slot) where
  /-- Number of recursive phase calls, e.g. three for a two-limb table. -/
  arity : ℕ
  child : Fin arity → Slot
  run : ((i : Fin arity) → Action (child i)) → Action s
  correct : ∀ f, (∀ i, f i = spec (child i)) → run f = spec s

inductive Tree : Slot → Type where
  | leaf (s) : Tree s
  | node {s} (family : Family s) (children : (i : Fin family.arity) → Tree (family.child i)) : Tree s

def Tree.run {s} : Tree s → Action s
  | .leaf _ => grid _
  | .node family children => family.run fun i => (children i).run

theorem Tree.sound {s} (t : Tree s) : t.run = spec s := by
  induction t with
  | leaf s => exact grid_correct s
  | node f _ ih => exact f.correct _ ih

/-- A typed one-hole context may contain any number of enclosing family nodes. -/
theorem Tree.substitute {a b : Slot} (context : Tree a → Tree b) (old new : Tree a) :
    (context old).run = (context new).run := (context old).sound.trans (context new).sound.symm

/-- A portable two-limb schedule. Each child may use independent signed
    widths. Its local obligations specify encodability of the actual row,
    parent reconstruction, control and phase scale. -/
def rows (p : ℤ × ℤ) : Fin 3 → ℤ := ![p.1, p.1+p.2, p.2]
def coefficients (b : ℤ) : Fin 3 → ℚ := ![1-b, b, (b:ℚ)^2-b]

theorem radix_identity (b : ℤ) (x z : ℤ × ℤ) :
    (x.1 + (b:ℚ)*x.2) * (z.1 + (b:ℚ)*z.2) =
    ∑ i, coefficients b i * (rows x i : ℚ) * (rows z i : ℚ) := by
  simp [coefficients,rows,Fin.sum_univ_three]; ring

abbrev Row := ℤ × ℤ
abbrev Registers := Row × Row

inductive RowOp where
  | addLow (c : ℤ)
  | addHigh (c : ℤ)
  | saveLow
  | saveHigh
  deriving DecidableEq

def combine (a b : Row) (c : ℤ) : Row := (a.1 + c*b.1, a.2 + c*b.2)
def execute : List RowOp → Registers → List Row × Registers
  | [], r => ([], r)
  | .addLow c :: ops, r => execute ops (combine r.1 r.2 c, r.2)
  | .addHigh c :: ops, r => execute ops (r.1, combine r.2 r.1 c)
  | .saveLow :: ops, r => let out := execute ops r; (r.1 :: out.1, out.2)
  | .saveHigh :: ops, r => let out := execute ops r; (r.2 :: out.1, out.2)

def initial : Registers := ((1,0),(0,1))
def expected : List Row := [(1,0),(1,1),(0,1)]
def scheduleOK (p : List RowOp) : Bool := decide (execute p initial = (expected, initial))
def canonical : List RowOp := [.saveLow,.addLow 1,.saveLow,.addLow (-1),.saveHigh]
theorem canonical_ok : scheduleOK canonical = true := by decide
theorem invalid_schedule : scheduleOK [.saveLow,.addLow 1,.saveLow,.saveHigh] = false := by decide
theorem schedule_sound {p} (h : scheduleOK p = true) : execute p initial = (expected,initial) :=
  of_decide_eq_true h

def rowValue (p r : Row) : ℤ := r.1*p.1 + r.2*p.2
def values (p : Row) (r : Registers) : ℤ × ℤ := (rowValue p r.1, rowValue p r.2)
def executeValues : List RowOp → ℤ × ℤ → List ℤ × (ℤ × ℤ)
  | [], v => ([],v)
  | .addLow c :: ops,v => executeValues ops (v.1+c*v.2,v.2)
  | .addHigh c :: ops,v => executeValues ops (v.1,v.2+c*v.1)
  | .saveLow :: ops,v => let out := executeValues ops v; (v.1 :: out.1,out.2)
  | .saveHigh :: ops,v => let out := executeValues ops v; (v.2 :: out.1,out.2)

theorem rowValue_combine (p a b : Row) (c : ℤ) :
    rowValue p (combine a b c) = rowValue p a + c*rowValue p b := by
  simp [rowValue,combine]; ring

theorem execute_agrees (p : Row) (ops : List RowOp) (r : Registers) :
    executeValues ops (values p r) =
      ((execute ops r).1.map (rowValue p),values p (execute ops r).2) := by
  induction ops generalizing r with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | addLow c => simpa [execute,executeValues,values,rowValue_combine] using ih (combine r.1 r.2 c,r.2)
    | addHigh c => simpa [execute,executeValues,values,rowValue_combine] using ih (r.1,combine r.2 r.1 c)
    | saveLow => simp only [execute,executeValues,ih r,List.map_cons]; rfl
    | saveHigh => simp only [execute,executeValues,ih r,List.map_cons]; rfl

theorem checked_execution {ops : List RowOp} (h : scheduleOK ops = true) (p : Row) :
    executeValues ops p = ([p.1,p.1+p.2,p.2],p) := by
  have H := execute_agrees p ops initial
  rw [schedule_sound h] at H
  simpa [initial,expected,values,rowValue] using H

structure LegacyData (s : Slot) where
  program : List RowOp
  checked : scheduleOK program = true
  radix : ℤ
  child : Fin 3 → Slot
  leftLimbs : Bits s.left → ℤ × ℤ
  rightLimbs : Bits s.right → ℤ × ℤ
  args : (i : Fin 3) → Input s → Input (child i)
  leftSplit : ∀ x, decode s.left x = (leftLimbs x).1 + radix * (leftLimbs x).2
  rightSplit : ∀ z, decode s.right z = (rightLimbs z).1 + radix * (rightLimbs z).2
  leftRow : ∀ i v, decode (child i).left (args i v).x = rows (leftLimbs v.x) i
  rightRow : ∀ i v, decode (child i).right (args i v).z = rows (rightLimbs v.z) i
  controls : ∀ i v, enabled (child i) (args i v) = enabled s v
  scales : ∀ i, (child i).scale = s.scale * coefficients radix i

theorem LegacyData.realized {s : Slot} (d : LegacyData s) (v : Input s) :
    executeValues d.program (d.leftLimbs v.x) =
      ((List.ofFn fun i => decode (d.child i).left (d.args i v).x),d.leftLimbs v.x) ∧
    executeValues d.program (d.rightLimbs v.z) =
      ((List.ofFn fun i => decode (d.child i).right (d.args i v).z),d.rightLimbs v.z) := by
  simp only [d.leftRow,d.rightRow,checked_execution d.checked]
  exact ⟨rfl,rfl⟩

def LegacyData.family {s : Slot} (d : LegacyData s) : Family s where
  arity := 3
  child := d.child
  run f v := ∑ i, f i (d.args i v)
  correct f h := by
    funext v
    simp only [h,spec,d.leftRow,d.rightRow,d.controls,d.scales,d.leftSplit,d.rightSplit,
      Int.cast_add,Int.cast_mul]
    rw [mul_assoc (enabled s v * s.scale), radix_identity, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem framed_norm {s : Slot} {R : Type} (phi : ℝ) (a : Action s)
    (ψ : Input s × R → ℂ) (p : Input s × R) : ‖framed phi a ψ p‖ = ‖ψ p‖ := by
  simp [framed,phase_norm]

/-- At radix 2 the low limb is unsigned and the high limb is signed. -/
def parent (c : Bool) (q : ℚ) : Slot := ⟨⟨2,true⟩, ⟨2,true⟩, q, c⟩

def part : Fin 3 → Word := ![⟨1,false⟩, ⟨2,true⟩, ⟨1,true⟩]
def coeff : Fin 3 → ℚ := ![-1,2,2]
def childSlot (c : Bool) (q : ℚ) (i : Fin 3) : Slot :=
  ⟨part i, part i, q * coeff i, c⟩

def checkpoint (x : Bits ⟨2,true⟩) : (i : Fin 3) → Bits (part i) :=
  fun i j => if i = 0 then x 0 else if i = 2 then x 1 else
    if j.val = 0 then xor (x 0) (x 1) else !x 0 && x 1

def atChild {c q} (v : Input (parent c q)) (i : Fin 3) : Input (childSlot c q i) :=
  ⟨checkpoint v.x i, checkpoint v.z i, v.control⟩

/-- Integer lift of addScaled(+,shift=0) and its inverse, valid for all
    original limb vectors. The checkpoint is (low+high, high). -/
def addRow (p : ℤ × ℤ) := (p.1 + p.2, p.2)
def undoRow (p : ℤ × ℤ) := (p.1 - p.2, p.2)

theorem restore_rows (x z : ℤ × ℤ) :
    (undoRow (addRow x), undoRow (addRow z)) = (x,z) := by simp [undoRow, addRow]

def limbs (x : Bits ⟨2,true⟩) : ℤ × ℤ := (digit (x 0), -digit (x 1))

theorem split_realized : ∀ x : Bits ⟨2,true⟩,
    decode ⟨2,true⟩ x = (limbs x).1 + 2*(limbs x).2 := by decide

theorem rows_realized : ∀ (i : Fin 3) (x : Bits ⟨2,true⟩),
    decode (part i) (checkpoint x i) = rows (limbs x) i := by decide

theorem checkpoint_realized (x : Bits ⟨2,true⟩) :
    decode (part 1) (checkpoint x 1) = (addRow (limbs x)).1 := rows_realized 1 x

def witness (c : Bool) (q : ℚ) : LegacyData (parent c q) where
  program := canonical
  checked := canonical_ok
  radix := 2
  child := childSlot c q
  leftLimbs := limbs
  rightLimbs := limbs
  args := fun i v => atChild v i
  leftSplit := split_realized
  rightSplit := split_realized
  leftRow := fun i v => rows_realized i v.x
  rightRow := fun i v => rows_realized i v.z
  controls := fun _ _ => rfl
  scales := by intro i; fin_cases i <;> norm_num [parent,childSlot,coeff,coefficients]

def legacy (c : Bool) (q : ℚ) := (witness c q).family

theorem legacy_correct (c : Bool) (q : ℚ) (f : (i : Fin 3) → Action (childSlot c q i))
    (h : ∀ i, f i = spec (childSlot c q i)) :
    (legacy c q).run f = spec (parent c q) := (legacy c q).correct f h

def rectSlot (c : Bool) (q : ℚ) (i : Fin 3) : Slot := {childSlot c q i with right := ⟨2,true⟩}

def wideRightBits (x : Bits ⟨2,true⟩) (i : Fin 3) : Bits ⟨2,true⟩ :=
  fun j => if i = 0 then (j.val = 0 && x 0) else if i = 2 then x 1 else
    if j.val = 0 then xor (x 0) (x 1) else !x 0 && x 1

theorem wide_right_ok : ∀ (i : Fin 3) (x : Bits ⟨2,true⟩),
    decode ⟨2,true⟩ (wideRightBits x i) = rows (limbs x) i := by decide

def rectangular (c q) : LegacyData (parent c q) :=
  { witness c q with
    child := rectSlot c q
    args := fun i v => ⟨checkpoint v.x i,wideRightBits v.z i,v.control⟩
    leftRow := fun i v => rows_realized i v.x
    rightRow := fun i v => wide_right_ok i v.z
    controls := fun _ _ => rfl
    scales := (witness c q).scales }

def nested (c : Bool) (q : ℚ) : Tree (parent c q) :=
  by
    apply Tree.node (legacy c q)
    change ∀ i : Fin 3, Tree (childSlot c q i)
    intro i
    exact if h : i = 1 then by
      subst i
      exact .node (rectangular c (q*2)).family fun _ => .leaf _
    else .leaf _

theorem nested_correct (c q) : (nested c q).run = spec (parent c q) := (nested c q).sound

/-- A branch phase of one pi unit is observable against the off branch. -/
theorem controlled_phase_fault : phase 1 1 ≠ phase 1 0 := by
  norm_num [phase, mul_comm Complex.I, Complex.exp_pi_mul_I]

theorem missing_inverse_fails : addRow (1,-1) ≠ ((1,-1) : ℤ × ℤ) := by decide

theorem wrong_coefficient_fails : (-1 : ℚ)*1*1 + 1*1*1 + 2*0*0 ≠ 1 := by norm_num

end PhaseProduct

